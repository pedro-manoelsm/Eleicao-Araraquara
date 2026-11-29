import tempfile
import unittest
from pathlib import Path
import sys

import pandas as pd

PROJECT_DIR = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(PROJECT_DIR))

from gerar_mapa_eleicoes_araraquara_2026 import (
    ARQUIVO_INDEX_HTML,
    ARQUIVO_SAIDA_HTML,
    ARQUIVO_VOTACAO,
    MAPA_EQUIVALENCIA_BAIRROS,
    MIN_ZOOM_SP,
    SP_MAX_LAT,
    SP_MAX_LON,
    SP_MIN_LAT,
    SP_MIN_LON,
    calcular_metricas_eleitorais,
    executar_pipeline,
    extrair_resumo_outros_t1,
    padronizar_texto,
    reconciliar_nomes_bairros,
)


class TestPipelineEleicoesAraraquara(unittest.TestCase):
    def test_padronizar_texto(self):
        self.assertEqual(padronizar_texto("  Vila José Bonifácio  "), "VILA JOSE BONIFACIO")
        self.assertEqual(
            padronizar_texto("Dr. Tancredo de Almeida Neves (CECAP)"),
            "DR TANCREDO DE ALMEIDA NEVES CECAP",
        )
        self.assertEqual(padronizar_texto("Parque   São Paulo - I"), "PARQUE SAO PAULO I")
        self.assertEqual(padronizar_texto(None), "")
        self.assertEqual(padronizar_texto(float("nan")), "")

    def test_reconciliar_nomes_bairros(self):
        bairros_tse = [
            "CENTRO",
            "DR TANCREDO DE ALMEIDA NEVES CECAP",
            "JARDIM ROBERTO SELMI DEI",
            "BAIRRO INEXISTENTE XYZ",
        ]
        bairros_geo = [
            "CENTRO",
            "CONJUNTO HABITACIONAL DR TANCREDO DE ALMEIDA NEVES",
            "JD ROBERTO SELMI DEI",
        ]
        mapa, relatorio = reconciliar_nomes_bairros(
            bairros_tse=bairros_tse,
            bairros_geo=bairros_geo,
            dicionario_de_para=MAPA_EQUIVALENCIA_BAIRROS,
        )

        self.assertEqual(mapa["CENTRO"], "CENTRO")
        self.assertEqual(
            mapa["DR TANCREDO DE ALMEIDA NEVES CECAP"],
            "CONJUNTO HABITACIONAL DR TANCREDO DE ALMEIDA NEVES",
        )
        self.assertEqual(mapa["JARDIM ROBERTO SELMI DEI"], "JD ROBERTO SELMI DEI")
        self.assertNotIn("BAIRRO INEXISTENTE XYZ", mapa)

        metodos = dict(zip(relatorio["Bairro_TSE"], relatorio["Metodo"]))
        self.assertEqual(metodos["CENTRO"], "EXATO")
        self.assertEqual(metodos["DR TANCREDO DE ALMEIDA NEVES CECAP"], "DICIONARIO_DE_PARA")
        self.assertTrue(metodos["JARDIM ROBERTO SELMI DEI"].startswith("FUZZY"))
        self.assertEqual(metodos["BAIRRO INEXISTENTE XYZ"], "NAO_ENCONTRADO")

    def test_calcular_metricas_eleitorais(self):
        df = pd.DataFrame(
            [
                {"Bairro": "A", "Votos_Lula": 60, "Votos_Flavio": 40, "Votos_Lula_T1": 45, "Votos_Flavio_T1": 45, "Votos_Outros_T1": 10},
                {"Bairro": "Empate", "Votos_Lula": 50, "Votos_Flavio": 50, "Votos_Lula_T1": 50, "Votos_Flavio_T1": 50, "Votos_Outros_T1": 0},
                {"Bairro": "Zerado", "Votos_Lula": 0, "Votos_Flavio": 0, "Votos_Lula_T1": 0, "Votos_Flavio_T1": 0, "Votos_Outros_T1": 0},
            ]
        )
        res = calcular_metricas_eleitorais(df)

        self.assertEqual(res.loc[0, "Total_Votos_Validos"], 100)
        self.assertEqual(res.loc[0, "Perc_Lula"], 60.0)
        self.assertEqual(res.loc[0, "Perc_Flavio"], 40.0)
        self.assertEqual(res.loc[0, "Diferenca_Votos"], 20)
        self.assertEqual(res.loc[0, "Diferenca_Percentual"], 20.0)
        self.assertEqual(res.loc[0, "Perc_Outros_T1"], 10.0)
        self.assertEqual(res.loc[0, "Virada_Votos"], 20)

        self.assertEqual(res.loc[1, "Diferenca_Votos"], 0)
        self.assertEqual(res.loc[1, "Diferenca_Percentual"], 0.0)

        self.assertEqual(res.loc[2, "Total_Votos_Validos"], 0)
        self.assertEqual(res.loc[2, "Perc_Lula"], 0.0)
        self.assertEqual(res.loc[2, "Perc_Flavio"], 0.0)
        self.assertEqual(res.loc[2, "Diferenca_Percentual"], 0.0)
        self.assertEqual(res.loc[2, "Perc_Lula_T1"], 0.0)
        self.assertFalse(res.isna().any().any())

    def test_extrair_resumo_outros_t1(self):
        resumo = extrair_resumo_outros_t1(ARQUIVO_VOTACAO)
        self.assertIn("4.143", resumo)
        self.assertIn("3.963", resumo)
        self.assertIn("2.622", resumo)

    def test_pipeline_integracao_e_otimizacao(self):
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            html_out = tmp / "mapa_teste.html"
            csv_out = tmp / "resumo_teste.csv"

            gdf = executar_pipeline(
                caminho_saida_html=html_out,
                caminho_saida_csv=csv_out,
                gerar_index_hospedagem=False,
            )

            self.assertEqual(len(gdf), 45)
            self.assertEqual(int(gdf["Qtd_Secoes"].sum()), 602)
            # Validação 2º Turno
            self.assertEqual(int(gdf["Votos_Lula"].sum()), 68699)
            self.assertEqual(int(gdf["Votos_Flavio"].sum()), 63218)
            self.assertEqual(int(gdf["Diferenca_Votos"].sum()), 5481)
            # Validação 1º Turno e Virada
            self.assertEqual(int(gdf["Votos_Lula_T1"].sum()), 56181)
            self.assertEqual(int(gdf["Votos_Flavio_T1"].sum()), 57432)
            self.assertEqual(int(gdf["Votos_Outros_T1"].sum()), 11724)
            self.assertEqual(int(gdf["Diferenca_Votos_T1"].sum()), -1251)
            self.assertEqual(int(gdf["Virada_Votos"].sum()), 6732)
            # Validação de Eleitorado, Comparecimento e Abstenção oficial do TSE
            self.assertEqual(int(gdf["Eleitores_Aptos_T2"].sum()), 170293)
            self.assertEqual(int(gdf["Comparecimento_T2"].sum()), 137611)
            self.assertEqual(int(gdf["Abstencao_T2"].sum()), 32682)
            self.assertEqual(int(gdf["Eleitores_Aptos_T1"].sum()), 170310)
            self.assertEqual(int(gdf["Abstencao_T1"].sum()), 37117)

            self.assertTrue(html_out.exists())
            html_texto = html_out.read_text(encoding="utf-8")
            self.assertIn("254.508", html_texto)
            self.assertIn("32.682 (19.19%)", html_texto)
            self.assertIn("buildBairroPopupHtml", html_texto)
            self.assertIn("Abstenção nas seções do bairro (2ºT)", html_texto)
            # Valida endereços exatos dos locais de votação (TSE), votos por local e cartórios das ZEs
            self.assertIn("RUA JOÃO GURGEL, 1935", html_texto)
            self.assertIn("14801-405", html_texto)
            self.assertIn("Rua Itália (Rua 7), 1.673", html_texto)
            self.assertIn("Alameda Paulista, 2.380", html_texto)
            self.assertIn("Locais (67)", html_texto)
            self.assertIn("Votos por local / endereço", html_texto)

            # Metadados de hospedagem e otimização de payload (sem bibliotecas mortas)
            self.assertIn('<html lang="pt-BR">', html_texto)
            self.assertIn("<title>Eleições 2026 em Araraquara (SP)", html_texto)
            self.assertNotIn("code.jquery.com", html_texto)
            self.assertNotIn("bootstrap.bundle.min.js", html_texto)
            self.assertNotIn("Leaflet.awesome-markers", html_texto)
            self.assertNotIn(".resetStyle(", html_texto)

            # Integridade visual, vista satélite e responsividade mobile
            self.assertIn("rgba(255, 255, 255, 0.95)", html_texto)
            self.assertNotIn("rgba(255.", html_texto)
            self.assertIn("server.arcgisonline.com/ArcGIS/rest/services/World_Imagery", html_texto)
            self.assertNotIn("tile.openstreetmap.org", html_texto)
            self.assertIn("switchTurno('t1')", html_texto)
            self.assertIn("switchTurno('virada')", html_texto)
            self.assertIn("@media (max-width: 768px)", html_texto)
            self.assertIn("togglePanelMinimize()", html_texto)

            # Trava geográfica no Estado de São Paulo (maxBounds + minZoom responsivo)
            self.assertIn(f"[[{SP_MIN_LAT}, {SP_MIN_LON}], [{SP_MAX_LAT}, {SP_MAX_LON}]]", html_texto)
            self.assertIn("maxBoundsViscosity = 1.0", html_texto)
            self.assertIn(f"Math.max({MIN_ZOOM_SP}, map.getBoundsZoom(boundsSP, true))", html_texto)
            # Verifica que o script do mapa está dentro de <body> (HTML5 válido para WebViews mobile)
            self.assertLess(html_texto.rfind("</script>"), html_texto.rfind("</body>"))
            self.assertIn("height: 100dvh !important;", html_texto)

            self.assertTrue(csv_out.exists())
            df_csv = pd.read_csv(csv_out, sep=";", encoding="utf-8-sig")
            self.assertEqual(len(df_csv), 45)
            self.assertEqual(int(df_csv["Votos_Lula"].sum()), 68699)
            self.assertEqual(int(df_csv["Votos_Flavio"].sum()), 63218)


if __name__ == "__main__":
    unittest.main()
