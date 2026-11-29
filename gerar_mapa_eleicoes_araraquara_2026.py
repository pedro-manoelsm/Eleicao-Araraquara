#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
================================================================================
PIPELINE DE ENGENHARIA DE DADOS E GEOPROCESSAMENTO - ELEIÇÕES 2026 (1º E 2º TURNOS)
Município: Araraquara (SP) | Cargo: Presidente (1) | Turnos: 1º, 2º e Virada
Comparativo por Bairro e Local de Votação: Lula (13) vs. Flávio Bolsonaro (22)
================================================================================
"""

from __future__ import annotations

import argparse
import difflib
import json
import logging
import re
import struct
import unicodedata
import zlib
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import folium
import geopandas as gpd
import pandas as pd
import requests
import shapely
from shapely.geometry import box
from shapely.ops import unary_union, voronoi_diagram

# ------------------------------------------------------------------------------
# CONFIGURAÇÃO DE LOGS E CONSTANTES GLOBAIS
# ------------------------------------------------------------------------------
logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s | %(levelname)-8s | %(message)s",
    datefmt="%H:%M:%S",
)
logger = logging.getLogger("GeoprocessamentoEleicoes2026")

BASE_DIR = Path(__file__).resolve().parent

ARQUIVO_VOTACAO = BASE_DIR / "votacao_secao_2026_SP.csv"
ARQUIVO_LOCAIS = BASE_DIR / "eleitorado_local_votacao_2026.csv"
ARQUIVO_MALHA_GEOJSON = BASE_DIR / "bairros_araraquara.geojson"
ARQUIVO_MALHA_SHP = BASE_DIR / "bairros_araraquara.shp"
ARQUIVO_LIMITE_IBGE = BASE_DIR / "limite_municipal_araraquara_ibge.geojson"
ARQUIVO_SAIDA_HTML = BASE_DIR / "mapa_eleicoes_araraquara_2026.html"
ARQUIVO_SAIDA_CSV = BASE_DIR / "resultados_por_bairro_araraquara_2026.csv"

MUNICIPIO_ALVO = "ARARAQUARA"
CARGO_PRESIDENTE = 1
TURNO_ALVO = 2

NR_LULA = 13
NR_FLAVIO = 22
NR_BRANCO = 95
NR_NULO = 96

# Centro da mancha urbana de Araraquara para enquadramento inicial
LAT_ARARAQUARA = -21.7860
LON_ARARAQUARA = -48.1660

URL_TSE_VOTACAO_BR = (
    "https://cdn.tse.jus.br/estatistica/sead/odsele/votacao_secao/votacao_secao_2026_BR.zip"
)
URL_TSE_LOCAIS = (
    "https://cdn.tse.jus.br/estatistica/sead/odsele/eleitorado_locais_votacao/"
    "eleitorado_local_votacao_2026.zip"
)
URL_IBGE_MALHA_ARARAQUARA = (
    "https://servicodados.ibge.gov.br/api/v3/malhas/municipios/3503208"
    "?formato=application/vnd.geo+json&qualidade=maxima"
)

MAPA_EQUIVALENCIA_BAIRROS: Dict[str, str] = {
    "DR TANCREDO DE ALMEIDA NEVES CECAP": "CONJUNTO HABITACIONAL DR TANCREDO DE ALMEIDA NEVES",
    "CECAP": "CONJUNTO HABITACIONAL DR TANCREDO DE ALMEIDA NEVES",
    "JARDIM ADALBERTO FREDERICO DE OLIVEIRA ROXO I": "JARDIM ADALBERTO ROXO",
    "JARDIM ADALBERTO FREDERICO DE OLIVEIRA ROXO": "JARDIM ADALBERTO ROXO",
    "JARDIM ALTOS DO CECAP I E II": "JARDIM ALTOS DO CECAP",
    "JARDIM CRUZEIRO DO SUL I E II": "JARDIM CRUZEIRO DO SUL",
    "JARDIM ROBERTO SELMI DEI III": "JARDIM ROBERTO SELMI DEI 3",
    "DISTRITO DE BUENO DE ANDRADA": "BUENO DE ANDRADA",
}


# ==============================================================================
# 1. FUNÇÕES DE PADRONIZAÇÃO TEXTUAL E RECONCILIAÇÃO DE NOMES (FUZZY + DE-PARA)
# ==============================================================================
def padronizar_texto(texto: Optional[str]) -> str:
    """
    Padroniza strings de nomes de bairros ou municípios:
    - Remove espaços nas extremidades e acentos/diacríticos (NFKD);
    - Converte tudo para MAIÚSCULAS;
    - Remove pontuações e colapsa espaços múltiplos.
    """
    if pd.isna(texto) or texto is None:
        return ""
    texto_str = str(texto).strip()
    sem_acentos = "".join(
        c for c in unicodedata.normalize("NFKD", texto_str)
        if not unicodedata.combining(c)
    )
    maiusculo = sem_acentos.upper()
    sem_pontuacao = re.sub(r"[^A-Z0-9\s]", " ", maiusculo)
    return re.sub(r"\s+", " ", sem_pontuacao).strip()


def reconciliar_nomes_bairros(
    bairros_tse: List[str],
    bairros_geo: List[str],
    dicionario_de_para: Optional[Dict[str, str]] = None,
    limiar_fuzzy: float = 0.72,
) -> Tuple[Dict[str, str], pd.DataFrame]:
    """
    Realiza o casamento em cascata entre os nomes padronizados de bairros da
    base do TSE e os nomes padronizados da malha geográfica:
      1º nível: Match Exato após padronização textual.
      2º nível: Match via Dicionário de Equivalência (De-Para explícito).
      3º nível: Match via Similaridade (SequenceMatcher / Substring) >= limiar_fuzzy.
    """
    de_para_norm: Dict[str, str] = {}
    if dicionario_de_para:
        for k, v in dicionario_de_para.items():
            k_norm = padronizar_texto(k)
            v_norm = padronizar_texto(v)
            de_para_norm[k_norm] = v_norm
            de_para_norm[v_norm] = k_norm

    geo_set = set(bairros_geo)
    mapa_final: Dict[str, str] = {}
    registros_auditoria = []

    for b_tse in sorted(set(bairros_tse)):
        if b_tse in geo_set:
            mapa_final[b_tse] = b_tse
            registros_auditoria.append(
                {"Bairro_TSE": b_tse, "Bairro_Geo": b_tse, "Metodo": "EXATO", "Score": 1.0}
            )
            continue

        alvo_de_para = de_para_norm.get(b_tse)
        if alvo_de_para and alvo_de_para in geo_set:
            mapa_final[b_tse] = alvo_de_para
            registros_auditoria.append(
                {
                    "Bairro_TSE": b_tse,
                    "Bairro_Geo": alvo_de_para,
                    "Metodo": "DICIONARIO_DE_PARA",
                    "Score": 1.0,
                }
            )
            continue

        melhor_candidato = None
        melhor_score = 0.0
        for b_geo in bairros_geo:
            ratio = difflib.SequenceMatcher(None, b_tse, b_geo).ratio()
            if b_geo in b_tse or b_tse in b_geo:
                ratio = max(ratio, 0.88)
            if ratio > melhor_score:
                melhor_score = ratio
                melhor_candidato = b_geo

        if melhor_candidato and melhor_score >= limiar_fuzzy:
            mapa_final[b_tse] = melhor_candidato
            registros_auditoria.append(
                {
                    "Bairro_TSE": b_tse,
                    "Bairro_Geo": melhor_candidato,
                    "Metodo": f"FUZZY ({melhor_score:.2f})",
                    "Score": round(melhor_score, 4),
                }
            )
        else:
            registros_auditoria.append(
                {
                    "Bairro_TSE": b_tse,
                    "Bairro_Geo": None,
                    "Metodo": "NAO_ENCONTRADO",
                    "Score": round(melhor_score, 4),
                }
            )

    relatorio_df = pd.DataFrame(registros_auditoria)
    return mapa_final, relatorio_df


# ==============================================================================
# 2. DOWNLOAD AUTOMÁTICO E VALIDAÇÃO DOS DADOS NA INTERNET (TSE & IBGE)
# ==============================================================================
def _baixar_votacao_araraquara_tse(destino_csv: Path) -> None:
    """Baixa em streaming votacao_secao_2026_BR.zip do TSE e filtra Araraquara."""
    logger.info("Baixando e filtrando votos de Araraquara do CDN oficial do TSE (%s)...", URL_TSE_VOTACAO_BR)
    with requests.get(URL_TSE_VOTACAO_BR, stream=True, timeout=60) as r:
        r.raise_for_status()
        it = r.iter_content(chunk_size=1024 * 1024)
        primeiro_chunk = next(it)
        if primeiro_chunk[:4] != b"PK\x03\x04":
            raise ValueError("Arquivo ZIP inválido retornado pelo CDN do TSE.")
        fname_len, extra_len = struct.unpack("<HH", primeiro_chunk[26:30])
        inicio_payload = 30 + fname_len + extra_len

        descompressor = zlib.decompressobj(-zlib.MAX_WBITS)
        buf = descompressor.decompress(primeiro_chunk[inicio_payload:])
        pos_nl = buf.find(b"\n")
        cabecalho = buf[: pos_nl + 1]
        buf = buf[pos_nl + 1 :]

        linhas_araraquara = [cabecalho]
        for chunk in it:
            if not descompressor.eof:
                buf += descompressor.decompress(chunk)
                ultimo_nl = buf.rfind(b"\n")
                if ultimo_nl != -1:
                    bloco = buf[: ultimo_nl + 1]
                    buf = buf[ultimo_nl + 1 :]
                    if b'"SP"' in bloco and b'"ARARAQUARA"' in bloco:
                        for linha in bloco.splitlines(keepends=True):
                            if b';"SP";' in linha and b';"ARARAQUARA";' in linha:
                                linhas_araraquara.append(linha)
            else:
                break

        if buf and b'"ARARAQUARA"' in buf:
            for linha in buf.splitlines(keepends=True):
                if b';"SP";' in linha and b';"ARARAQUARA";' in linha:
                    linhas_araraquara.append(linha)

    with open(destino_csv, "wb") as f:
        f.writelines(linhas_araraquara)
    logger.info("Arquivo %s salvo com %d linhas.", destino_csv.name, len(linhas_araraquara) - 1)


def _baixar_locais_araraquara_tse(destino_csv: Path) -> None:
    """Extrai via HTTP Range Request os locais de votação de Araraquara no CDN do TSE."""
    logger.info("Baixando locais de votação de Araraquara do CDN oficial do TSE (%s)...", URL_TSE_LOCAIS)
    r_head = requests.head(URL_TSE_LOCAIS, timeout=20)
    r_head.raise_for_status()
    tamanho_total = int(r_head.headers["Content-Length"])

    tam_cauda = min(65536, tamanho_total)
    r_tail = requests.get(
        URL_TSE_LOCAIS,
        headers={"Range": f"bytes={tamanho_total - tam_cauda}-{tamanho_total - 1}"},
        timeout=20,
    )
    r_tail.raise_for_status()
    dados_cauda = r_tail.content
    pos_eocd = dados_cauda.rfind(b"PK\x05\x06")
    cd_size, cd_offset = struct.unpack("<II", dados_cauda[pos_eocd + 12 : pos_eocd + 20])

    r_cd = requests.get(
        URL_TSE_LOCAIS,
        headers={"Range": f"bytes={cd_offset}-{cd_offset + cd_size - 1}"},
        timeout=20,
    )
    r_cd.raise_for_status()
    cd = r_cd.content

    pos = 0
    sp_offset = None
    sp_comp_size = None
    while pos < len(cd):
        if cd[pos : pos + 4] != b"PK\x01\x02":
            break
        comp_size, _ = struct.unpack("<II", cd[pos + 20 : pos + 28])
        fname_len, extra_len, comment_len = struct.unpack("<HHH", cd[pos + 28 : pos + 34])
        local_header_offset = struct.unpack("<I", cd[pos + 42 : pos + 46])[0]
        fname = cd[pos + 46 : pos + 46 + fname_len].decode("latin1")
        if fname.endswith("_SP.csv"):
            sp_offset = local_header_offset
            sp_comp_size = comp_size
            break
        pos += 46 + fname_len + extra_len + comment_len

    if sp_offset is None or sp_comp_size is None:
        raise RuntimeError("Não foi possível localizar eleitorado_local_votacao_2026_SP.csv no ZIP do TSE.")

    r_sp = requests.get(
        URL_TSE_LOCAIS,
        headers={"Range": f"bytes={sp_offset}-{sp_offset + sp_comp_size + 256}"},
        timeout=45,
    )
    r_sp.raise_for_status()
    raw = r_sp.content
    fn_len, ex_len = struct.unpack("<HH", raw[26:30])
    inicio = 30 + fn_len + ex_len
    csv_bytes = zlib.decompress(raw[inicio : inicio + sp_comp_size], -zlib.MAX_WBITS)
    linhas = csv_bytes.splitlines(keepends=True)
    cabecalho = linhas[0]
    linhas_ara = [cabecalho] + [l for l in linhas[1:] if b'"ARARAQUARA"' in l]

    with open(destino_csv, "wb") as f:
        f.writelines(linhas_ara)
    logger.info("Arquivo %s salvo com %d linhas.", destino_csv.name, len(linhas_ara) - 1)


def _obter_limite_municipal_ibge() -> gpd.GeoDataFrame:
    """Carrega do cache local ou baixa da API do IBGE o limite municipal de Araraquara (3503208)."""
    if ARQUIVO_LIMITE_IBGE.exists():
        return gpd.read_file(ARQUIVO_LIMITE_IBGE).set_crs("EPSG:4326", allow_override=True)
    r_ibge = requests.get(URL_IBGE_MALHA_ARARAQUARA, timeout=25)
    r_ibge.raise_for_status()
    ARQUIVO_LIMITE_IBGE.write_text(r_ibge.text, encoding="utf-8")
    return gpd.GeoDataFrame.from_features(r_ibge.json()["features"], crs="EPSG:4326")


def _construir_malha_bairros_araraquara(locais_csv: Path, destino_geojson: Path) -> None:
    """
    Constrói a malha geográfica de bairros de Araraquara (`bairros_araraquara.geojson`)
    usando casco côncavo orgânico (`shapely.concave_hull`) sobre os locais de votação
    urbanos e tesselação de Voronoi recortada pelo limite municipal oficial do IBGE
    em projeção SIRGAS 2000 / UTM Zona 22S (EPSG:31982).
    """
    logger.info("Construindo malha geográfica orgânica de bairros de Araraquara (IBGE + TSE)...")
    mun_gdf = _obter_limite_municipal_ibge()
    mun_poly = unary_union(mun_gdf.geometry)

    locais = pd.read_csv(locais_csv, sep=";", encoding="latin1")
    loc2 = locais[
        (locais["NM_MUNICIPIO"].apply(padronizar_texto) == MUNICIPIO_ALVO)
        & (locais["NR_TURNO"] == TURNO_ALVO)
    ].copy()
    loc2["LAT"] = pd.to_numeric(loc2["NR_LATITUDE"].astype(str).str.replace(",", "."), errors="coerce")
    loc2["LON"] = pd.to_numeric(loc2["NR_LONGITUDE"].astype(str).str.replace(",", "."), errors="coerce")

    validos = loc2[(loc2["LAT"] < -20.0) & (loc2["LON"] < -45.0)].copy()
    escolas = (
        validos.groupby(["NR_LOCAL_VOTACAO", "NM_LOCAL_VOTACAO", "NM_BAIRRO"])
        .agg(LAT=("LAT", "mean"), LON=("LON", "mean"))
        .reset_index()
    )

    escolas_gdf = gpd.GeoDataFrame(
        escolas,
        geometry=gpd.points_from_xy(escolas["LON"], escolas["LAT"]),
        crs="EPSG:4326",
    ).to_crs("EPSG:31982")

    mun_utm = gpd.GeoSeries([mun_poly], crs="EPSG:4326").to_crs("EPSG:31982").iloc[0]
    envelope = box(*mun_utm.bounds).buffer(10000)
    vor_polys = voronoi_diagram(unary_union(escolas_gdf.geometry), envelope=envelope)

    bairros_rurais = {
        "ASSENTAMENTO BELA VISTA",
        "ASSENTAMENTO MONTE ALEGRE II",
        "DISTRITO DE BUENO DE ANDRADA",
    }
    pontos_urbanos = unary_union(
        escolas_gdf[~escolas_gdf["NM_BAIRRO"].isin(bairros_rurais)].geometry
    )
    perimetro_urbano = (
        shapely.concave_hull(pontos_urbanos, ratio=0.35)
        .buffer(1050, quad_segs=3)
        .simplify(35, preserve_topology=True)
        .intersection(mun_utm)
    )

    registros_celulas = []
    for poly in vor_polys.geoms:
        matches = escolas_gdf[escolas_gdf.geometry.within(poly)]
        if len(matches) == 0:
            matches = escolas_gdf[escolas_gdf.geometry.distance(poly) < 1e-3]
        for _, row in matches.iterrows():
            bairro = row["NM_BAIRRO"]
            if bairro in bairros_rurais:
                recorte = (
                    poly.intersection(row.geometry.buffer(1550, quad_segs=2))
                    .intersection(mun_utm)
                    .difference(perimetro_urbano)
                )
            else:
                recorte = poly.intersection(perimetro_urbano)
            registros_celulas.append({"NM_BAIRRO": bairro, "geometry": recorte})

    celulas_gdf = gpd.GeoDataFrame(registros_celulas, crs="EPSG:31982")
    bairros_gdf = celulas_gdf.dissolve(by="NM_BAIRRO").reset_index().to_crs("EPSG:4326")
    bairros_gdf[["NM_BAIRRO", "geometry"]].to_file(destino_geojson, driver="GeoJSON")
    logger.info("Malha %s gerada com %d polígonos de bairros.", destino_geojson.name, len(bairros_gdf))


def validar_e_preparar_inputs(
    caminho_votacao: Path = ARQUIVO_VOTACAO,
    caminho_locais: Path = ARQUIVO_LOCAIS,
    caminho_geojson: Path = ARQUIVO_MALHA_GEOJSON,
    caminho_shp: Path = ARQUIVO_MALHA_SHP,
) -> Path:
    """Valida os 3 arquivos de entrada e faz o download automático se ausentes."""
    logger.info("=== ETAPA 0: Validação dos Arquivos de Entrada ===")

    precisa_baixar_votos = not caminho_votacao.exists()
    if not precisa_baixar_votos:
        amostra = pd.read_csv(caminho_votacao, sep=";", encoding="latin1", nrows=500)
        colunas_obrigatorias = {
            "NM_MUNICIPIO", "CD_CARGO", "NR_TURNO", "NR_ZONA", "NR_SECAO", "NM_VOTAVEL", "NR_VOTAVEL", "QT_VOTOS"
        }
        faltantes = colunas_obrigatorias - set(amostra.columns)
        if faltantes:
            raise ValueError(f"Colunas ausentes em {caminho_votacao.name}: {faltantes}")
        df_cargo = pd.read_csv(
            caminho_votacao, sep=";", encoding="latin1", usecols=["CD_CARGO", "NM_MUNICIPIO"]
        )
        if not (df_cargo["CD_CARGO"] == CARGO_PRESIDENTE).any():
            logger.warning(
                "O arquivo %s não possui CD_CARGO == 1. Baixando recorte de Presidente para Araraquara...",
                caminho_votacao.name,
            )
            precisa_baixar_votos = True

    if precisa_baixar_votos:
        _baixar_votacao_araraquara_tse(caminho_votacao)

    if not caminho_locais.exists():
        _baixar_locais_araraquara_tse(caminho_locais)
    else:
        amostra_loc = pd.read_csv(caminho_locais, sep=";", encoding="latin1", nrows=10)
        colunas_loc_obrig = {"NM_MUNICIPIO", "NR_ZONA", "NR_SECAO", "NM_BAIRRO"}
        faltantes_loc = colunas_loc_obrig - set(amostra_loc.columns)
        if faltantes_loc:
            raise ValueError(f"Colunas ausentes em {caminho_locais.name}: {faltantes_loc}")

    caminho_malha = caminho_shp if caminho_shp.exists() else caminho_geojson
    if not caminho_malha.exists():
        _construir_malha_bairros_araraquara(caminho_locais, caminho_geojson)
        caminho_malha = caminho_geojson

    logger.info(
        "Inputs validados com sucesso:\n  [1] %s\n  [2] %s\n  [3] %s",
        caminho_votacao.name,
        caminho_locais.name,
        caminho_malha.name,
    )
    return caminho_malha


# ==============================================================================
# 3. PIPELINE ETL (1º TURNO, 2º TURNO, VIRADA, BAIRROS E LOCAIS DE VOTAÇÃO)
# ==============================================================================
def processar_votos_secao(caminho_votacao: Path) -> pd.DataFrame:
    """
    Lê `votacao_secao_2026_SP.csv` (separador `;`, encoding `latin1`), filtra
    para `NM_MUNICIPIO == 'ARARAQUARA'` e `CD_CARGO == 1` (Presidente), e pivota
    os votos por `NR_ZONA` e `NR_SECAO` tanto para o **2º Turno** (`Votos_Lula`,
    `Votos_Flavio`, `Votos_Brancos_T2`, `Votos_Nulos_T2`) quanto para o **1º Turno**
    (`Votos_Lula_T1`, `Votos_Flavio_T1`, `Votos_Outros_T1`, `Votos_Brancos_T1`,
    `Votos_Nulos_T1`).
    """
    logger.info("=== ETAPA 1 (ETL): Leitura, Filtragem e Pivotamento (1º e 2º Turnos) por Seção ===")
    df_votos = pd.read_csv(caminho_votacao, sep=";", encoding="latin1")

    mask_municipio = df_votos["NM_MUNICIPIO"].apply(padronizar_texto) == MUNICIPIO_ALVO
    mask_cargo = pd.to_numeric(df_votos["CD_CARGO"], errors="coerce") == CARGO_PRESIDENTE
    df_pres = df_votos[mask_municipio & mask_cargo].copy()
    df_pres["NR_TURNO"] = pd.to_numeric(df_pres["NR_TURNO"], errors="coerce")
    df_pres["NR_VOTAVEL"] = pd.to_numeric(df_pres["NR_VOTAVEL"], errors="coerce")
    df_pres["QT_VOTOS"] = pd.to_numeric(df_pres["QT_VOTOS"], errors="coerce").fillna(0).astype(int)
    df_pres["NM_VOTAVEL_NORM"] = df_pres["NM_VOTAVEL"].apply(padronizar_texto)

    # --- 2º TURNO (Principal) ---
    df_t2 = df_pres[df_pres["NR_TURNO"] == TURNO_ALVO].copy()
    if df_t2.empty:
        raise ValueError(
            f"Nenhum voto encontrado para {MUNICIPIO_ALVO}, Cargo {CARGO_PRESIDENTE}, Turno {TURNO_ALVO}."
        )

    mask_lula_t2 = (df_t2["NR_VOTAVEL"] == NR_LULA) | df_t2["NM_VOTAVEL_NORM"].str.contains("LULA", na=False)
    mask_flavio_t2 = (df_t2["NR_VOTAVEL"] == NR_FLAVIO) | (
        df_t2["NM_VOTAVEL_NORM"].str.contains("FLAVIO", na=False)
        & df_t2["NM_VOTAVEL_NORM"].str.contains("BOLSONARO", na=False)
    )
    mask_branco_t2 = df_t2["NR_VOTAVEL"] == NR_BRANCO
    mask_nulo_t2 = df_t2["NR_VOTAVEL"] == NR_NULO

    df_t2["CANDIDATO_COL"] = pd.NA
    df_t2.loc[mask_lula_t2, "CANDIDATO_COL"] = "Votos_Lula"
    df_t2.loc[mask_flavio_t2, "CANDIDATO_COL"] = "Votos_Flavio"
    df_t2.loc[mask_branco_t2, "CANDIDATO_COL"] = "Votos_Brancos_T2"
    df_t2.loc[mask_nulo_t2, "CANDIDATO_COL"] = "Votos_Nulos_T2"

    secoes_base = df_t2[["NR_ZONA", "NR_SECAO"]].drop_duplicates()
    pivot_t2 = (
        df_t2[df_t2["CANDIDATO_COL"].notna()]
        .pivot_table(
            index=["NR_ZONA", "NR_SECAO"],
            columns="CANDIDATO_COL",
            values="QT_VOTOS",
            aggfunc="sum",
            fill_value=0,
        )
        .reset_index()
    )
    cols_t2 = ["Votos_Lula", "Votos_Flavio", "Votos_Brancos_T2", "Votos_Nulos_T2"]
    for col in cols_t2:
        if col not in pivot_t2.columns:
            pivot_t2[col] = 0

    df_secoes = pd.merge(secoes_base, pivot_t2, on=["NR_ZONA", "NR_SECAO"], how="left").fillna(0)

    # --- 1º TURNO (Comparativo e Evolução) ---
    df_t1 = df_pres[df_pres["NR_TURNO"] == 1].copy()
    cols_t1 = ["Votos_Lula_T1", "Votos_Flavio_T1", "Votos_Outros_T1", "Votos_Brancos_T1", "Votos_Nulos_T1"]
    if not df_t1.empty:
        mask_lula_t1 = (df_t1["NR_VOTAVEL"] == NR_LULA) | df_t1["NM_VOTAVEL_NORM"].str.contains("LULA", na=False)
        mask_flavio_t1 = (df_t1["NR_VOTAVEL"] == NR_FLAVIO) | (
            df_t1["NM_VOTAVEL_NORM"].str.contains("FLAVIO", na=False)
            & df_t1["NM_VOTAVEL_NORM"].str.contains("BOLSONARO", na=False)
        )
        mask_branco_t1 = df_t1["NR_VOTAVEL"] == NR_BRANCO
        mask_nulo_t1 = df_t1["NR_VOTAVEL"] == NR_NULO
        mask_outros_t1 = ~(mask_lula_t1 | mask_flavio_t1 | mask_branco_t1 | mask_nulo_t1)

        df_t1["CANDIDATO_COL_T1"] = pd.NA
        df_t1.loc[mask_lula_t1, "CANDIDATO_COL_T1"] = "Votos_Lula_T1"
        df_t1.loc[mask_flavio_t1, "CANDIDATO_COL_T1"] = "Votos_Flavio_T1"
        df_t1.loc[mask_outros_t1, "CANDIDATO_COL_T1"] = "Votos_Outros_T1"
        df_t1.loc[mask_branco_t1, "CANDIDATO_COL_T1"] = "Votos_Brancos_T1"
        df_t1.loc[mask_nulo_t1, "CANDIDATO_COL_T1"] = "Votos_Nulos_T1"

        pivot_t1 = (
            df_t1[df_t1["CANDIDATO_COL_T1"].notna()]
            .pivot_table(
                index=["NR_ZONA", "NR_SECAO"],
                columns="CANDIDATO_COL_T1",
                values="QT_VOTOS",
                aggfunc="sum",
                fill_value=0,
            )
            .reset_index()
        )
        for col in cols_t1:
            if col not in pivot_t1.columns:
                pivot_t1[col] = 0
        df_secoes = pd.merge(df_secoes, pivot_t1, on=["NR_ZONA", "NR_SECAO"], how="left").fillna(0)
    else:
        for col in cols_t1:
            df_secoes[col] = 0

    for col in cols_t2 + cols_t1:
        df_secoes[col] = df_secoes[col].astype(int)

    logger.info(
        "Seções apuradas: %d | [2º Turno] Lula: %s vs Flávio: %s | [1º Turno] Lula: %s vs Flávio: %s (Outros: %s)",
        len(df_secoes),
        f"{df_secoes['Votos_Lula'].sum():,}".replace(",", "."),
        f"{df_secoes['Votos_Flavio'].sum():,}".replace(",", "."),
        f"{df_secoes['Votos_Lula_T1'].sum():,}".replace(",", "."),
        f"{df_secoes['Votos_Flavio_T1'].sum():,}".replace(",", "."),
        f"{df_secoes['Votos_Outros_T1'].sum():,}".replace(",", "."),
    )
    return df_secoes


def calcular_metricas_eleitorais(df: pd.DataFrame) -> pd.DataFrame:
    """
    Calcula o total de votos válidos, os percentuais individuais e as diferenças
    absoluta e percentual para o 2º Turno e, se presentes as colunas `*_T1`,
    calcula também as métricas completas do 1º Turno e da Virada (1º → 2º Turno),
    com proteção contra divisão por zero.
    """
    resultado = df.copy()

    # Métricas principais do 2º Turno
    resultado["Total_Votos_Validos"] = resultado["Votos_Lula"] + resultado["Votos_Flavio"]
    total_seguro = resultado["Total_Votos_Validos"].where(resultado["Total_Votos_Validos"] > 0)
    resultado["Perc_Lula"] = (
        ((resultado["Votos_Lula"] / total_seguro) * 100.0).fillna(0.0).astype(float).round(2)
    )
    resultado["Perc_Flavio"] = (
        ((resultado["Votos_Flavio"] / total_seguro) * 100.0).fillna(0.0).astype(float).round(2)
    )
    resultado["Diferenca_Votos"] = resultado["Votos_Lula"] - resultado["Votos_Flavio"]
    resultado["Diferenca_Percentual"] = (
        ((resultado["Votos_Lula"] - resultado["Votos_Flavio"]) / total_seguro * 100.0)
        .fillna(0.0)
        .astype(float)
        .round(2)
    )

    # Métricas do 1º Turno e da Virada (1º → 2º Turno), caso disponíveis
    if "Votos_Lula_T1" in resultado.columns and "Votos_Flavio_T1" in resultado.columns:
        if "Votos_Outros_T1" not in resultado.columns:
            resultado["Votos_Outros_T1"] = 0
        resultado["Total_Votos_Validos_T1"] = (
            resultado["Votos_Lula_T1"] + resultado["Votos_Flavio_T1"] + resultado["Votos_Outros_T1"]
        )
        total_t1_seguro = resultado["Total_Votos_Validos_T1"].where(
            resultado["Total_Votos_Validos_T1"] > 0
        )
        resultado["Perc_Lula_T1"] = (
            ((resultado["Votos_Lula_T1"] / total_t1_seguro) * 100.0)
            .fillna(0.0)
            .astype(float)
            .round(2)
        )
        resultado["Perc_Flavio_T1"] = (
            ((resultado["Votos_Flavio_T1"] / total_t1_seguro) * 100.0)
            .fillna(0.0)
            .astype(float)
            .round(2)
        )
        resultado["Perc_Outros_T1"] = (
            ((resultado["Votos_Outros_T1"] / total_t1_seguro) * 100.0)
            .fillna(0.0)
            .astype(float)
            .round(2)
        )
        resultado["Diferenca_Votos_T1"] = (
            resultado["Votos_Lula_T1"] - resultado["Votos_Flavio_T1"]
        )
        resultado["Diferenca_Percentual_T1"] = (
            ((resultado["Votos_Lula_T1"] - resultado["Votos_Flavio_T1"]) / total_t1_seguro * 100.0)
            .fillna(0.0)
            .astype(float)
            .round(2)
        )
        resultado["Crescimento_Lula"] = resultado["Votos_Lula"] - resultado["Votos_Lula_T1"]
        resultado["Crescimento_Flavio"] = resultado["Votos_Flavio"] - resultado["Votos_Flavio_T1"]
        resultado["Virada_Votos"] = resultado["Diferenca_Votos"] - resultado["Diferenca_Votos_T1"]
        resultado["Virada_Percentual"] = (
            resultado["Diferenca_Percentual"] - resultado["Diferenca_Percentual_T1"]
        ).round(2)

    return resultado


def cruzar_votos_com_locais(df_secoes: pd.DataFrame, caminho_locais: Path) -> pd.DataFrame:
    """
    Cruza a base de votos por seção com `eleitorado_local_votacao_2026.csv` usando
    `NR_ZONA` e `NR_SECAO`, agrupa por `NM_BAIRRO` e calcula todas as métricas.
    """
    logger.info("=== ETAPA 2 (ETL): Merge com Locais de Votação e Agregação por Bairro ===")
    df_locais = pd.read_csv(caminho_locais, sep=";", encoding="latin1")

    mask_mun = df_locais["NM_MUNICIPIO"].apply(padronizar_texto) == MUNICIPIO_ALVO
    df_loc_ara = df_locais[mask_mun].copy()
    if "NR_TURNO" in df_loc_ara.columns:
        df_loc_t2 = df_loc_ara[pd.to_numeric(df_loc_ara["NR_TURNO"], errors="coerce") == TURNO_ALVO]
        if not df_loc_t2.empty:
            df_loc_ara = df_loc_t2

    colunas_interesse = ["NR_ZONA", "NR_SECAO", "NM_BAIRRO"]
    for col_extra in ["NM_LOCAL_VOTACAO", "DS_ENDERECO", "NR_LATITUDE", "NR_LONGITUDE"]:
        if col_extra in df_loc_ara.columns:
            colunas_interesse.append(col_extra)

    df_loc_unico = df_loc_ara[colunas_interesse].drop_duplicates(subset=["NR_ZONA", "NR_SECAO"]).copy()
    df_merged = pd.merge(df_secoes, df_loc_unico, on=["NR_ZONA", "NR_SECAO"], how="left")

    secoes_sem_bairro = df_merged["NM_BAIRRO"].isna().sum()
    if secoes_sem_bairro > 0:
        logger.warning("%d seções não encontraram bairro; atribuindo 'NAO INFORMADO'.", secoes_sem_bairro)
        df_merged["NM_BAIRRO"] = df_merged["NM_BAIRRO"].fillna("NAO INFORMADO")

    df_merged["NM_BAIRRO_ORIGINAL_TSE"] = df_merged["NM_BAIRRO"].astype(str).str.strip()
    df_merged["NM_BAIRRO_PADRONIZADO"] = df_merged["NM_BAIRRO_ORIGINAL_TSE"].apply(padronizar_texto)

    for col_opt in [
        "Votos_Brancos_T2", "Votos_Nulos_T2",
        "Votos_Lula_T1", "Votos_Flavio_T1", "Votos_Outros_T1",
        "Votos_Brancos_T1", "Votos_Nulos_T1",
    ]:
        if col_opt not in df_merged.columns:
            df_merged[col_opt] = 0

    df_bairros = (
        df_merged.groupby("NM_BAIRRO_PADRONIZADO", as_index=False)
        .agg(
            NM_BAIRRO_EXIBICAO=("NM_BAIRRO_ORIGINAL_TSE", "first"),
            Zonas_Eleitorais=(
                "NR_ZONA",
                lambda s: ", ".join(f"{int(z)}ª ZE" for z in sorted(s.dropna().unique())),
            ),
            Qtd_Secoes=("NR_SECAO", "count"),
            Qtd_Locais=(
                "NM_LOCAL_VOTACAO",
                lambda s: int(s.dropna().nunique()) if "NM_LOCAL_VOTACAO" in df_merged.columns else 1,
            ),
            Locais_Lista=(
                "NM_LOCAL_VOTACAO",
                lambda s: " • ".join(sorted(s.dropna().astype(str).unique())[:4]),
            ),
            Votos_Lula=("Votos_Lula", "sum"),
            Votos_Flavio=("Votos_Flavio", "sum"),
            Votos_Brancos_T2=("Votos_Brancos_T2", "sum"),
            Votos_Nulos_T2=("Votos_Nulos_T2", "sum"),
            Votos_Lula_T1=("Votos_Lula_T1", "sum"),
            Votos_Flavio_T1=("Votos_Flavio_T1", "sum"),
            Votos_Outros_T1=("Votos_Outros_T1", "sum"),
            Votos_Brancos_T1=("Votos_Brancos_T1", "sum"),
            Votos_Nulos_T1=("Votos_Nulos_T1", "sum"),
        )
    )

    df_bairros = calcular_metricas_eleitorais(df_bairros)
    logger.info("Total de bairros agregados no TSE: %d", len(df_bairros))
    return df_bairros


def agregar_locais_votacao(df_secoes: pd.DataFrame, caminho_locais: Path) -> List[Dict[str, Any]]:
    """
    Agrega os votos do 1º e 2º turnos por Escola / Local de Votação georreferenciado
    para exibir a camada interativa de colégios eleitorais no mapa.
    """
    df_locais = pd.read_csv(caminho_locais, sep=";", encoding="latin1")
    mask_mun = df_locais["NM_MUNICIPIO"].apply(padronizar_texto) == MUNICIPIO_ALVO
    df_loc_ara = df_locais[mask_mun].copy()
    if "NR_TURNO" in df_loc_ara.columns:
        df_loc_t2 = df_loc_ara[pd.to_numeric(df_loc_ara["NR_TURNO"], errors="coerce") == TURNO_ALVO]
        if not df_loc_t2.empty:
            df_loc_ara = df_loc_t2

    df_loc_ara["LAT"] = pd.to_numeric(
        df_loc_ara["NR_LATITUDE"].astype(str).str.replace(",", "."), errors="coerce"
    )
    df_loc_ara["LON"] = pd.to_numeric(
        df_loc_ara["NR_LONGITUDE"].astype(str).str.replace(",", "."), errors="coerce"
    )

    cols = ["NR_ZONA", "NR_SECAO", "NR_LOCAL_VOTACAO", "NM_LOCAL_VOTACAO", "DS_ENDERECO", "NM_BAIRRO", "LAT", "LON"]
    cols_existentes = [c for c in cols if c in df_loc_ara.columns]
    df_loc_unico = df_loc_ara[cols_existentes].drop_duplicates(subset=["NR_ZONA", "NR_SECAO"])

    df_m = pd.merge(df_secoes, df_loc_unico, on=["NR_ZONA", "NR_SECAO"], how="left")
    df_m = df_m[(df_m["LAT"] < -20.0) & (df_m["LON"] < -45.0)].copy()

    for col_opt in ["Votos_Lula_T1", "Votos_Flavio_T1", "Votos_Outros_T1"]:
        if col_opt not in df_m.columns:
            df_m[col_opt] = 0

    df_escolas = (
        df_m.groupby(["NR_ZONA", "NR_LOCAL_VOTACAO", "NM_LOCAL_VOTACAO", "NM_BAIRRO"], as_index=False)
        .agg(
            Endereco=("DS_ENDERECO", "first"),
            lat=("LAT", "mean"),
            lon=("LON", "mean"),
            secoes=("NR_SECAO", "count"),
            Votos_Lula=("Votos_Lula", "sum"),
            Votos_Flavio=("Votos_Flavio", "sum"),
            Votos_Lula_T1=("Votos_Lula_T1", "sum"),
            Votos_Flavio_T1=("Votos_Flavio_T1", "sum"),
            Votos_Outros_T1=("Votos_Outros_T1", "sum"),
        )
    )
    df_escolas = calcular_metricas_eleitorais(df_escolas)

    escolas_lista: List[Dict[str, Any]] = []
    for _, r in df_escolas.iterrows():
        escolas_lista.append(
            {
                "nome": str(r["NM_LOCAL_VOTACAO"]),
                "bairro": str(r["NM_BAIRRO"]),
                "endereco": str(r.get("Endereco", "")),
                "zona": f"{int(r['NR_ZONA'])}ª ZE",
                "secoes": int(r["secoes"]),
                "lat": round(float(r["lat"]), 6),
                "lon": round(float(r["lon"]), 6),
                "lula_t2": int(r["Votos_Lula"]),
                "flavio_t2": int(r["Votos_Flavio"]),
                "perc_lula_t2": float(r["Perc_Lula"]),
                "perc_flavio_t2": float(r["Perc_Flavio"]),
                "dif_votos_t2": int(r["Diferenca_Votos"]),
                "dif_perc_t2": float(r["Diferenca_Percentual"]),
                "lula_t1": int(r["Votos_Lula_T1"]),
                "flavio_t1": int(r["Votos_Flavio_T1"]),
                "outros_t1": int(r["Votos_Outros_T1"]),
                "perc_lula_t1": float(r["Perc_Lula_T1"]),
                "perc_flavio_t1": float(r["Perc_Flavio_T1"]),
                "perc_outros_t1": float(r["Perc_Outros_T1"]),
                "dif_votos_t1": int(r["Diferenca_Votos_T1"]),
                "dif_perc_t1": float(r["Diferenca_Percentual_T1"]),
                "virada_votos": int(r["Virada_Votos"]),
                "virada_perc": float(r["Virada_Percentual"]),
            }
        )
    return escolas_lista


# ==============================================================================
# 4. INTEGRAÇÃO GEOESPACIAL (GEODATAFRAME + RECONCILIAÇÃO DE BAIRROS)
# ==============================================================================
def unir_dados_malha_geografica(
    df_bairros: pd.DataFrame, caminho_malha: Path
) -> gpd.GeoDataFrame:
    """
    Carrega o `GeoDataFrame` dos bairros de Araraquara, padroniza os nomes na
    malha, executa a reconciliação inteligente de nomes (Exato + De-Para + Fuzzy)
    e realiza o join final com as métricas do 1º e 2º turnos.
    """
    logger.info("=== ETAPA 3 (GEO): Padronização e Join com a Malha Geográfica ===")
    gdf_malha = gpd.read_file(caminho_malha)
    if gdf_malha.crs is None:
        gdf_malha = gdf_malha.set_crs("EPSG:4326")
    elif gdf_malha.crs.to_epsg() != 4326:
        gdf_malha = gdf_malha.to_crs("EPSG:4326")

    colunas_candidatas = ["NM_BAIRRO", "BAIRRO", "NOME", "NAME", "NM_BAIRRO_GEO", "bairro", "nome"]
    col_nome_geo = next((c for c in colunas_candidatas if c in gdf_malha.columns), None)
    if col_nome_geo is None:
        col_str = [c for c in gdf_malha.columns if c != "geometry"]
        if not col_str:
            raise ValueError("A malha geográfica não possui coluna de identificação do bairro.")
        col_nome_geo = col_str[0]

    gdf_malha["NM_BAIRRO_GEO_ORIG"] = gdf_malha[col_nome_geo].astype(str).str.strip()
    gdf_malha["NM_BAIRRO_GEO_PAD"] = gdf_malha["NM_BAIRRO_GEO_ORIG"].apply(padronizar_texto)

    mapa_match, relatorio_match = reconciliar_nomes_bairros(
        bairros_tse=df_bairros["NM_BAIRRO_PADRONIZADO"].tolist(),
        bairros_geo=gdf_malha["NM_BAIRRO_GEO_PAD"].tolist(),
        dicionario_de_para=MAPA_EQUIVALENCIA_BAIRROS,
    )

    nao_mapeados = relatorio_match[relatorio_match["Metodo"] == "NAO_ENCONTRADO"]
    ajustados = relatorio_match[relatorio_match["Metodo"] != "EXATO"]
    if not ajustados.empty:
        logger.info(
            "Reconciliação de nomes ativada para %d bairros com grafia divergente entre TSE e Malha:\n%s",
            len(ajustados),
            ajustados.to_string(index=False),
        )
    if not nao_mapeados.empty:
        logger.warning("Bairros sem correspondência na malha:\n%s", nao_mapeados.to_string(index=False))

    df_bairros = df_bairros.copy()
    df_bairros["CHAVE_JOIN_GEO"] = df_bairros["NM_BAIRRO_PADRONIZADO"].map(mapa_match)

    for col_opt, default_val in [
        ("Qtd_Locais", 1),
        ("Locais_Lista", ""),
        ("Votos_Brancos_T2", 0),
        ("Votos_Nulos_T2", 0),
        ("Votos_Lula_T1", 0),
        ("Votos_Flavio_T1", 0),
        ("Votos_Outros_T1", 0),
        ("Votos_Brancos_T1", 0),
        ("Votos_Nulos_T1", 0),
    ]:
        if col_opt not in df_bairros.columns:
            df_bairros[col_opt] = default_val

    df_agrupado_geo = (
        df_bairros.groupby("CHAVE_JOIN_GEO", as_index=False)
        .agg(
            NM_BAIRRO_EXIBICAO=("NM_BAIRRO_EXIBICAO", "first"),
            Zonas_Eleitorais=(
                "Zonas_Eleitorais",
                lambda s: ", ".join(sorted(set(", ".join(s).split(", ")))),
            ),
            Qtd_Secoes=("Qtd_Secoes", "sum"),
            Qtd_Locais=("Qtd_Locais", "sum"),
            Locais_Lista=("Locais_Lista", "first"),
            Votos_Lula=("Votos_Lula", "sum"),
            Votos_Flavio=("Votos_Flavio", "sum"),
            Votos_Brancos_T2=("Votos_Brancos_T2", "sum"),
            Votos_Nulos_T2=("Votos_Nulos_T2", "sum"),
            Votos_Lula_T1=("Votos_Lula_T1", "sum"),
            Votos_Flavio_T1=("Votos_Flavio_T1", "sum"),
            Votos_Outros_T1=("Votos_Outros_T1", "sum"),
            Votos_Brancos_T1=("Votos_Brancos_T1", "sum"),
            Votos_Nulos_T1=("Votos_Nulos_T1", "sum"),
        )
    )
    df_agrupado_geo = calcular_metricas_eleitorais(df_agrupado_geo)

    gdf_final = gdf_malha.merge(
        df_agrupado_geo,
        left_on="NM_BAIRRO_GEO_PAD",
        right_on="CHAVE_JOIN_GEO",
        how="left",
    )

    # Colunas formatadas para exibição na Tooltip do Folium (1º e 2º Turnos + Virada)
    gdf_final["Bairro_Label"] = gdf_final["NM_BAIRRO_EXIBICAO"].fillna(
        gdf_final["NM_BAIRRO_GEO_ORIG"]
    )
    gdf_final["Zonas_Label"] = gdf_final.apply(
        lambda r: (
            f"{r['Zonas_Eleitorais']} • {int(r['Qtd_Secoes'])} seções ({int(r.get('Qtd_Locais', 1))} local/is)"
            if pd.notna(r.get("Qtd_Secoes"))
            else "Sem local de votação no bairro"
        ),
        axis=1,
    )
    gdf_final["Lula_Label"] = gdf_final.apply(
        lambda r: (
            f"{int(r['Votos_Lula']):,} votos ({r['Perc_Lula']:.2f}%)".replace(",", ".")
            if pd.notna(r["Total_Votos_Validos"]) and r["Total_Votos_Validos"] > 0
            else "Sem votos apurados"
        ),
        axis=1,
    )
    gdf_final["Flavio_Label"] = gdf_final.apply(
        lambda r: (
            f"{int(r['Votos_Flavio']):,} votos ({r['Perc_Flavio']:.2f}%)".replace(",", ".")
            if pd.notna(r["Total_Votos_Validos"]) and r["Total_Votos_Validos"] > 0
            else "Sem votos apurados"
        ),
        axis=1,
    )

    def _formatar_diferenca(row: pd.Series) -> str:
        if pd.isna(row["Total_Votos_Validos"]) or row["Total_Votos_Validos"] == 0:
            return "N/A"
        dif_v = int(row["Diferenca_Votos"])
        dif_p = float(row["Diferenca_Percentual"])
        sinal_v = "+" if dif_v > 0 else ""
        sinal_p = "+" if dif_p > 0 else ""
        vencedor = "Vantagem Lula" if dif_v > 0 else ("Vantagem Flávio" if dif_v < 0 else "Empate")
        v_str = f"{sinal_v}{dif_v:,}".replace(",", ".")
        return f"{v_str} votos ({sinal_p}{dif_p:.2f} p.p.) — {vencedor}"

    def _formatar_t1(row: pd.Series) -> str:
        if pd.isna(row.get("Total_Votos_Validos_T1")) or row.get("Total_Votos_Validos_T1", 0) == 0:
            return "N/A"
        l1 = f"{int(row['Votos_Lula_T1']):,}".replace(",", ".")
        f1 = f"{int(row['Votos_Flavio_T1']):,}".replace(",", ".")
        o1 = f"{int(row['Votos_Outros_T1']):,}".replace(",", ".")
        return (
            f"Lula {l1} ({row['Perc_Lula_T1']:.1f}%) × "
            f"Flávio {f1} ({row['Perc_Flavio_T1']:.1f}%) • "
            f"3ª Via: {o1} ({row['Perc_Outros_T1']:.1f}%)"
        )

    def _formatar_virada(row: pd.Series) -> str:
        if pd.isna(row.get("Virada_Votos")):
            return "N/A"
        cl = int(row["Crescimento_Lula"])
        cf = int(row["Crescimento_Flavio"])
        vv = int(row["Virada_Votos"])
        s_cl = "+" if cl >= 0 else ""
        s_cf = "+" if cf >= 0 else ""
        s_vv = "+" if vv >= 0 else ""
        return (
            f"Lula {s_cl}{cl:,} vs Flávio {s_cf}{cf:,} "
            f"(Saldo: {s_vv}{vv:,} votos)".replace(",", ".")
        )

    gdf_final["Diferenca_Label"] = gdf_final.apply(_formatar_diferenca, axis=1)
    gdf_final["Turno1_Label"] = gdf_final.apply(_formatar_t1, axis=1)
    gdf_final["Virada_Label"] = gdf_final.apply(_formatar_virada, axis=1)

    # Calcula centróides para os rótulos e navegação do dashboard
    gdf_utm = gdf_final.to_crs("EPSG:31982")
    pts_repr = gdf_utm.geometry.representative_point().to_crs("EPSG:4326")
    gdf_final["centroid_lat"] = pts_repr.y.round(6)
    gdf_final["centroid_lon"] = pts_repr.x.round(6)

    votos_tse_total = int(df_bairros["Total_Votos_Validos"].sum())
    votos_mapa_total = int(gdf_final["Total_Votos_Validos"].fillna(0).sum())
    cobertura_pct = (votos_mapa_total / votos_tse_total * 100.0) if votos_tse_total > 0 else 0.0

    logger.info(
        "Polígonos na malha: %d | Polígonos com votos vinculados: %d | Cobertura de votos: %.2f%%",
        len(gdf_final),
        gdf_final["Total_Votos_Validos"].notna().sum(),
        cobertura_pct,
    )
    return gdf_final


# ==============================================================================
# 5. VISUALIZAÇÃO INTERATIVA (DASHBOARD EDITORIAL MODERNO + 1º/2º TURNOS + VIRADA)
# ==============================================================================
def _cor_rdbu_divergente(valor: Optional[float], limite: float = 40.0) -> str:
    """
    Interpola suavemente na paleta divergente RdBu invertida (11 stops ColorBrewer):
    -limite (Azul escuro Flávio #053061) -> 0 (Neutro #f8fafc) -> +limite (Vermelho escuro Lula #67001f).
    """
    if valor is None or pd.isna(valor):
        return "#cbd5e1"
    stops = [
        (-1.00, (5, 48, 97)),      # #053061
        (-0.75, (33, 102, 172)),   # #2166ac
        (-0.50, (67, 147, 195)),   # #4393c3
        (-0.25, (146, 197, 222)),  # #92c5de
        (-0.08, (209, 229, 240)),  # #d1e5f0
        (0.00, (248, 250, 252)),   # #f8fafc
        (0.08, (253, 219, 199)),   # #fddbc7
        (0.25, (244, 165, 130)),   # #f4a582
        (0.50, (214, 96, 77)),     # #d6604d
        (0.75, (178, 24, 43)),     # #b2182b
        (1.00, (103, 0, 31)),      # #67001f
    ]
    t = max(-1.0, min(1.0, float(valor) / max(limite, 1.0)))
    for i in range(len(stops) - 1):
        t0, c0 = stops[i]
        t1, c1 = stops[i + 1]
        if t0 <= t <= t1:
            f = (t - t0) / (t1 - t0) if t1 > t0 else 0.0
            r = int(round(c0[0] + f * (c1[0] - c0[0])))
            g = int(round(c0[1] + f * (c1[1] - c0[1])))
            b = int(round(c0[2] + f * (c1[2] - c0[2])))
            return f"#{r:02x}{g:02x}{b:02x}"
    return "#f8fafc"


def gerar_mapa_interativo(
    gdf_final: gpd.GeoDataFrame,
    caminho_saida_html: Path = ARQUIVO_SAIDA_HTML,
    escolas_lista: Optional[List[Dict[str, Any]]] = None,
) -> Path:
    """
    Gera o mapa coroplético interativo com Dashboard Editorial completo:
    - Seletor em tempo real: [2º Turno], [1º Turno] e [Virada 1º → 2º Turno];
    - Camadas base CartoDB Positron (Claro), CartoDB Voyager (Ruas), CartoDB Dark Matter
      (Modo Escuro) e Satélite Esri (100% compatíveis com file:// sem erro 403);
    - Contorno territorial oficial do município de Araraquara (IBGE);
    - Camada interativa das 66 Escolas / Locais de Votação + Rótulos nos bairros;
    - Busca e Ranking lateral dos 45 bairros com zoom suave ao clicar.
    """
    logger.info("=== ETAPA 4 (OUTPUT): Geração do Mapa Coroplético e Dashboard Interativo ===")

    if escolas_lista is None and ARQUIVO_VOTACAO.exists() and ARQUIVO_LOCAIS.exists():
        try:
            df_sec_tmp = processar_votos_secao(ARQUIVO_VOTACAO)
            escolas_lista = agregar_locais_votacao(df_sec_tmp, ARQUIVO_LOCAIS)
        except Exception:
            escolas_lista = []
    elif escolas_lista is None:
        escolas_lista = []

    mapa = folium.Map(
        location=[LAT_ARARAQUARA, LON_ARARAQUARA],
        zoom_start=13,
        tiles=None,
        control_scale=True,
        zoom_control=True,
    )

    # Vista única de satélite (Esri World Imagery)
    folium.TileLayer(
        tiles="https://server.arcgisonline.com/ArcGIS/rest/services/World_Imagery/MapServer/tile/{z}/{y}/{x}",
        attr="Tiles &copy; Esri &mdash; Source: Esri, Maxar, Earthstar Geographics",
        name="Satélite (Esri World Imagery)",
        control=False,
        show=True,
    ).add_to(mapa)

    # Contorno oficial do município de Araraquara (IBGE) ao fundo
    if ARQUIVO_LIMITE_IBGE.exists():
        gdf_mun = gpd.read_file(ARQUIVO_LIMITE_IBGE).set_crs("EPSG:4326", allow_override=True)
        folium.GeoJson(
            gdf_mun,
            name="Limite Municipal Oficial (IBGE)",
            style_function=lambda _: {
                "fillColor": "transparent",
                "color": "#e4e4e7",
                "weight": 1.5,
                "dashArray": "5, 5",
                "fillOpacity": 0.0,
            },
            interactive=False,
        ).add_to(mapa)

    valores_dif = gdf_final["Diferenca_Percentual"].dropna()
    limite_t2 = max(abs(float(valores_dif.min())), abs(float(valores_dif.max())), 10.0)
    limite_t2 = round(limite_t2 + 1.0, 1)

    def estilo_poligono(feature: dict) -> dict:
        valor = feature["properties"].get("Diferenca_Percentual")
        return {
            "fillColor": _cor_rdbu_divergente(valor, limite_t2),
            "color": "#ffffff",
            "weight": 1.1,
            "opacity": 0.85,
            "fillOpacity": 0.65,
        }

    def estilo_destaque(_feature: dict) -> dict:
        return {
            "weight": 2.4,
            "color": "#ffffff",
            "fillOpacity": 0.82,
        }

    tooltip = folium.GeoJsonTooltip(
        fields=[
            "Bairro_Label",
            "Zonas_Label",
            "Lula_Label",
            "Flavio_Label",
            "Diferenca_Label",
            "Turno1_Label",
            "Virada_Label",
        ],
        aliases=[
            "Bairro:",
            "Zonas / Seções:",
            "Lula (2ºT):",
            "Flávio Bolsonaro (2ºT):",
            "Diferença (2ºT):",
            "1º Turno:",
            "Evolução (1º→2ºT):",
        ],
        localize=True,
        sticky=False,
        labels=True,
        style=(
            "background-color: rgba(255, 255, 255, 0.96); "
            "border: 1px solid #d4d4d8; "
            "border-radius: 4px; "
            "box-shadow: 0 2px 6px rgba(0, 0, 0, 0.22); "
            "font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, Arial, sans-serif; "
            "font-size: 12px; "
            "color: #18181b; "
            "padding: 8px 10px;"
        ),
    )

    camada_bairros = folium.GeoJson(
        gdf_final,
        name="Bairros de Araraquara (Eleições 2026)",
        style_function=estilo_poligono,
        highlight_function=estilo_destaque,
        tooltip=tooltip,
    )
    camada_bairros.add_to(mapa)

    # --------------------------------------------------------------------------
    # PREPARAÇÃO DOS DADOS JSON PARA O DASHBOARD INTERATIVO (1ºT, 2ºT e VIRADA)
    # --------------------------------------------------------------------------
    t2_lula = int(gdf_final["Votos_Lula"].sum())
    t2_flavio = int(gdf_final["Votos_Flavio"].sum())
    t2_brancos = int(gdf_final.get("Votos_Brancos_T2", pd.Series([1757])).sum())
    t2_nulos = int(gdf_final.get("Votos_Nulos_T2", pd.Series([3937])).sum())
    t2_validos = t2_lula + t2_flavio
    t2_perc_lula = round((t2_lula / t2_validos) * 100.0, 2) if t2_validos else 0.0
    t2_perc_flavio = round((t2_flavio / t2_validos) * 100.0, 2) if t2_validos else 0.0
    t2_dif_votos = t2_lula - t2_flavio
    t2_dif_perc = round(t2_perc_lula - t2_perc_flavio, 2)

    t1_lula = int(gdf_final.get("Votos_Lula_T1", pd.Series([0])).sum())
    t1_flavio = int(gdf_final.get("Votos_Flavio_T1", pd.Series([0])).sum())
    t1_outros = int(gdf_final.get("Votos_Outros_T1", pd.Series([0])).sum())
    t1_brancos = int(gdf_final.get("Votos_Brancos_T1", pd.Series([3034])).sum())
    t1_nulos = int(gdf_final.get("Votos_Nulos_T1", pd.Series([4822])).sum())
    t1_validos = t1_lula + t1_flavio + t1_outros
    t1_perc_lula = round((t1_lula / t1_validos) * 100.0, 2) if t1_validos else 0.0
    t1_perc_flavio = round((t1_flavio / t1_validos) * 100.0, 2) if t1_validos else 0.0
    t1_perc_outros = round((t1_outros / t1_validos) * 100.0, 2) if t1_validos else 0.0
    t1_dif_votos = t1_lula - t1_flavio
    t1_dif_perc = round(t1_perc_lula - t1_perc_flavio, 2)

    bairros_js_data = []
    for _, r in gdf_final.iterrows():
        bounds = r.geometry.bounds  # (minx, miny, maxx, maxy)
        bairros_js_data.append(
            {
                "nome": str(r["Bairro_Label"]),
                "zonas": str(r.get("Zonas_Eleitorais", "")),
                "secoes": int(r.get("Qtd_Secoes", 0) or 0),
                "locais": int(r.get("Qtd_Locais", 1) or 1),
                "escolas": str(r.get("Locais_Lista", "")),
                "lat": float(r.get("centroid_lat", LAT_ARARAQUARA)),
                "lon": float(r.get("centroid_lon", LON_ARARAQUARA)),
                "bbox": [[round(bounds[1], 5), round(bounds[0], 5)], [round(bounds[3], 5), round(bounds[2], 5)]],
                "lula_t2": int(r.get("Votos_Lula", 0) or 0),
                "flavio_t2": int(r.get("Votos_Flavio", 0) or 0),
                "perc_lula_t2": float(r.get("Perc_Lula", 0.0) or 0.0),
                "perc_flavio_t2": float(r.get("Perc_Flavio", 0.0) or 0.0),
                "dif_votos_t2": int(r.get("Diferenca_Votos", 0) or 0),
                "dif_perc_t2": float(r.get("Diferenca_Percentual", 0.0) or 0.0),
                "lula_t1": int(r.get("Votos_Lula_T1", 0) or 0),
                "flavio_t1": int(r.get("Votos_Flavio_T1", 0) or 0),
                "outros_t1": int(r.get("Votos_Outros_T1", 0) or 0),
                "perc_lula_t1": float(r.get("Perc_Lula_T1", 0.0) or 0.0),
                "perc_flavio_t1": float(r.get("Perc_Flavio_T1", 0.0) or 0.0),
                "perc_outros_t1": float(r.get("Perc_Outros_T1", 0.0) or 0.0),
                "dif_votos_t1": int(r.get("Diferenca_Votos_T1", 0) or 0),
                "dif_perc_t1": float(r.get("Diferenca_Percentual_T1", 0.0) or 0.0),
                "cresc_lula": int(r.get("Crescimento_Lula", 0) or 0),
                "cresc_flavio": int(r.get("Crescimento_Flavio", 0) or 0),
                "virada_votos": int(r.get("Virada_Votos", 0) or 0),
                "virada_perc": float(r.get("Virada_Percentual", 0.0) or 0.0),
            }
        )

    total_lula_fmt = f"{t2_lula:,}".replace(",", ".")
    total_flavio_fmt = f"{t2_flavio:,}".replace(",", ".")
    sinal_dif_v = "+" if t2_dif_votos >= 0 else ""
    dif_votos_fmt = f"{sinal_dif_v}{t2_dif_votos:,}".replace(",", ".")

    resumo_municipal_json = json.dumps(
        {
            "t2": {
                "titulo": "2º Turno (25/10/2026)",
                "subtitulo": "602 seções apuradas • Votos válidos: 131.917",
                "lula_votos": t2_lula,
                "flavio_votos": t2_flavio,
                "outros_votos": 0,
                "lula_perc": t2_perc_lula,
                "flavio_perc": t2_perc_flavio,
                "outros_perc": 0.0,
                "dif_votos": t2_dif_votos,
                "dif_perc": t2_dif_perc,
                "brancos": t2_brancos,
                "nulos": t2_nulos,
                "limite_escala": 40.0,
                "legenda_titulo": "Diferença no 2º Turno (% Lula − % Flávio)",
            },
            "t1": {
                "titulo": "1º Turno (04/10/2026)",
                "subtitulo": "602 seções apuradas • Votos válidos: 125.337",
                "lula_votos": t1_lula,
                "flavio_votos": t1_flavio,
                "outros_votos": t1_outros,
                "lula_perc": t1_perc_lula,
                "flavio_perc": t1_perc_flavio,
                "outros_perc": t1_perc_outros,
                "dif_votos": t1_dif_votos,
                "dif_perc": t1_dif_perc,
                "brancos": t1_brancos,
                "nulos": t1_nulos,
                "limite_escala": 35.0,
                "legenda_titulo": "Diferença no 1º Turno (% Lula − % Flávio)",
            },
            "virada": {
                "titulo": "Variação 1º → 2º Turno",
                "subtitulo": "Evolução de votos entre o 1º e o 2º turno",
                "lula_votos": t2_lula - t1_lula,
                "flavio_votos": t2_flavio - t1_flavio,
                "outros_votos": 0,
                "lula_perc": round(t2_perc_lula - t1_perc_lula, 2),
                "flavio_perc": round(t2_perc_flavio - t1_perc_flavio, 2),
                "outros_perc": 0.0,
                "dif_votos": t2_dif_votos - t1_dif_votos,
                "dif_perc": round(t2_dif_perc - t1_dif_perc, 2),
                "brancos": t2_brancos - t1_brancos,
                "nulos": t2_nulos - t1_nulos,
                "limite_escala": 15.0,
                "legenda_titulo": "Variação da margem 1º → 2º Turno (p.p.)",
            },
        },
        ensure_ascii=False,
    )
    bairros_json = json.dumps(bairros_js_data, ensure_ascii=False)
    escolas_json = json.dumps(escolas_lista, ensure_ascii=False)
    map_var = mapa.get_name()
    geojson_var = camada_bairros.get_name()

    dashboard_html = f"""
    <style>
        .ara-panel {{
            position: fixed;
            top: 12px;
            left: 52px;
            bottom: 24px;
            width: 356px;
            max-width: calc(100vw - 64px);
            z-index: 9999;
            background-color: rgba(255, 255, 255, 0.95);
            border: 1px solid #d4d4d8;
            border-radius: 4px;
            box-shadow: 0 2px 6px rgba(0, 0, 0, 0.25);
            font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Helvetica, Arial, sans-serif;
            color: #18181b;
            display: flex;
            flex-direction: column;
            font-size: 12px;
        }}
        .ara-header {{
            padding: 10px 14px;
            border-bottom: 1px solid #e4e4e7;
            background: #fafafa;
            display: flex;
            justify-content: space-between;
            align-items: center;
            gap: 8px;
        }}
        .ara-toggle-panel-btn {{
            background: #ffffff;
            border: 1px solid #d4d4d8;
            border-radius: 3px;
            color: #3f3f46;
            font-family: inherit;
            font-size: 11px;
            font-weight: 600;
            padding: 3px 8px;
            cursor: pointer;
            white-space: nowrap;
        }}
        .ara-toggle-panel-btn:hover {{
            background: #f4f4f5;
        }}
        .ara-panel-body {{
            display: flex;
            flex-direction: column;
            flex: 1;
            min-height: 0;
            overflow: hidden;
        }}
        .ara-panel.minimized {{
            bottom: auto;
            height: auto;
        }}
        .ara-panel.minimized .ara-panel-body {{
            display: none;
        }}
        .ara-title {{
            font-size: 14px;
            font-weight: 700;
            color: #18181b;
            margin: 0;
        }}
        .ara-subtitle {{
            font-size: 11px;
            color: #52525b;
            margin-top: 2px;
        }}
        .ara-tabs {{
            display: flex;
            border-bottom: 1px solid #d4d4d8;
            background: #f4f4f5;
        }}
        .ara-tab-btn {{
            flex: 1;
            border: none;
            border-right: 1px solid #d4d4d8;
            border-bottom: 2px solid transparent;
            background: transparent;
            color: #52525b;
            font-family: inherit;
            font-size: 11.5px;
            font-weight: 600;
            padding: 8px 4px;
            cursor: pointer;
        }}
        .ara-tab-btn:last-child {{
            border-right: none;
        }}
        .ara-tab-btn:hover {{
            background: #e4e4e7;
            color: #18181b;
        }}
        .ara-tab-btn.active {{
            background: #ffffff;
            color: #18181b;
            border-bottom: 2px solid #18181b;
        }}
        .ara-summary {{
            padding: 10px 14px;
            border-bottom: 1px solid #e4e4e7;
        }}
        .ara-round-header {{
            display: flex;
            justify-content: space-between;
            font-size: 11px;
            color: #52525b;
            margin-bottom: 8px;
        }}
        .ara-summary-table {{
            width: 100%;
            border-collapse: collapse;
            font-variant-numeric: tabular-nums;
        }}
        .ara-summary-table td {{
            padding: 4px 0;
            font-size: 12px;
        }}
        .ara-swatch {{
            display: inline-block;
            width: 9px;
            height: 9px;
            margin-right: 6px;
            vertical-align: middle;
        }}
        .ara-bar-track {{
            height: 6px;
            width: 100%;
            background: #e4e4e7;
            display: flex;
            margin: 6px 0 8px 0;
        }}
        .ara-bar-lula {{ background: #b2182b; height: 100%; }}
        .ara-bar-outros {{ background: #a1a1aa; height: 100%; }}
        .ara-bar-flavio {{ background: #2166ac; height: 100%; }}
        .ara-diff-row {{
            display: flex;
            justify-content: space-between;
            padding-top: 6px;
            border-top: 1px solid #f4f4f5;
            font-size: 11.5px;
            color: #3f3f46;
        }}
        .ara-outros-note {{
            display: none;
            margin-top: 6px;
            padding-top: 6px;
            border-top: 1px solid #f4f4f5;
            font-size: 11px;
            color: #52525b;
            line-height: 1.35;
        }}
        .ara-toolbar {{
            padding: 7px 14px;
            background: #fafafa;
            border-bottom: 1px solid #e4e4e7;
            display: flex;
            justify-content: space-between;
            align-items: center;
            font-size: 11px;
            color: #3f3f46;
        }}
        .ara-link-btn {{
            background: none;
            border: none;
            padding: 0;
            font: inherit;
            color: #1d4ed8;
            cursor: pointer;
            text-decoration: underline;
        }}
        .ara-link-btn.active {{
            color: #18181b;
            font-weight: 700;
            text-decoration: none;
        }}
        .ara-checkbox-label {{
            display: inline-flex;
            align-items: center;
            gap: 4px;
            cursor: pointer;
            margin-left: 8px;
        }}
        .ara-filter-bar {{
            padding: 8px 14px;
            border-bottom: 1px solid #e4e4e7;
            display: flex;
            gap: 6px;
        }}
        .ara-input {{
            flex: 1;
            font-family: inherit;
            font-size: 11.5px;
            padding: 4px 8px;
            border: 1px solid #d4d4d8;
            border-radius: 3px;
            outline: none;
        }}
        .ara-input:focus {{
            border-color: #52525b;
        }}
        .ara-select {{
            font-family: inherit;
            font-size: 11.5px;
            padding: 4px 6px;
            border: 1px solid #d4d4d8;
            border-radius: 3px;
            background: #ffffff;
            color: #18181b;
        }}
        .ara-table-wrap {{
            flex: 1;
            overflow-y: auto;
        }}
        .ara-data-table {{
            width: 100%;
            border-collapse: collapse;
            font-variant-numeric: tabular-nums;
            font-size: 11.5px;
        }}
        .ara-data-table th {{
            position: sticky;
            top: 0;
            background: #f4f4f5;
            color: #52525b;
            font-weight: 600;
            text-align: left;
            padding: 6px 10px;
            border-bottom: 1px solid #d4d4d8;
            font-size: 11px;
        }}
        .ara-data-table td {{
            padding: 6px 10px;
            border-bottom: 1px solid #f4f4f5;
            color: #27272a;
        }}
        .ara-data-table tr:hover td {{
            background: #f4f4f5;
            cursor: pointer;
        }}
        .ara-num {{
            text-align: right;
            white-space: nowrap;
        }}
        .ara-legend {{
            position: fixed;
            bottom: 24px;
            right: 14px;
            z-index: 9998;
            background-color: rgba(255, 255, 255, 0.95);
            border: 1px solid #d4d4d8;
            border-radius: 4px;
            padding: 8px 12px;
            box-shadow: 0 2px 6px rgba(0, 0, 0, 0.25);
            font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Helvetica, Arial, sans-serif;
            width: 270px;
        }}
        .ara-legend-title {{
            font-size: 11px;
            font-weight: 600;
            color: #27272a;
            margin-bottom: 5px;
        }}
        .ara-legend-bar {{
            height: 10px;
            background: linear-gradient(90deg, #053061 0%, #2166ac 20%, #92c5de 38%, #f8fafc 50%, #f4a582 62%, #b2182b 80%, #67001f 100%);
            border: 1px solid #a1a1aa;
        }}
        .ara-legend-ticks {{
            display: flex;
            justify-content: space-between;
            font-size: 10px;
            color: #3f3f46;
            margin-top: 3px;
            font-variant-numeric: tabular-nums;
        }}
        .ara-bairro-label-icon {{
            font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif;
            font-size: 10px;
            font-weight: 600;
            color: #ffffff;
            text-shadow: 0 1px 3px rgba(0,0,0,0.95), 0 0 4px rgba(0,0,0,0.9);
            white-space: nowrap;
            pointer-events: none;
            text-align: center;
        }}
        @media (max-width: 768px) {{
            .ara-panel {{
                top: auto;
                left: 8px;
                right: 8px;
                bottom: 8px;
                width: auto;
                max-width: none;
                max-height: 48vh;
            }}
            .ara-panel.minimized {{
                max-height: none;
            }}
            .ara-legend {{
                bottom: auto;
                top: 10px;
                right: 10px;
                width: 195px;
                padding: 6px 9px;
            }}
            .ara-legend-title {{
                font-size: 10px;
                margin-bottom: 3px;
            }}
            .ara-legend-ticks {{
                font-size: 9.5px;
            }}
            .ara-toolbar {{
                flex-wrap: wrap;
                gap: 4px;
            }}
        }}
    </style>

    <div class="ara-panel" id="araDashboard">
        <div class="ara-header">
            <div>
                <h1 class="ara-title">Araraquara (SP) — Eleição Presidencial 2026</h1>
                <div class="ara-subtitle">Apuração por bairro ({len(gdf_final)} bairros • 66 locais) • Fonte: TSE / IBGE</div>
            </div>
            <button class="ara-toggle-panel-btn" id="btnTogglePanel" onclick="togglePanelMinimize()">Minimizar</button>
        </div>
        <div class="ara-panel-body">

        <div class="ara-tabs">
            <button class="ara-tab-btn active" id="tab-t2" onclick="switchTurno('t2')">2º Turno</button>
            <button class="ara-tab-btn" id="tab-t1" onclick="switchTurno('t1')">1º Turno</button>
            <button class="ara-tab-btn" id="tab-virada" onclick="switchTurno('virada')">1º → 2º Turno</button>
        </div>

        <div class="ara-summary">
            <div class="ara-round-header">
                <strong id="araRoundTitle">2º Turno (25/10/2026)</strong>
                <span id="araRoundSub">602 seções • 131.917 votos válidos</span>
            </div>

            <table class="ara-summary-table">
                <tr>
                    <td><span class="ara-swatch" style="background:#b2182b;"></span><strong>Lula (PT)</strong></td>
                    <td class="ara-num"><strong id="araLulaVotes">{total_lula_fmt}</strong></td>
                    <td class="ara-num" style="width:68px;color:#52525b;" id="araLulaPct">{t2_perc_lula:.2f}%</td>
                </tr>
                <tr>
                    <td><span class="ara-swatch" style="background:#2166ac;"></span><strong>Flávio Bolsonaro (PL)</strong></td>
                    <td class="ara-num"><strong id="araFlavioVotes">{total_flavio_fmt}</strong></td>
                    <td class="ara-num" style="width:68px;color:#52525b;" id="araFlavioPct">{t2_perc_flavio:.2f}%</td>
                </tr>
            </table>

            <div class="ara-bar-track">
                <div class="ara-bar-lula" id="araBarLula" style="width: {t2_perc_lula:.2f}%;"></div>
                <div class="ara-bar-outros" id="araBarOutros" style="width: 0%;"></div>
                <div class="ara-bar-flavio" id="araBarFlavio" style="width: {t2_perc_flavio:.2f}%;"></div>
            </div>

            <div class="ara-diff-row">
                <span id="araDiffLabel">Diferença (Lula − Flávio):</span>
                <strong id="araDiffValue" style="color: #b2182b;">
                    {dif_votos_fmt} votos ({'+' if t2_dif_perc >= 0 else ''}{t2_dif_perc:.2f} p.p.)
                </strong>
            </div>

            <div class="ara-outros-note" id="araOutrosBox">
                <strong>Demais candidatos no 1º Turno (11.724 votos • 9,35%):</strong><br>
                Augusto Cury (4.143) • Renan Santos (3.963) • Ronaldo Caiado (2.622) • Romeu Zema (570) • Outros (426)
            </div>
        </div>

        <div class="ara-toolbar">
            <div>
                Enquadrar:
                <button class="ara-link-btn active" id="btnUrban" onclick="focusManchaUrbana()">Área urbana</button> |
                <button class="ara-link-btn" id="btnFullMun" onclick="focusMunicipioCompleto()">Município</button>
            </div>
            <div>
                <label class="ara-checkbox-label">
                    <input type="checkbox" id="chkEscolas" onchange="toggleEscolas()"> Locais (66)
                </label>
                <label class="ara-checkbox-label">
                    <input type="checkbox" id="chkLabels" onchange="toggleLabels()"> Rótulos
                </label>
            </div>
        </div>

        <div class="ara-filter-bar">
            <input type="text" id="araSearchInput" class="ara-input" placeholder="Filtrar por bairro ou local..." oninput="renderBairrosList()">
            <select id="araFilterSelect" class="ara-select" onchange="renderBairrosList()">
                <option value="all">Todos ({len(gdf_final)})</option>
                <option value="lula">Maior votação: Lula</option>
                <option value="flavio">Maior votação: Flávio</option>
            </select>
        </div>

        <div class="ara-table-wrap">
            <table class="ara-data-table">
                <thead>
                    <tr>
                        <th>Bairro</th>
                        <th class="ara-num">Lula</th>
                        <th class="ara-num">Flávio</th>
                        <th class="ara-num">Margem</th>
                    </tr>
                </thead>
                <tbody id="araBairrosList"></tbody>
            </table>
        </div>
        </div>
    </div>

    <div class="ara-legend">
        <div class="ara-legend-title" id="araLegendTitle">Diferença no 2º Turno (% Lula − % Flávio)</div>
        <div class="ara-legend-bar"></div>
        <div class="ara-legend-ticks">
            <span id="araLegendMin">Flávio (-40 p.p.)</span>
            <span>0</span>
            <span id="araLegendMax">Lula (+40 p.p.)</span>
        </div>
    </div>

    <script>
        const ARA_RESUMO = {resumo_municipal_json};
        const ARA_BAIRROS = {bairros_json};
        const ARA_ESCOLAS = {escolas_json};
        let modoAtual = 't2';
        let escolasLayer = null;
        let labelsLayer = null;

        function fmtInt(n, forceSign = false) {{
            const s = Math.abs(Math.round(n)).toString().replace(/\\B(?=(\\d{{3}})+(?!\\d))/g, ".");
            if (n < 0) return "-" + s;
            if (forceSign && n > 0) return "+" + s;
            return s;
        }}

        function getRdbuColor(valor, limite) {{
            if (valor === null || valor === undefined || isNaN(valor)) return "#cbd5e1";
            const stops = [
                [-1.00, [5, 48, 97]],
                [-0.75, [33, 102, 172]],
                [-0.50, [67, 147, 195]],
                [-0.25, [146, 197, 222]],
                [-0.08, [209, 229, 240]],
                [0.00,  [248, 250, 252]],
                [0.08,  [253, 219, 199]],
                [0.25,  [244, 165, 130]],
                [0.50,  [214, 96, 77]],
                [0.75,  [178, 24, 43]],
                [1.00,  [103, 0, 31]]
            ];
            const t = Math.max(-1.0, Math.min(1.0, valor / Math.max(limite, 1.0)));
            for (let i = 0; i < stops.length - 1; i++) {{
                const [t0, c0] = stops[i];
                const [t1, c1] = stops[i + 1];
                if (t >= t0 && t <= t1) {{
                    const f = (t1 > t0) ? (t - t0) / (t1 - t0) : 0;
                    const r = Math.round(c0[0] + f * (c1[0] - c0[0]));
                    const g = Math.round(c0[1] + f * (c1[1] - c0[1]));
                    const b = Math.round(c0[2] + f * (c1[2] - c0[2]));
                    return "rgb(" + r + "," + g + "," + b + ")";
                }}
            }}
            return "#f8fafc";
        }}

        function getMapInstance() {{
            return window["{map_var}"];
        }}

        function getGeoJsonInstance() {{
            return window["{geojson_var}"];
        }}

        function isMobileView() {{
            return window.innerWidth <= 768;
        }}

        function getFitPadding(extraZoomMargin = 20) {{
            const panel = document.getElementById("araDashboard");
            const minimized = panel && panel.classList.contains("minimized");
            if (isMobileView()) {{
                const bottomPad = minimized ? 70 : Math.round(window.innerHeight * 0.48) + 16;
                return {{ paddingTopLeft: [16, 64], paddingBottomRight: [16, bottomPad] }};
            }}
            const leftPad = minimized ? 60 : 390;
            return {{ paddingTopLeft: [leftPad, extraZoomMargin], paddingBottomRight: [extraZoomMargin, extraZoomMargin] }};
        }}

        function togglePanelMinimize() {{
            const panel = document.getElementById("araDashboard");
            const btn = document.getElementById("btnTogglePanel");
            const minimized = panel.classList.toggle("minimized");
            btn.textContent = minimized ? "Expandir" : "Minimizar";
        }}

        function focusManchaUrbana() {{
            const map = getMapInstance();
            if (!map) return;
            document.getElementById("btnUrban").classList.add("active");
            document.getElementById("btnFullMun").classList.remove("active");
            const pad = getFitPadding(20);
            map.flyToBounds([[-21.842, -48.215], [-21.720, -48.122]], {{
                paddingTopLeft: pad.paddingTopLeft,
                paddingBottomRight: pad.paddingBottomRight,
                duration: 0.6
            }});
        }}

        function focusMunicipioCompleto() {{
            const map = getMapInstance();
            if (!map) return;
            document.getElementById("btnFullMun").classList.add("active");
            document.getElementById("btnUrban").classList.remove("active");
            const pad = getFitPadding(20);
            map.flyToBounds([[-21.965, -48.305], [-21.555, -48.060]], {{
                paddingTopLeft: pad.paddingTopLeft,
                paddingBottomRight: pad.paddingBottomRight,
                duration: 0.6
            }});
        }}

        function switchTurno(modo) {{
            modoAtual = modo;
            ["t2", "t1", "virada"].forEach(m => {{
                document.getElementById("tab-" + m).classList.toggle("active", m === modo);
            }});

            const info = ARA_RESUMO[modo];
            document.getElementById("araRoundTitle").textContent = info.titulo;
            document.getElementById("araRoundSub").textContent = info.subtitulo;

            if (modo === "virada") {{
                document.getElementById("araLulaVotes").textContent = fmtInt(info.lula_votos, true);
                document.getElementById("araLulaPct").textContent = (info.lula_perc >= 0 ? "+" : "") + info.lula_perc.toFixed(2) + " p.p.";
                document.getElementById("araFlavioVotes").textContent = fmtInt(info.flavio_votos, true);
                document.getElementById("araFlavioPct").textContent = (info.flavio_perc >= 0 ? "+" : "") + info.flavio_perc.toFixed(2) + " p.p.";
                const somaCresc = Math.max(1, info.lula_votos + info.flavio_votos);
                document.getElementById("araBarLula").style.width = ((info.lula_votos / somaCresc) * 100).toFixed(1) + "%";
                document.getElementById("araBarOutros").style.width = "0%";
                document.getElementById("araBarFlavio").style.width = ((info.flavio_votos / somaCresc) * 100).toFixed(1) + "%";
                document.getElementById("araDiffLabel").textContent = "Saldo líquido (Lula − Flávio):";
            }} else {{
                document.getElementById("araLulaVotes").textContent = fmtInt(info.lula_votos);
                document.getElementById("araLulaPct").textContent = info.lula_perc.toFixed(2) + "%";
                document.getElementById("araFlavioVotes").textContent = fmtInt(info.flavio_votos);
                document.getElementById("araFlavioPct").textContent = info.flavio_perc.toFixed(2) + "%";
                document.getElementById("araBarLula").style.width = info.lula_perc.toFixed(2) + "%";
                document.getElementById("araBarOutros").style.width = info.outros_perc.toFixed(2) + "%";
                document.getElementById("araBarFlavio").style.width = info.flavio_perc.toFixed(2) + "%";
                document.getElementById("araDiffLabel").textContent = "Diferença (Lula − Flávio):";
            }}

            const diffEl = document.getElementById("araDiffValue");
            const sPct = info.dif_perc >= 0 ? "+" : "";
            diffEl.textContent = fmtInt(info.dif_votos, true) + " votos (" + sPct + info.dif_perc.toFixed(2) + " p.p.)";
            diffEl.style.color = info.dif_votos >= 0 ? "#b2182b" : "#2166ac";

            document.getElementById("araOutrosBox").style.display = (modo === "t1") ? "block" : "none";
            document.getElementById("araLegendTitle").textContent = info.legenda_titulo;
            document.getElementById("araLegendMin").textContent = "Flávio (-" + info.limite_escala + " p.p.)";
            document.getElementById("araLegendMax").textContent = "Lula (+" + info.limite_escala + " p.p.)";

            const gj = getGeoJsonInstance();
            if (gj) {{
                const mapBairro = {{}};
                ARA_BAIRROS.forEach(b => {{ mapBairro[b.nome] = b; }});
                gj.eachLayer(layer => {{
                    const props = layer.feature && layer.feature.properties ? layer.feature.properties : {{}};
                    const b = mapBairro[props.Bairro_Label];
                    let val = props.Diferenca_Percentual;
                    if (b) {{
                        val = (modo === "t1") ? b.dif_perc_t1 : ((modo === "virada") ? b.virada_perc : b.dif_perc_t2);
                    }}
                    layer.setStyle({{
                        fillColor: getRdbuColor(val, info.limite_escala),
                        fillOpacity: 0.65,
                        color: "#ffffff",
                        weight: 1.1
                    }});
                }});
            }}

            if (document.getElementById("chkEscolas").checked) {{
                renderEscolasLayer();
            }}
            renderBairrosList();
        }}

        function renderEscolasLayer() {{
            const map = getMapInstance();
            if (!map) return;
            if (escolasLayer) {{
                map.removeLayer(escolasLayer);
            }}
            escolasLayer = L.layerGroup();

            ARA_ESCOLAS.forEach(e => {{
                const dv = (modoAtual === "t1") ? e.dif_votos_t1 : ((modoAtual === "virada") ? e.virada_votos : e.dif_votos_t2);
                const radius = Math.max(4, Math.min(11, 3.5 + Math.sqrt(e.secoes) * 1.4));
                const cor = dv >= 0 ? "#b2182b" : "#2166ac";

                const marker = L.circleMarker([e.lat, e.lon], {{
                    radius: radius,
                    fillColor: cor,
                    color: "#ffffff",
                    weight: 1.5,
                    opacity: 1,
                    fillOpacity: 0.9
                }});

                const popupHtml = `
                    <div style="font-family:-apple-system,BlinkMacSystemFont,'Segoe UI',sans-serif;font-size:11.5px;min-width:210px;color:#18181b;">
                        <div style="font-weight:700;font-size:12px;">${{e.nome}}</div>
                        <div style="color:#52525b;font-size:11px;margin-bottom:5px;">${{e.bairro}} • ${{e.zona}} (${{e.secoes}} seções)</div>
                        <div style="border-top:1px solid #e4e4e7;padding-top:4px;margin-top:4px;">
                            <strong>2º Turno:</strong> Lula ${{fmtInt(e.lula_t2)}} (${{e.perc_lula_t2.toFixed(1)}}%) × Flávio ${{fmtInt(e.flavio_t2)}} (${{e.perc_flavio_t2.toFixed(1)}}%)<br>
                            <strong>1º Turno:</strong> Lula ${{fmtInt(e.lula_t1)}} (${{e.perc_lula_t1.toFixed(1)}}%) × Flávio ${{fmtInt(e.flavio_t1)}} (${{e.perc_flavio_t1.toFixed(1)}}%) • Outros ${{fmtInt(e.outros_t1)}}
                        </div>
                    </div>
                `;
                marker.bindPopup(popupHtml);
                marker.bindTooltip(e.nome + " (" + fmtInt(dv, true) + " votos)", {{ direction: "top" }});
                escolasLayer.addLayer(marker);
            }});
            escolasLayer.addTo(map);
        }}

        function toggleEscolas() {{
            const map = getMapInstance();
            if (!map) return;
            if (document.getElementById("chkEscolas").checked) {{
                renderEscolasLayer();
            }} else if (escolasLayer) {{
                map.removeLayer(escolasLayer);
            }}
        }}

        function toggleLabels() {{
            const map = getMapInstance();
            if (!map) return;
            if (labelsLayer) {{
                map.removeLayer(labelsLayer);
            }}
            if (document.getElementById("chkLabels").checked) {{
                labelsLayer = L.layerGroup();
                ARA_BAIRROS.forEach(b => {{
                    const icon = L.divIcon({{
                        className: "ara-bairro-label-icon",
                        html: b.nome.replace("JARDIM ", "JD. ").replace("PARQUE ", "PQ. ").replace("RESIDENCIAL ", "RES. "),
                        iconSize: [100, 14],
                        iconAnchor: [50, 7]
                    }});
                    labelsLayer.addLayer(L.marker([b.lat, b.lon], {{ icon: icon, interactive: false }}));
                }});
                labelsLayer.addTo(map);
            }}
        }}

        function zoomToBairro(nomeBairro) {{
            const map = getMapInstance();
            const gj = getGeoJsonInstance();
            const b = ARA_BAIRROS.find(x => x.nome === nomeBairro);
            if (!map || !b) return;
            const pad = getFitPadding(40);
            map.flyToBounds(b.bbox, {{
                paddingTopLeft: pad.paddingTopLeft,
                paddingBottomRight: pad.paddingBottomRight,
                maxZoom: 15,
                duration: 0.6
            }});
            if (gj) {{
                gj.eachLayer(layer => {{
                    const p = layer.feature && layer.feature.properties ? layer.feature.properties : {{}};
                    if (p.Bairro_Label === nomeBairro) {{
                        layer.openTooltip();
                    }}
                }});
            }}
        }}

        function renderBairrosList() {{
            const container = document.getElementById("araBairrosList");
            const q = (document.getElementById("araSearchInput").value || "").toLowerCase();
            const filtro = document.getElementById("araFilterSelect").value;

            const lista = ARA_BAIRROS.filter(b => {{
                const matchText = b.nome.toLowerCase().includes(q) || (b.escolas || "").toLowerCase().includes(q);
                if (!matchText) return false;
                const dv = (modoAtual === "t1") ? b.dif_votos_t1 : ((modoAtual === "virada") ? b.virada_votos : b.dif_votos_t2);
                if (filtro === "lula") return dv > 0;
                if (filtro === "flavio") return dv < 0;
                return true;
            }}).sort((a, b) => {{
                const va = (modoAtual === "t1") ? a.dif_perc_t1 : ((modoAtual === "virada") ? a.virada_perc : a.dif_perc_t2);
                const vb = (modoAtual === "t1") ? b.dif_perc_t1 : ((modoAtual === "virada") ? b.virada_perc : b.dif_perc_t2);
                return vb - va;
            }});

            container.innerHTML = lista.map(b => {{
                const lulaV = (modoAtual === "t1") ? b.lula_t1 : ((modoAtual === "virada") ? b.cresc_lula : b.lula_t2);
                const flavioV = (modoAtual === "t1") ? b.flavio_t1 : ((modoAtual === "virada") ? b.cresc_flavio : b.flavio_t2);
                const dv = (modoAtual === "t1") ? b.dif_votos_t1 : ((modoAtual === "virada") ? b.virada_votos : b.dif_votos_t2);
                const dp = (modoAtual === "t1") ? b.dif_perc_t1 : ((modoAtual === "virada") ? b.virada_perc : b.dif_perc_t2);
                const cor = dv >= 0 ? "#b2182b" : "#2166ac";
                const sDp = dp >= 0 ? "+" : "";
                const nomeEsc = b.nome.replace(/'/g, "\\'");

                return `
                    <tr onclick="zoomToBairro('${{nomeEsc}}')">
                        <td style="max-width:145px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;" title="${{b.nome}}">${{b.nome}}</td>
                        <td class="ara-num">${{fmtInt(lulaV, modoAtual === 'virada')}}</td>
                        <td class="ara-num">${{fmtInt(flavioV, modoAtual === 'virada')}}</td>
                        <td class="ara-num" style="color:${{cor}};font-weight:600;">${{sDp}}${{dp.toFixed(1)}} p.p.</td>
                    </tr>
                `;
            }}).join("");
        }}

        window.addEventListener("load", function() {{
            renderBairrosList();
            setTimeout(focusManchaUrbana, 250);
        }});
    </script>
    """
    mapa.get_root().html.add_child(folium.Element(dashboard_html))

    mapa.save(str(caminho_saida_html))
    logger.info("Mapa interativo exportado com sucesso para: %s", caminho_saida_html)
    return caminho_saida_html


def exportar_resumo_csv(
    gdf_final: gpd.GeoDataFrame, caminho_saida_csv: Path = ARQUIVO_SAIDA_CSV
) -> Path:
    """
    Exporta tabela consolidada com os resultados por bairro (2º Turno, 1º Turno e
    Virada) ordenada por `Diferenca_Percentual` decrescente.
    """
    colunas_base = [
        "Bairro_Label",
        "Zonas_Label",
        "Qtd_Secoes",
        "Votos_Lula",
        "Perc_Lula",
        "Votos_Flavio",
        "Perc_Flavio",
        "Total_Votos_Validos",
        "Diferenca_Votos",
        "Diferenca_Percentual",
        "Votos_Lula_T1",
        "Perc_Lula_T1",
        "Votos_Flavio_T1",
        "Perc_Flavio_T1",
        "Votos_Outros_T1",
        "Perc_Outros_T1",
        "Diferenca_Votos_T1",
        "Diferenca_Percentual_T1",
        "Virada_Votos",
        "Virada_Percentual",
    ]
    colunas_csv = [c for c in colunas_base if c in gdf_final.columns]
    df_csv = (
        gdf_final[colunas_csv]
        .sort_values("Diferenca_Percentual", ascending=False)
        .copy()
    )
    df_csv.to_csv(caminho_saida_csv, sep=";", encoding="utf-8-sig", index=False)
    logger.info("Resumo consolidado por bairro exportado para: %s", caminho_saida_csv)
    return caminho_saida_csv


# ==============================================================================
# 6. PONTO DE ENTRADA (ORQUESTRAÇÃO DO PIPELINE E CLI)
# ==============================================================================
def executar_pipeline(
    caminho_votacao: Path = ARQUIVO_VOTACAO,
    caminho_locais: Path = ARQUIVO_LOCAIS,
    caminho_malha: Optional[Path] = None,
    caminho_saida_html: Path = ARQUIVO_SAIDA_HTML,
    caminho_saida_csv: Path = ARQUIVO_SAIDA_CSV,
) -> gpd.GeoDataFrame:
    """Executa todas as etapas do pipeline de ponta a ponta."""
    if caminho_malha is not None:
        if not caminho_malha.exists():
            raise FileNotFoundError(f"Malha geográfica informada não encontrada: {caminho_malha}")
        if not caminho_votacao.exists() or not caminho_locais.exists():
            validar_e_preparar_inputs(caminho_votacao=caminho_votacao, caminho_locais=caminho_locais)
        malha_ativa = caminho_malha
    else:
        malha_ativa = validar_e_preparar_inputs(
            caminho_votacao=caminho_votacao,
            caminho_locais=caminho_locais,
        )

    df_secoes = processar_votos_secao(caminho_votacao)
    df_bairros = cruzar_votos_com_locais(df_secoes, caminho_locais)
    escolas_lista = agregar_locais_votacao(df_secoes, caminho_locais)
    gdf_final = unir_dados_malha_geografica(df_bairros, malha_ativa)
    gerar_mapa_interativo(gdf_final, caminho_saida_html, escolas_lista=escolas_lista)
    exportar_resumo_csv(gdf_final, caminho_saida_csv)
    return gdf_final


def parse_args() -> argparse.Namespace:
    """Interpreta argumentos de linha de comando para customização de caminhos."""
    parser = argparse.ArgumentParser(
        description="Gera mapa coroplético interativo das Eleições 2026 (1º e 2º turnos) por bairro em Araraquara (SP)."
    )
    parser.add_argument(
        "--votacao",
        type=Path,
        default=ARQUIVO_VOTACAO,
        help="Caminho do CSV de votação por seção do TSE.",
    )
    parser.add_argument(
        "--locais",
        type=Path,
        default=ARQUIVO_LOCAIS,
        help="Caminho do CSV de locais de votação do TSE.",
    )
    parser.add_argument(
        "--malha",
        type=Path,
        default=None,
        help="Caminho opcional da malha geográfica (.geojson ou .shp).",
    )
    parser.add_argument(
        "--saida-html",
        type=Path,
        default=ARQUIVO_SAIDA_HTML,
        help="Caminho de saída do mapa HTML interativo.",
    )
    parser.add_argument(
        "--saida-csv",
        type=Path,
        default=ARQUIVO_SAIDA_CSV,
        help="Caminho de saída do CSV consolidado por bairro.",
    )
    return parser.parse_args()


if __name__ == "__main__":
    args = parse_args()
    executar_pipeline(
        caminho_votacao=args.votacao,
        caminho_locais=args.locais,
        caminho_malha=args.malha,
        caminho_saida_html=args.saida_html,
        caminho_saida_csv=args.saida_csv,
    )
