# Eleições Presidenciais 2026 em Araraquara (SP) — Mapa Interativo por Bairro

Pipeline de Engenharia de Dados e Geoprocessamento em Python (`pandas`, `geopandas`, `folium`, `shapely`) que processa os boletins de seção oficiais do **TSE (1º e 2º turnos de 2026)** no município de **Araraquara (SP)**, cruza com os locais de votação georreferenciados e a malha territorial do **IBGE (`3503208`)**, e gera uma aplicação web estática pronta para hospedagem.

## Principais Recursos

- **Comparativo Completo (1º Turno, 2º Turno e Variação 1º → 2ºT):** alternância instantânea no painel sem recarregar a página, preservando o destaque de hover/seleção em cada modo.
- **Vista de Satélite (`Esri World Imagery`) com Trava no Estado de São Paulo:** área de arraste (`maxBounds` com `maxBoundsViscosity = 1.0`) e afastamento (`minZoom = 7`) restritos às divisas do Estado de São Paulo (`lat -25.35 a -19.75`, `lon -53.15 a -44.15`).
- **Tabela Ordenável e Busca sem Acentos:** ordenação clicável por `Bairro`, `Lula`, `Flávio` ou `Margem`, busca instantânea tolerante a acentos por bairro ou escola, e camada opcional dos **66 locais de votação**.
- **Responsivo (Desktop e Celular):** painel lateral no computador e gaveta inferior recolhível (`Minimizar`/`Expandir`) no celular, com suporte a `safe-area-inset-bottom`.
- **HTML Otimizado para Produção (~115 KB):** remoção de bibliotecas não utilizadas do Folium (jQuery, Bootstrap, FontAwesome), geometrias com precisão otimizada (`1e-5` grau ≈ 1,1 m), SEO/OpenGraph e favicon SVG inline.

## Estrutura de Arquivos

- `index.html` e `mapa_eleicoes_araraquara_2026.html`: aplicação web estática pronta para publicação.
- `gerar_mapa_eleicoes_araraquara_2026.py`: pipeline completo de ingestão, validação, ETL, geoprocessamento e build do HTML/CSV.
- `votacao_secao_2026_SP.csv`: votos por seção eleitoral de Araraquara (1º e 2º turnos, extraído do CDN do TSE).
- `eleitorado_local_votacao_2026.csv`: cadastro de seções, endereços, bairros e coordenadas das escolas de Araraquara.
- `bairros_araraquara.geojson` e `limite_municipal_araraquara_ibge.geojson`: malha de 45 bairros e perímetro municipal do IBGE.
- `resultados_por_bairro_araraquara_2026.csv`: planilha consolidada por bairro (1º turno, 2º turno e variação).
- `tests/test_pipeline.py`: suíte de testes automatizados (`unittest`).

## Como Executar Localmente

```bash
# Regerar mapa (index.html + mapa_eleicoes_araraquara_2026.html) e CSV
.venv/bin/python gerar_mapa_eleicoes_araraquara_2026.py

# Executar suíte de testes automatizados
.venv/bin/python -m unittest discover -s tests -v
```

## Como Hospedar (Pronto para Deploy)

Como o projeto gera o arquivo `index.html` autocontido na raiz (além de `.nojekyll` e `vercel.json`), não é necessário servidor Python em produção:

1. **GitHub Pages (Gratuito direto do repositório):**
   - Faça `git add . && git commit -m "Deploy mapa otimizado" && git push`.
   - No GitHub (`Settings` → `Pages`), em **Build and deployment**, selecione **Deploy from a branch**, escolha a branch `main` e a pasta `/ (root)` e clique em **Save**.
2. **Vercel / Netlify / Cloudflare Pages:**
   - Conecte o repositório GitHub sem comando de build (*Framework Preset: Other*, *Output Directory: `.`*). O arquivo `index.html` será servido diretamente na URL raiz.

## Resultados Validados (Araraquara — Presidente 2026)

- **Seções Apuradas:** 602 seções em 45 bairros e 66 locais de votação (`13ª ZE` e `385ª ZE`)
- **1º Turno:** Flávio Bolsonaro `57.432` (**45,82%**) × Lula `56.181` (**44,82%**) • Demais candidatos: `11.724` (**9,35%**)
- **2º Turno:** Lula `68.699` (**52,08%**) × Flávio Bolsonaro `63.218` (**47,92%**) — Diferença final: **+5.481 votos (+4,16 p.p.)**
