# Mapa Coroplético — Eleições Presidenciais 2026 (2º Turno) em Araraquara (SP)

Pipeline em Python (`pandas`, `geopandas`, `folium`, `shapely`, `scipy`) para processar os dados oficiais do TSE (2º turno de 2026 para Presidente) no município de **Araraquara (SP)**, cruzando os votos por seção eleitoral com os locais de votação e a malha geográfica dos bairros.

## Estrutura do Projeto

- `gerar_mapa_eleicoes_araraquara_2026.py`: script ETL + geoprocessamento + geração do mapa interativo e exportação tabular.
- `votacao_secao_2026_SP.csv`: recorte oficial de Araraquara da votação por seção (`CD_CARGO = 1`, extraído de `votacao_secao_2026_BR.zip` do CDN do TSE).
- `eleitorado_local_votacao_2026.csv`: locais de votação, bairros e coordenadas de Araraquara (extraído de `eleitorado_local_votacao_2026.zip`).
- `bairros_araraquara.geojson`: malha geográfica de 45 bairros gerada a partir das coordenadas dos locais de votação do TSE recortadas pelo limite municipal oficial do IBGE (`3503208`) em projeção métrica SIRGAS 2000 / UTM 22S (`EPSG:31982`).
- `mapa_eleicoes_araraquara_2026.html`: mapa coroplético interativo gerado com escala divergente `RdBu` (vermelho = vantagem Lula; azul = vantagem Flávio Bolsonaro).
- `resultados_por_bairro_araraquara_2026.csv`: tabela consolidada por bairro com votos, percentuais, zonas eleitorais e diferenças.
- `tests/test_pipeline.py`: suíte de testes unitários e de integração (`unittest`).

## Como Executar

### 1. Execução padrão
```bash
.venv/bin/python gerar_mapa_eleicoes_araraquara_2026.py
```

### 2. Execução com malha ou saídas customizadas (CLI)
```bash
.venv/bin/python gerar_mapa_eleicoes_araraquara_2026.py \
  --malha caminho/para/sua_malha.shp \
  --saida-html mapa_customizado.html \
  --saida-csv resultados_customizado.csv
```

### 3. Executar testes automatizados
```bash
.venv/bin/python -m unittest discover -s tests -v
```

## Resultados Consolidados Validados (Araraquara — 2º Turno 2026)

- **Seções Apuradas:** 602 seções em 45 bairros (`13ª ZE` e `385ª ZE`)
- **Luiz Inácio Lula da Silva (13):** 68.699 votos (**52,08%**)
- **Flávio Bolsonaro (22):** 63.218 votos (**47,92%**)
- **Diferença Municipal:** +5.481 votos (**+4,16 p.p.**) a favor de Lula
