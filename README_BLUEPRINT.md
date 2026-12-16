# Blueprint Formal — Modelo Fiscal de Dois Canais para TSH e Tax Tilting (Lean 4 + GitHub Actions)

Este pacote estrutura a modelagem determinística da **Arquitetura B (v3)** para o teste da Hipótese de Suavização Tributária (TSH) e da Inclinação Tributária (*Tax Tilting*) como um projeto compatível com **Lean 4 (`Mathlib`)** e **`leanblueprint`**, pronto para publicar o site HTML e o grafo de dependências automaticamente no GitHub Pages.

## Estrutura incluída

- `.github/workflows/blueprint.yml`: workflow do GitHub Actions para compilar o Lean 4 (quando `lean-toolchain` estiver presente), gerar o site HTML + PDF via `leanblueprint` e publicar no GitHub Pages.
- `lakefile.toml`: manifesto Lake configurado para a biblioteca `TSHTT` com dependências `mathlib` e `checkdecls`.
- `TSHTT.lean`: ponto de entrada da biblioteca Lean 4 (`import TSHTT.FiscalModel`).
- `TSHTT/FiscalModel.lean`: formalização completa em Lean 4 (sem `sorry`) cobrindo Proposição 0 e Teoremas 1 a 6.
- `blueprint/src/content.tex`: enunciados formais e demonstrações em LaTeX anotados com `\label`, `\lean` e `\uses`, em correspondência 1-para-1 com `TSHTT/FiscalModel.lean`.
- `blueprint/src/web.tex` e `print.tex`: pontos de entrada enxutos para `plasTeX` e PDF.
- `blueprint/src/macros/`: macros compartilhadas (`common.tex`, `web.tex`, `print.tex`), já incluindo `\providecommand{\coloneqq}{\mathrel{:=}}` para compatibilidade total com `plasTeX`.
- `blueprint/src/plastex.cfg`: configuração do compilador `plasTeX` + MathJax 3.

## Como publicar no GitHub em 3 passos (HTML + Grafo imediato)

1. Crie um repositório vazio no GitHub (ex.: `tsh-tt-fiscal-blueprint`) e descompacte todos os arquivos deste `.zip` na raiz local do repositório.
2. Faça `git add .`, `git commit -m "Initial TSH/TT blueprint and Lean 4 model"` e `git push -u origin main`.
3. No GitHub, abra **Settings > Pages**, mude **Source** para **GitHub Actions** e aguarde o workflow `Build and Deploy Lean Blueprint (TSH/TT Fiscal Model)` concluir.

> **Por que o workflow não quebra no primeiro push:** `blueprint.yml` só aciona `lake build` e `leanblueprint checkdecls` quando o arquivo `lean-toolchain` existir na raiz. Assim, o site HTML e o grafo de dependências entram no ar imediatamente sem erro de toolchain ausente.

## Como ativar a verificação completa em Lean 4 (`lake build` + nós verdes `\leanok`)

No seu terminal (Linux, WSL2 ou Windows com `elan` instalado), na raiz do repositório:

```bash
# 1. Baixa o lean-toolchain compatível com a versão atual do Mathlib4 e resolve lake-manifest.json
curl -L https://raw.githubusercontent.com/leanprover-community/mathlib4/master/lean-toolchain -o lean-toolchain
lake update
lake exe cache get

# 2. Compila e verifica todas as provas de TSHTT/FiscalModel.lean
lake build
```

Após `lake build` compilar sem erros:
- Faça commit de `lean-toolchain` e `lake-manifest.json` para ativar a checagem automática (`lake build` + `leanblueprint checkdecls`) no GitHub Actions.
- Adicione `\leanok` dentro de cada ambiente em `blueprint/src/content.tex` já verificado para que os nós fiquem verdes no grafo de dependências HTML.
