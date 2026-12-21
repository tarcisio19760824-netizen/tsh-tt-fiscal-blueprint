# ==============================================================================
# 00_setup.R — Configuracao portavel do subprojeto empirico (EUA / FRED)
# ==============================================================================

if (!requireNamespace("pacman", quietly = TRUE)) {
  install.packages("pacman")
}

pacman::p_load(
  here, dplyr, tidyr, purrr, readr, tibble, fredr, zoo
)

dir_root      <- here::here()
dir_data_raw  <- here::here("data", "raw")
dir_data_proc <- here::here("data", "processed")
dir_logs      <- here::here("output", "logs")
dir_tables    <- here::here("output", "tables")
dir_figures   <- here::here("output", "figures")

invisible(lapply(
  c(dir_data_raw, dir_data_proc, dir_logs, dir_tables, dir_figures),
  dir.create,
  recursive = TRUE, showWarnings = FALSE
))

# Alerta defensivo caso exista um .Renviron local dentro do repositorio Git
if (file.exists(here::here(".Renviron"))) {
  warning(
    "Detectado .Renviron dentro da pasta do projeto. ",
    "Mantenha FRED_API_KEY apenas em ~/.Renviron (fora do repositorio Git)."
  )
}

get_fred_key <- function() {
  key <- Sys.getenv("FRED_API_KEY", unset = "")
  if (!nzchar(key) || identical(key, "SUA_CHAVE_FRED_AQUI")) {
    stop(
      "FRED_API_KEY nao encontrada no ambiente.\n",
      "Configure FRED_API_KEY=... em ~/.Renviron (fora do repositorio) ",
      "e reinicie a sessao do R (Ctrl+Shift+F10)."
    )
  }
  key
}
