import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Módulo 1 — Tipos, Estados, Identidades Fiscais e Função de Transição
-/

namespace TSHTT.FiscalModel

open Classical

/-- Regra de transição de regime do Canal 2 (gatilho sobre o desequilíbrio efetivo `d_t`). -/
inductive RegimeRule where
  | TAR_Fiscal   -- d_t ≥ τ_lim
  | MTAR_Fiscal  -- d_t - d_{t-1} ≥ τ_lim
  deriving DecidableEq, Repr

/-- Parâmetros estruturais do sistema fiscal acoplado. -/
structure FiscalParams where
  τ₀      : ℝ
  g₀      : ℝ
  b₀      : ℝ
  R       : ℝ       -- R̃ = (1 + r)/(1 + γ_y); r* = R - 1
  ψ       : ℝ       -- parâmetro de reação de Bohn
  θ_pos   : ℝ
  θ_neg   : ℝ
  α_τ_pos : ℝ
  α_τ_neg : ℝ
  α_g_pos : ℝ
  α_g_neg : ℝ
  τ_lim   : ℝ := 0
  rule    : RegimeRule := RegimeRule.MTAR_Fiscal

/-- Vetor de estado fiscal no instante `t`. -/
structure FiscalState where
  τ      : ℝ
  g      : ℝ
  g_pos  : ℝ
  g_neg  : ℝ
  b      : ℝ
  d_prev : ℝ

noncomputable section

/-- Desequilíbrio fiscal efetivo: `d_t = (τ_t - g_t) - (R̃ - 1) b_t = -Δb_{t+1}`. -/
def fiscalDiseq (p : FiscalParams) (s : FiscalState) : ℝ :=
  (s.τ - s.g) - (p.R - 1) * s.b

/-- Desequilíbrio frente à regra primária de Bohn. -/
def bohnDiseq (p : FiscalParams) (s : FiscalState) : ℝ :=
  (s.τ - s.g) - ((p.R - 1) * p.b₀ + p.ψ * (s.b - p.b₀))

/-- Cunha acumulada de Tax Tilting do Canal 1: `𝒯_t = (1 - θ⁺) g_t⁺ + (1 - θ⁻) g_t⁻`. -/
def tiltingWedge (p : FiscalParams) (s : FiscalState) : ℝ :=
  (1 - p.θ_pos) * s.g_pos + (1 - p.θ_neg) * s.g_neg

/-- Norma política de financiamento de longo prazo `τ*_t`. -/
def targetRev (p : FiscalParams) (s : FiscalState) : ℝ :=
  p.τ₀ + p.ψ * (s.b - p.b₀) + p.θ_pos * s.g_pos + p.θ_neg * s.g_neg

/-- Erro de cointegração `z_t = τ_t - τ*_t`. -/
def cointError (p : FiscalParams) (s : FiscalState) : ℝ :=
  s.τ - targetRev p s

/-- Erro de cointegração pré-ajuste no início de `t+1`: `z̃_t = z_t + ψ d_t`. -/
def preAdjError (p : FiscalParams) (s : FiscalState) : ℝ :=
  cointError p s + p.ψ * fiscalDiseq p s

/-- Predicado de ativação do regime superior (`I_{t+1} = 1`). -/
def inUpperRegime (p : FiscalParams) (s : FiscalState) : Prop :=
  match p.rule with
  | RegimeRule.TAR_Fiscal  => fiscalDiseq p s ≥ p.τ_lim
  | RegimeRule.MTAR_Fiscal => fiscalDiseq p s - s.d_prev ≥ p.τ_lim

/-- Velocidade de ajuste ativa da arrecadação (`α_τ`). -/
def alphaTau (p : FiscalParams) (s : FiscalState) : ℝ :=
  if inUpperRegime p s then p.α_τ_pos else p.α_τ_neg

/-- Velocidade de ajuste ativa da despesa primária (`α_g`). -/
def alphaG (p : FiscalParams) (s : FiscalState) : ℝ :=
  if inUpperRegime p s then p.α_g_pos else p.α_g_neg

/-- Velocidade líquida composta nos quatro ramos `(r, σ)`. -/
def effLambda (p : FiscalParams) (r σ : Bool) : ℝ :=
  (if r then p.α_τ_pos else p.α_τ_neg) -
  (if σ then p.θ_pos else p.θ_neg) *
  (if r then p.α_g_pos else p.α_g_neg)

/-- Operador determinístico de transição de um período com choque de despesa `δ_g`. -/
def step (p : FiscalParams) (s : FiscalState) (δ_g : ℝ) : FiscalState :=
  let d  := fiscalDiseq p s
  let zt := preAdjError p s
  let b' := s.b - d
  let dτ := alphaTau p s * zt
  let dg := alphaG p s * zt + δ_g
  { τ      := s.τ + dτ
    g      := s.g + dg
    g_pos  := s.g_pos + max dg 0
    g_neg  := s.g_neg + min dg 0
    b      := b'
    d_prev := d }

/-- Trajetória sob sequência arbitrária de choques exógenos `shocks`. -/
def run (p : FiscalParams) (s₀ : FiscalState) (shocks : ℕ → ℝ) : ℕ → FiscalState
  | 0     => s₀
  | n + 1 => step p (run p s₀ shocks n) (shocks n)

/-- Trajetória autônoma (`δ_g = 0` em todos os períodos). -/
def runAutonomous (p : FiscalParams) (s₀ : FiscalState) (n : ℕ) : FiscalState :=
  run p s₀ (fun _ => 0) n

/-- Estado estacionário inicial `(τ₀, g₀, 0, 0, b₀, 0)`. -/
def steadyState (p : FiscalParams) : FiscalState :=
  { τ := p.τ₀, g := p.g₀, g_pos := 0, g_neg := 0, b := p.b₀, d_prev := 0 }

/-- Sequência de choque transitório único de sinal `s`: `s` em `t=0`, `-s` em `t=1`, `0` para `t≥2`. -/
def singleCycleShock (s : ℝ) : ℕ → ℝ
  | 0 => s
  | 1 => -s
  | _ => 0

/-- Sequência de ciclos simétricos recorrentes: `+δ` em passos pares, `-δ` em passos ímpares. -/
def recurrentCycleShock (δ : ℝ) (n : ℕ) : ℝ :=
  if n % 2 = 0 then δ else -δ

/-- Constrói a versão simetrizada dos parâmetros com `θ⁺ = θ⁻ = (θ⁺ + θ⁻) / 2`. -/
def symmetrizeParams (p : FiscalParams) : FiscalParams :=
  { p with θ_pos := (p.θ_pos + p.θ_neg) / 2, θ_neg := (p.θ_pos + p.θ_neg) / 2 }

@[simp] lemma symmetrizeParams_τ₀ (p : FiscalParams) : (symmetrizeParams p).τ₀ = p.τ₀ := rfl
@[simp] lemma symmetrizeParams_g₀ (p : FiscalParams) : (symmetrizeParams p).g₀ = p.g₀ := rfl
@[simp] lemma symmetrizeParams_b₀ (p : FiscalParams) : (symmetrizeParams p).b₀ = p.b₀ := rfl
@[simp] lemma symmetrizeParams_R  (p : FiscalParams) : (symmetrizeParams p).R  = p.R  := rfl
@[simp] lemma symmetrizeParams_ψ  (p : FiscalParams) : (symmetrizeParams p).ψ  = p.ψ  := rfl
@[simp] lemma symmetrizeParams_α_τ_pos (p : FiscalParams) : (symmetrizeParams p).α_τ_pos = p.α_τ_pos := rfl
@[simp] lemma symmetrizeParams_α_τ_neg (p : FiscalParams) : (symmetrizeParams p).α_τ_neg = p.α_τ_neg := rfl
@[simp] lemma symmetrizeParams_α_g_pos (p : FiscalParams) : (symmetrizeParams p).α_g_pos = p.α_g_pos := rfl
@[simp] lemma symmetrizeParams_α_g_neg (p : FiscalParams) : (symmetrizeParams p).α_g_neg = p.α_g_neg := rfl

end

end TSHTT.FiscalModel
