import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic

/-!
# Formalização em Lean 4: Modelo Fiscal de Dois Canais (Arquitetura B v3)

Espelho formal exato de `blueprint/src/content.tex` para a Hipótese de Suavização
Tributária (TSH) e Inclinação Tributária (Tax Tilting):
  * Proposição 0: Consistência microeconômica das CPOs (gradualismo e assimetria)
  * Teorema 1: Invariante contábil, identidade-ponte e forma matricial 2x2
  * Teorema 2: Estabilidade sem âncora, Corredor de Schur-Cohn e CQLF comutada
  * Teorema 3: Gradualismo da carga tributária (ausência de overshooting e volatilidade)
  * Teorema 4: Dois canais de Tax Tilting, captura de regime por déficit oculto e TSH pura
  * Teorema 5: Solvência intertemporal (falha da transversalidade, separação espectral,
               patamar permanente e ruptura de teto sob ciclos recorrentes)
  * Teorema 6: Bem-estar de Barro (Jensen estrito, decomposição ortogonal par/ímpar
               e divergência intergeracional sob ciclos recorrentes)
-/

namespace TSHTT.FiscalModel

open Classical Filter Topology

-- ============================================================================
-- 1. TIPOS, ESTADOS, IDENTIDADES FISCAIS E FUNÇÃO DE TRANSIÇÃO
-- ============================================================================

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
noncomputable def alphaTau (p : FiscalParams) (s : FiscalState) : ℝ :=
  if inUpperRegime p s then p.α_τ_pos else p.α_τ_neg

/-- Velocidade de ajuste ativa da despesa primária (`α_g`). -/
noncomputable def alphaG (p : FiscalParams) (s : FiscalState) : ℝ :=
  if inUpperRegime p s then p.α_g_pos else p.α_g_neg

/-- Velocidade líquida composta nos quatro ramos `(r, σ)`. -/
def effLambda (p : FiscalParams) (r σ : Bool) : ℝ :=
  (if r then p.α_τ_pos else p.α_τ_neg) -
  (if σ then p.θ_pos else p.θ_neg) *
  (if r then p.α_g_pos else p.α_g_neg)

/-- Operador determinístico de transição de um período com choque de despesa `δ_g`. -/
noncomputable def step (p : FiscalParams) (s : FiscalState) (δ_g : ℝ) : FiscalState :=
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
noncomputable def run (p : FiscalParams) (s₀ : FiscalState) (shocks : ℕ → ℝ) : ℕ → FiscalState
  | 0     => s₀
  | n + 1 => step p (run p s₀ shocks n) (shocks n)

/-- Trajetória autônoma (`δ_g = 0` em todos os períodos). -/
noncomputable def runAutonomous (p : FiscalParams) (s₀ : FiscalState) (n : ℕ) : FiscalState :=
  run p s₀ (fun _ => 0) n

/-- Estado estacionário inicial `(τ₀, g₀, 0, 0, b₀, 0)`. -/
def steadyState (p : FiscalParams) : FiscalState :=
  { τ := p.τ₀, g := p.g₀, g_pos := 0, g_neg := 0, b := p.b₀, d_prev := 0 }

-- ============================================================================
-- 2. PROPOSIÇÃO 0 — MICROFUNDAMENTAÇÃO DAS CPOs
-- ============================================================================

def optAlphaTau (φ_τ φ_g θ : ℝ) : ℝ :=
  -(1 / φ_τ) / (1 + 1 / φ_τ + θ ^ 2 / φ_g)

def optAlphaG (φ_τ φ_g θ : ℝ) : ℝ :=
  (θ / φ_g) / (1 + 1 / φ_τ + θ ^ 2 / φ_g)

def optLambda (φ_τ φ_g θ : ℝ) : ℝ :=
  optAlphaTau φ_τ φ_g θ - θ * optAlphaG φ_τ φ_g θ

/-- **Proposição 0a:** Penalidades positivas implicam gradualismo endógeno. -/
theorem prop0_cpo_gradualism (φ_τ φ_g θ : ℝ)
    (hφτ : 0 < φ_τ) (hφg : 0 < φ_g) (hθ : 0 < θ) :
    (-1 < optAlphaTau φ_τ φ_g θ ∧ optAlphaTau φ_τ φ_g θ < 0) ∧
    0 < optAlphaG φ_τ φ_g θ ∧
    (-1 < optLambda φ_τ φ_g θ ∧ optLambda φ_τ φ_g θ < 0) := by
  have h1 : 0 < 1 / φ_τ := one_div_pos.mpr hφτ
  have h2 : 0 < θ ^ 2 / φ_g := div_pos (sq_pos_of_pos hθ) hφg
  have h3 : 0 < θ / φ_g := div_pos hθ hφg
  set D := 1 + 1 / φ_τ + θ ^ 2 / φ_g with hD_def
  have hD : 0 < D := by linarith
  have hlam : optLambda φ_τ φ_g θ = -(1 / φ_τ + θ ^ 2 / φ_g) / D := by
    unfold optLambda optAlphaTau optAlphaG
    rw [← hD_def]
    field_simp
    ring
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · unfold optAlphaTau; rw [← hD_def, lt_div_iff₀ hD]; linarith
  · unfold optAlphaTau; rw [← hD_def, div_lt_iff₀ hD]; linarith
  · unfold optAlphaG; rw [← hD_def]; exact div_pos h3 hD
  · rw [hlam, lt_div_iff₀ hD]; linarith
  · rw [hlam, div_lt_iff₀ hD]; linarith

/-- **Proposição 0b:** Rigidez política maior sob déficit implica `λ⁺ < λ⁻ < 0`. -/
theorem prop0_cpo_political_asymmetry (φ_τ_pos φ_τ_neg φ_g_pos φ_g_neg θ : ℝ)
    (hτp : 0 < φ_τ_pos) (hτn : φ_τ_pos < φ_τ_neg)
    (hgp : 0 < φ_g_pos) (hgn : φ_g_pos < φ_g_neg)
    (hθ : 0 < θ) :
    optLambda φ_τ_pos φ_g_pos θ < optLambda φ_τ_neg φ_g_neg θ ∧
    optLambda φ_τ_neg φ_g_neg θ < 0 := by
  have hτn_pos : 0 < φ_τ_neg := lt_trans hτp hτn
  have hgn_pos : 0 < φ_g_neg := lt_trans hgp hgn
  set Sp := 1 / φ_τ_pos + θ ^ 2 / φ_g_pos
  set Sn := 1 / φ_τ_neg + θ ^ 2 / φ_g_neg
  have hSp_pos : 0 < Sp := add_pos (one_div_pos.mpr hτp) (div_pos (sq_pos_of_pos hθ) hgp)
  have hSn_pos : 0 < Sn := add_pos (one_div_pos.mpr hτn_pos) (div_pos (sq_pos_of_pos hθ) hgn_pos)
  have hS_lt : Sn < Sp := by
    have h1 : 1 / φ_τ_neg < 1 / φ_τ_pos := one_div_lt_one_div_of_lt hτp hτn
    have h2 : θ ^ 2 / φ_g_neg < θ ^ 2 / φ_g_pos :=
      div_lt_div_of_pos_left (sq_pos_of_pos hθ) hgp hgn
    linarith
  have hlp : optLambda φ_τ_pos φ_g_pos θ = -Sp / (1 + Sp) := by
    unfold optLambda optAlphaTau optAlphaG
    have hDp : 1 + 1 / φ_τ_pos + θ ^ 2 / φ_g_pos = 1 + Sp := by simp [Sp]; ring
    rw [hDp]; field_simp [Sp]; ring
  have hln : optLambda φ_τ_neg φ_g_neg θ = -Sn / (1 + Sn) := by
    unfold optLambda optAlphaTau optAlphaG
    have hDn : 1 + 1 / φ_τ_neg + θ ^ 2 / φ_g_neg = 1 + Sn := by simp [Sn]; ring
    rw [hDn]; field_simp [Sn]; ring
  constructor
  · rw [hlp, hln, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · exact (prop0_cpo_gradualism φ_τ_neg φ_g_neg θ hτn_pos hgn_pos hθ).2.2.2

-- ============================================================================
-- 3. TEOREMA 1 — INVARIANTE CONTÁBIL, IDENTIDADE-PONTE E FORMA MATRICIAL
-- ============================================================================

lemma max_zero_add_min_zero (x : ℝ) : max x 0 + min x 0 = x := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, min_eq_left h, zero_add]
  · rw [max_eq_left h, min_eq_right h, add_zero]

def AccountingInvariant (p : FiscalParams) (s : FiscalState) : Prop :=
  s.g = p.g₀ + s.g_pos + s.g_neg

lemma step_preserves_accounting (p : FiscalParams) (s : FiscalState) (δ_g : ℝ)
    (h : AccountingInvariant p s) :
    AccountingInvariant p (step p s δ_g) := by
  unfold AccountingInvariant step at *
  dsimp only
  have hsplit := max_zero_add_min_zero (alphaG p s * preAdjError p s + δ_g)
  linarith

/-- **Teorema 1a (Invariante Contábil):** `g_n = g₀ + g_n⁺ + g_n⁻` para todo `n`. -/
theorem theorem1a_accounting_invariant (p : FiscalParams) (s₀ : FiscalState) (shocks : ℕ → ℝ)
    (h₀ : AccountingInvariant p s₀) :
    ∀ n : ℕ, AccountingInvariant p (run p s₀ shocks n) := by
  intro n
  induction n with
  | zero => exact h₀
  | succ k ih => exact step_preserves_accounting p (run p s₀ shocks k) (shocks k) ih

/-- **Teorema 1b (Identidade-Ponte da Arquitetura B):** elo exato entre `d_t`, `d_t^Bohn`, `z_t` e `𝒯_t`. -/
theorem theorem1b_bridge_identity (p : FiscalParams) (s : FiscalState)
    (hacc : AccountingInvariant p s)
    (heq0 : p.τ₀ - p.g₀ = (p.R - 1) * p.b₀) :
    bohnDiseq p s = cointError p s - tiltingWedge p s ∧
    fiscalDiseq p s = cointError p s + (p.ψ - (p.R - 1)) * (s.b - p.b₀) - tiltingWedge p s := by
  unfold AccountingInvariant at hacc
  unfold bohnDiseq fiscalDiseq cointError targetRev tiltingWedge
  constructor <;> linarith

/-- Matriz de transição 2x2 acoplada `M(λ)` atuando sobre `(z_t, b_t - b₀)`. -/
def transMatrix (p : FiscalParams) (lam : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  ((1 + lam) * (1 + p.ψ) * v.1 + (1 + lam) * p.ψ * (p.ψ - (p.R - 1)) * v.2,
   -v.1 + (p.R - p.ψ) * v.2)

/-- **Teorema 1c (Forma Matricial Exata):** evolução autônoma de `(z_t, b_t - b₀)`. -/
theorem theorem1c_matrix_dynamics (p : FiscalParams) (s : FiscalState)
    (hacc : AccountingInvariant p s)
    (heq0 : p.τ₀ - p.g₀ = (p.R - 1) * p.b₀) :
    ∃ (r σ : Bool),
      let lam := effLambda p r σ
      let v' := transMatrix p lam (cointError p s, s.b - p.b₀)
      cointError p (step p s 0) = v'.1 - (1 + lam) * p.ψ * tiltingWedge p s ∧
      (step p s 0).b - p.b₀ = v'.2 + tiltingWedge p s := by
  have hd := (theorem1b_bridge_identity p s hacc heq0).2
  have hzt : preAdjError p s =
      (1 + p.ψ) * cointError p s + p.ψ * (p.ψ - (p.R - 1)) * (s.b - p.b₀) -
      p.ψ * tiltingWedge p s := by
    unfold preAdjError; rw [hd]; ring
  have hb : (step p s 0).b - p.b₀ =
      -cointError p s + (p.R - p.ψ) * (s.b - p.b₀) + tiltingWedge p s := by
    unfold step; dsimp only; rw [hd]; ring
  have hz_raw : cointError p (step p s 0) =
      preAdjError p s + alphaTau p s * preAdjError p s -
      (p.θ_pos * max (alphaG p s * preAdjError p s) 0 +
       p.θ_neg * min (alphaG p s * preAdjError p s) 0) := by
    unfold cointError targetRev step preAdjError
    dsimp only
    simp only [add_zero]
    ring
  by_cases hr : inUpperRegime p s
  · have hατ : alphaTau p s = p.α_τ_pos := if_pos hr
    have hαg : alphaG p s = p.α_g_pos := if_pos hr
    by_cases hdg : 0 ≤ p.α_g_pos * preAdjError p s
    · refine ⟨true, true, ?_, by simpa [transMatrix] using hb⟩
      rw [hz_raw, hατ, hαg, max_eq_left hdg, min_eq_right hdg, hzt]
      simp only [transMatrix, effLambda, ite_true]
      ring
    · have hdg' : p.α_g_pos * preAdjError p s ≤ 0 := le_of_not_ge hdg
      refine ⟨true, false, ?_, by simpa [transMatrix] using hb⟩
      rw [hz_raw, hατ, hαg, max_eq_right hdg', min_eq_left hdg', hzt]
      simp only [transMatrix, effLambda, ite_true, Bool.false_eq_true, ite_false]
      ring
  · have hατ : alphaTau p s = p.α_τ_neg := if_neg hr
    have hαg : alphaG p s = p.α_g_neg := if_neg hr
    by_cases hdg : 0 ≤ p.α_g_neg * preAdjError p s
    · refine ⟨false, true, ?_, by simpa [transMatrix] using hb⟩
      rw [hz_raw, hατ, hαg, max_eq_left hdg, min_eq_right hdg, hzt]
      simp only [transMatrix, effLambda, Bool.false_eq_true, ite_false, ite_true]
      ring
    · have hdg' : p.α_g_neg * preAdjError p s ≤ 0 := le_of_not_ge hdg
      refine ⟨false, false, ?_, by simpa [transMatrix] using hb⟩
      rw [hz_raw, hατ, hαg, max_eq_right hdg', min_eq_left hdg', hzt]
      simp only [transMatrix, effLambda, Bool.false_eq_true, ite_false]
      ring

-- ============================================================================
-- 4. TEOREMA 2 — PILAR 1: ESTABILIDADE CONJUNTA, SCHUR-COHN E CQLF
-- ============================================================================

def matTrace (p : FiscalParams) (lam : ℝ) : ℝ :=
  (1 + lam) * (1 + p.ψ) + (p.R - p.ψ)

def matDet (p : FiscalParams) (lam : ℝ) : ℝ :=
  (1 + lam) * (1 + p.ψ) * (p.R - p.ψ) + (1 + lam) * p.ψ * (p.ψ - (p.R - 1))

def charPoly (p : FiscalParams) (lam x : ℝ) : ℝ :=
  x ^ 2 - matTrace p lam * x + matDet p lam

/-- **Lema (Polinômio Característico):** identidades fechadas de `det(M)`, `P(1)`, `P(-1)`, `P(R̃)`. -/
lemma lemma_charpoly_identities (p : FiscalParams) (lam : ℝ) :
    matDet p lam = (1 + lam) * p.R ∧
    charPoly p lam 1 = -lam * (p.ψ - (p.R - 1)) ∧
    charPoly p lam (-1) = 4 + 2 * (p.R - 1) + lam * (2 + p.ψ + (p.R - 1)) ∧
    charPoly p lam p.R = -p.R * lam * p.ψ := by
  unfold charPoly matTrace matDet
  refine ⟨by ring, by ring, by ring, by ring⟩

def StabilityCond (p : FiscalParams) : Prop :=
  ∀ r σ : Bool, -2 < effLambda p r σ ∧ effLambda p r σ < 0

def contractionFactor (p : FiscalParams) : ℝ :=
  max |1 + effLambda p true true|
    (max |1 + effLambda p true false|
      (max |1 + effLambda p false true|
           |1 + effLambda p false false|))

lemma contractionFactor_nonneg (p : FiscalParams) : 0 ≤ contractionFactor p :=
  le_trans (abs_nonneg _) (le_max_left _ _)

lemma contractionFactor_lt_one (p : FiscalParams) (hstab : StabilityCond p) :
    contractionFactor p < 1 := by
  have hb : ∀ r σ, |1 + effLambda p r σ| < 1 := fun r σ =>
    abs_lt.mpr ⟨by linarith [(hstab r σ).1], by linarith [(hstab r σ).2]⟩
  unfold contractionFactor
  exact max_lt (hb true true) (max_lt (hb true false) (max_lt (hb false true) (hb false false)))

lemma abs_branch_le_contraction (p : FiscalParams) (r σ : Bool) :
    |1 + effLambda p r σ| ≤ contractionFactor p := by
  unfold contractionFactor
  cases r <;> cases σ
  · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_max_left _ _

/-- **Teorema 2a:** Com `ψ = 0`, `z²` é função de Lyapunov estrita e `z_n → 0` sob comutação arbitrária. -/
theorem theorem2a_unanchored_lyapunov (p : FiscalParams) (s₀ : FiscalState)
    (hψ : p.ψ = 0) (hacc : AccountingInvariant p s₀)
    (heq0 : p.τ₀ - p.g₀ = (p.R - 1) * p.b₀)
    (hstab : StabilityCond p) :
    (∀ s, AccountingInvariant p s → cointError p s ≠ 0 →
      (cointError p (step p s 0)) ^ 2 < (cointError p s) ^ 2) ∧
    Tendsto (fun n => cointError p (runAutonomous p s₀ n)) atTop (𝓝 0) := by
  have hstep_z : ∀ s, AccountingInvariant p s →
      ∃ r σ, cointError p (step p s 0) = (1 + effLambda p r σ) * cointError p s := by
    intro s hs
    rcases theorem1c_matrix_dynamics p s hs heq0 with ⟨r, σ, hz, _⟩
    refine ⟨r, σ, ?_⟩
    simp only [transMatrix, hψ] at hz
    linarith
  constructor
  · intro s hs hne
    rcases hstep_z s hs with ⟨r, σ, hupd⟩
    rw [hupd]
    rcases hstab r σ with ⟨hlo, hhi⟩
    have hsq : (1 + effLambda p r σ) ^ 2 < 1 := by nlinarith
    have hz2 : 0 < (cointError p s) ^ 2 := sq_pos_of_ne_zero hne
    nlinarith [mul_pow (1 + effLambda p r σ) (cointError p s) 2]
  · have hbound : ∀ n, |cointError p (runAutonomous p s₀ n)| ≤
        (contractionFactor p) ^ n * |cointError p s₀| := by
      intro n
      induction n with
      | zero => simp [runAutonomous, run]
      | succ k ih =>
        have hk_acc : AccountingInvariant p (runAutonomous p s₀ k) :=
          theorem1a_accounting_invariant p s₀ (fun _ => 0) hacc k
        rcases hstep_z _ hk_acc with ⟨r, σ, hupd⟩
        change |cointError p (step p (runAutonomous p s₀ k) 0)| ≤ _
        rw [hupd, abs_mul]
        calc |1 + effLambda p r σ| * |cointError p (runAutonomous p s₀ k)|
            ≤ contractionFactor p * |cointError p (runAutonomous p s₀ k)| :=
              mul_le_mul_of_nonneg_right (abs_branch_le_contraction p r σ) (abs_nonneg _)
          _ ≤ contractionFactor p * ((contractionFactor p) ^ k * |cointError p s₀|) :=
              mul_le_mul_of_nonneg_left ih (contractionFactor_nonneg p)
          _ = (contractionFactor p) ^ (k + 1) * |cointError p s₀| := by ring
    have hlim : Tendsto (fun n => (contractionFactor p) ^ n * |cointError p s₀|) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (contractionFactor_nonneg p) (contractionFactor_lt_one p hstab)).mul_const |cointError p s₀|
    refine squeeze_zero_norm (fun n => ?_) hlim
    rw [Real.norm_eq_abs]
    exact hbound n

/-- Critério algébrico de Schur-Cohn para `M(λ)`. -/
def SchurCohnStable (p : FiscalParams) (lam : ℝ) : Prop :=
  |matDet p lam| < 1 ∧ 0 < charPoly p lam 1 ∧ 0 < charPoly p lam (-1)

/-- Piso de solvência do Corredor de Gradualismo Sustentável. -/
def CorridorCond (p : FiscalParams) (lam : ℝ) : Prop :=
  p.R - 1 < p.ψ ∧ (p.R - 1) / p.R < -lam

/-- **Teorema 2b:** Equivalência exata entre Schur-Cohn e o piso do Corredor. -/
theorem theorem2b_schur_cohn_corridor (p : FiscalParams) (lam : ℝ)
    (hR : 1 < p.R) (hlo : -1 < lam) (hhi : lam < 0) (hψ_ub : p.ψ ≤ 2 + (p.R - 1)) :
    (SchurCohnStable p lam ↔ CorridorCond p lam) ∧
    (-lam ≤ (p.R - 1) / p.R → 1 ≤ matDet p lam) := by
  have hR_pos : 0 < p.R := by linarith
  rcases lemma_charpoly_identities p lam with ⟨hdet, hp1, hpm1, _⟩
  have hdet_pos : 0 < matDet p lam := by rw [hdet]; nlinarith
  constructor
  · constructor
    · rintro ⟨habs, h1, _⟩
      rw [abs_of_pos hdet_pos, hdet] at habs
      rw [hp1] at h1
      constructor
      · nlinarith
      · rw [div_lt_iff₀ hR_pos]; linarith
    · rintro ⟨hψ_gt, hlam_gt⟩
      rw [div_lt_iff₀ hR_pos] at hlam_gt
      refine ⟨?_, ?_, ?_⟩
      · rw [abs_of_pos hdet_pos, hdet]; linarith
      · rw [hp1]; nlinarith
      · rw [hpm1]; nlinarith
  · intro hslow
    rw [le_div_iff₀ hR_pos] at hslow
    rw [hdet]; linarith

/-- Forma quadrática em `ℝ²` associada a uma matriz simétrica `(p11, p12, p22)`. -/
def quadForm2 (p11 p12 p22 : ℝ) (v : ℝ × ℝ) : ℝ :=
  p11 * v.1 ^ 2 + 2 * p12 * v.1 * v.2 + p22 * v.2 ^ 2

/-- Certificado de Função de Lyapunov Quadrática Comum (CQLF) nos quatro ramos. -/
structure CQLFCertificate (p : FiscalParams) where
  p11  : ℝ
  p12  : ℝ
  p22  : ℝ
  cmin : ℝ
  ρ    : ℝ
  hcmin : 0 < cmin
  hρ0  : 0 ≤ ρ
  hρ1  : ρ < 1
  hpd  : ∀ v : ℝ × ℝ, cmin * (v.1 ^ 2 + v.2 ^ 2) ≤ quadForm2 p11 p12 p22 v
  hdec : ∀ (r σ : Bool) (v : ℝ × ℝ),
    quadForm2 p11 p12 p22 (transMatrix p (effLambda p r σ) v) ≤ ρ * quadForm2 p11 p12 p22 v

/-- **Teorema 2c (CQLF):** convergência global `(z_n, b_n - b₀) → (0,0)` sob comutação arbitrária. -/
theorem theorem2c_cqlf_switched_convergence (p : FiscalParams) (s₀ : FiscalState)
    (cert : CQLFCertificate p)
    (hacc : AccountingInvariant p s₀)
    (heq0 : p.τ₀ - p.g₀ = (p.R - 1) * p.b₀)
    (hT0 : ∀ n, tiltingWedge p (runAutonomous p s₀ n) = 0) :
    Tendsto (fun n => cointError p (runAutonomous p s₀ n)) atTop (𝓝 0) ∧
    Tendsto (fun n => (runAutonomous p s₀ n).b - p.b₀) atTop (𝓝 0) := by
  let v : ℕ → ℝ × ℝ := fun n => (cointError p (runAutonomous p s₀ n), (runAutonomous p s₀ n).b - p.b₀)
  let V : ℕ → ℝ := fun n => quadForm2 cert.p11 cert.p12 cert.p22 (v n)
  have hV_le : ∀ n, V n ≤ cert.ρ ^ n * V 0 := by
    intro n
    induction n with
    | zero => simp [V]
    | succ k ih =>
      have hk_acc : AccountingInvariant p (runAutonomous p s₀ k) :=
        theorem1a_accounting_invariant p s₀ (fun _ => 0) hacc k
      rcases theorem1c_matrix_dynamics p (runAutonomous p s₀ k) hk_acc heq0 with ⟨r, σ, hz, hb⟩
      have hTk := hT0 k
      have hv_eq : v (k + 1) = transMatrix p (effLambda p r σ) (v k) := by
        apply Prod.ext
        · change cointError p (step p (runAutonomous p s₀ k) 0) = _
          rw [hz, hTk]; simp [v]
        · change (step p (runAutonomous p s₀ k) 0).b - p.b₀ = _
          rw [hb, hTk]; simp [v]
      calc V (k + 1)
          = quadForm2 cert.p11 cert.p12 cert.p22 (transMatrix p (effLambda p r σ) (v k)) := by
            simp only [V, hv_eq]
        _ ≤ cert.ρ * V k := cert.hdec r σ (v k)
        _ ≤ cert.ρ * (cert.ρ ^ k * V 0) := mul_le_mul_of_nonneg_left ih cert.hρ0
        _ = cert.ρ ^ (k + 1) * V 0 := by ring
  have hV_nonneg : ∀ n, 0 ≤ V n := fun n =>
    le_trans (mul_nonneg (le_of_lt cert.hcmin) (by positivity)) (cert.hpd (v n))
  have hV_lim : Tendsto V atTop (𝓝 0) := by
    have htop : Tendsto (fun n => cert.ρ ^ n * V 0) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one cert.hρ0 cert.hρ1).mul_const (V 0)
    exact squeeze_zero hV_nonneg hV_le htop
  have hsq_lim : Tendsto (fun n => (v n).1 ^ 2 + (v n).2 ^ 2) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n => V n / cert.cmin) atTop (𝓝 0) := by
      simpa using hV_lim.div_const cert.cmin
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) hdiv
    rw [le_div_iff₀ cert.hcmin, mul_comm]
    exact cert.hpd (v n)
  have h1_sq : Tendsto (fun n => (v n).1 ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun n => sq_nonneg _) (fun n => le_add_of_nonneg_right (sq_nonneg _)) hsq_lim
  have h2_sq : Tendsto (fun n => (v n).2 ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun n => sq_nonneg _) (fun n => le_add_of_nonneg_left (sq_nonneg _)) hsq_lim
  have hsqrt : ∀ f : ℕ → ℝ, Tendsto (fun n => (f n) ^ 2) atTop (𝓝 0) → Tendsto f atTop (𝓝 0) := by
    intro f hf
    have hfa : Tendsto (fun n => Real.sqrt ((f n) ^ 2)) atTop (𝓝 0) := by
      simpa using (Real.continuous_sqrt.tendsto 0).comp hf
    refine squeeze_zero_norm (fun n => ?_) hfa
    rw [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  exact ⟨hsqrt (fun n => (v n).1) h1_sq, hsqrt (fun n => (v n).2) h2_sq⟩

-- ============================================================================
-- 5. TEOREMA 3 — PILAR 2: GRADUALISMO DA CARGA TRIBUTÁRIA τ_t
-- ============================================================================

/-- **Teorema 3a:** Ausência de overshooting tributário no impacto de choque `+δ`. -/
theorem theorem3a_no_tax_overshooting (p : FiscalParams) (δ : ℝ)
    (heq0 : p.τ₀ - p.g₀ = (p.R - 1) * p.b₀)
    (hlim : p.τ_lim = 0)
    (hδ : 0 < δ) (h_exo : p.α_g_pos = 0 ∧ p.α_g_neg = 0)
    (hα_neg : p.α_τ_neg < 0) (hθψ_pos : 0 < p.θ_pos + p.ψ) :
    let s₀ := steadyState p
    let s₁ := step p s₀ δ
    let s₂ := step p s₁ (-δ)
    (s₂.τ - s₁.τ = (-p.α_τ_neg) * (p.θ_pos + p.ψ) * δ) ∧
    ((0 < s₂.τ - s₁.τ ∧ s₂.τ - s₁.τ < δ) ↔ (-p.α_τ_neg) * (p.θ_pos + p.ψ) < 1) := by
  have hαg : ∀ s, alphaG p s = 0 := fun s => by unfold alphaG; split_ifs <;> simp [h_exo]
  have hd0 : fiscalDiseq p (steadyState p) = 0 := by
    unfold fiscalDiseq steadyState; linarith
  have hz0 : cointError p (steadyState p) = 0 := by
    unfold cointError targetRev steadyState; ring
  have hzt0 : preAdjError p (steadyState p) = 0 := by
    unfold preAdjError; rw [hd0, hz0]; ring
  set s₁ := step p (steadyState p) δ
  have hs1_eq : s₁ = { τ := p.τ₀, g := p.g₀ + δ, g_pos := δ, g_neg := 0, b := p.b₀, d_prev := 0 } := by
    simp only [s₁, step, steadyState, hd0, hzt0, hαg, mul_zero, zero_mul, add_zero, sub_zero, zero_add]
    rw [max_eq_left (le_of_lt hδ), min_eq_right (le_of_lt hδ)]
  have hd1 : fiscalDiseq p s₁ = -δ := by
    rw [hs1_eq]; unfold fiscalDiseq; dsimp only; linarith
  have hnot_up : ¬ inUpperRegime p s₁ := by
    unfold inUpperRegime
    cases p.rule
    · rw [hd1, hlim]; linarith
    · rw [hd1, hs1_eq, hlim]; dsimp only; linarith
  have hzt1 : preAdjError p s₁ = -(p.θ_pos + p.ψ) * δ := by
    rw [preAdjError, hd1, hs1_eq]; unfold cointError targetRev; dsimp only; ring
  have hdtau2 : (step p s₁ (-δ)).τ - s₁.τ = (-p.α_τ_neg) * (p.θ_pos + p.ψ) * δ := by
    unfold step; dsimp only
    unfold alphaTau
    rw [if_neg hnot_up, hzt1]
    ring
  refine ⟨hdtau2, ?_⟩
  rw [hdtau2]
  constructor
  · intro ⟨_, hlt⟩; nlinarith
  · intro hlt; exact ⟨by nlinarith, by nlinarith⟩

/-- **Teorema 3b:** Amortecimento da volatilidade quadrática de `τ` frente a `g`. -/
theorem theorem3b_volatility_damping (p : FiscalParams) (δ : ℝ)
    (heq0 : p.τ₀ - p.g₀ = (p.R - 1) * p.b₀)
    (hlim : p.τ_lim = 0)
    (hδ : 0 < δ) (h_exo : p.α_g_pos = 0 ∧ p.α_g_neg = 0)
    (hα_neg : p.α_τ_neg < 0) (hθψ_pos : 0 < p.θ_pos + p.ψ)
    (hno_over : (-p.α_τ_neg) * (p.θ_pos + p.ψ) < 1) :
    let s₀ := steadyState p
    let s₁ := step p s₀ δ
    let s₂ := step p s₁ (-δ)
    (s₁.τ - s₀.τ) ^ 2 + (s₂.τ - s₁.τ) ^ 2 < δ ^ 2 ∧
    δ ^ 2 < (s₁.g - s₀.g) ^ 2 + (s₂.g - s₁.g) ^ 2 := by
  have hαg : ∀ s, alphaG p s = 0 := fun s => by unfold alphaG; split_ifs <;> simp [h_exo]
  have hd0 : fiscalDiseq p (steadyState p) = 0 := by unfold fiscalDiseq steadyState; linarith
  have hz0 : cointError p (steadyState p) = 0 := by unfold cointError targetRev steadyState; ring
  have hzt0 : preAdjError p (steadyState p) = 0 := by unfold preAdjError; rw [hd0, hz0]; ring
  have hdtau1 : (step p (steadyState p) δ).τ - (steadyState p).τ = 0 := by
    unfold step; dsimp only; rw [hzt0, mul_zero]; ring
  have h3a := theorem3a_no_tax_overshooting p δ heq0 hlim hδ h_exo hα_neg hθψ_pos
  have hpos_lt := h3a.2.mpr hno_over
  have hdg1 : (step p (steadyState p) δ).g - (steadyState p).g = δ := by
    unfold step; dsimp only; rw [hαg]; ring
  have hdg2 : (step p (step p (steadyState p) δ) (-δ)).g - (step p (steadyState p) δ).g = -δ := by
    unfold step; dsimp only; rw [hαg]; ring
  constructor
  · rw [hdtau1]; nlinarith
  · rw [hdg1, hdg2]; nlinarith

/-- **Teorema 3c:** Monotonicidade sem inversão de sinal de `z_t` sob `ψ = 0` e `-1 < λ < 0`. -/
theorem theorem3c_error_monotonicity (p : FiscalParams) (s : FiscalState)
    (hψ : p.ψ = 0) (hacc : AccountingInvariant p s)
    (heq0 : p.τ₀ - p.g₀ = (p.R - 1) * p.b₀)
    (hgrad : ∀ r σ : Bool, -1 < effLambda p r σ ∧ effLambda p r σ < 0)
    (hne : cointError p s ≠ 0) :
    0 < cointError p s * cointError p (step p s 0) ∧
    |cointError p (step p s 0)| < |cointError p s| := by
  rcases theorem1c_matrix_dynamics p s hacc heq0 with ⟨r, σ, hz, _⟩
  have hupd : cointError p (step p s 0) = (1 + effLambda p r σ) * cointError p s := by
    simp only [transMatrix, hψ] at hz; linarith
  rw [hupd]
  rcases hgrad r σ with ⟨hlo, hhi⟩
  have hpos : 0 < 1 + effLambda p r σ := by linarith
  have hz2 : 0 < (cointError p s) ^ 2 := sq_pos_of_ne_zero hne
  have habs : 0 < |cointError p s| := abs_pos.mpr hne
  constructor
  · nlinarith
  · rw [abs_mul, abs_of_pos hpos]; nlinarith

-- ============================================================================
-- 6. TEOREMA 4 — PILAR 3: OS DOIS CANAIS DE TAX TILTING E CAPTURA DE REGIME
-- ============================================================================

/-- **Teorema 4a (Canal 1 / NARDL):** Efeito catraca permanente na cunha `𝒯_t`. -/
theorem theorem4a_nardl_ratchet (p : FiscalParams) (s₀ : FiscalState) (δ : ℝ)
    (hδ : 0 < δ) (h_exo : p.α_g_pos = 0 ∧ p.α_g_neg = 0) :
    let s₁ := step p s₀ δ
    let s₂ := step p s₁ (-δ)
    s₂.g = s₀.g ∧
    tiltingWedge p s₂ - tiltingWedge p s₀ = (p.θ_neg - p.θ_pos) * δ ∧
    (p.θ_pos < p.θ_neg → tiltingWedge p s₀ < tiltingWedge p s₂) := by
  have hαg : ∀ s, alphaG p s = 0 := fun s => by unfold alphaG; split_ifs <;> simp [h_exo]
  have hdiff : tiltingWedge p (step p (step p s₀ δ) (-δ)) - tiltingWedge p s₀ =
      (p.θ_neg - p.θ_pos) * δ := by
    unfold tiltingWedge step; dsimp only
    simp only [hαg, zero_mul, zero_add]
    rw [max_eq_left (le_of_lt hδ), min_eq_right (le_of_lt hδ),
        max_eq_right (by linarith : -δ ≤ 0), min_eq_left (by linarith : -δ ≤ 0)]
    ring
  refine ⟨?_, hdiff, fun hlt => by nlinarith⟩
  unfold step; dsimp only; simp only [hαg, zero_mul, zero_add]; ring

/-- Auxiliar: evolução exata quando o Canal 1 está desligado (`θ⁺ = θ⁻ = 1`). -/
lemma step_sym_lr_coords (p : FiscalParams) (s : FiscalState)
    (hacc : AccountingInvariant p s) (heq0 : p.τ₀ - p.g₀ = (p.R - 1) * p.b₀)
    (hθp : p.θ_pos = 1) (hθn : p.θ_neg = 1) :
    let lam := alphaTau p s - alphaG p s
    cointError p (step p s 0) =
      (1 + lam) * (1 + p.ψ) * cointError p s +
      (1 + lam) * p.ψ * (p.ψ - (p.R - 1)) * (s.b - p.b₀) ∧
    (step p s 0).b - p.b₀ = -cointError p s + (p.R - p.ψ) * (s.b - p.b₀) := by
  have hT : tiltingWedge p s = 0 := by unfold tiltingWedge; rw [hθp, hθn]; ring
  have hd : fiscalDiseq p s = cointError p s + (p.ψ - (p.R - 1)) * (s.b - p.b₀) := by
    have h := (theorem1b_bridge_identity p s hacc heq0).2; rw [hT] at h; linarith
  have hzt : preAdjError p s =
      (1 + p.ψ) * cointError p s + p.ψ * (p.ψ - (p.R - 1)) * (s.b - p.b₀) := by
    unfold preAdjError; rw [hd]; ring
  constructor
  · have hz_raw : cointError p (step p s 0) =
        preAdjError p s + alphaTau p s * preAdjError p s -
        (p.θ_pos * max (alphaG p s * preAdjError p s) 0 +
         p.θ_neg * min (alphaG p s * preAdjError p s) 0) := by
      unfold cointError targetRev step preAdjError; dsimp only; simp only [add_zero]; ring
    rw [hz_raw, hθp, hθn, one_mul, one_mul, max_zero_add_min_zero, hzt]
    ring
  · unfold step; dsimp only; rw [hd]; ring

/-- **Teorema 4b-i (Canal 2 / M-TAR-Fiscal):** viés deficitário médio no impacto (`t = 1`). -/
theorem theorem4b_mtar_impact_bias (p : FiscalParams)
    (s_sup s_def : FiscalState) (η : ℝ)
    (hrule : p.rule = RegimeRule.MTAR_Fiscal) (hlim : p.τ_lim = 0)
    (heq0 : p.τ₀ - p.g₀ = (p.R - 1) * p.b₀)
    (hθp : p.θ_pos = 1) (hθn : p.θ_neg = 1)
    (hψ : 0 ≤ p.ψ) (hη : 0 < η)
    (hacc_p : AccountingInvariant p s_sup) (hacc_n : AccountingInvariant p s_def)
    (hb_p : s_sup.b = p.b₀) (hb_n : s_def.b = p.b₀)
    (hprev_p : s_sup.d_prev = 0) (hprev_n : s_def.d_prev = 0)
    (hz_p : cointError p s_sup = η) (hz_n : cointError p s_def = -η)
    (hasym : p.α_τ_pos - p.α_g_pos < p.α_τ_neg - p.α_g_neg) :
    let avgZ := (cointError p (step p s_sup 0) + cointError p (step p s_def 0)) / 2
    let avgD := (fiscalDiseq p (step p s_sup 0) + fiscalDiseq p (step p s_def 0)) / 2
    avgZ = ((p.α_τ_pos - p.α_g_pos) - (p.α_τ_neg - p.α_g_neg)) * (1 + p.ψ) * η / 2 ∧
    avgD = avgZ ∧ avgZ < 0 := by
  have hTp : tiltingWedge p s_sup = 0 := by unfold tiltingWedge; rw [hθp, hθn]; ring
  have hTn : tiltingWedge p s_def = 0 := by unfold tiltingWedge; rw [hθp, hθn]; ring
  have hd_p : fiscalDiseq p s_sup = η := by
    have h := (theorem1b_bridge_identity p s_sup hacc_p heq0).2; rw [hTp, hb_p, hz_p] at h; linarith
  have hd_n : fiscalDiseq p s_def = -η := by
    have h := (theorem1b_bridge_identity p s_def hacc_n heq0).2; rw [hTn, hb_n, hz_n] at h; linarith
  have hup : inUpperRegime p s_sup := by
    unfold inUpperRegime; rw [hrule, hlim, hd_p, hprev_p]; linarith
  have hdn : ¬ inUpperRegime p s_def := by
    unfold inUpperRegime; rw [hrule, hlim, hd_n, hprev_n]; linarith
  rcases step_sym_lr_coords p s_sup hacc_p heq0 hθp hθn with ⟨hz1_p, hb1_p⟩
  rcases step_sym_lr_coords p s_def hacc_n heq0 hθp hθn with ⟨hz1_n, hb1_n⟩
  have hαp : alphaTau p s_sup - alphaG p s_sup = p.α_τ_pos - p.α_g_pos := by
    unfold alphaTau alphaG; rw [if_pos hup, if_pos hup]
  have hαn : alphaTau p s_def - alphaG p s_def = p.α_τ_neg - p.α_g_neg := by
    unfold alphaTau alphaG; rw [if_neg hdn, if_neg hdn]
  rw [hαp, hz_p, hb_p] at hz1_p hb1_p
  rw [hαn, hz_n, hb_n] at hz1_n hb1_n
  have hacc1_p := step_preserves_accounting p s_sup 0 hacc_p
  have hacc1_n := step_preserves_accounting p s_def 0 hacc_n
  have hT1_p : tiltingWedge p (step p s_sup 0) = 0 := by unfold tiltingWedge; rw [hθp, hθn]; ring
  have hT1_n : tiltingWedge p (step p s_def 0) = 0 := by unfold tiltingWedge; rw [hθp, hθn]; ring
  have hd1_p := (theorem1b_bridge_identity p (step p s_sup 0) hacc1_p heq0).2
  have hd1_n := (theorem1b_bridge_identity p (step p s_def 0) hacc1_n heq0).2
  rw [hT1_p, hz1_p, hb1_p] at hd1_p
  rw [hT1_n, hz1_n, hb1_n] at hd1_n
  refine ⟨?_, ?_, ?_⟩
  · dsimp only; rw [hz1_p, hz1_n]; ring
  · dsimp only; rw [hd1_p, hd1_n, hz1_p, hz1_n]; ring
  · dsimp only; rw [hz1_p, hz1_n]; nlinarith

/-- **Teorema 4b-ii (Canal 2 / TAR-Fiscal multi-horizonte):**
Sob `0 ≤ ψ ≤ r*` e `-1 < λ⁺ < λ⁻ < 0`, o sistema não troca de regime, mantendo viés
deficitário em `z_n` e `d_n` para todo `n ≥ 1` e viés de dívida para todo `n ≥ 2`. -/
theorem theorem4b_tar_multihorizon_bias (p : FiscalParams)
    (s_sup s_def : FiscalState) (η : ℝ)
    (hrule : p.rule = RegimeRule.TAR_Fiscal) (hlim : p.τ_lim = 0)
    (hR : 1 < p.R) (heq0 : p.τ₀ - p.g₀ = (p.R - 1) * p.b₀)
    (hθp : p.θ_pos = 1) (hθn : p.θ_neg = 1)
    (hψ0 : 0 ≤ p.ψ) (hψ_le : p.ψ ≤ p.R - 1) (hη : 0 < η)
    (hacc_p : AccountingInvariant p s_sup) (hacc_n : AccountingInvariant p s_def)
    (hb_p : s_sup.b = p.b₀) (hb_n : s_def.b = p.b₀)
    (hz_p : cointError p s_sup = η) (hz_n : cointError p s_def = -η)
    (hgrad_p : -1 < p.α_τ_pos - p.α_g_pos)
    (hasym : p.α_τ_pos - p.α_g_pos < p.α_τ_neg - p.α_g_neg)
    (hgrad_n : p.α_τ_neg - p.α_g_neg < 0) :
    (∀ n : ℕ, 1 ≤ n →
      (cointError p (runAutonomous p s_sup n) + cointError p (runAutonomous p s_def n)) / 2 < 0 ∧
      (fiscalDiseq p (runAutonomous p s_sup n) + fiscalDiseq p (runAutonomous p s_def n)) / 2 < 0) ∧
    (∀ n : ℕ, 2 ≤ n →
      ((runAutonomous p s_sup n).b + (runAutonomous p s_def n).b) / 2 > p.b₀) := by
  set λp := p.α_τ_pos - p.α_g_pos
  set λn := p.α_τ_neg - p.α_g_neg
  have h1p : 0 < 1 + λp := by linarith
  have h1n : 0 < 1 + λn := by linarith
  have hRψ : 0 < p.R - p.ψ := by linarith
  -- Invariante indutivo em coordenadas (u_n = z_n^sup, w_n = -(b_n^sup - b0)) e (-z_n^def, b_n^def - b0)
  have hind : ∀ n : ℕ,
      let sp := runAutonomous p s_sup n
      let sn := runAutonomous p s_def n
      0 < cointError p sp ∧ 0 ≤ -(sp.b - p.b₀) ∧
      0 < -cointError p sn ∧ 0 ≤ sn.b - p.b₀ ∧
      cointError p sp ≤ -cointError p sn ∧
      -(sp.b - p.b₀) ≤ sn.b - p.b₀ ∧
      (1 ≤ n → cointError p sp < -cointError p sn) ∧
      (2 ≤ n → -(sp.b - p.b₀) < sn.b - p.b₀) := by
    intro n
    induction n with
    | zero =>
      simp only [runAutonomous, run]
      refine ⟨by linarith, by linarith, by linarith, by linarith,
              by linarith, by linarith, fun h => by omega, fun h => by omega⟩
    | succ k ih =>
      rcases ih with ⟨hzp_pos, hwp_nn, hzn_pos, hwn_nn, hz_le, hw_le, hz_lt, hw_lt⟩
      set sp := runAutonomous p s_sup k
      set sn := runAutonomous p s_def k
      have hacc_kp := theorem1a_accounting_invariant p s_sup (fun _ => 0) hacc_p k
      have hacc_kn := theorem1a_accounting_invariant p s_def (fun _ => 0) hacc_n k
      have hTp : tiltingWedge p sp = 0 := by unfold tiltingWedge; rw [hθp, hθn]; ring
      have hTn : tiltingWedge p sn = 0 := by unfold tiltingWedge; rw [hθp, hθn]; ring
      have hdp : fiscalDiseq p sp = cointError p sp + ((p.R - 1) - p.ψ) * (-(sp.b - p.b₀)) := by
        have h := (theorem1b_bridge_identity p sp hacc_kp heq0).2; rw [hTp] at h; linarith
      have hdn : fiscalDiseq p sn = -((-cointError p sn) + ((p.R - 1) - p.ψ) * (sn.b - p.b₀)) := by
        have h := (theorem1b_bridge_identity p sn hacc_kn heq0).2; rw [hTn] at h; linarith
      have hup : inUpperRegime p sp := by
        unfold inUpperRegime; rw [hrule, hlim, hdp]; nlinarith
      have hlo : ¬ inUpperRegime p sn := by
        unfold inUpperRegime; rw [hrule, hlim, hdn]; nlinarith
      rcases step_sym_lr_coords p sp hacc_kp heq0 hθp hθn with ⟨hzp', hbp'⟩
      rcases step_sym_lr_coords p sn hacc_kn heq0 hθp hθn with ⟨hzn', hbn'⟩
      have hαp : alphaTau p sp - alphaG p sp = λp := by
        unfold alphaTau alphaG; rw [if_pos hup, if_pos hup]
      have hαn : alphaTau p sn - alphaG p sn = λn := by
        unfold alphaTau alphaG; rw [if_neg hlo, if_neg hlo]
      rw [hαp] at hzp'
      rw [hαn] at hzn'
      have hzp'_eq : cointError p (step p sp 0) =
          (1 + λp) * ((1 + p.ψ) * cointError p sp + p.ψ * ((p.R - 1) - p.ψ) * (-(sp.b - p.b₀))) := by
        linarith
      have hzn'_eq : -cointError p (step p sn 0) =
          (1 + λn) * ((1 + p.ψ) * (-cointError p sn) + p.ψ * ((p.R - 1) - p.ψ) * (sn.b - p.b₀)) := by
        linarith
      have hwp'_eq : -((step p sp 0).b - p.b₀) = cointError p sp + (p.R - p.ψ) * (-(sp.b - p.b₀)) := by
        linarith
      have hwn'_eq : (step p sn 0).b - p.b₀ = (-cointError p sn) + (p.R - p.ψ) * (sn.b - p.b₀) := by
        linarith
      change 0 < cointError p (step p sp 0) ∧ _
      have hAp_pos : 0 < (1 + p.ψ) * cointError p sp + p.ψ * ((p.R - 1) - p.ψ) * (-(sp.b - p.b₀)) := by
        nlinarith
      have hAn_ge : (1 + p.ψ) * cointError p sp + p.ψ * ((p.R - 1) - p.ψ) * (-(sp.b - p.b₀)) ≤
                    (1 + p.ψ) * (-cointError p sn) + p.ψ * ((p.R - 1) - p.ψ) * (sn.b - p.b₀) := by
        nlinarith
      have hz'_strict : cointError p (step p sp 0) < -cointError p (step p sn 0) := by
        rw [hzp'_eq, hzn'_eq]; nlinarith
      refine ⟨by rw [hzp'_eq]; nlinarith,
              by rw [hwp'_eq]; nlinarith,
              by rw [hzn'_eq]; nlinarith,
              by rw [hwn'_eq]; nlinarith,
              le_of_lt hz'_strict,
              by rw [hwp'_eq, hwn'_eq]; nlinarith,
              fun _ => hz'_strict,
              fun h2 => by
                have hk1 : 1 ≤ k := by omega
                have hz_k := hz_lt hk1
                rw [hwp'_eq, hwn'_eq]; nlinarith⟩
  constructor
  · intro n hn
    rcases hind n with ⟨_, _, _, _, _, hw_le, hz_lt, _⟩
    have hz_s := hz_lt hn
    have hacc_np := theorem1a_accounting_invariant p s_sup (fun _ => 0) hacc_p n
    have hacc_nn := theorem1a_accounting_invariant p s_def (fun _ => 0) hacc_n n
    have hTp : tiltingWedge p (runAutonomous p s_sup n) = 0 := by unfold tiltingWedge; rw [hθp, hθn]; ring
    have hTn : tiltingWedge p (runAutonomous p s_def n) = 0 := by unfold tiltingWedge; rw [hθp, hθn]; ring
    have hdp := (theorem1b_bridge_identity p (runAutonomous p s_sup n) hacc_np heq0).2
    have hdn := (theorem1b_bridge_identity p (runAutonomous p s_def n) hacc_nn heq0).2
    rw [hTp] at hdp; rw [hTn] at hdn
    exact ⟨by linarith, by nlinarith⟩
  · intro n hn
    rcases hind n with ⟨_, _, _, _, _, _, _, hw_lt⟩
    have hw_s := hw_lt hn
    linarith

/-- **Teorema 4b-iii (Limiar de inversão do M-TAR-Fiscal):**
Inversão de regime em `t = 2` ocorre se e somente se `|λ^r| > r* / (1 + ψ)`. -/
theorem theorem4b_mtar_flip_threshold (p : FiscalParams)
    (s_sup s_def : FiscalState) (η : ℝ)
    (hrule : p.rule = RegimeRule.MTAR_Fiscal) (hlim : p.τ_lim = 0)
    (heq0 : p.τ₀ - p.g₀ = (p.R - 1) * p.b₀)
    (hθp : p.θ_pos = 1) (hθn : p.θ_neg = 1)
    (hψ : 0 ≤ p.ψ) (hη : 0 < η)
    (hacc_p : AccountingInvariant p s_sup) (hacc_n : AccountingInvariant p s_def)
    (hb_p : s_sup.b = p.b₀) (hb_n : s_def.b = p.b₀)
    (hprev_p : s_sup.d_prev = 0) (hprev_n : s_def.d_prev = 0)
    (hz_p : cointError p s_sup = η) (hz_n : cointError p s_def = -η) :
    (¬ inUpperRegime p (step p s_sup 0) ↔ (p.R - 1) / (1 + p.ψ) < -(p.α_τ_pos - p.α_g_pos)) ∧
    (inUpperRegime p (step p s_def 0) ↔ (p.R - 1) / (1 + p.ψ) ≤ -(p.α_τ_neg - p.α_g_neg)) := by
  have h1ψ : 0 < 1 + p.ψ := by linarith
  have hTp : tiltingWedge p s_sup = 0 := by unfold tiltingWedge; rw [hθp, hθn]; ring
  have hTn : tiltingWedge p s_def = 0 := by unfold tiltingWedge; rw [hθp, hθn]; ring
  have hd_p : fiscalDiseq p s_sup = η := by
    have h := (theorem1b_bridge_identity p s_sup hacc_p heq0).2; rw [hTp, hb_p, hz_p] at h; linarith
  have hd_n : fiscalDiseq p s_def = -η := by
    have h := (theorem1b_bridge_identity p s_def hacc_n heq0).2; rw [hTn, hb_n, hz_n] at h; linarith
  have hup0 : inUpperRegime p s_sup := by
    unfold inUpperRegime; rw [hrule, hlim, hd_p, hprev_p]; linarith
  have hdn0 : ¬ inUpperRegime p s_def := by
    unfold inUpperRegime; rw [hrule, hlim, hd_n, hprev_n]; linarith
  rcases step_sym_lr_coords p s_sup hacc_p heq0 hθp hθn with ⟨hz1_p, hb1_p⟩
  rcases step_sym_lr_coords p s_def hacc_n heq0 hθp hθn with ⟨hz1_n, hb1_n⟩
  have hαp : alphaTau p s_sup - alphaG p s_sup = p.α_τ_pos - p.α_g_pos := by
    unfold alphaTau alphaG; rw [if_pos hup0, if_pos hup0]
  have hαn : alphaTau p s_def - alphaG p s_def = p.α_τ_neg - p.α_g_neg := by
    unfold alphaTau alphaG; rw [if_neg hdn0, if_neg hdn0]
  rw [hαp, hz_p, hb_p] at hz1_p hb1_p
  rw [hαn, hz_n, hb_n] at hz1_n hb1_n
  have hT1_p : tiltingWedge p (step p s_sup 0) = 0 := by unfold tiltingWedge; rw [hθp, hθn]; ring
  have hT1_n : tiltingWedge p (step p s_def 0) = 0 := by unfold tiltingWedge; rw [hθp, hθn]; ring
  have hd1_p := (theorem1b_bridge_identity p (step p s_sup 0) (step_preserves_accounting p s_sup 0 hacc_p) heq0).2
  have hd1_n := (theorem1b_bridge_identity p (step p s_def 0) (step_preserves_accounting p s_def 0 hacc_n) heq0).2
  rw [hT1_p, hz1_p, hb1_p] at hd1_p
  rw [hT1_n, hz1_n, hb1_n] at hd1_n
  have hdd_p : fiscalDiseq p (step p s_sup 0) - (step p s_sup 0).d_prev =
      ((p.α_τ_pos - p.α_g_pos) * (1 + p.ψ) + (p.R - 1)) * η := by
    have hprev1 : (step p s_sup 0).d_prev = η := by simp [step, hd_p]
    rw [hprev1, hd1_p]; ring
  have hdd_n : fiscalDiseq p (step p s_def 0) - (step p s_def 0).d_prev =
      -((p.α_τ_neg - p.α_g_neg) * (1 + p.ψ) + (p.R - 1)) * η := by
    have hprev1 : (step p s_def 0).d_prev = -η := by simp [step, hd_n]
    rw [hprev1, hd1_n]; ring
  constructor
  · unfold inUpperRegime; rw [hrule, hlim, hdd_p, div_lt_iff₀ h1ψ]
    constructor <;> intro h <;> nlinarith
  · unfold inUpperRegime; rw [hrule, hlim, hdd_n, div_le_iff₀ h1ψ]
    constructor <;> intro h <;> nlinarith

/-- **Teorema 4c (Déficit Oculto e Captura de Regime — Arquitetura B):**
A cunha `𝒯_t > 0` cria déficit efetivo (`d_t < 0`), elevação de dívida (`b_{t+1} > b_t`)
e captura do regime TAR-Fiscal (`I = 0`) mesmo sob `z_t ≥ 0`. -/
theorem theorem4c_hidden_deficit_capture (p : FiscalParams) (s : FiscalState)
    (hrule : p.rule = RegimeRule.TAR_Fiscal) (hlim : p.τ_lim = 0)
    (hacc : AccountingInvariant p s) (heq0 : p.τ₀ - p.g₀ = (p.R - 1) * p.b₀)
    (hb : p.b₀ ≤ s.b) (hψ : p.ψ ≤ p.R - 1)
    (hz0 : 0 ≤ cointError p s) (hz_lt : cointError p s < tiltingWedge p s) :
    0 ≤ cointError p s ∧
    fiscalDiseq p s < 0 ∧
    s.b < (step p s 0).b ∧
    ¬ inUpperRegime p s := by
  have hd := (theorem1b_bridge_identity p s hacc heq0).2
  have hd_neg : fiscalDiseq p s < 0 := by nlinarith
  refine ⟨hz0, hd_neg, ?_, ?_⟩
  · unfold step; dsimp only; linarith
  · unfold inUpperRegime; rw [hrule, hlim]; linarith

/-- Condição forte de Hipótese de Suavização Tributária Pura (TSH). -/
def PureTSH (p : FiscalParams) : Prop :=
  p.θ_pos = 1 ∧ p.θ_neg = 1 ∧ p.α_τ_pos = p.α_τ_neg ∧ p.α_g_pos = p.α_g_neg

/-- **Corolário (Suficiência da TSH Pura):** anulação exata de ambos os canais. -/
theorem corollary_pure_tsh_sufficiency (p : FiscalParams)
    (htsh : PureTSH p) (heq0 : p.τ₀ - p.g₀ = (p.R - 1) * p.b₀) :
    (∀ (s₀ : FiscalState) (δ : ℝ), 0 < δ → p.α_g_pos = 0 →
      tiltingWedge p (step p (step p s₀ δ) (-δ)) = tiltingWedge p s₀) ∧
    (∀ (s_sup s_def : FiscalState) (η : ℝ),
      AccountingInvariant p s_sup → AccountingInvariant p s_def →
      s_sup.b = p.b₀ → s_def.b = p.b₀ →
      cointError p s_sup = η → cointError p s_def = -η →
      ∀ n : ℕ,
        cointError p (runAutonomous p s_sup n) + cointError p (runAutonomous p s_def n) = 0 ∧
        ((runAutonomous p s_sup n).b - p.b₀) + ((runAutonomous p s_def n).b - p.b₀) = 0) := by
  rcases htsh with ⟨hθp, hθn, hατ, hαg⟩
  constructor
  · intro s₀ δ hδ hg0
    have h4a := (theorem4a_nardl_ratchet p s₀ δ hδ ⟨hg0, by linarith⟩).2.1
    rw [hθp, hθn] at h4a; linarith
  · intro s_sup s_def η hacc_p hacc_n hb_p hb_n hz_p hz_n n
    induction n with
    | zero => simp [runAutonomous, run, hz_p, hz_n, hb_p, hb_n]
    | succ k ih =>
      rcases ih with ⟨ihz, ihb⟩
      have hkp := theorem1a_accounting_invariant p s_sup (fun _ => 0) hacc_p k
      have hkn := theorem1a_accounting_invariant p s_def (fun _ => 0) hacc_n k
      rcases step_sym_lr_coords p (runAutonomous p s_sup k) hkp heq0 hθp hθn with ⟨hz1, hb1⟩
      rcases step_sym_lr_coords p (runAutonomous p s_def k) hkn heq0 hθp hθn with ⟨hz2, hb2⟩
      have hα_const : ∀ s, alphaTau p s - alphaG p s = p.α_τ_pos - p.α_g_pos := by
        intro s; unfold alphaTau alphaG; split_ifs <;> simp [hατ, hαg]
      rw [hα_const] at hz1 hz2
      change cointError p (step p _ 0) + cointError p (step p _ 0) = 0 ∧
             ((step p _ 0).b - p.b₀) + ((step p _ 0).b - p.b₀) = 0
      constructor <;> [rw [hz1, hz2]; rw [hb1, hb2]] <;> linarith

/-- **Corolário (Necessidade — Brecha de Escala do Estado):**
Ausência de deriva identifica `θ⁺ = θ⁻` e `α_τ⁺ - α_g⁺ = α_τ⁻ - α_g⁻`. -/
theorem corollary_pure_tsh_necessity (p : FiscalParams)
    (s₀ s_sup s_def : FiscalState) (δ η : ℝ)
    (hrule : p.rule = RegimeRule.MTAR_Fiscal) (hlim : p.τ_lim = 0)
    (heq0 : p.τ₀ - p.g₀ = (p.R - 1) * p.b₀)
    (hψ : 0 ≤ p.ψ) (hδ : 0 < δ) (hη : 0 < η)
    (h_exo : p.α_g_pos = 0 ∧ p.α_g_neg = 0) (hθ1 : p.θ_pos = 1)
    (h_no_ratchet : tiltingWedge p (step p (step p s₀ δ) (-δ)) = tiltingWedge p s₀)
    (hacc_p : AccountingInvariant p s_sup) (hacc_n : AccountingInvariant p s_def)
    (hb_p : s_sup.b = p.b₀) (hb_n : s_def.b = p.b₀)
    (hprev_p : s_sup.d_prev = 0) (hprev_n : s_def.d_prev = 0)
    (hz_p : cointError p s_sup = η) (hz_n : cointError p s_def = -η)
    (h_no_bias : cointError p (step p s_sup 0) + cointError p (step p s_def 0) = 0) :
    p.θ_pos = p.θ_neg ∧ (p.α_τ_pos - p.α_g_pos = p.α_τ_neg - p.α_g_neg) := by
  have h4a := (theorem4a_nardl_ratchet p s₀ δ hδ h_exo).2.1
  have hθ_eq : p.θ_pos = p.θ_neg := by
    have hmul : (p.θ_neg - p.θ_pos) * δ = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h0 <;> linarith
  have hθn : p.θ_neg = 1 := by linarith
  have hTp : tiltingWedge p s_sup = 0 := by unfold tiltingWedge; rw [hθ1, hθn]; ring
  have hTn : tiltingWedge p s_def = 0 := by unfold tiltingWedge; rw [hθ1, hθn]; ring
  have hd_p : fiscalDiseq p s_sup = η := by
    have h := (theorem1b_bridge_identity p s_sup hacc_p heq0).2; rw [hTp, hb_p, hz_p] at h; linarith
  have hd_n : fiscalDiseq p s_def = -η := by
    have h := (theorem1b_bridge_identity p s_def hacc_n heq0).2; rw [hTn, hb_n, hz_n] at h; linarith
  have hup : inUpperRegime p s_sup := by
    unfold inUpperRegime; rw [hrule, hlim, hd_p, hprev_p]; linarith
  have hdn : ¬ inUpperRegime p s_def := by
    unfold inUpperRegime; rw [hrule, hlim, hd_n, hprev_n]; linarith
  rcases step_sym_lr_coords p s_sup hacc_p heq0 hθ1 hθn with ⟨hz1_p, _⟩
  rcases step_sym_lr_coords p s_def hacc_n heq0 hθ1 hθn with ⟨hz1_n, _⟩
  have hαp : alphaTau p s_sup - alphaG p s_sup = p.α_τ_pos - p.α_g_pos := by
    unfold alphaTau alphaG; rw [if_pos hup, if_pos hup]
  have hαn : alphaTau p s_def - alphaG p s_def = p.α_τ_neg - p.α_g_neg := by
    unfold alphaTau alphaG; rw [if_neg hdn, if_neg hdn]
  rw [hαp, hz_p, hb_p] at hz1_p
  rw [hαn, hz_n, hb_n] at hz1_n
  have hλ_eq : p.α_τ_pos - p.α_g_pos = p.α_τ_neg - p.α_g_neg := by
    have hmul : ((p.α_τ_pos - p.α_g_pos) - (p.α_τ_neg - p.α_g_neg)) * ((1 + p.ψ) * η) = 0 := by
      linarith
    rcases mul_eq_zero.mp hmul with h0 | h0
    · linarith
    · exfalso; nlinarith
  exact ⟨hθ_eq, hλ_eq⟩

-- ============================================================================
-- 7. LEMA DE LYAPUNOV DA FORMA COMPANHEIRA E TEOREMA 5 — SOLVÊNCIA
-- ============================================================================

/-- Forma quadrática explícita de Lyapunov para o sistema companheiro `u_{n+2} = -d u_n + t u_{n+1}`. -/
def companionQuadForm (d t x y : ℝ) : ℝ :=
  ((1 + d) * (1 + d ^ 2) - (1 - d) * t ^ 2) * x ^ 2 - 4 * d * t * x * y + 2 * (1 + d) * y ^ 2

/-- Fator de contração uniforme `ρ ∈ (0, 1)` da forma companheira sob Schur-Cohn. -/
def companionContraction (d t : ℝ) : ℝ :=
  let D0 := (1 - d) * (1 - t + d) * (1 + t + d)
  let trP0 := ((1 + d) * (1 + d ^ 2) - (1 - d) * t ^ 2) + 2 * (1 + d)
  1 - D0 / trP0

/-- **Lema da Forma Companheira:** contração quadrática explícita sob Schur-Cohn. -/
lemma lemma_companion_contraction (d t : ℝ)
    (hd_lo : -1 < d) (hd_hi : d < 1) (hp1 : 0 < 1 - t + d) (hpm1 : 0 < 1 + t + d) :
    let D0 := (1 - d) * (1 - t + d) * (1 + t + d)
    let trP0 := ((1 + d) * (1 + d ^ 2) - (1 - d) * t ^ 2) + 2 * (1 + d)
    0 < D0 ∧ D0 < trP0 ∧
    0 < companionContraction d t ∧ companionContraction d t < 1 ∧
    (∀ x y : ℝ, D0 * (x ^ 2 + y ^ 2) ≤ companionQuadForm d t x y ∧
                companionQuadForm d t x y ≤ trP0 * (x ^ 2 + y ^ 2)) ∧
    (∀ x y : ℝ, companionQuadForm d t y (-d * x + t * y) ≤
                companionContraction d t * companionQuadForm d t x y) := by
  set D0 := (1 - d) * (1 - t + d) * (1 + t + d)
  set p11 := (1 + d) * (1 + d ^ 2) - (1 - d) * t ^ 2
  set p12 := -2 * d * t
  set p22 := 2 * (1 + d)
  set trP0 := p11 + p22
  have hD0_pos : 0 < D0 := mul_pos (mul_pos (by linarith) hp1) hpm1
  have hp22_pos : 0 < p22 := by simp [p22]; linarith
  have hdetP0 : p11 * p22 - p12 ^ 2 = 2 * (1 + d ^ 2) * (1 - t + d) * (1 + t + d) := by
    simp [p11, p12, p22]; ring
  have hdetP0_pos : 0 < p11 * p22 - p12 ^ 2 := by
    rw [hdetP0]; exact mul_pos (mul_pos (mul_pos (by positivity) (by positivity)) hp1) hpm1
  have htr_sub : trP0 - D0 = 2 * (1 + d) * (1 + d ^ 2) := by
    simp [trP0, p11, p22, D0]; ring
  have hD0_lt_tr : D0 < trP0 := by
    have : 0 < 2 * (1 + d) * (1 + d ^ 2) := mul_pos (by linarith) (by positivity)
    linarith
  have htr_pos : 0 < trP0 := lt_trans hD0_pos hD0_lt_tr
  have hlyap_id : ∀ x y : ℝ,
      companionQuadForm d t y (-d * x + t * y) = companionQuadForm d t x y - D0 * (x ^ 2 + y ^ 2) := by
    intro x y; unfold companionQuadForm; simp [D0]; ring
  have hQ_nn : ∀ u v : ℝ, 0 ≤ companionQuadForm d t u v := by
    intro u v
    have hsq : p22 * companionQuadForm d t u v =
        (p22 * v + p12 * u) ^ 2 + (p11 * p22 - p12 ^ 2) * u ^ 2 := by
      unfold companionQuadForm; simp [p11, p12, p22]; ring
    have hmul : 0 ≤ p22 * companionQuadForm d t u v := by
      rw [hsq]; exact add_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt hdetP0_pos) (sq_nonneg _))
    exact nonneg_of_mul_nonneg_right hmul hp22_pos
  have hbounds : ∀ x y : ℝ,
      D0 * (x ^ 2 + y ^ 2) ≤ companionQuadForm d t x y ∧
      companionQuadForm d t x y ≤ trP0 * (x ^ 2 + y ^ 2) := by
    intro x y
    constructor
    · have := hQ_nn y (-d * x + t * y)
      rw [hlyap_id] at this; linarith
    · have hup : p22 * (trP0 * (x ^ 2 + y ^ 2) - companionQuadForm d t x y) =
          (p22 * x - p12 * y) ^ 2 + (p11 * p22 - p12 ^ 2) * y ^ 2 := by
        unfold companionQuadForm; simp [trP0, p11, p12, p22]; ring
      have hmul : 0 ≤ p22 * (trP0 * (x ^ 2 + y ^ 2) - companionQuadForm d t x y) := by
        rw [hup]; exact add_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt hdetP0_pos) (sq_nonneg _))
      have := nonneg_of_mul_nonneg_right hmul hp22_pos
      linarith
  have hρ_pos : 0 < companionContraction d t := by
    unfold companionContraction; dsimp only
    rw [sub_pos, div_lt_one htr_pos]; exact hD0_lt_tr
  have hρ_lt1 : companionContraction d t < 1 := by
    unfold companionContraction; dsimp only
    linarith [div_pos hD0_pos htr_pos]
  refine ⟨hD0_pos, hD0_lt_tr, hρ_pos, hρ_lt1, hbounds, ?_⟩
  intro x y
  rw [hlyap_id]
  have hub := (hbounds x y).2
  have h1 : D0 / trP0 * companionQuadForm d t x y ≤ D0 * (x ^ 2 + y ^ 2) := by
    calc D0 / trP0 * companionQuadForm d t x y
        ≤ D0 / trP0 * (trP0 * (x ^ 2 + y ^ 2)) :=
          mul_le_mul_of_nonneg_left hub (le_of_lt (div_pos hD0_pos htr_pos))
      _ = D0 * (x ^ 2 + y ^ 2) := by field_simp [ne_of_gt htr_pos]
  unfold companionContraction; dsimp only
  linarith

/-- Auxiliar: convergência a zero de qualquer trajetória linear `v_{n+1} = M(lam) v_n` sob Schur-Cohn. -/
lemma linear_matrix_tendsto_zero (p : FiscalParams) (lam : ℝ)
    (v : ℕ → ℝ × ℝ) (hrec : ∀ n, v (n + 1) = transMatrix p lam (v n))
    (hSC : SchurCohnStable p lam) :
    Tendsto (fun n => (v n).1) atTop (𝓝 0) ∧ Tendsto (fun n => (v n).2) atTop (𝓝 0) := by
  set d := matDet p lam
  set t := matTrace p lam
  have hd_lo : -1 < d := (abs_lt.mp hSC.1).1
  have hd_hi : d < 1 := (abs_lt.mp hSC.1).2
  have hp1 : 0 < 1 - t + d := by simpa [charPoly, d, t] using hSC.2.1
  have hpm1 : 0 < 1 + t + d := by simpa [charPoly, d, t] using hSC.2.2
  rcases lemma_companion_contraction d t hd_lo hd_hi hp1 hpm1 with
    ⟨hD0_pos, _, hρ_pos, hρ_lt1, hbounds, hdec⟩
  set D0 := (1 - d) * (1 - t + d) * (1 + t + d)
  set ρ := companionContraction d t
  have hch : ∀ n, (v (n + 2)).2 = -d * (v n).2 + t * (v (n + 1)).2 := by
    intro n
    have h1 := hrec n
    have h2 := hrec (n + 1)
    have h1_1 : (v (n + 1)).1 = (transMatrix p lam (v n)).1 := congrArg Prod.fst h1
    have h1_2 : (v (n + 1)).2 = (transMatrix p lam (v n)).2 := congrArg Prod.snd h1
    have h2_2 : (v (n + 2)).2 = (transMatrix p lam (v (n + 1))).2 := congrArg Prod.snd h2
    rw [h2_2]; unfold transMatrix at h1_1 h1_2 ⊢; dsimp only at h1_1 h1_2 ⊢
    rw [h1_1, h1_2]; unfold d t matDet matTrace; ring
  let Q : ℕ → ℝ := fun n => companionQuadForm d t (v n).2 (v (n + 1)).2
  have hQ_le : ∀ n, Q n ≤ ρ ^ n * Q 0 := by
    intro n
    induction n with
    | zero => simp [Q]
    | succ k ih =>
      calc Q (k + 1)
          = companionQuadForm d t (v (k + 1)).2 (-d * (v k).2 + t * (v (k + 1)).2) := by
            simp only [Q, hch k]
        _ ≤ ρ * Q k := hdec (v k).2 (v (k + 1)).2
        _ ≤ ρ * (ρ ^ k * Q 0) := mul_le_mul_of_nonneg_left ih (le_of_lt hρ_pos)
        _ = ρ ^ (k + 1) * Q 0 := by ring
  have hQ_nn : ∀ n, 0 ≤ Q n := fun n =>
    le_trans (mul_nonneg (le_of_lt hD0_pos) (by positivity)) (hbounds (v n).2 (v (n + 1)).2).1
  have hQ_lim : Tendsto Q atTop (𝓝 0) :=
    squeeze_zero hQ_nn hQ_le (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hρ_pos) hρ_lt1).mul_const (Q 0))
  have hv2_sq : Tendsto (fun n => (v n).2 ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) (by simpa using hQ_lim.div_const D0)
    rw [le_div_iff₀ hD0_pos, mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (le_of_lt hD0_pos))
      (hbounds (v n).2 (v (n + 1)).2).1
  have hv2_lim : Tendsto (fun n => (v n).2) atTop (𝓝 0) := by
    have hfa : Tendsto (fun n => Real.sqrt ((v n).2 ^ 2)) atTop (𝓝 0) := by
      simpa using (Real.continuous_sqrt.tendsto 0).comp hv2_sq
    exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]) hfa
  have hv1_lim : Tendsto (fun n => (v n).1) atTop (𝓝 0) := by
    have hrec_z : ∀ n, (v n).1 = (p.R - p.ψ) * (v n).2 - (v (n + 1)).2 := by
      intro n
      have h2 := congrArg Prod.snd (hrec n)
      unfold transMatrix at h2; dsimp only at h2; linarith
    simp_rw [hrec_z]
    have hshift : Tendsto (fun n => (v (n + 1)).2) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr hv2_lim
    simpa using (hv2_lim.const_mul (p.R - p.ψ)).sub hshift
  exact ⟨hv1_lim, hv2_lim⟩

/-- Sequência de choque transitório único de sinal `s`: `s` em `t=0`, `-s` em `t=1`, `0` para `t≥2`. -/
def singleCycleShock (s : ℝ) : ℕ → ℝ
  | 0 => s
  | 1 => -s
  | _ => 0

/-- Sequência de ciclos simétricos recorrentes: `+δ` em passos pares, `-δ` em passos ímpares. -/
def recurrentCycleShock (δ : ℝ) (n : ℕ) : ℝ :=
  if n % 2 = 0 then δ else -δ

/-- **Teorema 5a (Falha da Condição de Transversalidade sob `ψ = 0`):**
Mesmo com `z_t → 0`, um único ciclo `( +δ, -δ )` viola `lim R̃^{-T} (b_T - b₀) = 0`. -/
theorem theorem5a_transversality_failure (p : FiscalParams) (μ δ : ℝ)
    (hR : 1 < p.R) (hψ : p.ψ = 0) (heq0 : p.τ₀ - p.g₀ = (p.R - 1) * p.b₀)
    (h_exo : p.α_g_pos = 0 ∧ p.α_g_neg = 0)
    (h_ατ : p.α_τ_pos = -μ ∧ p.α_τ_neg = -μ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hδ : 0 < δ)
    (hθp_le : p.θ_pos ≤ 1) (hθ_lt : p.θ_pos < p.θ_neg) :
    let traj := run p (steadyState p) (singleCycleShock δ)
    let L := δ / (p.R ^ 2 * (p.R - 1) * ((p.R - 1) + μ)) *
             ((p.R - 1) ^ 2 + μ * (p.R - 1) * (1 - p.θ_pos) + μ * (p.θ_neg - p.θ_pos))
    0 < L ∧
    Tendsto (fun T => p.R⁻¹ ^ T * ((traj T).b - p.b₀)) atTop (𝓝 L) := by
  have hR_pos : 0 < p.R := by linarith
  have hr_pos : 0 < p.R - 1 := by linarith
  have hrμ_pos : 0 < (p.R - 1) + μ := by linarith
  set traj := run p (steadyState p) (singleCycleShock δ)
  have hαg : ∀ s, alphaG p s = 0 := fun s => by unfold alphaG; split_ifs <;> simp [h_exo]
  have hατ : ∀ s, alphaTau p s = -μ := fun s => by unfold alphaTau; split_ifs <;> simp [h_ατ]
  -- Passo 0 -> 1 -> 2
  have hd0 : fiscalDiseq p (steadyState p) = 0 := by unfold fiscalDiseq steadyState; linarith
  have hz0 : cointError p (steadyState p) = 0 := by unfold cointError targetRev steadyState; ring
  have hs1 : traj 1 = { τ := p.τ₀, g := p.g₀ + δ, g_pos := δ, g_neg := 0, b := p.b₀, d_prev := 0 } := by
    change step p (steadyState p) δ = _
    simp only [step, steadyState, preAdjError, hd0, hz0, hψ, hαg, hατ, mul_zero, zero_mul, add_zero, sub_zero, zero_add]
    rw [max_eq_left (le_of_lt hδ), min_eq_right (le_of_lt hδ)]
  have hz1 : cointError p (traj 1) = -p.θ_pos * δ := by
    rw [hs1]; unfold cointError targetRev; dsimp only; ring
  have hd1 : fiscalDiseq p (traj 1) = -δ := by
    rw [hs1]; unfold fiscalDiseq; dsimp only; linarith
  have hs2_gpos : (traj 2).g_pos = δ := by
    change (step p (traj 1) (-δ)).g_pos = δ
    unfold step; dsimp only; rw [hαg, hs1]; dsimp only
    rw [max_eq_right (by linarith : -δ ≤ 0)]; ring
  have hs2_gneg : (traj 2).g_neg = -δ := by
    change (step p (traj 1) (-δ)).g_neg = -δ
    unfold step; dsimp only; rw [hαg, hs1]; dsimp only
    rw [min_eq_left (by linarith : -δ ≤ 0)]; ring
  have hb2 : (traj 2).b - p.b₀ = δ := by
    change (step p (traj 1) (-δ)).b - p.b₀ = δ
    unfold step; dsimp only; rw [hd1, hs1]; dsimp only; ring
  have hz2 : cointError p (traj 2) = -(1 - μ) * p.θ_pos * δ + p.θ_neg * δ := by
    change cointError p (step p (traj 1) (-δ)) = _
    unfold cointError targetRev step preAdjError; dsimp only
    rw [hψ, hατ, hαg, hs1]; dsimp only
    rw [max_eq_right (by linarith : -δ ≤ 0), min_eq_left (by linarith : -δ ≤ 0)]
    ring
  -- Para todo k ≥ 0 (t = k + 2): T = (θ⁻ - θ⁺)δ, z_{k+2} = (1-μ)^k z_2, db_{k+3} = R db_{k+2} + T - z_{k+2}
  set T2 := (p.θ_neg - p.θ_pos) * δ
  set z2 := -(1 - μ) * p.θ_pos * δ + p.θ_neg * δ
  have htail : ∀ k : ℕ,
      tiltingWedge p (traj (k + 2)) = T2 ∧
      cointError p (traj (k + 2)) = (1 - μ) ^ k * z2 ∧
      (traj (k + 3)).b - p.b₀ = p.R * ((traj (k + 2)).b - p.b₀) + T2 - (1 - μ) ^ k * z2 := by
    have hinv : ∀ k : ℕ, (traj (k + 2)).g_pos = δ ∧ (traj (k + 2)).g_neg = -δ ∧
        cointError p (traj (k + 2)) = (1 - μ) ^ k * z2 := by
      intro k
      induction k with
      | zero => exact ⟨hs2_gpos, hs2_gneg, by simpa using hz2⟩
      | succ m ih =>
        rcases ih with ⟨hgp, hgn, hzm⟩
        have hstep : traj (m + 1 + 2) = step p (traj (m + 2)) 0 := rfl
        have hgp' : (traj (m + 1 + 2)).g_pos = δ := by
          rw [hstep]; unfold step; dsimp only; rw [hαg, hgp]; simp
        have hgn' : (traj (m + 1 + 2)).g_neg = -δ := by
          rw [hstep]; unfold step; dsimp only; rw [hαg, hgn]; simp
        have hz' : cointError p (traj (m + 1 + 2)) = (1 - μ) ^ (m + 1) * z2 := by
          rw [hstep]
          have hacc := theorem1a_accounting_invariant p (steadyState p) (singleCycleShock δ)
            (by unfold AccountingInvariant steadyState; ring) (m + 2)
          rcases theorem1c_matrix_dynamics p (traj (m + 2)) hacc heq0 with ⟨r, σ, hz_eq, _⟩
          have hlam : effLambda p r σ = -μ := by
            unfold effLambda; cases r <;> cases σ <;> simp [h_ατ, h_exo]
          rw [hlam, hψ] at hz_eq
          simp only [transMatrix] at hz_eq
          rw [hz_eq, hzm, pow_succ]
          ring
        exact ⟨hgp', hgn', hz'⟩
    intro k
    rcases hinv k with ⟨hgp, hgn, hzk⟩
    have hTk : tiltingWedge p (traj (k + 2)) = T2 := by
      unfold tiltingWedge; rw [hgp, hgn]; simp [T2]; ring
    have hbk : (traj (k + 3)).b - p.b₀ = p.R * ((traj (k + 2)).b - p.b₀) + T2 - (1 - μ) ^ k * z2 := by
      change (step p (traj (k + 2)) 0).b - p.b₀ = _
      have hacc := theorem1a_accounting_invariant p (steadyState p) (singleCycleShock δ)
        (by unfold AccountingInvariant steadyState; ring) (k + 2)
      rcases theorem1c_matrix_dynamics p (traj (k + 2)) hacc heq0 with ⟨r, σ, _, hb_eq⟩
      simp only [transMatrix, hψ] at hb_eq
      rw [hb_eq, hTk, hzk]; ring
    exact ⟨hTk, hzk, hbk⟩
  -- Forma fechada da dívida descontada para t = k + 2
  have hclosed : ∀ k : ℕ,
      p.R⁻¹ ^ (k + 2) * ((traj (k + 2)).b - p.b₀) =
        p.R⁻¹ ^ 2 * δ +
        T2 / (p.R ^ 2 * (p.R - 1)) * (1 - p.R⁻¹ ^ k) -
        z2 / (p.R ^ 2 * ((p.R - 1) + μ)) * (1 - ((1 - μ) / p.R) ^ k) := by
    intro k
    induction k with
    | zero => simp [hb2]
    | succ m ih =>
      have hrec := (htail m).2.2
      have hpow : p.R⁻¹ ^ (m + 1 + 2) = p.R⁻¹ * p.R⁻¹ ^ (m + 2) := by
        rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ']
      rw [show m + 1 + 2 = m + 3 by omega] at hpow ⊢
      have hdiv : p.R⁻¹ ^ (m + 3) * ((traj (m + 3)).b - p.b₀) =
          p.R⁻¹ ^ (m + 2) * ((traj (m + 2)).b - p.b₀) +
          p.R⁻¹ ^ (m + 3) * T2 - p.R⁻¹ ^ (m + 3) * ((1 - μ) ^ m * z2) := by
        rw [hrec, hpow]
        field_simp [ne_of_gt hR_pos]
        ring
      rw [hdiv, ih]
      have hRne : p.R ≠ 0 := ne_of_gt hR_pos
      have hrne : p.R - 1 ≠ 0 := ne_of_gt hr_pos
      have hrμne : p.R - 1 + μ ≠ 0 := ne_of_gt hrμ_pos
      have h1 : p.R⁻¹ ^ (m + 3) = p.R⁻¹ ^ 3 * p.R⁻¹ ^ m := by
        rw [← pow_add]; congr 1; omega
      have h2 : ((1 - μ) / p.R) ^ m = (1 - μ) ^ m * p.R⁻¹ ^ m := by
        rw [div_eq_mul_inv, mul_pow]
      rw [pow_succ, pow_succ, h1, h2]
      field_simp [hRne, hrne, hrμne]
      ring
  set L := δ / (p.R ^ 2 * (p.R - 1) * ((p.R - 1) + μ)) *
           ((p.R - 1) ^ 2 + μ * (p.R - 1) * (1 - p.θ_pos) + μ * (p.θ_neg - p.θ_pos))
  have hL_eq : p.R⁻¹ ^ 2 * δ + T2 / (p.R ^ 2 * (p.R - 1)) - z2 / (p.R ^ 2 * ((p.R - 1) + μ)) = L := by
    simp only [L, T2, z2]
    field_simp [ne_of_gt hR_pos, ne_of_gt hr_pos, ne_of_gt hrμ_pos]
    ring
  have hL_pos : 0 < L := by
    have hnum : 0 < (p.R - 1) ^ 2 + μ * (p.R - 1) * (1 - p.θ_pos) + μ * (p.θ_neg - p.θ_pos) := by
      nlinarith
    have hden : 0 < p.R ^ 2 * (p.R - 1) * ((p.R - 1) + μ) := by positivity
    exact mul_pos (div_pos hδ hden) hnum
  refine ⟨hL_pos, ?_⟩
  rw [← tendsto_add_atTop_iff_nat 2]
  simp_rw [hclosed]
  have hq1 : Tendsto (fun k : ℕ => p.R⁻¹ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hR)
  have hq2 : Tendsto (fun k : ℕ => ((1 - μ) / p.R) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (by linarith) (le_of_lt hR_pos))
      ((div_lt_one hR_pos).mpr (by linarith))
  have hlim_rhs : Tendsto (fun k : ℕ =>
      p.R⁻¹ ^ 2 * δ +
      T2 / (p.R ^ 2 * (p.R - 1)) * (1 - p.R⁻¹ ^ k) -
      z2 / (p.R ^ 2 * ((p.R - 1) + μ)) * (1 - ((1 - μ) / p.R) ^ k)) atTop
      (𝓝 (p.R⁻¹ ^ 2 * δ + T2 / (p.R ^ 2 * (p.R - 1)) * (1 - 0) -
          z2 / (p.R ^ 2 * ((p.R - 1) + μ)) * (1 - 0))) := by
    exact (tendsto_const_nhds.add ((tendsto_const_nhds.sub hq1).const_mul _)).sub
      ((tendsto_const_nhds.sub hq2).const_mul _)
  simpa [hL_eq] using hlim_rhs

/-- **Teorema 5b (Sustentabilidade Fraca de Quintos — Separação Espectral):**
Sob `0 < ψ < r*`, o polinômio característico de `M(-μ)` tem raízes reais `0 < μ₂ < 1 < μ₁ < R̃`. -/
theorem theorem5b_weak_sustainability_spectral (p : FiscalParams) (μ : ℝ)
    (hR : 1 < p.R) (hψ0 : 0 < p.ψ) (hψ_lt : p.ψ < p.R - 1)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    ∃ μ₁ μ₂ : ℝ,
      charPoly p (-μ) μ₁ = 0 ∧ charPoly p (-μ) μ₂ = 0 ∧
      0 < μ₂ ∧ μ₂ < 1 ∧ 1 < μ₁ ∧ μ₁ < p.R := by
  rcases lemma_charpoly_identities p (-μ) with ⟨hdet, hp1, _, hpR⟩
  set t := matTrace p (-μ)
  set d := matDet p (-μ)
  have hd_pos : 0 < d := by rw [hdet]; nlinarith
  have hp1_neg : 1 - t + d < 0 := by
    have : charPoly p (-μ) 1 = 1 - t + d := by unfold charPoly; ring
    rw [← this, hp1]; nlinarith
  have hpR_pos : p.R ^ 2 - t * p.R + d > 0 := by
    have : charPoly p (-μ) p.R = p.R ^ 2 - t * p.R + d := by unfold charPoly; ring
    rw [← this, hpR]; nlinarith
  set Δ := t ^ 2 - 4 * d
  have hΔ_pos : 0 < Δ := by
    have : Δ = (t - 2) ^ 2 - 4 * (1 - t + d) := by simp [Δ]; ring
    rw [this]; nlinarith [sq_nonneg (t - 2)]
  set sΔ := Real.sqrt Δ
  have hsΔ_pos : 0 < sΔ := Real.sqrt_pos.mpr hΔ_pos
  have hsΔ_sq : sΔ ^ 2 = Δ := Real.sq_sqrt (le_of_lt hΔ_pos)
  refine ⟨(t + sΔ) / 2, (t - sΔ) / 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold charPoly; change ((t + sΔ) / 2) ^ 2 - t * ((t + sΔ) / 2) + d = 0
    nlinarith [hsΔ_sq]
  · unfold charPoly; change ((t - sΔ) / 2) ^ 2 - t * ((t - sΔ) / 2) + d = 0
    nlinarith [hsΔ_sq]
  · -- 0 < (t - sΔ) / 2: como t > 1 + d > 0 e sΔ^2 = t^2 - 4d < t^2
    have ht_pos : 0 < t := by linarith
    have hs_lt_t : sΔ < t := by nlinarith [hsΔ_sq]
    linarith
  · -- (t - sΔ) / 2 < 1: (t - 2)^2 < Δ
    have hlt : t - 2 < sΔ := by nlinarith [hsΔ_sq]
    linarith
  · -- 1 < (t + sΔ) / 2: (2 - t) < sΔ
    have hlt : 2 - t < sΔ := by nlinarith [hsΔ_sq]
    linarith
  · -- (t + sΔ) / 2 < R: 2*R - t > sΔ pois P(R) > 0 e R > 1 > (t - sΔ)/2
    have h2Rt : 0 < 2 * p.R - t := by
      -- t = (1-μ)(1+ψ) + (R - ψ) < 1 + R < 2R
      have : t = (1 - μ) * (1 + p.ψ) + (p.R - p.ψ) := rfl
      nlinarith
    have hs_lt : sΔ < 2 * p.R - t := by nlinarith [hsΔ_sq]
    linarith

/-- **Teorema 5c-i (Patamar Permanente de Dívida dentro do Corredor):**
Após um único ciclo `( +δ, -δ )`, `(z_T, b_T)` converge para `(0, b₀ + (θ⁻ - θ⁺)δ/(ψ - r*))`. -/
theorem theorem5c_permanent_plateau (p : FiscalParams) (μ δ : ℝ)
    (hR : 1 < p.R) (heq0 : p.τ₀ - p.g₀ = (p.R - 1) * p.b₀)
    (h_exo : p.α_g_pos = 0 ∧ p.α_g_neg = 0)
    (h_ατ : p.α_τ_pos = -μ ∧ p.α_τ_neg = -μ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hψ_ub : p.ψ ≤ 2 + (p.R - 1))
    (hcorr : CorridorCond p (-μ)) :
    let traj := run p (steadyState p) (singleCycleShock δ)
    let b_inf := p.b₀ + (p.θ_neg - p.θ_pos) * δ / (p.ψ - (p.R - 1))
    Tendsto (fun T => cointError p (traj T)) atTop (𝓝 0) ∧
    Tendsto (fun T => (traj T).b) atTop (𝓝 b_inf) := by
  have hSC : SchurCohnStable p (-μ) :=
    (theorem2b_schur_cohn_corridor p (-μ) hR (by linarith) (by linarith) hψ_ub).1.mpr hcorr
  have hψr_pos : 0 < p.ψ - (p.R - 1) := sub_pos.mpr hcorr.1
  set traj := run p (steadyState p) (singleCycleShock δ)
  have hαg : ∀ s, alphaG p s = 0 := fun s => by unfold alphaG; split_ifs <;> simp [h_exo]
  set db_inf := (p.θ_neg - p.θ_pos) * δ / (p.ψ - (p.R - 1))
  -- Invariante g_pos + g_neg e cunha constante T2 a partir de t = 2
  have hT2_const : ∀ k : ℕ, tiltingWedge p (traj (k + 2)) = (p.θ_neg - p.θ_pos) * δ := by
    have hgp2 : (traj 2).g_pos = max δ 0 + max (-δ) 0 := by
      change (step p (step p (steadyState p) δ) (-δ)).g_pos = _
      unfold step steadyState; dsimp only; simp [hαg]
    have hgn2 : (traj 2).g_neg = min δ 0 + min (-δ) 0 := by
      change (step p (step p (steadyState p) δ) (-δ)).g_neg = _
      unfold step steadyState; dsimp only; simp [hαg]
    have hpair : ∀ k : ℕ, (traj (k + 2)).g_pos = (traj 2).g_pos ∧ (traj (k + 2)).g_neg = (traj 2).g_neg := by
      intro k
      induction k with
      | zero => exact ⟨rfl, rfl⟩
      | succ m ih =>
        have hs : traj (m + 1 + 2) = step p (traj (m + 2)) 0 := rfl
        rw [hs]; unfold step; dsimp only; simp [hαg, ih.1, ih.2]
    intro k
    unfold tiltingWedge
    rw [(hpair k).1, (hpair k).2, hgp2, hgn2]
    rcases le_total δ 0 with h | h
    · rw [max_eq_right h, min_eq_left h, max_eq_left (by linarith), min_eq_right (by linarith)]
      ring
    · rw [max_eq_left h, min_eq_right h, max_eq_right (by linarith), min_eq_left (by linarith)]
      ring
  -- Desvio v_k = (z_{k+2}, (b_{k+2} - b₀) - db_inf) obedece exatamente v_{k+1} = M(-μ) v_k
  let v : ℕ → ℝ × ℝ := fun k => (cointError p (traj (k + 2)), (traj (k + 2)).b - p.b₀ - db_inf)
  have hrec : ∀ k, v (k + 1) = transMatrix p (-μ) (v k) := by
    intro k
    have hacc := theorem1a_accounting_invariant p (steadyState p) (singleCycleShock δ)
      (by unfold AccountingInvariant steadyState; ring) (k + 2)
    have hstep : traj (k + 1 + 2) = step p (traj (k + 2)) 0 := rfl
    rcases theorem1c_matrix_dynamics p (traj (k + 2)) hacc heq0 with ⟨r, σ, hz, hb⟩
    have hlam : effLambda p r σ = -μ := by
      unfold effLambda; cases r <;> cases σ <;> simp [h_ατ, h_exo]
    rw [hlam, hT2_const k] at hz hb
    have hcancel : (p.ψ - (p.R - 1)) * db_inf = (p.θ_neg - p.θ_pos) * δ := by
      simp only [db_inf]; field_simp [ne_of_gt hψr_pos]
    apply Prod.ext
    · change cointError p (traj (k + 1 + 2)) = (transMatrix p (-μ) (v k)).1
      rw [hstep, hz]; unfold transMatrix; dsimp only [v]; nlinarith [hcancel]
    · change (traj (k + 1 + 2)).b - p.b₀ - db_inf = (transMatrix p (-μ) (v k)).2
      rw [hstep]; unfold transMatrix; dsimp only [v]; linarith [hb, hcancel]
  rcases linear_matrix_tendsto_zero p (-μ) v hrec hSC with ⟨hz_lim, hb_lim⟩
  constructor
  · rw [← tendsto_add_atTop_iff_nat 2]; exact hz_lim
  · rw [← tendsto_add_atTop_iff_nat 2]
    have := hb_lim.add_const (p.b₀ + db_inf)
    simpa [v, sub_add_add_cancel, add_comm, add_left_comm, add_assoc] using this

/-- Auxiliar compartilhado (Teoremas 5c-ii e 6c): convergência do resíduo `u_k = v_{2k} - v*(k)`
sob ciclos simétricos recorrentes dentro do Corredor. -/
lemma recurrent_cycle_orbit_decomposition (p : FiscalParams) (μ δ : ℝ)
    (hR : 1 < p.R) (heq0 : p.τ₀ - p.g₀ = (p.R - 1) * p.b₀)
    (h_exo : p.α_g_pos = 0 ∧ p.α_g_neg = 0)
    (h_ατ : p.α_τ_pos = -μ ∧ p.α_τ_neg = -μ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hψ_ub : p.ψ ≤ 2 + (p.R - 1))
    (hcorr : CorridorCond p (-μ)) (hδ : 0 < δ) :
    let traj := run p (steadyState p) (recurrentCycleShock δ)
    let slope := (p.θ_neg - p.θ_pos) * δ / (p.ψ - (p.R - 1))
    ∃ (u_star : ℝ × ℝ),
      (∀ k : ℕ, (traj (2 * k)).g_pos = (k : ℝ) * δ ∧ (traj (2 * k)).g_neg = -((k : ℝ) * δ)) ∧
      Tendsto (fun k : ℕ => cointError p (traj (2 * k))) atTop (𝓝 u_star.1) ∧
      Tendsto (fun k : ℕ => (traj (2 * k)).b - p.b₀ - (k : ℝ) * slope) atTop (𝓝 u_star.2) := by
  have hSC : SchurCohnStable p (-μ) :=
    (theorem2b_schur_cohn_corridor p (-μ) hR (by linarith) (by linarith) hψ_ub).1.mpr hcorr
  have hψr_pos : 0 < p.ψ - (p.R - 1) := sub_pos.mpr hcorr.1
  set traj := run p (steadyState p) (recurrentCycleShock δ)
  have hαg : ∀ s, alphaG p s = 0 := fun s => by unfold alphaG; split_ifs <;> simp [h_exo]
  have hατ : ∀ s, alphaTau p s = -μ := fun s => by unfold alphaTau; split_ifs <;> simp [h_ατ]
  set DT := (p.θ_neg - p.θ_pos) * δ
  set slope := DT / (p.ψ - (p.R - 1))
  -- 1. Somas parciais nos instantes pares `2k`
  have hgp_gn : ∀ k : ℕ, (traj (2 * k)).g_pos = (k : ℝ) * δ ∧ (traj (2 * k)).g_neg = -((k : ℝ) * δ) := by
    intro k
    induction k with
    | zero => simp [traj, run, steadyState]
    | succ m ih =>
      have h1 : traj (2 * m + 1) = step p (traj (2 * m)) δ := by
        change step p (traj (2 * m)) (recurrentCycleShock δ (2 * m)) = _
        simp [recurrentCycleShock]
      have h2 : traj (2 * (m + 1)) = step p (traj (2 * m + 1)) (-δ) := by
        change step p (traj (2 * m + 1)) (recurrentCycleShock δ (2 * m + 1)) = _
        have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
        simp [recurrentCycleShock, hodd]
      rw [h2, h1]; unfold step; dsimp only; simp only [hαg, zero_mul, zero_add]
      rw [ih.1, ih.2, max_eq_left (le_of_lt hδ), min_eq_right (le_of_lt hδ),
          max_eq_right (by linarith : -δ ≤ 0), min_eq_left (by linarith : -δ ≤ 0)]
      push_cast; constructor <;> ring
  -- 2. Equação exata de 2 passos para u_k = (z_{2k}, b_{2k} - b0 - k*slope): u_{k+1} = M^2 u_k + h_vec
  let u : ℕ → ℝ × ℝ := fun k => (cointError p (traj (2 * k)), (traj (2 * k)).b - p.b₀ - (k : ℝ) * slope)
  have hstep_gen : ∀ (s : FiscalState) (sh : ℝ), AccountingInvariant p s →
      (step p s sh).b - p.b₀ = (transMatrix p (-μ) (cointError p s, s.b - p.b₀)).2 + tiltingWedge p s ∧
      cointError p (step p s sh) = (transMatrix p (-μ) (cointError p s, s.b - p.b₀)).1 -
        (1 - μ) * p.ψ * tiltingWedge p s - (p.θ_pos * max sh 0 + p.θ_neg * min sh 0) := by
    intro s sh hacc
    have hd := (theorem1b_bridge_identity p s hacc heq0).2
    constructor
    · unfold step transMatrix; dsimp only; rw [hd]; ring
    · unfold cointError targetRev step preAdjError transMatrix; dsimp only
      rw [hατ, hαg]; simp only [zero_mul, zero_add]; rw [hd]; ring
  set M2 : ℝ × ℝ → ℝ × ℝ := fun w => transMatrix p (-μ) (transMatrix p (-μ) w)
  -- Calcular h_const avaliando no passo k = 0 com u_0 = (0, 0)
  have hconst_vec : ∃ h_vec : ℝ × ℝ, ∀ k : ℕ,
      u (k + 1) = ((M2 (u k)).1 + h_vec.1, (M2 (u k)).2 + h_vec.2) := by
    -- h_vec explícito
    set w1_shift := transMatrix p (-μ) (-p.θ_pos * δ, 0)
    set h_vec : ℝ × ℝ :=
      (w1_shift.1 - (1 - μ) * p.ψ * ((1 - p.θ_pos) * δ) + p.θ_neg * δ,
       w1_shift.2 + (1 - p.θ_pos) * δ - slope)
    refine ⟨h_vec, fun k => ?_⟩
    have hacc_e := theorem1a_accounting_invariant p (steadyState p) (recurrentCycleShock δ)
      (by unfold AccountingInvariant steadyState; ring) (2 * k)
    have hacc_o := theorem1a_accounting_invariant p (steadyState p) (recurrentCycleShock δ)
      (by unfold AccountingInvariant steadyState; ring) (2 * k + 1)
    have h1 : traj (2 * k + 1) = step p (traj (2 * k)) δ := by
      change step p (traj (2 * k)) (recurrentCycleShock δ (2 * k)) = _
      simp [recurrentCycleShock]
    have h2 : traj (2 * (k + 1)) = step p (traj (2 * k + 1)) (-δ) := by
      change step p (traj (2 * k + 1)) (recurrentCycleShock δ (2 * k + 1)) = _
      have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
      simp [recurrentCycleShock, hodd]
    have hTe : tiltingWedge p (traj (2 * k)) = (k : ℝ) * DT := by
      unfold tiltingWedge; rw [(hgp_gn k).1, (hgp_gn k).2]; simp [DT]; ring
    have hTo : tiltingWedge p (traj (2 * k + 1)) = (k : ℝ) * DT + (1 - p.θ_pos) * δ := by
      rw [h1]; unfold tiltingWedge step; dsimp only; simp only [hαg, zero_mul, zero_add]
      rw [(hgp_gn k).1, (hgp_gn k).2, max_eq_left (le_of_lt hδ), min_eq_right (le_of_lt hδ)]
      simp [DT]; ring
    rcases hstep_gen (traj (2 * k)) δ hacc_e with ⟨hb_o, hz_o⟩
    rcases hstep_gen (traj (2 * k + 1)) (-δ) hacc_o with ⟨hb_e, hz_e⟩
    rw [← h1, hTe, max_eq_left (le_of_lt hδ), min_eq_right (le_of_lt hδ)] at hb_o hz_o
    rw [← h2, hTo, max_eq_right (by linarith : -δ ≤ 0), min_eq_left (by linarith : -δ ≤ 0)] at hb_e hz_e
    have hcancel : (p.ψ - (p.R - 1)) * slope = DT := by
      simp only [slope]; field_simp [ne_of_gt hψr_pos]
    apply Prod.ext
    · change cointError p (traj (2 * (k + 1))) = (M2 (u k)).1 + h_vec.1
      rw [hz_e]; unfold M2 transMatrix; dsimp only [u, h_vec, w1_shift]
      rw [hz_o, hb_o]; unfold transMatrix; dsimp only
      push_cast; nlinarith [hcancel]
    · change (traj (2 * (k + 1))).b - p.b₀ - ((k + 1 : ℕ) : ℝ) * slope = (M2 (u k)).2 + h_vec.2
      rw [hb_e]; unfold M2 transMatrix; dsimp only [u, h_vec, w1_shift]
      rw [hz_o, hb_o]; unfold transMatrix; dsimp only
      push_cast; nlinarith [hcancel]
  rcases hconst_vec with ⟨h_vec, hu_rec⟩
  -- 3. Ponto fixo u* = (I - M^2)^{-1} h_vec (det(I - M^2) = P(1) * P(-1) > 0)
  -- Calculamos explicitamente as entradas da matriz 2x2 A = I - M^2
  set a11 := 1 - (M2 (1, 0)).1
  set a12 := -(M2 (0, 1)).1
  set a21 := -(M2 (1, 0)).2
  set a22 := 1 - (M2 (0, 1)).2
  have hdetA : a11 * a22 - a12 * a21 = charPoly p (-μ) 1 * charPoly p (-μ) (-1) := by
    simp only [a11, a12, a21, a22, M2, transMatrix, charPoly, matTrace, matDet]; ring
  have hdetA_pos : 0 < a11 * a22 - a12 * a21 := by
    rw [hdetA]; exact mul_pos hSC.2.1 hSC.2.2
  set detA := a11 * a22 - a12 * a21
  set u_star : ℝ × ℝ := ((a22 * h_vec.1 - a12 * h_vec.2) / detA,
                         (-a21 * h_vec.1 + a11 * h_vec.2) / detA)
  have hfix : ((M2 u_star).1 + h_vec.1, (M2 u_star).2 + h_vec.2) = u_star := by
    have hlin : ∀ w : ℝ × ℝ, M2 w =
        ((1 - a11) * w.1 - a12 * w.2, -a21 * w.1 + (1 - a22) * w.2) := by
      intro w; apply Prod.ext <;> simp only [a11, a12, a21, a22, M2, transMatrix] <;> ring
    rw [hlin u_star]
    apply Prod.ext
    · dsimp only [u_star]; field_simp [ne_of_gt hdetA_pos]; simp only [detA]; ring
    · dsimp only [u_star]; field_simp [ne_of_gt hdetA_pos]; simp only [detA]; ring
  -- 4. Definir a sequência linearizada completa `w` com passo 1 = M(-μ): w(2k) = u(k) - u_star
  let w : ℕ → ℝ × ℝ := fun n =>
    if n % 2 = 0 then (u (n / 2) |>.1 - u_star.1, u (n / 2) |>.2 - u_star.2)
    else transMatrix p (-μ) (u (n / 2) |>.1 - u_star.1, u (n / 2) |>.2 - u_star.2)
  have hw_rec : ∀ n, w (n + 1) = transMatrix p (-μ) (w n) := by
    intro n
    by_cases hev : n % 2 = 0
    · have hodd : (n + 1) % 2 ≠ 0 := by omega
      have hdiv : (n + 1) / 2 = n / 2 := by omega
      simp only [w, if_pos hev, if_neg hodd, hdiv]
    · have hev' : (n + 1) % 2 = 0 := by omega
      have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
      simp only [w, if_neg hev, if_pos hev', hdiv]
      have hk := hu_rec (n / 2)
      have hf1 := congrArg Prod.fst hfix
      have hf2 := congrArg Prod.snd hfix
      have hk1 := congrArg Prod.fst hk
      have hk2 := congrArg Prod.snd hk
      apply Prod.ext
      · change (u (n / 2 + 1)).1 - u_star.1 = (M2 ((u (n / 2)).1 - u_star.1, (u (n / 2)).2 - u_star.2)).1
        rw [hk1, ← hf1]; unfold M2 transMatrix; dsimp only; ring
      · change (u (n / 2 + 1)).2 - u_star.2 = (M2 ((u (n / 2)).1 - u_star.1, (u (n / 2)).2 - u_star.2)).2
        rw [hk2, ← hf2]; unfold M2 transMatrix; dsimp only; ring
  rcases linear_matrix_tendsto_zero p (-μ) w hw_rec hSC with ⟨hw1, hw2⟩
  have hsub1 : Tendsto (fun k => (w (2 * k)).1) atTop (𝓝 0) :=
    hw1.comp (tendsto_atTop_mono (fun k => by omega) tendsto_id)
  have hsub2 : Tendsto (fun k => (w (2 * k)).2) atTop (𝓝 0) :=
    hw2.comp (tendsto_atTop_mono (fun k => by omega) tendsto_id)
  have hw_even : ∀ k, w (2 * k) = ((u k).1 - u_star.1, (u k).2 - u_star.2) := by
    intro k; simp [w]
  refine ⟨u_star, hgp_gn, ?_, ?_⟩
  · have := (by simpa [hw_even] using hsub1 : Tendsto (fun k => (u k).1 - u_star.1) atTop (𝓝 0)).add_const u_star.1
    simpa [u] using this
  · have := (by simpa [hw_even] using hsub2 : Tendsto (fun k => (u k).2 - u_star.2) atTop (𝓝 0)).add_const u_star.2
    simpa [u] using this

/-- **Teorema 5c-ii (Ruptura de Teto Finito sob Ciclos Recorrentes):**
Mesmo dentro do Corredor, se `θ⁺ < θ⁻`, a dívida rompe qualquer teto `B_max` em tempo finito. -/
theorem theorem5c_recurrent_ceiling_breach (p : FiscalParams) (μ δ B_max : ℝ)
    (hR : 1 < p.R) (heq0 : p.τ₀ - p.g₀ = (p.R - 1) * p.b₀)
    (h_exo : p.α_g_pos = 0 ∧ p.α_g_neg = 0)
    (h_ατ : p.α_τ_pos = -μ ∧ p.α_τ_neg = -μ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hψ_ub : p.ψ ≤ 2 + (p.R - 1))
    (hcorr : CorridorCond p (-μ)) (hδ : 0 < δ) (hθ_lt : p.θ_pos < p.θ_neg) :
    ∃ T : ℕ, B_max < (run p (steadyState p) (recurrentCycleShock δ) T).b := by
  rcases recurrent_cycle_orbit_decomposition p μ δ hR heq0 h_exo h_ατ hμ0 hμ1 hψ_ub hcorr hδ with
    ⟨u_star, _, _, hb_lim⟩
  set traj := run p (steadyState p) (recurrentCycleShock δ)
  set slope := (p.θ_neg - p.θ_pos) * δ / (p.ψ - (p.R - 1))
  have hslope_pos : 0 < slope := div_pos (mul_pos (sub_pos.mpr hθ_lt) hδ) (sub_pos.mpr hcorr.1)
  have hnear : ∀ᶠ k in atTop, u_star.2 - 1 < (traj (2 * k)).b - p.b₀ - (k : ℝ) * slope :=
    hb_lim.eventually (Ioi_mem_nhds (by linarith))
  rw [eventually_atTop] at hnear
  rcases hnear with ⟨K0, hK0⟩
  obtain ⟨K1, hK1⟩ := exists_nat_gt ((B_max - p.b₀ - u_star.2 + 1) / slope)
  set k := max K0 K1
  refine ⟨2 * k, ?_⟩
  have h1 := hK0 k (le_max_left K0 K1)
  have h2 : (B_max - p.b₀ - u_star.2 + 1) / slope < (k : ℝ) :=
    lt_of_lt_of_le hK1 (Nat.cast_le.mpr (le_max_right K0 K1))
  rw [div_lt_iff₀ hslope_pos] at h2
  linarith

-- ============================================================================
-- 8. TEOREMA 6 — BEM-ESTAR DE BARRO, JENSEN ESTRITO E DECOMPOSIÇÃO ORTOGONAL
-- ============================================================================

/-- Pesos intertemporais normalizados de Barro: `w_k = (R̃ - 1) R̃^{-(k+1)}`. -/
def barroWeight (R : ℝ) (k : ℕ) : ℝ :=
  (R - 1) * R⁻¹ ^ (k + 1)

/-- Custo intertemporal descontado de peso morto. -/
noncomputable def welfareLoss (R : ℝ) (f : ℝ → ℝ) (τ : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, barroWeight R k * f (τ (k + 1))

/-- Função quadrática canônica de peso morto de Barro (1979) e Ghosh (1995). -/
def quadLoss (τ : ℝ) : ℝ := (1 / 2) * τ ^ 2

lemma barroWeight_pos {R : ℝ} (hR : 1 < R) (k : ℕ) : 0 < barroWeight R k := by
  unfold barroWeight
  exact mul_pos (by linarith) (pow_pos (inv_pos.mpr (by linarith)) (k + 1))

lemma barroWeight_tsum_one {R : ℝ} (hR : 1 < R) :
    HasSum (barroWeight R) 1 := by
  have hR_pos : 0 < R := by linarith
  have hinv_nn : 0 ≤ R⁻¹ := le_of_lt (inv_pos.mpr hR_pos)
  have hinv_lt : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  have hgeom := hasSum_geometric_of_lt_one hinv_nn hinv_lt
  have hmul := hgeom.mul_left ((R - 1) * R⁻¹)
  have heq : (fun k : ℕ => (R - 1) * R⁻¹ * R⁻¹ ^ k) = barroWeight R := by
    ext k; unfold barroWeight; rw [pow_succ']; ring
  rw [heq] at hmul
  have hval : (R - 1) * R⁻¹ * (1 - R⁻¹)⁻¹ = 1 := by
    have h1 : 1 - R⁻¹ = (R - 1) * R⁻¹ := by field_simp [ne_of_gt hR_pos]
    rw [h1]; exact mul_inv_cancel₀ (ne_of_gt (mul_pos (by linarith) (inv_pos.mpr hR_pos)))
  simpa [hval] using hmul

/-- **Teorema 6a (Lema de Jensen Intertemporal Estrito via Hiperplano Suporte):**
Para qualquer `f` com suporte estrito em `τ_Barro`, toda trajetória solvente paga
peso morto `≥ f(τ_Barro)`, estritamente maior se `∃ k₀, τ(k₀ + 1) ≠ τ_Barro`. -/
theorem theorem6a_jensen_intertemporal_strict (R : ℝ) (f : ℝ → ℝ) (τ : ℕ → ℝ)
    (τ_barro m : ℝ) (hR : 1 < R)
    (hsupport : ∀ x : ℝ, f τ_barro + m * (x - τ_barro) ≤ f x)
    (hstrict : ∀ x : ℝ, x ≠ τ_barro → f τ_barro + m * (x - τ_barro) < f x)
    (hsum_τ : HasSum (fun k => barroWeight R k * τ (k + 1)) τ_barro)
    (hsum_f : Summable (fun k => barroWeight R k * f (τ (k + 1)))) :
    f τ_barro ≤ welfareLoss R f τ ∧
    ((∃ k₀ : ℕ, τ (k₀ + 1) ≠ τ_barro) → f τ_barro < welfareLoss R f τ) := by
  have hw := barroWeight_tsum_one hR
  have hlin_sum : HasSum (fun k => barroWeight R k * (f τ_barro + m * (τ (k + 1) - τ_barro))) (f τ_barro) := by
    have h1 : HasSum (fun k => barroWeight R k * f τ_barro) (f τ_barro) := by
      simpa using hw.mul_right (f τ_barro)
    have h2 : HasSum (fun k => m * (barroWeight R k * τ (k + 1) - barroWeight R k * τ_barro)) 0 := by
      have hdiff := hsum_τ.sub (by simpa using hw.mul_right τ_barro)
      simpa using hdiff.mul_left m
    have hadd := h1.add h2
    have heq : (fun k => barroWeight R k * f τ_barro +
        m * (barroWeight R k * τ (k + 1) - barroWeight R k * τ_barro)) =
        (fun k => barroWeight R k * (f τ_barro + m * (τ (k + 1) - τ_barro))) := by
      ext k; ring
    simpa [heq] using hadd
  have hle_pt : ∀ k, barroWeight R k * (f τ_barro + m * (τ (k + 1) - τ_barro)) ≤
                     barroWeight R k * f (τ (k + 1)) := fun k =>
    mul_le_mul_of_nonneg_left (hsupport (τ (k + 1))) (le_of_lt (barroWeight_pos hR k))
  constructor
  · rw [← hlin_sum.tsum_eq]
    exact hlin_sum.summable.tsum_le_tsum hle_pt hsum_f
  · rintro ⟨k₀, hne⟩
    rw [← hlin_sum.tsum_eq]
    exact hlin_sum.summable.tsum_lt_tsum (i := k₀) hle_pt
      (mul_lt_mul_of_pos_left (hstrict _ hne) (barroWeight_pos hR k₀)) hsum_f

/-- Constrói a versão simetrizada dos parâmetros com `θ⁺ = θ⁻ = (θ⁺ + θ⁻) / 2`. -/
def symmetrizeParams (p : FiscalParams) : FiscalParams :=
  { p with θ_pos := (p.θ_pos + p.θ_neg) / 2, θ_neg := (p.θ_pos + p.θ_neg) / 2 }

/-- **Teorema 6b-i (Decomposição Exata Par/Ímpar sobre o Par Espelho `s ∈ {+δ, -δ}`):**
Para todo `t ≥ 1`, `τ_t(θ⁺, θ⁻; ±δ) = τ_t^sym(θ̄; ±δ) + e_t(Δ_θ)` com
`τ_t^sym(θ̄; +δ) + τ_t^sym(θ̄; -δ) = 2 τ₀` e `e_2 = -μ ((θ⁻ - θ⁺)/2) δ`. -/
theorem theorem6b_odd_even_decomposition (p : FiscalParams) (μ δ : ℝ)
    (heq0 : p.τ₀ - p.g₀ = (p.R - 1) * p.b₀)
    (h_exo : p.α_g_pos = 0 ∧ p.α_g_neg = 0)
    (h_ατ : p.α_τ_pos = -μ ∧ p.α_τ_neg = -μ) (hδ : 0 < δ) :
    let ps := symmetrizeParams p
    let τp := fun t => (run p (steadyState p) (singleCycleShock δ) t).τ
    let τm := fun t => (run p (steadyState p) (singleCycleShock (-δ)) t).τ
    let τsp := fun t => (run ps (steadyState ps) (singleCycleShock δ) t).τ
    let τsm := fun t => (run ps (steadyState ps) (singleCycleShock (-δ)) t).τ
    ∃ e : ℕ → ℝ,
      (∀ t : ℕ, 1 ≤ t →
        τp t = τsp t + e t ∧
        τm t = τsm t + e t ∧
        τsp t + τsm t = 2 * p.τ₀) ∧
      e 1 = 0 ∧
      e 2 = -μ * ((p.θ_neg - p.θ_pos) / 2) * δ := by
  set ps := symmetrizeParams p
  set traj_p  := run p  (steadyState p)  (singleCycleShock δ)
  set traj_m  := run p  (steadyState p)  (singleCycleShock (-δ))
  set traj_sp := run ps (steadyState ps) (singleCycleShock δ)
  set traj_sm := run ps (steadyState ps) (singleCycleShock (-δ))
  have hαg : ∀ q : FiscalParams, q.α_g_pos = 0 ∧ q.α_g_neg = 0 → ∀ s, alphaG q s = 0 :=
    fun q hq s => by unfold alphaG; split_ifs <;> simp [hq]
  have hατ : ∀ q : FiscalParams, q.α_τ_pos = -μ ∧ q.α_τ_neg = -μ → ∀ s, alphaTau q s = -μ :=
    fun q hq s => by unfold alphaTau; split_ifs <;> simp [hq]
  -- Evolução linear exata de (z, db, τ) para qualquer parâmetro com α_g = 0 e α_τ = -μ
  have hstep_lin : ∀ (q : FiscalParams) (s : FiscalState) (sh : ℝ),
      q.τ₀ - q.g₀ = (q.R - 1) * q.b₀ →
      q.α_g_pos = 0 ∧ q.α_g_neg = 0 →
      q.α_τ_pos = -μ ∧ q.α_τ_neg = -μ →
      AccountingInvariant q s →
      (step q s sh).b - q.b₀ = -cointError q s + (q.R - q.ψ) * (s.b - q.b₀) + tiltingWedge q s ∧
      cointError q (step q s sh) =
        (1 - μ) * ((1 + q.ψ) * cointError q s + q.ψ * (q.ψ - (q.R - 1)) * (s.b - q.b₀) -
        q.ψ * tiltingWedge q s) - (q.θ_pos * max sh 0 + q.θ_neg * min sh 0) ∧
      (step q s sh).τ = s.τ - μ * ((1 + q.ψ) * cointError q s +
        q.ψ * (q.ψ - (q.R - 1)) * (s.b - q.b₀) - q.ψ * tiltingWedge q s) := by
    intro q s sh hq0 hq_g hq_τ hacc
    have hd := (theorem1b_bridge_identity q s hacc hq0).2
    have hzt : preAdjError q s =
        (1 + q.ψ) * cointError q s + q.ψ * (q.ψ - (q.R - 1)) * (s.b - q.b₀) - q.ψ * tiltingWedge q s := by
      unfold preAdjError; rw [hd]; ring
    refine ⟨?_, ?_, ?_⟩
    · unfold step; dsimp only; rw [hd]; ring
    · unfold cointError targetRev step; dsimp only
      rw [hατ q hq_τ, hαg q hq_g]; simp only [zero_mul, zero_add]
      have : s.τ - (q.τ₀ + q.ψ * (s.b - fiscalDiseq q s - q.b₀) + q.θ_pos * s.g_pos + q.θ_neg * s.g_neg) =
          preAdjError q s := by unfold preAdjError cointError targetRev; ring
      linarith [hzt]
    · unfold step; dsimp only; rw [hατ q hq_τ, hzt]; ring
  -- Somas parciais e cunhas para todos os 4 caminhos em t ≥ 1
  have hgp_gn_single : ∀ (q : FiscalParams) (s_sh : ℝ),
      q.α_g_pos = 0 ∧ q.α_g_neg = 0 →
      (∀ t : ℕ, 2 ≤ t →
        (run q (steadyState q) (singleCycleShock s_sh) t).g_pos = max s_sh 0 + max (-s_sh) 0 ∧
        (run q (steadyState q) (singleCycleShock s_sh) t).g_neg = min s_sh 0 + min (-s_sh) 0) := by
    intro q s_sh hq_g t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    induction k with
    | zero =>
      change (step q (step q (steadyState q) s_sh) (-s_sh)).g_pos = _ ∧ _
      unfold step steadyState; dsimp only; simp [hαg q hq_g]
    | succ m ih =>
      have hs : run q (steadyState q) (singleCycleShock s_sh) (m + 1 + 2) =
                step q (run q (steadyState q) (singleCycleShock s_sh) (m + 2)) 0 := rfl
      rw [hs]; unfold step; dsimp only; simp [hαg q hq_g, ih.1, ih.2]
  -- Valores exatos em t = 1
  have h1_p : cointError p (traj_p 1) = -p.θ_pos * δ ∧ (traj_p 1).b - p.b₀ = 0 ∧
      (traj_p 1).τ = p.τ₀ ∧ tiltingWedge p (traj_p 1) = (1 - p.θ_pos) * δ := by
    have h0 : AccountingInvariant p (steadyState p) := by unfold AccountingInvariant steadyState; ring
    have hd0 : fiscalDiseq p (steadyState p) = 0 := by unfold fiscalDiseq steadyState; linarith
    have hz0 : cointError p (steadyState p) = 0 := by unfold cointError targetRev steadyState; ring
    have hT0 : tiltingWedge p (steadyState p) = 0 := by unfold tiltingWedge steadyState; ring
    rcases hstep_lin p (steadyState p) δ heq0 h_exo h_ατ h0 with ⟨hb, hz, hτ⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · change cointError p (step p (steadyState p) δ) = _
      rw [hz, hz0, hT0, max_eq_left (le_of_lt hδ), min_eq_right (le_of_lt hδ)]; simp [steadyState]
    · change (step p (steadyState p) δ).b - p.b₀ = _
      rw [hb, hz0, hT0]; simp [steadyState]
    · change (step p (steadyState p) δ).τ = _
      rw [hτ, hz0, hT0]; simp [steadyState]
    · change tiltingWedge p (step p (steadyState p) δ) = _
      unfold tiltingWedge step steadyState; dsimp only; simp only [hαg p h_exo, zero_mul, zero_add]
      rw [max_eq_left (le_of_lt hδ), min_eq_right (le_of_lt hδ)]; ring
  have h1_m : cointError p (traj_m 1) = p.θ_neg * δ ∧ (traj_m 1).b - p.b₀ = 0 ∧
      (traj_m 1).τ = p.τ₀ ∧ tiltingWedge p (traj_m 1) = -(1 - p.θ_neg) * δ := by
    have h0 : AccountingInvariant p (steadyState p) := by unfold AccountingInvariant steadyState; ring
    have hz0 : cointError p (steadyState p) = 0 := by unfold cointError targetRev steadyState; ring
    have hT0 : tiltingWedge p (steadyState p) = 0 := by unfold tiltingWedge steadyState; ring
    rcases hstep_lin p (steadyState p) (-δ) heq0 h_exo h_ατ h0 with ⟨hb, hz, hτ⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · change cointError p (step p (steadyState p) (-δ)) = _
      rw [hz, hz0, hT0, max_eq_right (by linarith : -δ ≤ 0), min_eq_left (by linarith : -δ ≤ 0)]
      simp [steadyState]
    · change (step p (steadyState p) (-δ)).b - p.b₀ = _
      rw [hb, hz0, hT0]; simp [steadyState]
    · change (step p (steadyState p) (-δ)).τ = _
      rw [hτ, hz0, hT0]; simp [steadyState]
    · change tiltingWedge p (step p (steadyState p) (-δ)) = _
      unfold tiltingWedge step steadyState; dsimp only; simp only [hαg p h_exo, zero_mul, zero_add]
      rw [max_eq_right (by linarith : -δ ≤ 0), min_eq_left (by linarith : -δ ≤ 0)]; ring
  have h1_sp : cointError ps (traj_sp 1) = -((p.θ_pos + p.θ_neg) / 2) * δ ∧ (traj_sp 1).b - p.b₀ = 0 ∧
      (traj_sp 1).τ = p.τ₀ ∧ tiltingWedge ps (traj_sp 1) = (1 - (p.θ_pos + p.θ_neg) / 2) * δ := by
    have h0 : AccountingInvariant ps (steadyState ps) := by unfold AccountingInvariant steadyState; ring
    have hz0 : cointError ps (steadyState ps) = 0 := by unfold cointError targetRev steadyState; ring
    have hT0 : tiltingWedge ps (steadyState ps) = 0 := by unfold tiltingWedge steadyState; ring
    rcases hstep_lin ps (steadyState ps) δ heq0 h_exo h_ατ h0 with ⟨hb, hz, hτ⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · change cointError ps (step ps (steadyState ps) δ) = _
      rw [hz, hz0, hT0, max_eq_left (le_of_lt hδ), min_eq_right (le_of_lt hδ)]
      simp [steadyState, ps, symmetrizeParams]
    · change (step ps (steadyState ps) δ).b - p.b₀ = _
      simpa [ps, symmetrizeParams, steadyState, hz0, hT0] using hb
    · change (step ps (steadyState ps) δ).τ = _
      simpa [ps, symmetrizeParams, steadyState, hz0, hT0] using hτ
    · change tiltingWedge ps (step ps (steadyState ps) δ) = _
      unfold tiltingWedge step steadyState; dsimp only; simp only [hαg ps h_exo, zero_mul, zero_add]
      rw [max_eq_left (le_of_lt hδ), min_eq_right (le_of_lt hδ)]
      simp [ps, symmetrizeParams]
  have h1_sm : cointError ps (traj_sm 1) = ((p.θ_pos + p.θ_neg) / 2) * δ ∧ (traj_sm 1).b - p.b₀ = 0 ∧
      (traj_sm 1).τ = p.τ₀ ∧ tiltingWedge ps (traj_sm 1) = -(1 - (p.θ_pos + p.θ_neg) / 2) * δ := by
    have h0 : AccountingInvariant ps (steadyState ps) := by unfold AccountingInvariant steadyState; ring
    have hz0 : cointError ps (steadyState ps) = 0 := by unfold cointError targetRev steadyState; ring
    have hT0 : tiltingWedge ps (steadyState ps) = 0 := by unfold tiltingWedge steadyState; ring
    rcases hstep_lin ps (steadyState ps) (-δ) heq0 h_exo h_ατ h0 with ⟨hb, hz, hτ⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · change cointError ps (step ps (steadyState ps) (-δ)) = _
      rw [hz, hz0, hT0, max_eq_right (by linarith : -δ ≤ 0), min_eq_left (by linarith : -δ ≤ 0)]
      simp [steadyState, ps, symmetrizeParams]
    · change (step ps (steadyState ps) (-δ)).b - p.b₀ = _
      simpa [ps, symmetrizeParams, steadyState, hz0, hT0] using hb
    · change (step ps (steadyState ps) (-δ)).τ = _
      simpa [ps, symmetrizeParams, steadyState, hz0, hT0] using hτ
    · change tiltingWedge ps (step ps (steadyState ps) (-δ)) = _
      unfold tiltingWedge step steadyState; dsimp only; simp only [hαg ps h_exo, zero_mul, zero_add]
      rw [max_eq_right (by linarith : -δ ≤ 0), min_eq_left (by linarith : -δ ≤ 0)]
      simp [ps, symmetrizeParams]
  -- Indução unificada para todo t ≥ 1: paridade exata de (z, db, τ)
  have hparity : ∀ k : ℕ,
      let t := k + 1
      cointError p (traj_p t) - cointError ps (traj_sp t) = cointError p (traj_m t) - cointError ps (traj_sm t) ∧
      ((traj_p t).b - p.b₀) - ((traj_sp t).b - p.b₀) = ((traj_m t).b - p.b₀) - ((traj_sm t).b - p.b₀) ∧
      (traj_p t).τ - (traj_sp t).τ = (traj_m t).τ - (traj_sm t).τ ∧
      cointError ps (traj_sp t) + cointError ps (traj_sm t) = 0 ∧
      ((traj_sp t).b - p.b₀) + ((traj_sm t).b - p.b₀) = 0 ∧
      (traj_sp t).τ + (traj_sm t).τ = 2 * p.τ₀ := by
    intro k
    induction k with
    | zero =>
      refine ⟨by linarith [h1_p.1, h1_m.1, h1_sp.1, h1_sm.1],
              by linarith [h1_p.2.1, h1_m.2.1, h1_sp.2.1, h1_sm.2.1],
              by linarith [h1_p.2.2.1, h1_m.2.2.1, h1_sp.2.2.1, h1_sm.2.2.1],
              by linarith [h1_sp.1, h1_sm.1],
              by linarith [h1_sp.2.1, h1_sm.2.1],
              by linarith [h1_sp.2.2.1, h1_sm.2.2.1]⟩
    | succ m ih =>
      rcases ih with ⟨ihz_e, ihb_e, ihτ_e, ihz_o, ihb_o, ihτ_o⟩
      have hacc_p := theorem1a_accounting_invariant p (steadyState p) (singleCycleShock δ)
        (by unfold AccountingInvariant steadyState; ring) (m + 1)
      have hacc_m := theorem1a_accounting_invariant p (steadyState p) (singleCycleShock (-δ))
        (by unfold AccountingInvariant steadyState; ring) (m + 1)
      have hacc_sp := theorem1a_accounting_invariant ps (steadyState ps) (singleCycleShock δ)
        (by unfold AccountingInvariant steadyState; ring) (m + 1)
      have hacc_sm := theorem1a_accounting_invariant ps (steadyState ps) (singleCycleShock (-δ))
        (by unfold AccountingInvariant steadyState; ring) (m + 1)
      have hTp_eq : tiltingWedge p (traj_p (m + 1)) - tiltingWedge ps (traj_sp (m + 1)) =
                    tiltingWedge p (traj_m (m + 1)) - tiltingWedge ps (traj_sm (m + 1)) ∧
                    tiltingWedge ps (traj_sp (m + 1)) + tiltingWedge ps (traj_sm (m + 1)) = 0 := by
        cases m with
        | zero =>
          exact ⟨by linarith [h1_p.2.2.2, h1_m.2.2.2, h1_sp.2.2.2, h1_sm.2.2.2],
                 by linarith [h1_sp.2.2.2, h1_sm.2.2.2]⟩
        | succ r =>
          have hge2 : 2 ≤ r + 2 := by omega
          rcases hgp_gn_single p δ h_exo (r + 2) hge2 with ⟨gp1, gn1⟩
          rcases hgp_gn_single p (-δ) h_exo (r + 2) hge2 with ⟨gp2, gn2⟩
          rcases hgp_gn_single ps δ h_exo (r + 2) hge2 with ⟨gp3, gn3⟩
          rcases hgp_gn_single ps (-δ) h_exo (r + 2) hge2 with ⟨gp4, gn4⟩
          have hm1 : max δ 0 + max (-δ) 0 = δ := by rw [max_eq_left (le_of_lt hδ), max_eq_right (by linarith)]; ring
          have hm2 : min δ 0 + min (-δ) 0 = -δ := by rw [min_eq_right (le_of_lt hδ), min_eq_left (by linarith)]; ring
          have hm3 : max (-δ) 0 + max (-(-δ)) 0 = δ := by rw [neg_neg, max_eq_right (by linarith), max_eq_left (le_of_lt hδ)]; ring
          have hm4 : min (-δ) 0 + min (-(-δ)) 0 = -δ := by rw [neg_neg, min_eq_left (by linarith), min_eq_right (le_of_lt hδ)]; ring
          unfold tiltingWedge
          rw [gp1, gn1, gp2, gn2, gp3, gn3, gp4, gn4, hm1, hm2, hm3, hm4]
          simp only [ps, symmetrizeParams]
          constructor <;> ring
      rcases hTp_eq with ⟨hTe, hTo⟩
      rcases hstep_lin p (traj_p (m + 1)) (singleCycleShock δ (m + 1)) heq0 h_exo h_ατ hacc_p with ⟨hb1, hz1, hτ1⟩
      rcases hstep_lin p (traj_m (m + 1)) (singleCycleShock (-δ) (m + 1)) heq0 h_exo h_ατ hacc_m with ⟨hb2, hz2, hτ2⟩
      rcases hstep_lin ps (traj_sp (m + 1)) (singleCycleShock δ (m + 1)) heq0 h_exo h_ατ hacc_sp with ⟨hb3, hz3, hτ3⟩
      rcases hstep_lin ps (traj_sm (m + 1)) (singleCycleShock (-δ) (m + 1)) heq0 h_exo h_ατ hacc_sm with ⟨hb4, hz4, hτ4⟩
      have hsh_eq :
          (p.θ_pos * max (singleCycleShock δ (m + 1)) 0 + p.θ_neg * min (singleCycleShock δ (m + 1)) 0) -
          (ps.θ_pos * max (singleCycleShock δ (m + 1)) 0 + ps.θ_neg * min (singleCycleShock δ (m + 1)) 0) =
          (p.θ_pos * max (singleCycleShock (-δ) (m + 1)) 0 + p.θ_neg * min (singleCycleShock (-δ) (m + 1)) 0) -
          (ps.θ_pos * max (singleCycleShock (-δ) (m + 1)) 0 + ps.θ_neg * min (singleCycleShock (-δ) (m + 1)) 0) ∧
          (ps.θ_pos * max (singleCycleShock δ (m + 1)) 0 + ps.θ_neg * min (singleCycleShock δ (m + 1)) 0) +
          (ps.θ_pos * max (singleCycleShock (-δ) (m + 1)) 0 + ps.θ_neg * min (singleCycleShock (-δ) (m + 1)) 0) = 0 := by
        cases m with
        | zero =>
          simp only [singleCycleShock, neg_neg, ps, symmetrizeParams]
          rw [max_eq_right (by linarith : -δ ≤ 0), min_eq_left (by linarith : -δ ≤ 0),
              max_eq_left (le_of_lt hδ), min_eq_right (le_of_lt hδ)]
          constructor <;> ring
        | succ _ =>
          simp [singleCycleShock]
      rcases hsh_eq with ⟨hsh_e, hsh_o⟩
      simp only [ps, symmetrizeParams] at hb3 hb4 hz3 hz4 hτ3 hτ4
      change cointError p (step p (traj_p (m + 1)) _) - cointError ps (step ps (traj_sp (m + 1)) _) = _ ∧ _
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hz1, hz2, hz3, hz4]; linarith
      · rw [hb1, hb2, hb3, hb4]; linarith
      · rw [hτ1, hτ2, hτ3, hτ4]; linarith
      · rw [hz3, hz4]; linarith
      · rw [hb3, hb4]; linarith
      · rw [hτ3, hτ4]; linarith
  -- Construir e(t) = τ_p(t) - τ_sp(t) e avaliar e(1) e e(2)
  refine ⟨fun t => (traj_p t).τ - (traj_sp t).τ, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rcases hparity k with ⟨_, _, hτe, _, _, hτo⟩
    exact ⟨by ring, by linarith, hτo⟩
  · linarith [h1_p.2.2.1, h1_sp.2.2.1]
  · have hacc_p1 := theorem1a_accounting_invariant p (steadyState p) (singleCycleShock δ)
      (by unfold AccountingInvariant steadyState; ring) 1
    have hacc_sp1 := theorem1a_accounting_invariant ps (steadyState ps) (singleCycleShock δ)
      (by unfold AccountingInvariant steadyState; ring) 1
    have hτ2_p := (hstep_lin p (traj_p 1) (-δ) heq0 h_exo h_ατ hacc_p1).2.2
    have hτ2_sp := (hstep_lin ps (traj_sp 1) (-δ) heq0 h_exo h_ατ hacc_sp1).2.2
    change (step p (traj_p 1) (-δ)).τ - (step ps (traj_sp 1) (-δ)).τ = _
    rw [hτ2_p, hτ2_sp, h1_p.1, h1_p.2.1, h1_p.2.2.1, h1_p.2.2.2,
        h1_sp.1, h1_sp.2.1, h1_sp.2.2.1, h1_sp.2.2.2]
    simp only [ps, symmetrizeParams]
    ring

/-- **Teorema 6b-ii (Dominância Ex Ante da Regra Simétrica via Lei do Paralelogramo):**
Elimina o paradoxo do choque único com cota inferior fechada estritamente positiva. -/
theorem theorem6b_ex_ante_symmetry_dominance (p : FiscalParams) (μ δ : ℝ)
    (hR : 1 < p.R) (heq0 : p.τ₀ - p.g₀ = (p.R - 1) * p.b₀)
    (h_exo : p.α_g_pos = 0 ∧ p.α_g_neg = 0)
    (h_ατ : p.α_τ_pos = -μ ∧ p.α_τ_neg = -μ)
    (hμ0 : 0 < μ) (hδ : 0 < δ) (hθ_ne : p.θ_pos ≠ p.θ_neg)
    (hs_p : Summable (fun k => barroWeight p.R k * quadLoss ((run p (steadyState p) (singleCycleShock δ) (k + 1)).τ)))
    (hs_m : Summable (fun k => barroWeight p.R k * quadLoss ((run p (steadyState p) (singleCycleShock (-δ)) (k + 1)).τ)))
    (hs_sp : Summable (fun k => barroWeight p.R k * quadLoss ((run (symmetrizeParams p) (steadyState (symmetrizeParams p)) (singleCycleShock δ) (k + 1)).τ)))
    (hs_sm : Summable (fun k => barroWeight p.R k * quadLoss ((run (symmetrizeParams p) (steadyState (symmetrizeParams p)) (singleCycleShock (-δ)) (k + 1)).τ)))
    (hibc_diff : HasSum (fun k => barroWeight p.R k *
      ((run p (steadyState p) (singleCycleShock δ) (k + 1)).τ -
       (run (symmetrizeParams p) (steadyState (symmetrizeParams p)) (singleCycleShock δ) (k + 1)).τ)) 0) :
    let ps := symmetrizeParams p
    let W_tilt := (welfareLoss p.R quadLoss (fun t => (run p (steadyState p) (singleCycleShock δ) t).τ) +
                   welfareLoss p.R quadLoss (fun t => (run p (steadyState p) (singleCycleShock (-δ)) t).τ)) / 2
    let W_sym  := (welfareLoss p.R quadLoss (fun t => (run ps (steadyState ps) (singleCycleShock δ) t).τ) +
                   welfareLoss p.R quadLoss (fun t => (run ps (steadyState ps) (singleCycleShock (-δ)) t).τ)) / 2
    let lb := (p.R - 1) * μ ^ 2 * (p.θ_neg - p.θ_pos) ^ 2 * δ ^ 2 / (8 * p.R ^ 2)
    0 < lb ∧ lb ≤ W_tilt - W_sym := by
  rcases theorem6b_odd_even_decomposition p μ δ heq0 h_exo h_ατ hδ with ⟨e, hdecomp, _, he2⟩
  set ps := symmetrizeParams p
  let τp  := fun t => (run p  (steadyState p)  (singleCycleShock δ) t).τ
  let τm  := fun t => (run p  (steadyState p)  (singleCycleShock (-δ)) t).τ
  let τsp := fun t => (run ps (steadyState ps) (singleCycleShock δ) t).τ
  let τsm := fun t => (run ps (steadyState ps) (singleCycleShock (-δ)) t).τ
  have he_eq : ∀ k : ℕ, e (k + 1) = τp (k + 1) - τsp (k + 1) := by
    intro k; linarith [(hdecomp (k + 1) (by omega)).1]
  have hpara : ∀ k : ℕ,
      (barroWeight p.R k * quadLoss (τp (k + 1)) + barroWeight p.R k * quadLoss (τm (k + 1))) / 2 -
      (barroWeight p.R k * quadLoss (τsp (k + 1)) + barroWeight p.R k * quadLoss (τsm (k + 1))) / 2 =
      barroWeight p.R k * ((1 / 2) * e (k + 1) ^ 2) + p.τ₀ * (barroWeight p.R k * e (k + 1)) := by
    intro k
    rcases hdecomp (k + 1) (by omega) with ⟨hp, hm, hsym⟩
    unfold quadLoss
    rw [hp, hm]
    have hsm : τsm (k + 1) = 2 * p.τ₀ - τsp (k + 1) := by linarith
    rw [hsm]; ring
  have hsum_lin : HasSum (fun k => p.τ₀ * (barroWeight p.R k * e (k + 1))) 0 := by
    have h0 : HasSum (fun k => barroWeight p.R k * e (k + 1)) 0 := by
      simpa [he_eq] using hibc_diff
    simpa using h0.mul_left p.τ₀
  have hsum_lhs : Summable (fun k =>
      (barroWeight p.R k * quadLoss (τp (k + 1)) + barroWeight p.R k * quadLoss (τm (k + 1))) / 2 -
      (barroWeight p.R k * quadLoss (τsp (k + 1)) + barroWeight p.R k * quadLoss (τsm (k + 1))) / 2) :=
    ((hs_p.add hs_m).div_const 2).sub ((hs_sp.add hs_sm).div_const 2)
  have hsum_quad : Summable (fun k => barroWeight p.R k * ((1 / 2) * e (k + 1) ^ 2)) := by
    have h := hsum_lhs.sub hsum_lin.summable
    have heq_f : (fun k =>
        ((barroWeight p.R k * quadLoss (τp (k + 1)) + barroWeight p.R k * quadLoss (τm (k + 1))) / 2 -
         (barroWeight p.R k * quadLoss (τsp (k + 1)) + barroWeight p.R k * quadLoss (τsm (k + 1))) / 2) -
        p.τ₀ * (barroWeight p.R k * e (k + 1))) =
        (fun k => barroWeight p.R k * ((1 / 2) * e (k + 1) ^ 2)) := by
      ext k; rw [hpara k]; ring
    rwa [heq_f] at h
  have hW_diff :
      (welfareLoss p.R quadLoss τp + welfareLoss p.R quadLoss τm) / 2 -
      (welfareLoss p.R quadLoss τsp + welfareLoss p.R quadLoss τsm) / 2 =
      ∑' k : ℕ, barroWeight p.R k * ((1 / 2) * e (k + 1) ^ 2) := by
    unfold welfareLoss
    rw [← hs_p.tsum_add hs_m, ← hs_sp.tsum_add hs_sm, ← tsum_div_const, ← tsum_div_const,
        ← ((hs_p.add hs_m).div_const 2).tsum_sub ((hs_sp.add hs_sm).div_const 2)]
    simp_rw [hpara]
    rw [hsum_quad.tsum_add hsum_lin.summable, hsum_lin.tsum_eq, add_zero]
  have hterm1 : barroWeight p.R 1 * ((1 / 2) * e 2 ^ 2) =
      (p.R - 1) * μ ^ 2 * (p.θ_neg - p.θ_pos) ^ 2 * δ ^ 2 / (8 * p.R ^ 2) := by
    unfold barroWeight; rw [he2]
    field_simp [ne_of_gt (show 0 < p.R by linarith)]
    ring
  have hlb_pos : 0 < (p.R - 1) * μ ^ 2 * (p.θ_neg - p.θ_pos) ^ 2 * δ ^ 2 / (8 * p.R ^ 2) := by
    have hdiff_ne : p.θ_neg - p.θ_pos ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ_ne)
    have h1 : 0 < (p.θ_neg - p.θ_pos) ^ 2 := sq_pos_of_ne_zero hdiff_ne
    have h2 : 0 < p.R - 1 := by linarith
    have h3 : 0 < μ ^ 2 := sq_pos_of_pos hμ0
    have h4 : 0 < δ ^ 2 := sq_pos_of_pos hδ
    have h5 : 0 < 8 * p.R ^ 2 := by positivity
    exact div_pos (mul_pos (mul_pos (mul_pos h2 h3) h1) h4) h5
  refine ⟨hlb_pos, ?_⟩
  change _ ≤ (welfareLoss p.R quadLoss τp + welfareLoss p.R quadLoss τm) / 2 -
             (welfareLoss p.R quadLoss τsp + welfareLoss p.R quadLoss τsm) / 2
  rw [hW_diff, ← hterm1]
  exact hsum_quad.le_tsum 1 (fun k _ => mul_nonneg (le_of_lt (barroWeight_pos hR k)) (by positivity))

/-- **Teorema 6c (Ciclos Recorrentes — Divergência Intergeracional de Bem-Estar):**
Sob ciclos recorrentes `( +δ, -δ )` dentro do Corredor, o custo quadrático por período
é uniformemente limitado sob regra simétrica e diverge sem teto sob `θ⁺ < θ⁻`. -/
theorem theorem6c_recurrent_welfare_divergence (p : FiscalParams) (μ δ : ℝ)
    (hR : 1 < p.R) (heq0 : p.τ₀ - p.g₀ = (p.R - 1) * p.b₀)
    (h_exo : p.α_g_pos = 0 ∧ p.α_g_neg = 0)
    (h_ατ : p.α_τ_pos = -μ ∧ p.α_τ_neg = -μ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hψ_ub : p.ψ ≤ 2 + (p.R - 1))
    (hcorr : CorridorCond p (-μ)) (hδ : 0 < δ) (hθ_lt : p.θ_pos < p.θ_neg) :
    let ps := symmetrizeParams p
    let traj_sym  := run ps (steadyState ps) (recurrentCycleShock δ)
    let traj_tilt := run p  (steadyState p)  (recurrentCycleShock δ)
    (∃ C_sym : ℝ, ∀ k : ℕ, quadLoss (traj_sym (2 * k)).τ ≤ C_sym) ∧
    (∀ M : ℝ, ∃ T : ℕ, M < quadLoss (traj_tilt T).τ) := by
  set ps := symmetrizeParams p
  set traj_sym  := run ps (steadyState ps) (recurrentCycleShock δ)
  set traj_tilt := run p  (steadyState p)  (recurrentCycleShock δ)
  have hψr_pos : 0 < p.ψ - (p.R - 1) := sub_pos.mpr hcorr.1
  have hR_pos : 0 < p.R := by linarith
  have hψ_pos : 0 < p.ψ := by linarith
  constructor
  · -- Parte 1: sob regra simétrica (θ⁺ = θ⁻), τ_{2k} converge e portanto é limitada
    rcases recurrent_cycle_orbit_decomposition ps μ δ hR heq0 h_exo h_ατ hμ0 hμ1 hψ_ub hcorr hδ with
      ⟨u_s, hgp_s, hz_s, hb_s⟩
    have hτ_eq : ∀ k : ℕ, (traj_sym (2 * k)).τ =
        p.τ₀ + cointError ps (traj_sym (2 * k)) + p.ψ * ((traj_sym (2 * k)).b - p.b₀) := by
      intro k
      have h1 := (hgp_s k).1
      have h2 := (hgp_s k).2
      unfold cointError targetRev; simp only [ps, symmetrizeParams] at h1 h2 ⊢
      rw [h1, h2]; ring
    have hslope0 : (ps.θ_neg - ps.θ_pos) * δ / (ps.ψ - (ps.R - 1)) = 0 := by
      simp [ps, symmetrizeParams]
    have hb_s' : Tendsto (fun k => (traj_sym (2 * k)).b - p.b₀) atTop (𝓝 u_s.2) := by
      simpa [hslope0] using hb_s
    have hτ_lim : Tendsto (fun k => (traj_sym (2 * k)).τ) atTop (𝓝 (p.τ₀ + u_s.1 + p.ψ * u_s.2)) := by
      simp_rw [hτ_eq]
      exact (tendsto_const_nhds.add hz_s).add (hb_s'.const_mul p.ψ)
    have hnear : ∀ᶠ k in atTop, |(traj_sym (2 * k)).τ - (p.τ₀ + u_s.1 + p.ψ * u_s.2)| < 1 :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hτ_lim).eventually (Iio_mem_nhds zero_lt_one)
    rw [eventually_atTop] at hnear
    rcases hnear with ⟨K, hK⟩
    let tail_bound := |p.τ₀ + u_s.1 + p.ψ * u_s.2| + 1
    let init_bound := (Finset.range (K + 1)).sup' ⟨0, by simp⟩ (fun j => quadLoss (traj_sym (2 * j)).τ)
    refine ⟨max init_bound ((1 / 2) * tail_bound ^ 2), fun k => ?_⟩
    by_cases hk : k < K + 1
    · exact le_trans (Finset.le_sup' (fun j => quadLoss (traj_sym (2 * j)).τ) (Finset.mem_range.mpr hk))
        (le_max_left _ _)
    · have hkK : K ≤ k := by omega
      have hclose := hK k hkK
      have habs : |(traj_sym (2 * k)).τ| ≤ tail_bound := by
        have := abs_sub_abs_le_abs_sub (traj_sym (2 * k)).τ (p.τ₀ + u_s.1 + p.ψ * u_s.2)
        linarith
      have hsq : (traj_sym (2 * k)).τ ^ 2 ≤ tail_bound ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      unfold quadLoss
      exact le_trans (by linarith) (le_max_right _ _)
  · -- Parte 2: sob Tax Tilting (θ⁺ < θ⁻), τ_{2k} cresce linearmente sem teto -> quadLoss → +∞
    rcases recurrent_cycle_orbit_decomposition p μ δ hR heq0 h_exo h_ατ hμ0 hμ1 hψ_ub hcorr hδ with
      ⟨u_t, hgp_t, hz_t, hb_t⟩
    set slope := (p.θ_neg - p.θ_pos) * δ / (p.ψ - (p.R - 1))
    -- τ_{2k} = τ₀ + z_{2k} + ψ(b_{2k} - b₀) + (θ⁺ - θ⁻) k δ
    --        = τ₀ + z_{2k} + ψ(b_{2k} - b₀ - k*slope) + (r* * (θ⁻ - θ⁺) δ / (ψ - r*)) * k
    set tax_slope := (p.R - 1) * (p.θ_neg - p.θ_pos) * δ / (p.ψ - (p.R - 1))
    have hts_pos : 0 < tax_slope :=
      div_pos (mul_pos (mul_pos (by linarith) (sub_pos.mpr hθ_lt)) hδ) hψr_pos
    have hτ_eq : ∀ k : ℕ, (traj_tilt (2 * k)).τ =
        p.τ₀ + cointError p (traj_tilt (2 * k)) +
        p.ψ * ((traj_tilt (2 * k)).b - p.b₀ - (k : ℝ) * slope) +
        (k : ℝ) * tax_slope := by
      intro k
      have h1 := (hgp_t k).1
      have h2 := (hgp_t k).2
      have hcoeff : p.ψ * slope + (p.θ_pos - p.θ_neg) * δ = tax_slope := by
        simp only [slope, tax_slope]; field_simp [ne_of_gt hψr_pos]; ring
      unfold cointError targetRev; rw [h1, h2]
      linear_combination (k : ℝ) * hcoeff
    intro M
    have hconst_lim : Tendsto (fun k : ℕ =>
        p.τ₀ + cointError p (traj_tilt (2 * k)) +
        p.ψ * ((traj_tilt (2 * k)).b - p.b₀ - (k : ℝ) * slope)) atTop
        (𝓝 (p.τ₀ + u_t.1 + p.ψ * u_t.2)) :=
      (tendsto_const_nhds.add hz_t).add (hb_t.const_mul p.ψ)
    have hnear : ∀ᶠ k in atTop, p.τ₀ + u_t.1 + p.ψ * u_t.2 - 1 <
        p.τ₀ + cointError p (traj_tilt (2 * k)) +
        p.ψ * ((traj_tilt (2 * k)).b - p.b₀ - (k : ℝ) * slope) :=
      hconst_lim.eventually (Ioi_mem_nhds (by linarith))
    rw [eventually_atTop] at hnear
    rcases hnear with ⟨K0, hK0⟩
    set target_τ := max 1 (|M| + 1)
    obtain ⟨K1, hK1⟩ := exists_nat_gt ((target_τ - (p.τ₀ + u_t.1 + p.ψ * u_t.2 - 1)) / tax_slope)
    set k := max K0 K1
    refine ⟨2 * k, ?_⟩
    have h1 := hK0 k (le_max_left K0 K1)
    have h2 : (target_τ - (p.τ₀ + u_t.1 + p.ψ * u_t.2 - 1)) / tax_slope < (k : ℝ) :=
      lt_of_lt_of_le hK1 (Nat.cast_le.mpr (le_max_right K0 K1))
    rw [div_lt_iff₀ hts_pos] at h2
    have hτ_big : target_τ < (traj_tilt (2 * k)).τ := by rw [hτ_eq k]; linarith
    have ht_ge1 : 1 ≤ target_τ := le_max_left _ _
    have ht_gtM : M < target_τ := lt_of_le_of_lt (le_abs_self M) (lt_of_lt_of_le (by linarith) (le_max_right _ _))
    unfold quadLoss
    nlinarith

end TSHTT.FiscalModel
