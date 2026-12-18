import TSHTT.Thm1_Accounting

/-!
# Módulo 5 — Teorema 3 (Pilar 2): Gradualismo da Carga Tributária `τ_t`
-/

namespace TSHTT.FiscalModel

open Classical

noncomputable section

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
    simp only [s₁, step, hd0, hzt0, hαg, mul_zero, zero_mul, add_zero, sub_zero]
    simp only [steadyState, zero_add]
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
    rw [ite_eq_right hnot_up, hzt1]
    ring
  refine ⟨hdtau2, ?_⟩
  rw [hdtau2]
  constructor
  · intro ⟨_, hlt⟩; nlinarith
  · intro hlt
    have hpos : 0 < (-p.α_τ_neg) * (p.θ_pos + p.ψ) := mul_pos (neg_pos.mpr hα_neg) hθψ_pos
    exact ⟨mul_pos hpos hδ, by nlinarith⟩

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
    unfold step; dsimp only; simp only [hαg, zero_mul, zero_add]; ring
  have hdg2 : (step p (step p (steadyState p) δ) (-δ)).g - (step p (steadyState p) δ).g = -δ := by
    unfold step; dsimp only; simp only [hαg, zero_mul, zero_add]; ring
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

end

end TSHTT.FiscalModel
