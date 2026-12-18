import TSHTT.Defs

/-!
# Módulo 3 — Teorema 1: Invariante Contábil, Identidade-Ponte e Forma Matricial 2×2
-/

namespace TSHTT.FiscalModel

open Classical

noncomputable section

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

/-- Matriz de transição 2×2 acoplada `M(λ)` atuando sobre `(z_t, b_t - b₀)`. -/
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
    unfold cointError targetRev step
    dsimp only
    simp only [add_zero]
    unfold preAdjError cointError targetRev
    ring
  by_cases hr : inUpperRegime p s
  · have hατ : alphaTau p s = p.α_τ_pos := ite_eq_left hr
    have hαg : alphaG p s = p.α_g_pos := ite_eq_left hr
    by_cases hdg : 0 ≤ p.α_g_pos * preAdjError p s
    · refine ⟨true, true, ?_, by simpa [transMatrix] using hb⟩
      rw [hz_raw, hατ, hαg, max_eq_left hdg, min_eq_right hdg, hzt]
      simp only [transMatrix, effLambda, ite_true]; ring
    · have hdg' : p.α_g_pos * preAdjError p s ≤ 0 := le_of_not_ge hdg
      refine ⟨true, false, ?_, by simpa [transMatrix] using hb⟩
      rw [hz_raw, hατ, hαg, max_eq_right hdg', min_eq_left hdg', hzt]
      simp only [transMatrix, effLambda, ite_true, Bool.false_eq_true, ite_false]; ring
  · have hατ : alphaTau p s = p.α_τ_neg := ite_eq_right hr
    have hαg : alphaG p s = p.α_g_neg := ite_eq_right hr
    by_cases hdg : 0 ≤ p.α_g_neg * preAdjError p s
    · refine ⟨false, true, ?_, by simpa [transMatrix] using hb⟩
      rw [hz_raw, hατ, hαg, max_eq_left hdg, min_eq_right hdg, hzt]
      simp only [transMatrix, effLambda, Bool.false_eq_true, ite_false, ite_true]; ring
    · have hdg' : p.α_g_neg * preAdjError p s ≤ 0 := le_of_not_ge hdg
      refine ⟨false, false, ?_, by simpa [transMatrix] using hb⟩
      rw [hz_raw, hατ, hαg, max_eq_right hdg', min_eq_left hdg', hzt]
      simp only [transMatrix, effLambda, Bool.false_eq_true, ite_false]; ring

end

end TSHTT.FiscalModel
