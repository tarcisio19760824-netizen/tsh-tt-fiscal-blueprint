import TSHTT.Defs

/-!
# Módulo 2 — Proposição 0: Microfundamentação das CPOs
-/

namespace TSHTT.FiscalModel

noncomputable section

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
    have hDp : 1 + 1 / φ_τ_pos + θ ^ 2 / φ_g_pos = 1 + Sp := by dsimp [Sp]; ring
    rw [hDp, ← mul_div_assoc, ← sub_div]
    congr 1
    dsimp only [Sp]; ring
  have hln : optLambda φ_τ_neg φ_g_neg θ = -Sn / (1 + Sn) := by
    unfold optLambda optAlphaTau optAlphaG
    have hDn : 1 + 1 / φ_τ_neg + θ ^ 2 / φ_g_neg = 1 + Sn := by dsimp [Sn]; ring
    rw [hDn, ← mul_div_assoc, ← sub_div]
    congr 1
    dsimp only [Sn]; ring
  constructor
  · rw [hlp, hln, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · exact (prop0_cpo_gradualism φ_τ_neg φ_g_neg θ hτn_pos hgn_pos hθ).2.2.2

end

end TSHTT.FiscalModel
