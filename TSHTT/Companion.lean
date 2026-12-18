import TSHTT.Thm2_Stability

/-!
# Módulo 7 — Lema de Lyapunov da Forma Companheira e Convergência Linear
-/

namespace TSHTT.FiscalModel

open Classical Filter Topology

noncomputable section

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
      have h0 : Tendsto (fun n => Real.sqrt ((v n).2 ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp hv2_sq
      rwa [Real.sqrt_zero] at h0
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

end

end TSHTT.FiscalModel
