import TSHTT.Companion

/-!
# Módulo 8 — Teorema 5: Solvência Intertemporal, Patamar Permanente (`|δ|`) e Ruptura de Teto
-/

namespace TSHTT.FiscalModel

open Classical Filter Topology

noncomputable section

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
  have hd0 : fiscalDiseq p (steadyState p) = 0 := by unfold fiscalDiseq steadyState; linarith
  have hz0 : cointError p (steadyState p) = 0 := by unfold cointError targetRev steadyState; ring
  have hzt0 : preAdjError p (steadyState p) = 0 := by unfold preAdjError; rw [hd0, hz0]; ring
  have hs1 : traj 1 = { τ := p.τ₀, g := p.g₀ + δ, g_pos := δ, g_neg := 0, b := p.b₀, d_prev := 0 } := by
    change step p (steadyState p) δ = _
    simp only [step, hd0, hzt0, hαg, mul_zero, add_zero, sub_zero]
    simp only [steadyState, zero_add]
    rw [max_eq_left (le_of_lt hδ), min_eq_right (le_of_lt hδ)]
  have hz1 : cointError p (traj 1) = -p.θ_pos * δ := by
    rw [hs1]; unfold cointError targetRev; dsimp only; ring
  have hd1 : fiscalDiseq p (traj 1) = -δ := by
    rw [hs1]; unfold fiscalDiseq; dsimp only; linarith
  have hs2_gpos : (traj 2).g_pos = δ := by
    change (step p (traj 1) (-δ)).g_pos = δ
    unfold step; dsimp only; rw [hαg, hs1]; dsimp only
    simp only [zero_mul, zero_add]
    rw [max_eq_right (by linarith : -δ ≤ 0)]; ring
  have hs2_gneg : (traj 2).g_neg = -δ := by
    change (step p (traj 1) (-δ)).g_neg = -δ
    unfold step; dsimp only; rw [hαg, hs1]; dsimp only
    simp only [zero_mul, zero_add]
    rw [min_eq_left (by linarith : -δ ≤ 0)]
  have hb2 : (traj 2).b - p.b₀ = δ := by
    change (step p (traj 1) (-δ)).b - p.b₀ = δ
    unfold step; dsimp only; rw [hd1, hs1]; dsimp only; ring
  have hz2 : cointError p (traj 2) = -(1 - μ) * p.θ_pos * δ + p.θ_neg * δ := by
    have hzt1 : preAdjError p (traj 1) = -p.θ_pos * δ := by
      unfold preAdjError; rw [hz1, hψ]; ring
    change cointError p (step p (traj 1) (-δ)) = _
    unfold cointError targetRev step; dsimp only
    rw [hατ, hαg, hzt1, hd1]; simp only [zero_mul, zero_add]
    rw [max_eq_right (by linarith : -δ ≤ 0), min_eq_left (by linarith : -δ ≤ 0), hs1]
    dsimp only; rw [hψ]; ring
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
          simp only [transMatrix, hlam, hψ] at hz_eq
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
      rw [hdiv, ih]
      have hRne : p.R ≠ 0 := ne_of_gt hR_pos
      have hrne : p.R - 1 ≠ 0 := ne_of_gt hr_pos
      have hrμne : p.R - 1 + μ ≠ 0 := ne_of_gt hrμ_pos
      have h1 : p.R⁻¹ ^ (m + 3) = p.R⁻¹ ^ 3 * p.R⁻¹ ^ m := by
        rw [← pow_add]; congr 1; omega
      have h2 : ((1 - μ) / p.R) ^ m = (1 - μ) ^ m * p.R⁻¹ ^ m := by
        rw [div_eq_mul_inv, mul_pow]
      rw [pow_succ p.R⁻¹ m, pow_succ ((1 - μ) / p.R) m, h1, h2]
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
      have h1 : 0 < (p.R - 1) ^ 2 := sq_pos_of_pos hr_pos
      have h2 : 0 ≤ μ * (p.R - 1) * (1 - p.θ_pos) :=
        mul_nonneg (mul_nonneg (le_of_lt hμ0) (le_of_lt hr_pos)) (by linarith)
      have h3 : 0 < μ * (p.θ_neg - p.θ_pos) := mul_pos hμ0 (sub_pos.mpr hθ_lt)
      linarith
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
  rw [← hL_eq]
  simpa only [sub_zero, mul_one] using hlim_rhs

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
    have hR_pos : 0 < p.R := by linarith
    have : charPoly p (-μ) p.R = p.R ^ 2 - t * p.R + d := by unfold charPoly; ring
    rw [← this, hpR]
    have hprod : 0 < p.R * μ * p.ψ := mul_pos (mul_pos hR_pos hμ0) hψ0
    linarith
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
  · have ht_pos : 0 < t := by linarith
    have hs_lt_t : sΔ < t := by nlinarith [hsΔ_sq]
    linarith
  · have hlt : t - 2 < sΔ := by nlinarith [hsΔ_sq]
    linarith
  · have hlt : 2 - t < sΔ := by nlinarith [hsΔ_sq]
    linarith
  · have h2Rt : 0 < 2 * p.R - t := by
      have : t = (1 - μ) * (1 + p.ψ) + (p.R - p.ψ) := rfl
      nlinarith
    have hs_lt : sΔ < 2 * p.R - t := by nlinarith [hsΔ_sq]
    linarith

/-- **Teorema 5c-i (Patamar Permanente de Dívida dentro do Corredor — forma geral em `|δ|`):**
Após um único ciclo `(δ, -δ)` de qualquer sinal `δ ∈ ℝ`, `(z_T, b_T)` converge para
`(0, b₀ + (θ⁻ - θ⁺) |δ| / (ψ - r*))`. -/
theorem theorem5c_permanent_plateau (p : FiscalParams) (μ δ : ℝ)
    (hR : 1 < p.R) (heq0 : p.τ₀ - p.g₀ = (p.R - 1) * p.b₀)
    (h_exo : p.α_g_pos = 0 ∧ p.α_g_neg = 0)
    (h_ατ : p.α_τ_pos = -μ ∧ p.α_τ_neg = -μ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hψ_ub : p.ψ ≤ 2 + (p.R - 1))
    (hcorr : CorridorCond p (-μ)) :
    let traj := run p (steadyState p) (singleCycleShock δ)
    let b_inf := p.b₀ + (p.θ_neg - p.θ_pos) * |δ| / (p.ψ - (p.R - 1))
    Tendsto (fun T => cointError p (traj T)) atTop (𝓝 0) ∧
    Tendsto (fun T => (traj T).b) atTop (𝓝 b_inf) := by
  have hSC : SchurCohnStable p (-μ) :=
    (theorem2b_schur_cohn_corridor p (-μ) hR (by linarith) (by linarith) hψ_ub).1.mpr hcorr
  have hψr_pos : 0 < p.ψ - (p.R - 1) := sub_pos.mpr hcorr.1
  set traj := run p (steadyState p) (singleCycleShock δ)
  have hαg : ∀ s, alphaG p s = 0 := fun s => by unfold alphaG; split_ifs <;> simp [h_exo]
  set db_inf := (p.θ_neg - p.θ_pos) * |δ| / (p.ψ - (p.R - 1))
  have hT2_const : ∀ k : ℕ, tiltingWedge p (traj (k + 2)) = (p.θ_neg - p.θ_pos) * |δ| := by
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
    · rw [max_eq_right h, min_eq_left h, max_eq_left (by linarith), min_eq_right (by linarith),
          abs_of_nonpos h]
      ring
    · rw [max_eq_left h, min_eq_right h, max_eq_right (by linarith), min_eq_left (by linarith),
          abs_of_nonneg h]
      ring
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
    have hcancel : (p.ψ - (p.R - 1)) * db_inf = (p.θ_neg - p.θ_pos) * |δ| := by
      simp only [db_inf]; field_simp [ne_of_gt hψr_pos]
    apply Prod.ext
    · change cointError p (traj (k + 1 + 2)) = (transMatrix p (-μ) (v k)).1
      rw [hstep, hz]; unfold transMatrix; dsimp only [v]
      linear_combination (1 - μ) * p.ψ * hcancel
    · change (traj (k + 1 + 2)).b - p.b₀ - db_inf = (transMatrix p (-μ) (v k)).2
      rw [hstep, hb]; unfold transMatrix; dsimp only [v]
      linear_combination -hcancel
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
        simp [recurrentCycleShock]
      rw [h2, h1]; unfold step; dsimp only; simp only [hαg, zero_mul, zero_add]
      rw [ih.1, ih.2, max_eq_left (le_of_lt hδ), min_eq_right (le_of_lt hδ),
          max_eq_right (by linarith : -δ ≤ 0), min_eq_left (by linarith : -δ ≤ 0)]
      push_cast; constructor <;> ring
  let u : ℕ → ℝ × ℝ := fun k => (cointError p (traj (2 * k)), (traj (2 * k)).b - p.b₀ - (k : ℝ) * slope)
  have hstep_gen : ∀ (s : FiscalState) (sh : ℝ), AccountingInvariant p s →
      (step p s sh).b - p.b₀ = (transMatrix p (-μ) (cointError p s, s.b - p.b₀)).2 + tiltingWedge p s ∧
      cointError p (step p s sh) = (transMatrix p (-μ) (cointError p s, s.b - p.b₀)).1 -
        (1 - μ) * p.ψ * tiltingWedge p s - (p.θ_pos * max sh 0 + p.θ_neg * min sh 0) := by
    intro s sh hacc
    have hd := (theorem1b_bridge_identity p s hacc heq0).2
    constructor
    · unfold step transMatrix; dsimp only; rw [hd]; ring
    · have hpre : s.τ - (p.τ₀ + p.ψ * (s.b - fiscalDiseq p s - p.b₀) +
          p.θ_pos * s.g_pos + p.θ_neg * s.g_neg) = preAdjError p s := by
        unfold preAdjError cointError targetRev; ring
      have hzt : preAdjError p s =
          (1 + p.ψ) * cointError p s + p.ψ * (p.ψ - (p.R - 1)) * (s.b - p.b₀) -
          p.ψ * tiltingWedge p s := by
        unfold preAdjError; rw [hd]; ring
      have hstep_z : cointError p (step p s sh) =
          (s.τ - (p.τ₀ + p.ψ * (s.b - fiscalDiseq p s - p.b₀) +
           p.θ_pos * s.g_pos + p.θ_neg * s.g_neg)) - μ * preAdjError p s -
          (p.θ_pos * max sh 0 + p.θ_neg * min sh 0) := by
        unfold cointError targetRev step; dsimp only
        rw [hατ, hαg]; simp only [zero_mul, zero_add]; ring
      rw [hstep_z, hpre, hzt]; unfold transMatrix; dsimp only; ring
  set M2 : ℝ × ℝ → ℝ × ℝ := fun w => transMatrix p (-μ) (transMatrix p (-μ) w)
  have hconst_vec : ∃ h_vec : ℝ × ℝ, ∀ k : ℕ,
      u (k + 1) = ((M2 (u k)).1 + h_vec.1, (M2 (u k)).2 + h_vec.2) := by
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
      simp [recurrentCycleShock]
    have hTe : tiltingWedge p (traj (2 * k)) = (k : ℝ) * DT := by
      unfold tiltingWedge; rw [(hgp_gn k).1, (hgp_gn k).2]; simp [DT]; ring
    have hTo : tiltingWedge p (traj (2 * k + 1)) = (k : ℝ) * DT + (1 - p.θ_pos) * δ := by
      rw [h1]; unfold tiltingWedge step; dsimp only; simp only [hαg, zero_mul, zero_add]
      rw [(hgp_gn k).1, (hgp_gn k).2, max_eq_left (le_of_lt hδ), min_eq_right (le_of_lt hδ)]
      simp [DT]; ring
    rcases hstep_gen (traj (2 * k)) δ hacc_e with ⟨hb_o, hz_o⟩
    rcases hstep_gen (traj (2 * k + 1)) (-δ) hacc_o with ⟨hb_e, hz_e⟩
    rw [← h1, hTe] at hb_o hz_o
    rw [max_eq_left (le_of_lt hδ), min_eq_right (le_of_lt hδ)] at hz_o
    rw [← h2, hTo] at hb_e hz_e
    rw [max_eq_right (by linarith : -δ ≤ 0), min_eq_left (by linarith : -δ ≤ 0)] at hz_e
    have hcancel : (p.ψ - (p.R - 1)) * slope = DT := by
      simp only [slope]; field_simp [ne_of_gt hψr_pos]
    apply Prod.ext
    · change cointError p (traj (2 * (k + 1))) = (M2 (u k)).1 + h_vec.1
      rw [hz_e]; unfold M2 transMatrix; dsimp only [u, h_vec, w1_shift]
      rw [hz_o, hb_o]; unfold transMatrix; dsimp only
      push_cast
      linear_combination (k : ℝ) * p.ψ * (1 - μ) * (p.R - μ * p.ψ - μ + 1) * hcancel
    · change (traj (2 * (k + 1))).b - p.b₀ - ((k + 1 : ℕ) : ℝ) * slope = (M2 (u k)).2 + h_vec.2
      rw [hb_e]; unfold M2 transMatrix; dsimp only [u, h_vec, w1_shift]
      rw [hz_o, hb_o]; unfold transMatrix; dsimp only
      push_cast
      linear_combination -(k : ℝ) * (p.R - μ * p.ψ + 1) * hcancel
  rcases hconst_vec with ⟨h_vec, hu_rec⟩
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
  have hlin_sub : ∀ a b : ℝ × ℝ,
      M2 (a.1 - b.1, a.2 - b.2) = ((M2 a).1 - (M2 b).1, (M2 a).2 - (M2 b).2) := by
    intro a b; apply Prod.ext <;> (unfold M2 transMatrix; dsimp only; ring)
  let w : ℕ → ℝ × ℝ := fun n =>
    if n % 2 = 0 then ((u (n / 2)).1 - u_star.1, (u (n / 2)).2 - u_star.2)
    else transMatrix p (-μ) ((u (n / 2)).1 - u_star.1, (u (n / 2)).2 - u_star.2)
  have hw_rec : ∀ n, w (n + 1) = transMatrix p (-μ) (w n) := by
    intro n
    by_cases hev : n % 2 = 0
    · have hodd : (n + 1) % 2 ≠ 0 := by omega
      have hdiv : (n + 1) / 2 = n / 2 := by omega
      simp only [w, hev, hodd, ite_true, ite_false, hdiv]
    · have hev' : (n + 1) % 2 = 0 := by omega
      have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
      simp only [w, hev, hev', ite_true, ite_false, hdiv]
      have hk := hu_rec (n / 2)
      have hf1 : (M2 u_star).1 + h_vec.1 = u_star.1 := congrArg Prod.fst hfix
      have hf2 : (M2 u_star).2 + h_vec.2 = u_star.2 := congrArg Prod.snd hfix
      have hk1 : (u (n / 2 + 1)).1 = (M2 (u (n / 2))).1 + h_vec.1 := congrArg Prod.fst hk
      have hk2 : (u (n / 2 + 1)).2 = (M2 (u (n / 2))).2 + h_vec.2 := congrArg Prod.snd hk
      apply Prod.ext
      · change (u (n / 2 + 1)).1 - u_star.1 = (M2 ((u (n / 2)).1 - u_star.1, (u (n / 2)).2 - u_star.2)).1
        rw [hlin_sub (u (n / 2)) u_star]; dsimp only; linarith [hk1, hf1]
      · change (u (n / 2 + 1)).2 - u_star.2 = (M2 ((u (n / 2)).1 - u_star.1, (u (n / 2)).2 - u_star.2)).2
        rw [hlin_sub (u (n / 2)) u_star]; dsimp only; linarith [hk2, hf2]
  rcases linear_matrix_tendsto_zero p (-μ) w hw_rec hSC with ⟨hw1, hw2⟩
  have h2k : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun N => ⟨N, fun k hk => by omega⟩)
  have hsub1 : Tendsto (fun k => (w (2 * k)).1) atTop (𝓝 0) := hw1.comp h2k
  have hsub2 : Tendsto (fun k => (w (2 * k)).2) atTop (𝓝 0) := hw2.comp h2k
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

end

end TSHTT.FiscalModel
