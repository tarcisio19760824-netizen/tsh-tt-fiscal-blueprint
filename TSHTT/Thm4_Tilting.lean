import TSHTT.Thm1_Accounting

/-!
# Módulo 6 — Teorema 4 (Pilar 3): Os Dois Canais de Tax Tilting, Captura de Regime e TSH Pura
-/

namespace TSHTT.FiscalModel

open Classical

noncomputable section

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
      unfold cointError targetRev step
      dsimp only
      simp only [add_zero]
      have hpre : s.τ - (p.τ₀ + p.ψ * (s.b - fiscalDiseq p s - p.b₀) +
          p.θ_pos * s.g_pos + p.θ_neg * s.g_neg) = preAdjError p s := by
        unfold preAdjError cointError targetRev; ring
      linear_combination hpre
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
    simp [alphaTau, alphaG, hup]
  have hαn : alphaTau p s_def - alphaG p s_def = p.α_τ_neg - p.α_g_neg := by
    simp [alphaTau, alphaG, hdn]
  rw [hαp, hz_p, hb_p] at hz1_p
  rw [hz_p, hb_p] at hb1_p
  rw [hαn, hz_n, hb_n] at hz1_n
  rw [hz_n, hb_n] at hb1_n
  have hacc1_p := step_preserves_accounting p s_sup 0 hacc_p
  have hacc1_n := step_preserves_accounting p s_def 0 hacc_n
  have hT1_p : tiltingWedge p (step p s_sup 0) = 0 := by unfold tiltingWedge; rw [hθp, hθn]; ring
  have hT1_n : tiltingWedge p (step p s_def 0) = 0 := by unfold tiltingWedge; rw [hθp, hθn]; ring
  have hd1_p := (theorem1b_bridge_identity p (step p s_sup 0) hacc1_p heq0).2
  have hd1_n := (theorem1b_bridge_identity p (step p s_def 0) hacc1_n heq0).2
  rw [hT1_p, hz1_p, hb1_p] at hd1_p
  rw [hT1_n, hz1_n, hb1_n] at hd1_n
  have havgZ : (cointError p (step p s_sup 0) + cointError p (step p s_def 0)) / 2 =
      ((p.α_τ_pos - p.α_g_pos) - (p.α_τ_neg - p.α_g_neg)) * (1 + p.ψ) * η / 2 := by
    rw [hz1_p, hz1_n]; ring
  refine ⟨havgZ, ?_, ?_⟩
  · rw [hd1_p, hd1_n, hz1_p, hz1_n]; ring
  · rw [havgZ]
    have hdiff_neg : (p.α_τ_pos - p.α_g_pos) - (p.α_τ_neg - p.α_g_neg) < 0 := sub_neg.mpr hasym
    have hprod_neg : ((p.α_τ_pos - p.α_g_pos) - (p.α_τ_neg - p.α_g_neg)) * (1 + p.ψ) < 0 :=
      mul_neg_of_neg_of_pos hdiff_neg (by linarith)
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hprod_neg hη) (by norm_num)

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
  set lamp := p.α_τ_pos - p.α_g_pos
  set lamn := p.α_τ_neg - p.α_g_neg
  have h1p : 0 < 1 + lamp := by linarith
  have h1n : 0 < 1 + lamn := by linarith
  have hRψ : 0 < p.R - p.ψ := by linarith
  have hψr_nn : 0 ≤ p.ψ * ((p.R - 1) - p.ψ) := mul_nonneg hψ0 (by linarith)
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
      have hsp_succ : runAutonomous p s_sup (k + 1) = step p sp 0 := rfl
      have hsn_succ : runAutonomous p s_def (k + 1) = step p sn 0 := rfl
      have hacc_kp : AccountingInvariant p sp :=
        theorem1a_accounting_invariant p s_sup (fun _ => 0) hacc_p k
      have hacc_kn : AccountingInvariant p sn :=
        theorem1a_accounting_invariant p s_def (fun _ => 0) hacc_n k
      have hTp : tiltingWedge p sp = 0 := by unfold tiltingWedge; rw [hθp, hθn]; ring
      have hTn : tiltingWedge p sn = 0 := by unfold tiltingWedge; rw [hθp, hθn]; ring
      have hdp : fiscalDiseq p sp = cointError p sp + ((p.R - 1) - p.ψ) * (-(sp.b - p.b₀)) := by
        have h := (theorem1b_bridge_identity p sp hacc_kp heq0).2; rw [hTp] at h; linarith
      have hdn : fiscalDiseq p sn = -((-cointError p sn) + ((p.R - 1) - p.ψ) * (sn.b - p.b₀)) := by
        have h := (theorem1b_bridge_identity p sn hacc_kn heq0).2; rw [hTn] at h; linarith
      have hup : inUpperRegime p sp := by
        unfold inUpperRegime; rw [hrule, hlim, hdp]
        have : 0 ≤ ((p.R - 1) - p.ψ) * (-(sp.b - p.b₀)) := mul_nonneg (by linarith) hwp_nn
        linarith
      have hlo : ¬ inUpperRegime p sn := by
        unfold inUpperRegime; rw [hrule, hlim, hdn]
        have : 0 ≤ ((p.R - 1) - p.ψ) * (sn.b - p.b₀) := mul_nonneg (by linarith) hwn_nn
        linarith
      rcases step_sym_lr_coords p sp hacc_kp heq0 hθp hθn with ⟨hzp', hbp'⟩
      rcases step_sym_lr_coords p sn hacc_kn heq0 hθp hθn with ⟨hzn', hbn'⟩
      have hαp : alphaTau p sp - alphaG p sp = lamp := by
        simp [alphaTau, alphaG, hup, lamp]
      have hαn : alphaTau p sn - alphaG p sn = lamn := by
        simp [alphaTau, alphaG, hlo, lamn]
      rw [hαp] at hzp'
      rw [hαn] at hzn'
      set Ap := (1 + p.ψ) * cointError p sp + p.ψ * ((p.R - 1) - p.ψ) * (-(sp.b - p.b₀))
      set An := (1 + p.ψ) * (-cointError p sn) + p.ψ * ((p.R - 1) - p.ψ) * (sn.b - p.b₀)
      have hzp'_eq : cointError p (step p sp 0) = (1 + lamp) * Ap := by
        rw [hzp']; dsimp only [Ap]; ring
      have hzn'_eq : -cointError p (step p sn 0) = (1 + lamn) * An := by
        rw [hzn']; dsimp only [An]; ring
      have hwp'_eq : -((step p sp 0).b - p.b₀) = cointError p sp + (p.R - p.ψ) * (-(sp.b - p.b₀)) := by
        rw [hbp']; ring
      have hwn'_eq : (step p sn 0).b - p.b₀ = (-cointError p sn) + (p.R - p.ψ) * (sn.b - p.b₀) :=
        hbn'
      have hAp_pos : 0 < Ap := by
        dsimp only [Ap]
        have h1 : 0 < (1 + p.ψ) * cointError p sp := mul_pos (by linarith) hzp_pos
        have h2 : 0 ≤ p.ψ * ((p.R - 1) - p.ψ) * (-(sp.b - p.b₀)) := mul_nonneg hψr_nn hwp_nn
        linarith
      have hAn_ge : Ap ≤ An := by
        dsimp only [Ap, An]
        have h1 : (1 + p.ψ) * cointError p sp ≤ (1 + p.ψ) * (-cointError p sn) :=
          mul_le_mul_of_nonneg_left hz_le (by linarith)
        have h2 : p.ψ * ((p.R - 1) - p.ψ) * (-(sp.b - p.b₀)) ≤
                  p.ψ * ((p.R - 1) - p.ψ) * (sn.b - p.b₀) :=
          mul_le_mul_of_nonneg_left hw_le hψr_nn
        linarith
      have hz'_strict : cointError p (step p sp 0) < -cointError p (step p sn 0) := by
        rw [hzp'_eq, hzn'_eq]
        calc (1 + lamp) * Ap < (1 + lamn) * Ap := mul_lt_mul_of_pos_right (by linarith) hAp_pos
          _ ≤ (1 + lamn) * An := mul_le_mul_of_nonneg_left hAn_ge (le_of_lt h1n)
      dsimp only
      rw [hsp_succ, hsn_succ]
      refine ⟨by rw [hzp'_eq]; exact mul_pos h1p hAp_pos,
              by rw [hwp'_eq]; have := mul_nonneg (le_of_lt hRψ) hwp_nn; linarith,
              by rw [hzn'_eq]; exact mul_pos h1n (lt_of_lt_of_le hAp_pos hAn_ge),
              by rw [hwn'_eq]; have := mul_nonneg (le_of_lt hRψ) hwn_nn; linarith,
              le_of_lt hz'_strict,
              by rw [hwp'_eq, hwn'_eq]; have := mul_le_mul_of_nonneg_left hw_le (le_of_lt hRψ); linarith,
              fun _ => hz'_strict,
              fun h2 => by
                have hk1 : 1 ≤ k := by omega
                have hz_k := hz_lt hk1
                rw [hwp'_eq, hwn'_eq]
                have := mul_le_mul_of_nonneg_left hw_le (le_of_lt hRψ)
                linarith⟩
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
    have hb_sum_nn : 0 ≤ ((runAutonomous p s_sup n).b - p.b₀) + ((runAutonomous p s_def n).b - p.b₀) := by linarith
    have hterm_np : (p.ψ - (p.R - 1)) *
        (((runAutonomous p s_sup n).b - p.b₀) + ((runAutonomous p s_def n).b - p.b₀)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hb_sum_nn
    rw [mul_add] at hterm_np
    exact ⟨by linarith, by linarith⟩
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
    simp [alphaTau, alphaG, hup0]
  have hαn : alphaTau p s_def - alphaG p s_def = p.α_τ_neg - p.α_g_neg := by
    simp [alphaTau, alphaG, hdn0]
  rw [hαp, hz_p, hb_p] at hz1_p
  rw [hz_p, hb_p] at hb1_p
  rw [hαn, hz_n, hb_n] at hz1_n
  rw [hz_n, hb_n] at hb1_n
  have hT1_p : tiltingWedge p (step p s_sup 0) = 0 := by unfold tiltingWedge; rw [hθp, hθn]; ring
  have hT1_n : tiltingWedge p (step p s_def 0) = 0 := by unfold tiltingWedge; rw [hθp, hθn]; ring
  have hd1_p := (theorem1b_bridge_identity p (step p s_sup 0) (step_preserves_accounting p s_sup 0 hacc_p) heq0).2
  have hd1_n := (theorem1b_bridge_identity p (step p s_def 0) (step_preserves_accounting p s_def 0 hacc_n) heq0).2
  rw [hT1_p, hz1_p, hb1_p] at hd1_p
  rw [hT1_n, hz1_n, hb1_n] at hd1_n
  set Ap := (p.α_τ_pos - p.α_g_pos) * (1 + p.ψ) + (p.R - 1)
  set An := (p.α_τ_neg - p.α_g_neg) * (1 + p.ψ) + (p.R - 1)
  have hdd_p : fiscalDiseq p (step p s_sup 0) - (step p s_sup 0).d_prev = Ap * η := by
    have hprev1 : (step p s_sup 0).d_prev = η := by simp [step, hd_p]
    rw [hprev1, hd1_p]; dsimp only [Ap]; ring
  have hdd_n : fiscalDiseq p (step p s_def 0) - (step p s_def 0).d_prev = -An * η := by
    have hprev1 : (step p s_def 0).d_prev = -η := by simp [step, hd_n]
    rw [hprev1, hd1_n]; dsimp only [An]; ring
  constructor
  · unfold inUpperRegime; rw [hrule, hlim, hdd_p, div_lt_iff₀ h1ψ]
    constructor
    · intro h
      by_contra hle
      have hAp_nn : 0 ≤ Ap := by dsimp only [Ap]; linarith
      exact h (mul_nonneg hAp_nn (le_of_lt hη))
    · intro h hge
      have hAp_neg : Ap < 0 := by dsimp only [Ap]; linarith
      have : Ap * η < 0 := mul_neg_of_neg_of_pos hAp_neg hη
      linarith
  · unfold inUpperRegime; rw [hrule, hlim, hdd_n, div_le_iff₀ h1ψ]
    constructor
    · intro h
      by_contra hgt
      have hAn_pos : 0 < An := by dsimp only [An]; linarith
      have : -An * η < 0 := mul_neg_of_neg_of_pos (by linarith) hη
      linarith
    · intro h
      have hAn_np : 0 ≤ -An := by dsimp only [An]; linarith
      exact mul_nonneg hAn_np (le_of_lt hη)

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
      have hsp_s : runAutonomous p s_sup (k + 1) = step p (runAutonomous p s_sup k) 0 := rfl
      have hsn_s : runAutonomous p s_def (k + 1) = step p (runAutonomous p s_def k) 0 := rfl
      rw [hsp_s, hsn_s]
      constructor
      · rw [hz1, hz2]
        linear_combination (1 + (p.α_τ_pos - p.α_g_pos)) * (1 + p.ψ) * ihz +
                           (1 + (p.α_τ_pos - p.α_g_pos)) * p.ψ * (p.ψ - (p.R - 1)) * ihb
      · rw [hb1, hb2]
        linear_combination -ihz + (p.R - p.ψ) * ihb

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
    simp [alphaTau, alphaG, hup]
  have hαn : alphaTau p s_def - alphaG p s_def = p.α_τ_neg - p.α_g_neg := by
    simp [alphaTau, alphaG, hdn]
  rw [hαp, hz_p, hb_p] at hz1_p
  rw [hαn, hz_n, hb_n] at hz1_n
  have hlam_eq : p.α_τ_pos - p.α_g_pos = p.α_τ_neg - p.α_g_neg := by
    have hmul : ((p.α_τ_pos - p.α_g_pos) - (p.α_τ_neg - p.α_g_neg)) * ((1 + p.ψ) * η) = 0 := by
      linear_combination h_no_bias - hz1_p - hz1_n
    rcases mul_eq_zero.mp hmul with h0 | h0
    · linarith
    · exfalso
      have : 0 < (1 + p.ψ) * η := mul_pos (by linarith) hη
      linarith
  exact ⟨hθ_eq, hlam_eq⟩

end

end TSHTT.FiscalModel
