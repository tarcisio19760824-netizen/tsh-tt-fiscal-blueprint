import TSHTT.Thm5_Solvency
import TSHTT.Thm6a_Jensen

/-!
# Módulo 10 — Teoremas 6b e 6c: Decomposição Ortogonal Par/Ímpar, Dominância Ex Ante
# e Divergência Intergeracional de Bem-Estar sob Ciclos Recorrentes
-/

namespace TSHTT.FiscalModel

open Classical Filter Topology

noncomputable section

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
  have hps_τ₀ : ps.τ₀ = p.τ₀ := rfl
  have hps_g₀ : ps.g₀ = p.g₀ := rfl
  have hps_b₀ : ps.b₀ = p.b₀ := rfl
  have hps_R  : ps.R  = p.R  := rfl
  have hps_ψ  : ps.ψ  = p.ψ  := rfl
  have hps_θp : ps.θ_pos = (p.θ_pos + p.θ_neg) / 2 := rfl
  have hps_θn : ps.θ_neg = (p.θ_pos + p.θ_neg) / 2 := rfl
  set traj_p  := run p  (steadyState p)  (singleCycleShock δ)
  set traj_m  := run p  (steadyState p)  (singleCycleShock (-δ))
  set traj_sp := run ps (steadyState ps) (singleCycleShock δ)
  set traj_sm := run ps (steadyState ps) (singleCycleShock (-δ))
  have hαg : ∀ q : FiscalParams, q.α_g_pos = 0 ∧ q.α_g_neg = 0 → ∀ s, alphaG q s = 0 :=
    fun q hq s => by unfold alphaG; split_ifs <;> simp [hq]
  have hατ : ∀ q : FiscalParams, q.α_τ_pos = -μ ∧ q.α_τ_neg = -μ → ∀ s, alphaTau q s = -μ :=
    fun q hq s => by unfold alphaTau; split_ifs <;> simp [hq]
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
    · have hpre : s.τ - (q.τ₀ + q.ψ * (s.b - fiscalDiseq q s - q.b₀) +
          q.θ_pos * s.g_pos + q.θ_neg * s.g_neg) = preAdjError q s := by
        unfold preAdjError cointError targetRev; ring
      have hstep_z : cointError q (step q s sh) =
          (s.τ - (q.τ₀ + q.ψ * (s.b - fiscalDiseq q s - q.b₀) +
           q.θ_pos * s.g_pos + q.θ_neg * s.g_neg)) - μ * preAdjError q s -
          (q.θ_pos * max sh 0 + q.θ_neg * min sh 0) := by
        unfold cointError targetRev step; dsimp only
        rw [hατ q hq_τ, hαg q hq_g]; simp only [zero_mul, zero_add]; ring
      rw [hstep_z, hpre, hzt]; ring
    · unfold step; dsimp only; rw [hατ q hq_τ, hzt]; ring
  have hgp_gn_single : ∀ (q : FiscalParams) (s_sh : ℝ),
      q.α_g_pos = 0 ∧ q.α_g_neg = 0 →
      (∀ t : ℕ, 2 ≤ t →
        (run q (steadyState q) (singleCycleShock s_sh) t).g_pos = max s_sh 0 + max (-s_sh) 0 ∧
        (run q (steadyState q) (singleCycleShock s_sh) t).g_neg = min s_sh 0 + min (-s_sh) 0) := by
    intro q s_sh hq_g
    have haux : ∀ k : ℕ,
        (run q (steadyState q) (singleCycleShock s_sh) (k + 2)).g_pos = max s_sh 0 + max (-s_sh) 0 ∧
        (run q (steadyState q) (singleCycleShock s_sh) (k + 2)).g_neg = min s_sh 0 + min (-s_sh) 0 := by
      intro k
      induction k with
      | zero =>
        constructor
        · change (step q (step q (steadyState q) s_sh) (-s_sh)).g_pos = _
          unfold step steadyState; dsimp only
          simp only [hαg q hq_g, zero_mul, zero_add]
        · change (step q (step q (steadyState q) s_sh) (-s_sh)).g_neg = _
          unfold step steadyState; dsimp only
          simp only [hαg q hq_g, zero_mul, zero_add]
      | succ m ih =>
        have hs : run q (steadyState q) (singleCycleShock s_sh) (m + 1 + 2) =
                  step q (run q (steadyState q) (singleCycleShock s_sh) (m + 2)) 0 := rfl
        rw [hs]; unfold step; dsimp only
        constructor
        · simp only [hαg q hq_g, zero_mul, add_zero, max_self, ih.1]
        · simp only [hαg q hq_g, zero_mul, add_zero, min_self, ih.2]
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    exact haux k
  have h1_p : cointError p (traj_p 1) = -p.θ_pos * δ ∧ (traj_p 1).b - p.b₀ = 0 ∧
      (traj_p 1).τ = p.τ₀ ∧ tiltingWedge p (traj_p 1) = (1 - p.θ_pos) * δ := by
    have h0 : AccountingInvariant p (steadyState p) := by unfold AccountingInvariant steadyState; ring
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
      rw [hz, hz0, hT0, max_eq_left (le_of_lt hδ), min_eq_right (le_of_lt hδ), hps_θp]
      simp only [steadyState, sub_self, mul_zero, add_zero]; ring
    · change (step ps (steadyState ps) δ).b - p.b₀ = _
      rw [← hps_b₀, hb, hz0, hT0]
      simp only [steadyState, sub_self, mul_zero, add_zero, neg_zero]
    · change (step ps (steadyState ps) δ).τ = _
      rw [hτ, hz0, hT0, ← hps_τ₀]
      simp only [steadyState, sub_self, mul_zero, add_zero, sub_zero]
    · change tiltingWedge ps (step ps (steadyState ps) δ) = _
      unfold tiltingWedge step steadyState; dsimp only; simp only [hαg ps h_exo, zero_mul, zero_add]
      rw [max_eq_left (le_of_lt hδ), min_eq_right (le_of_lt hδ), hps_θp, hps_θn]; ring
  have h1_sm : cointError ps (traj_sm 1) = ((p.θ_pos + p.θ_neg) / 2) * δ ∧ (traj_sm 1).b - p.b₀ = 0 ∧
      (traj_sm 1).τ = p.τ₀ ∧ tiltingWedge ps (traj_sm 1) = -(1 - (p.θ_pos + p.θ_neg) / 2) * δ := by
    have h0 : AccountingInvariant ps (steadyState ps) := by unfold AccountingInvariant steadyState; ring
    have hz0 : cointError ps (steadyState ps) = 0 := by unfold cointError targetRev steadyState; ring
    have hT0 : tiltingWedge ps (steadyState ps) = 0 := by unfold tiltingWedge steadyState; ring
    rcases hstep_lin ps (steadyState ps) (-δ) heq0 h_exo h_ατ h0 with ⟨hb, hz, hτ⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · change cointError ps (step ps (steadyState ps) (-δ)) = _
      rw [hz, hz0, hT0, max_eq_right (by linarith : -δ ≤ 0), min_eq_left (by linarith : -δ ≤ 0), hps_θn]
      simp only [steadyState, sub_self, mul_zero, add_zero]; ring
    · change (step ps (steadyState ps) (-δ)).b - p.b₀ = _
      rw [← hps_b₀, hb, hz0, hT0]
      simp only [steadyState, sub_self, mul_zero, add_zero, neg_zero]
    · change (step ps (steadyState ps) (-δ)).τ = _
      rw [hτ, hz0, hT0, ← hps_τ₀]
      simp only [steadyState, sub_self, mul_zero, add_zero, sub_zero]
    · change tiltingWedge ps (step ps (steadyState ps) (-δ)) = _
      unfold tiltingWedge step steadyState; dsimp only; simp only [hαg ps h_exo, zero_mul, zero_add]
      rw [max_eq_right (by linarith : -δ ≤ 0), min_eq_left (by linarith : -δ ≤ 0), hps_θp, hps_θn]; ring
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
          rw [gp1, gn1, gp2, gn2, gp3, gn3, gp4, gn4, hm1, hm2, hm3, hm4, hps_θp, hps_θn]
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
          simp only [singleCycleShock, neg_neg, hps_θp, hps_θn]
          rw [max_eq_right (by linarith : -δ ≤ 0), min_eq_left (by linarith : -δ ≤ 0),
              max_eq_left (le_of_lt hδ), min_eq_right (le_of_lt hδ)]
          constructor <;> ring
        | succ _ =>
          simp [singleCycleShock]
      rcases hsh_eq with ⟨hsh_e, hsh_o⟩
      simp only [hps_b₀, hps_R, hps_ψ] at hb3 hb4 hz3 hz4 hτ3 hτ4
      have hp_s  : traj_p  (m + 1 + 1) = step p  (traj_p  (m + 1)) (singleCycleShock δ (m + 1)) := rfl
      have hm_s  : traj_m  (m + 1 + 1) = step p  (traj_m  (m + 1)) (singleCycleShock (-δ) (m + 1)) := rfl
      have hsp_s : traj_sp (m + 1 + 1) = step ps (traj_sp (m + 1)) (singleCycleShock δ (m + 1)) := rfl
      have hsm_s : traj_sm (m + 1 + 1) = step ps (traj_sm (m + 1)) (singleCycleShock (-δ) (m + 1)) := rfl
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hp_s, hm_s, hsp_s, hsm_s, hz1, hz2, hz3, hz4]
        linear_combination (1 - μ) * (1 + p.ψ) * ihz_e + (1 - μ) * p.ψ * (p.ψ - (p.R - 1)) * ihb_e -
                           (1 - μ) * p.ψ * hTe - hsh_e
      · rw [hp_s, hm_s, hsp_s, hsm_s, hb1, hb2, hb3, hb4]
        linear_combination -ihz_e + (p.R - p.ψ) * ihb_e + hTe
      · rw [hp_s, hm_s, hsp_s, hsm_s, hτ1, hτ2, hτ3, hτ4]
        linear_combination ihτ_e - μ * (1 + p.ψ) * ihz_e - μ * p.ψ * (p.ψ - (p.R - 1)) * ihb_e +
                           μ * p.ψ * hTe
      · rw [hsp_s, hsm_s, hz3, hz4]
        linear_combination (1 - μ) * (1 + p.ψ) * ihz_o + (1 - μ) * p.ψ * (p.ψ - (p.R - 1)) * ihb_o -
                           (1 - μ) * p.ψ * hTo - hsh_o
      · rw [hsp_s, hsm_s, hb3, hb4]
        linear_combination -ihz_o + (p.R - p.ψ) * ihb_o + hTo
      · rw [hsp_s, hsm_s, hτ3, hτ4]
        linear_combination ihτ_o - μ * (1 + p.ψ) * ihz_o - μ * p.ψ * (p.ψ - (p.R - 1)) * ihb_o +
                           μ * p.ψ * hTo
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
    rw [hτ2_p, hτ2_sp, hps_ψ, hps_R, hps_b₀,
        h1_p.1, h1_p.2.1, h1_p.2.2.1, h1_p.2.2.2,
        h1_sp.1, h1_sp.2.1, h1_sp.2.2.1, h1_sp.2.2.2]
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
    have hp' : τp (k + 1) = τsp (k + 1) + e (k + 1) := hp
    have hm' : τm (k + 1) = τsm (k + 1) + e (k + 1) := hm
    have hsm : τsm (k + 1) = 2 * p.τ₀ - τsp (k + 1) := by linarith [hsym]
    unfold quadLoss
    rw [hp', hm', hsm]
    ring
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
    rw [tsum_congr hpara]
    rw [hsum_quad.tsum_add hsum_lin.summable, hsum_lin.tsum_eq, add_zero]
  have hterm1 : barroWeight p.R 1 * ((1 / 2) * e 2 ^ 2) =
      (p.R - 1) * μ ^ 2 * (p.θ_neg - p.θ_pos) ^ 2 * δ ^ 2 / (8 * p.R ^ 2) := by
    unfold barroWeight; rw [he2]
    have hRne : p.R ≠ 0 := ne_of_gt (by linarith)
    rw [inv_pow]
    field_simp [hRne]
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
  · rcases recurrent_cycle_orbit_decomposition ps μ δ hR heq0 h_exo h_ατ hμ0 hμ1 hψ_ub hcorr hδ with
      ⟨u_s, hgp_s, hz_s, hb_s⟩
    have hτ_eq : ∀ k : ℕ, (traj_sym (2 * k)).τ =
        p.τ₀ + cointError ps (traj_sym (2 * k)) + p.ψ * ((traj_sym (2 * k)).b - p.b₀) := by
      intro k
      have h1 : (traj_sym (2 * k)).g_pos = (k : ℝ) * δ := (hgp_s k).1
      have h2 : (traj_sym (2 * k)).g_neg = -((k : ℝ) * δ) := (hgp_s k).2
      have hθ_eq : ps.θ_pos = ps.θ_neg := rfl
      have hτ0 : ps.τ₀ = p.τ₀ := rfl
      have hb0 : ps.b₀ = p.b₀ := rfl
      have hψ0 : ps.ψ = p.ψ := rfl
      unfold cointError targetRev
      rw [h1, h2, hτ0, hb0, hψ0, hθ_eq]
      ring
    have hslope0 : (ps.θ_neg - ps.θ_pos) * δ / (ps.ψ - (ps.R - 1)) = 0 := by
      have hθ_eq : ps.θ_pos = ps.θ_neg := rfl
      rw [hθ_eq, sub_self, zero_mul, zero_div]
    have hb0 : ps.b₀ = p.b₀ := rfl
    have hb_s' : Tendsto (fun k => (traj_sym (2 * k)).b - p.b₀) atTop (𝓝 u_s.2) := by
      change Tendsto (fun k => (run ps (steadyState ps) (recurrentCycleShock δ) (2 * k)).b - p.b₀) atTop (𝓝 u_s.2)
      simpa only [hslope0, mul_zero, sub_zero, hb0] using hb_s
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
  · rcases recurrent_cycle_orbit_decomposition p μ δ hR heq0 h_exo h_ατ hμ0 hμ1 hψ_ub hcorr hδ with
      ⟨u_t, hgp_t, hz_t, hb_t⟩
    set slope := (p.θ_neg - p.θ_pos) * δ / (p.ψ - (p.R - 1))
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
    set target_τ := max 2 (|M| + 1)
    obtain ⟨K1, hK1⟩ := exists_nat_gt ((target_τ - (p.τ₀ + u_t.1 + p.ψ * u_t.2 - 1)) / tax_slope)
    set k := max K0 K1
    refine ⟨2 * k, ?_⟩
    have h1 := hK0 k (le_max_left K0 K1)
    have h2 : (target_τ - (p.τ₀ + u_t.1 + p.ψ * u_t.2 - 1)) / tax_slope < (k : ℝ) :=
      lt_of_lt_of_le hK1 (Nat.cast_le.mpr (le_max_right K0 K1))
    rw [div_lt_iff₀ hts_pos] at h2
    have hτ_big : target_τ < (traj_tilt (2 * k)).τ := by rw [hτ_eq k]; linarith
    have ht_ge2 : 2 ≤ target_τ := le_max_left _ _
    have ht_gtM : M < target_τ :=
      lt_of_le_of_lt (le_abs_self M) (lt_of_lt_of_le (by linarith) (le_max_right _ _))
    have hτ_gt2 : 2 < (traj_tilt (2 * k)).τ := lt_of_le_of_lt ht_ge2 hτ_big
    have hquad : (traj_tilt (2 * k)).τ < (1 / 2) * (traj_tilt (2 * k)).τ ^ 2 := by
      have hpos_prod : 0 < ((traj_tilt (2 * k)).τ - 2) * (traj_tilt (2 * k)).τ :=
        mul_pos (by linarith) (by linarith)
      have hexp : ((traj_tilt (2 * k)).τ - 2) * (traj_tilt (2 * k)).τ =
          (traj_tilt (2 * k)).τ ^ 2 - 2 * (traj_tilt (2 * k)).τ := by ring
      linarith
    unfold quadLoss
    linarith

end

end TSHTT.FiscalModel
