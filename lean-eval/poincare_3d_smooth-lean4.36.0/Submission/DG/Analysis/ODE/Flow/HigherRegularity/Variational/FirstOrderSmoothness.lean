-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/ODE/Flow/C1Regularity/JointFrechetDerivative.lean, DifferentialGeometry/Analysis/ODE/Flow/C1Regularity/ContDiffOnOne.lean, DifferentialGeometry/Analysis/ODE/Flow/HigherRegularity/FiniteOrder.lean, DifferentialGeometry/Analysis/ODE/Flow/HigherRegularity/Variational/FiniteOrder.lean, DifferentialGeometry/Analysis/ODE/Flow/HigherRegularity/Variational/OrbitComparison.lean, DifferentialGeometry/Analysis/ODE/Flow/HigherRegularity/Variational/FirstOrderSmoothness.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.ODE.Flow.C1Regularity.FrechetDerivative
import Mathlib.Analysis.ODE.Gronwall

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/C1Regularity/JointFrechetDerivative.lean ======
section


noncomputable section

open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal

namespace DifferentialGeometry
namespace Analysis
namespace ODE
namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

section MainTheorem

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}


theorem hasFDerivAt_flow_jointly_of_isLocalFlow
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hsub : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin tmax)
    (hA_bd : ∀ τ ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f τ) (Φ ⟨x₀, τ⟩)‖ ≤ M)
    (hr : 0 < r)
    {t : ℝ} (ht : t ∈ Ioo (t₀ - T) (t₀ + T)) :
    HasFDerivAt Φ
      (((variationalLinearMapAt (f := f) (α := fun s => Φ ⟨x₀, s⟩) (t₀ := t₀)
            hT hM hMT
            ((hΦ.continuousOn_fderiv_along_orbit hf_C1 x₀
              (Metric.mem_closedBall_self (le_of_lt (by exact_mod_cast hr)))).mono hsub)
            hA_bd (Ioo_subset_Icc_self ht))).coprod
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (f t (Φ ⟨x₀, t⟩))))
      (x₀, t) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hx₀_in_ball : x₀ ∈ closedBall x₀ r := Metric.mem_closedBall_self (le_of_lt hr')
  set hA_cont :=
    (hΦ.continuousOn_fderiv_along_orbit hf_C1 x₀ hx₀_in_ball).mono hsub with hA_cont_def
  have ht_Icc : t ∈ Icc (t₀ - T) (t₀ + T) := Ioo_subset_Icc_self ht
  set Lmap := variationalLinearMapAt (f := f) (α := fun s => Φ ⟨x₀, s⟩) (t₀ := t₀)
    hT hM hMT hA_cont hA_bd ht_Icc with hLmap_def
  have h_space :=
    hasFDerivAt_flow_at_initial_of_isLocalFlow hΦ hf_C1 hT hM hMT hsub hA_bd hr ht_Icc
  set Ltime : ℝ →L[ℝ] E :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (f t (Φ ⟨x₀, t⟩)) with hLtime_def
  set Ljoint : (E × ℝ) →L[ℝ] E := Lmap.coprod Ltime with hLjoint_def
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set c2 : ℝ := c / 2 with hc2_def
  have hc2_pos : 0 < c2 := by positivity
  have hf_cont_pt : ContinuousAt (uncurry f) (t, Φ ⟨x₀, t⟩) :=
    hf_C1.continuousOn.continuousAt (IsOpen.mem_nhds isOpen_univ (mem_univ _))
  rcases Metric.continuousAt_iff.mp hf_cont_pt c2 hc2_pos with ⟨η_f, hη_f_pos, hη_f⟩
  have hΦ_cont_pt : ContinuousWithinAt Φ
      (closedBall x₀ r ×ˢ Icc tmin tmax) (x₀, t) := by
    apply hΦ.continuousOn
    exact ⟨hx₀_in_ball, hsub ht_Icc⟩
  rw [Metric.continuousWithinAt_iff] at hΦ_cont_pt
  set η_half : ℝ := η_f / 2 with hη_half_def
  have hη_half_pos : 0 < η_half := by positivity
  have hη_half_lt : η_half < η_f := by linarith
  rcases hΦ_cont_pt η_half hη_half_pos with ⟨ρ₀, hρ₀_pos, hΦ_close⟩
  set ρ_t_raw : ℝ := min ((t - (t₀ - T)) / 2) (((t₀ + T) - t) / 2) with hρ_t_raw_def
  have hρ_t_raw_pos : 0 < ρ_t_raw := by
    refine lt_min ?_ ?_
    · have h : 0 < t - (t₀ - T) := by linarith [ht.1]
      linarith
    · have h : 0 < (t₀ + T) - t := by linarith [ht.2]
      linarith
  have h_t_minus_ρ_t_raw : t₀ - T ≤ t - ρ_t_raw := by
    have h1 : ρ_t_raw ≤ (t - (t₀ - T)) / 2 := min_le_left _ _
    linarith
  have h_t_plus_ρ_t_raw : t + ρ_t_raw ≤ t₀ + T := by
    have h1 : ρ_t_raw ≤ ((t₀ + T) - t) / 2 := min_le_right _ _
    linarith
  have h_space_io := (hasFDerivAt_iff_isLittleO_nhds_zero.mp h_space)
  rw [Asymptotics.isLittleO_iff] at h_space_io
  have h_space_c2 := h_space_io hc2_pos
  rcases Filter.eventually_iff_exists_mem.mp h_space_c2 with ⟨U_space, hU_space_mem, hU_space⟩
  rcases Metric.mem_nhds_iff.mp hU_space_mem with ⟨ρ_s, hρ_s_pos, hρ_s_sub⟩
  set ρ : ℝ := min (min ((r : ℝ)) ρ_s) (min (min ρ_t_raw ρ₀) η_half) with hρ_def
  have hρ_pos : 0 < ρ := by
    refine lt_min (lt_min hr' hρ_s_pos) (lt_min (lt_min hρ_t_raw_pos hρ₀_pos) hη_half_pos)
  refine Filter.eventually_iff_exists_mem.mpr
    ⟨Metric.ball (0 : E × ℝ) ρ, Metric.ball_mem_nhds _ hρ_pos, fun p hp => ?_⟩
  rw [mem_ball_zero_iff] at hp
  rcases p with ⟨δ, s⟩
  have hp_norm : ‖(δ, s)‖ < ρ := hp
  rw [Prod.norm_def] at hp_norm
  have hδ_norm : ‖δ‖ < ρ := lt_of_le_of_lt (le_max_left _ _) hp_norm
  have hs_norm_real : ‖s‖ < ρ := lt_of_le_of_lt (le_max_right _ _) hp_norm
  have hs_abs : |s| < ρ := hs_norm_real
  have hδ_lt_r' : ‖δ‖ < (r : ℝ) :=
    lt_of_lt_of_le hδ_norm (le_trans (min_le_left _ _) (min_le_left _ _))
  have hδ_lt_ρ_s : ‖δ‖ < ρ_s :=
    lt_of_lt_of_le hδ_norm (le_trans (min_le_left _ _) (min_le_right _ _))
  have hs_lt_ρ_t_raw : |s| < ρ_t_raw :=
    lt_of_lt_of_le hs_abs (le_trans (min_le_right _ _) (le_trans (min_le_left _ _)
      (min_le_left _ _)))
  have hδ_lt_ρ₀ : ‖δ‖ < ρ₀ :=
    lt_of_lt_of_le hδ_norm (le_trans (min_le_right _ _) (le_trans (min_le_left _ _)
      (min_le_right _ _)))
  have hs_lt_ρ₀ : |s| < ρ₀ :=
    lt_of_lt_of_le hs_abs (le_trans (min_le_right _ _) (le_trans (min_le_left _ _)
      (min_le_right _ _)))
  have hs_lt_η_half : |s| < η_half :=
    lt_of_lt_of_le hs_abs (le_trans (min_le_right _ _) (min_le_right _ _))
  have hx_in_ball : x₀ + δ ∈ closedBall x₀ r := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact le_of_lt hδ_lt_r'
  have h_ab_sub_T : Icc (t - ρ_t_raw) (t + ρ_t_raw) ⊆ Icc (t₀ - T) (t₀ + T) := by
    intro u hu
    exact ⟨h_t_minus_ρ_t_raw.trans hu.1, hu.2.trans h_t_plus_ρ_t_raw⟩
  have h_ab_sub_tmin : Icc (t - ρ_t_raw) (t + ρ_t_raw) ⊆ Icc tmin tmax := h_ab_sub_T.trans hsub
  have hts_in_ab : t + s ∈ Icc (t - ρ_t_raw) (t + ρ_t_raw) := by
    refine ⟨?_, ?_⟩
    · have hs_ge : -(|s|) ≤ s := neg_abs_le _
      linarith [hs_lt_ρ_t_raw]
    · have hs_le : s ≤ |s| := le_abs_self _
      linarith [hs_lt_ρ_t_raw]
  have ht_in_ab : t ∈ Icc (t - ρ_t_raw) (t + ρ_t_raw) := by
    refine ⟨?_, ?_⟩ <;> linarith [hρ_t_raw_pos]
  set α : ℝ → E := fun u => Φ ⟨x₀ + δ, u⟩ with hα_def
  have hα_deriv : ∀ u ∈ Icc (t - ρ_t_raw) (t + ρ_t_raw),
      HasDerivWithinAt α (f u (α u)) (Icc (t - ρ_t_raw) (t + ρ_t_raw)) u := by
    intro u hu
    have hu_tmin : u ∈ Icc tmin tmax := h_ab_sub_tmin hu
    exact (hΦ.hasDerivWithinAt (x₀ + δ) hx_in_ball u hu_tmin).mono h_ab_sub_tmin
  set v₀ : E := f t (Φ ⟨x₀, t⟩) with hv₀_def
  set g : ℝ → E := fun u => α u - (u - t) • v₀ with hg_def
  have hg_deriv : ∀ u ∈ Icc (t - ρ_t_raw) (t + ρ_t_raw),
      HasDerivWithinAt g (f u (α u) - v₀) (Icc (t - ρ_t_raw) (t + ρ_t_raw)) u := by
    intro u hu
    have hsubconst :
        HasDerivWithinAt (fun u : ℝ => (u - t) • v₀) v₀
          (Icc (t - ρ_t_raw) (t + ρ_t_raw)) u := by
      have h_lin : HasDerivWithinAt (fun u : ℝ => u - t) (1 : ℝ)
          (Icc (t - ρ_t_raw) (t + ρ_t_raw)) u := by
        have hid : HasDerivAt (fun u : ℝ => u - t) ((1 : ℝ) - 0) u :=
          (hasDerivAt_id' u).sub (hasDerivAt_const u t)
        rw [sub_zero] at hid
        exact hid.hasDerivWithinAt
      have hsmul := h_lin.smul_const v₀
      simpa using hsmul
    exact (hα_deriv u hu).sub hsubconst
  set u_lo : ℝ := min t (t + s) with hu_lo_def
  set u_hi : ℝ := max t (t + s) with hu_hi_def
  have hu_lo_le_t : u_lo ≤ t := min_le_left _ _
  have ht_le_u_hi : t ≤ u_hi := le_max_left _ _
  have hu_lo_le_ts : u_lo ≤ t + s := min_le_right _ _
  have hts_le_u_hi : t + s ≤ u_hi := le_max_right _ _
  have hu_lo_le_u_hi : u_lo ≤ u_hi := hu_lo_le_t.trans ht_le_u_hi
  have h_uloIcc : t - ρ_t_raw ≤ u_lo := by
    rw [hu_lo_def, le_min_iff]
    refine ⟨by linarith [hρ_t_raw_pos], ?_⟩
    have hs_ge : -(|s|) ≤ s := neg_abs_le _
    linarith [hs_lt_ρ_t_raw]
  have h_uhiIcc : u_hi ≤ t + ρ_t_raw := by
    rw [hu_hi_def, max_le_iff]
    refine ⟨by linarith [hρ_t_raw_pos], ?_⟩
    have hs_le : s ≤ |s| := le_abs_self _
    linarith [hs_lt_ρ_t_raw]
  have hseg_sub : Icc u_lo u_hi ⊆ Icc (t - ρ_t_raw) (t + ρ_t_raw) := by
    intro u hu
    exact ⟨h_uloIcc.trans hu.1, hu.2.trans h_uhiIcc⟩
  have h_segment_dist : ∀ u ∈ Icc u_lo u_hi, |u - t| ≤ |s| := by
    intro u hu
    rcases le_or_gt 0 s with hs_nn | hs_neg
    · have hlo : u_lo = t := min_eq_left (by linarith)
      have hhi : u_hi = t + s := max_eq_right (by linarith)
      rw [hlo, hhi] at hu
      have h1 : t ≤ u := hu.1
      have h2 : u ≤ t + s := hu.2
      have h3 : 0 ≤ u - t := by linarith
      have h4 : u - t ≤ s := by linarith
      rw [abs_of_nonneg h3]
      have habs_s : |s| = s := abs_of_nonneg hs_nn
      rw [habs_s]; exact h4
    · have hlo : u_lo = t + s := min_eq_right (by linarith)
      have hhi : u_hi = t := max_eq_left (by linarith)
      rw [hlo, hhi] at hu
      have h1 : t + s ≤ u := hu.1
      have h2 : u ≤ t := hu.2
      have h3 : u - t ≤ 0 := by linarith
      have h4 : -(u - t) ≤ -s := by linarith
      rw [abs_of_nonpos h3]
      have habs_s : |s| = -s := abs_of_neg hs_neg
      rw [habs_s]; exact h4
  have hpair_dist_segment : ∀ u ∈ Icc u_lo u_hi,
      dist ((x₀ + δ, u) : E × ℝ) (x₀, t) < ρ₀ := by
    intro u hu
    rw [Prod.dist_eq]
    have h1 : dist (x₀ + δ) x₀ = ‖δ‖ := by
      rw [dist_eq_norm, add_sub_cancel_left]
    have h2 : dist u t = |u - t| := Real.dist_eq u t
    rw [h1, h2]
    have h3 : ‖δ‖ < ρ₀ := hδ_lt_ρ₀
    have h4 : |u - t| < ρ₀ := lt_of_le_of_lt (h_segment_dist u hu) hs_lt_ρ₀
    exact max_lt h3 h4
  have hΦ_segment : ∀ u ∈ Icc u_lo u_hi,
      dist (α u) (Φ ⟨x₀, t⟩) < η_half := by
    intro u hu
    have hpair_in : (x₀ + δ, u) ∈ closedBall x₀ r ×ˢ Icc tmin tmax := by
      refine ⟨hx_in_ball, ?_⟩
      exact h_ab_sub_tmin (hseg_sub hu)
    exact hΦ_close hpair_in (hpair_dist_segment u hu)
  have hpair_dist_f : ∀ u ∈ Icc u_lo u_hi,
      dist ((u, α u) : ℝ × E) (t, Φ ⟨x₀, t⟩) < η_f := by
    intro u hu
    rw [Prod.dist_eq]
    have h1 : dist u t = |u - t| := Real.dist_eq u t
    rw [h1]
    have hu_t : |u - t| < η_half := by
      have h_le : |u - t| ≤ |s| := h_segment_dist u hu
      exact lt_of_le_of_lt h_le hs_lt_η_half
    have h2 : dist (α u) (Φ ⟨x₀, t⟩) < η_half := hΦ_segment u hu
    have h3 : max (|u - t|) (dist (α u) (Φ ⟨x₀, t⟩)) < η_half := max_lt hu_t h2
    exact lt_trans h3 hη_half_lt
  have hf_close_segment : ∀ u ∈ Icc u_lo u_hi, ‖f u (α u) - v₀‖ ≤ c2 := by
    intro u hu
    have hd := hpair_dist_f u hu
    have h := hη_f hd
    rw [dist_eq_norm] at h
    change ‖f u (α u) - v₀‖ ≤ c2
    exact le_of_lt h
  have hg_deriv_segment : ∀ u ∈ Icc u_lo u_hi,
      HasDerivWithinAt g (f u (α u) - v₀) (Icc u_lo u_hi) u := fun u hu =>
    (hg_deriv u (hseg_sub hu)).mono hseg_sub
  have hf_segment_bound : ∀ u ∈ Ico u_lo u_hi, ‖f u (α u) - v₀‖ ≤ c2 := fun u hu =>
    hf_close_segment u ⟨hu.1, le_of_lt hu.2⟩
  have h_mvt :=
    norm_image_sub_le_of_norm_deriv_le_segment' (f := g)
      (f' := fun u => f u (α u) - v₀) (C := c2) (a := u_lo) (b := u_hi)
      hg_deriv_segment hf_segment_bound u_hi (right_mem_Icc.mpr hu_lo_le_u_hi)
  have h_u_diff : u_hi - u_lo = |s| := by
    rcases le_or_gt 0 s with hs_nn | hs_neg
    · have hlo : u_lo = t := min_eq_left (by linarith)
      have hhi : u_hi = t + s := max_eq_right (by linarith)
      rw [hlo, hhi]
      rw [abs_of_nonneg hs_nn]; ring
    · have hlo : u_lo = t + s := min_eq_right (by linarith)
      have hhi : u_hi = t := max_eq_left (by linarith)
      rw [hlo, hhi]
      rw [abs_of_neg hs_neg]; ring
  have h_time_residual : ‖α (t + s) - α t - s • v₀‖ ≤ c2 * |s| := by
    rcases le_or_gt 0 s with hs_nn | hs_neg
    · have hlo : u_lo = t := min_eq_left (by linarith)
      have hhi : u_hi = t + s := max_eq_right (by linarith)
      have h_mvt' : ‖g (t + s) - g t‖ ≤ c2 * (t + s - t) := by
        have := h_mvt
        rw [hlo, hhi] at this
        exact this
      have h_diff_eq : g (t + s) - g t = α (t + s) - α t - s • v₀ := by
        change (α (t + s) - (t + s - t) • v₀) - (α t - (t - t) • v₀)
            = α (t + s) - α t - s • v₀
        have h1 : t + s - t = s := by ring
        have h2 : t - t = (0 : ℝ) := by ring
        rw [h1, h2]; simp; abel
      rw [h_diff_eq] at h_mvt'
      have hs_eq : t + s - t = s := by ring
      rw [hs_eq] at h_mvt'
      rw [abs_of_nonneg hs_nn]; exact h_mvt'
    · have hlo : u_lo = t + s := min_eq_right (by linarith)
      have hhi : u_hi = t := max_eq_left (by linarith)
      have h_mvt' : ‖g t - g (t + s)‖ ≤ c2 * (t - (t + s)) := by
        have := h_mvt
        rw [hlo, hhi] at this
        exact this
      have h_diff_eq : g t - g (t + s) = -(α (t + s) - α t - s • v₀) := by
        change (α t - (t - t) • v₀) - (α (t + s) - (t + s - t) • v₀)
            = -(α (t + s) - α t - s • v₀)
        have h1 : t - t = (0 : ℝ) := by ring
        have h2 : t + s - t = s := by ring
        rw [h1, h2]
        simp
        abel
      rw [h_diff_eq, norm_neg] at h_mvt'
      have hs_eq : t - (t + s) = -s := by ring
      rw [hs_eq] at h_mvt'
      rw [abs_of_neg hs_neg]; exact h_mvt'
  have h_space_piece : ‖Φ ⟨x₀ + δ, t⟩ - Φ ⟨x₀, t⟩ - Lmap δ‖ ≤ c2 * ‖δ‖ := by
    have hδ_in_U : δ ∈ U_space :=
      hρ_s_sub (by rw [mem_ball_zero_iff]; exact hδ_lt_ρ_s)
    have h := hU_space δ hδ_in_U
    exact h
  have h_total :
      ‖Φ ⟨x₀ + δ, t + s⟩ - Φ ⟨x₀, t⟩ - Lmap δ - s • v₀‖
        ≤ c2 * ‖δ‖ + c2 * |s| := by
    have h_decomp :
        Φ ⟨x₀ + δ, t + s⟩ - Φ ⟨x₀, t⟩ - Lmap δ - s • v₀
          = (α (t + s) - α t - s • v₀) + (Φ ⟨x₀ + δ, t⟩ - Φ ⟨x₀, t⟩ - Lmap δ) := by
      change Φ ⟨x₀ + δ, t + s⟩ - Φ ⟨x₀, t⟩ - Lmap δ - s • v₀
          = (Φ ⟨x₀ + δ, t + s⟩ - Φ ⟨x₀ + δ, t⟩ - s • v₀)
            + (Φ ⟨x₀ + δ, t⟩ - Φ ⟨x₀, t⟩ - Lmap δ)
      abel
    rw [h_decomp]
    have hnorm := norm_add_le (α (t + s) - α t - s • v₀)
      (Φ ⟨x₀ + δ, t⟩ - Φ ⟨x₀, t⟩ - Lmap δ)
    have h_sum_le : c2 * |s| + c2 * ‖δ‖ ≤ c2 * ‖δ‖ + c2 * |s| := by linarith
    linarith [hnorm, h_time_residual, h_space_piece]
  have h_norm_pair : ‖(δ, s)‖ = max ‖δ‖ |s| := by
    rw [Prod.norm_def]
    rfl
  have h_δ_le : ‖δ‖ ≤ ‖(δ, s)‖ := by rw [h_norm_pair]; exact le_max_left _ _
  have h_s_le : |s| ≤ ‖(δ, s)‖ := by rw [h_norm_pair]; exact le_max_right _ _
  have h_final : c2 * ‖δ‖ + c2 * |s| ≤ c * ‖(δ, s)‖ := by
    have hsum : c2 * ‖δ‖ + c2 * |s| ≤ c2 * ‖(δ, s)‖ + c2 * ‖(δ, s)‖ := by
      have h1 : c2 * ‖δ‖ ≤ c2 * ‖(δ, s)‖ :=
        mul_le_mul_of_nonneg_left h_δ_le (le_of_lt hc2_pos)
      have h2 : c2 * |s| ≤ c2 * ‖(δ, s)‖ :=
        mul_le_mul_of_nonneg_left h_s_le (le_of_lt hc2_pos)
      linarith
    have hkey : c2 * ‖(δ, s)‖ + c2 * ‖(δ, s)‖ = c * ‖(δ, s)‖ := by
      rw [hc2_def]; ring
    linarith
  have h_Ljoint : Ljoint (δ, s) = Lmap δ + s • v₀ := by
    rw [hLjoint_def, hLtime_def]
    simp [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply]
  have h_goal_eq :
      Φ ((x₀, t) + (δ, s)) - Φ (x₀, t) - Ljoint (δ, s)
        = Φ ⟨x₀ + δ, t + s⟩ - Φ ⟨x₀, t⟩ - Lmap δ - s • v₀ := by
    rw [h_Ljoint]
    change Φ ⟨x₀ + δ, t + s⟩ - Φ ⟨x₀, t⟩ - (Lmap δ + s • v₀) = _
    abel
  rw [h_goal_eq]
  exact le_trans h_total h_final

end MainTheorem

end Flow
end ODE
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/C1Regularity/JointFrechetDerivative.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/C1Regularity/ContDiffOnOne.lean ======
section



noncomputable section

open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal

namespace DifferentialGeometry
namespace Analysis
namespace ODE
namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

namespace IsLocalFlow

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

omit [CompleteSpace E] in
lemma restrict_center
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    {x₁ : E} {r' : ℝ≥0}
    (hsub : closedBall x₁ (r' : ℝ) ⊆ closedBall x₀ (r : ℝ)) :
    IsLocalFlow f t₀ x₁ r' tmin tmax Φ where
  minTime_le_initial := hΦ.minTime_le_initial
  initial_le_maxTime := hΦ.initial_le_maxTime
  apply_initial := fun x hx => hΦ.apply_initial x (hsub hx)
  hasDerivWithinAt := fun x hx t ht => hΦ.hasDerivWithinAt x (hsub hx) t ht
  continuousOn := hΦ.continuousOn.mono (fun p hp => ⟨hsub hp.1, hp.2⟩)
  exists_lipschitz := by
    obtain ⟨L, hL⟩ := hΦ.exists_lipschitz
    exact ⟨L, fun t ht => (hL t ht).mono hsub⟩

omit [CompleteSpace E] in
lemma restrict_center_of_norm_le
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    {x₁ : E} {r' : ℝ≥0}
    (hd : dist x₁ x₀ + (r' : ℝ) ≤ (r : ℝ)) :
    IsLocalFlow f t₀ x₁ r' tmin tmax Φ := by
  apply hΦ.restrict_center
  intro y hy
  rw [mem_closedBall] at hy ⊢
  have := dist_triangle y x₁ x₀
  linarith

end IsLocalFlow

section JointPointwise

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

theorem hasFDerivAt_flow_jointly_at
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hsub : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin tmax)
    {ρ r' : ℝ≥0} (hr' : 0 < r')
    (hρρ' : (ρ : ℝ) + (r' : ℝ) ≤ (r : ℝ))
    (hA_bd : ∀ x ∈ closedBall x₀ (ρ : ℝ), ∀ τ ∈ Icc (t₀ - T) (t₀ + T),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M)
    {x : E} (hx : x ∈ closedBall x₀ (ρ : ℝ))
    {t : ℝ} (ht : t ∈ Ioo (t₀ - T) (t₀ + T)) :
    HasFDerivAt Φ
      (((variationalLinearMapAt (f := f) (α := fun s => Φ ⟨x, s⟩) (t₀ := t₀)
            hT hM hMT
            (((((hΦ.restrict_center_of_norm_le
                (x₁ := x) (r' := r') (by
                  rw [mem_closedBall] at hx
                  linarith))).continuousOn_fderiv_along_orbit hf_C1 x
              (Metric.mem_closedBall_self (by exact_mod_cast (le_of_lt hr'))))).mono hsub)
            (fun τ hτ => hA_bd x hx τ hτ) (Ioo_subset_Icc_self ht))).coprod
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (f t (Φ ⟨x, t⟩))))
      (x, t) := by
  have hΦ' := hΦ.restrict_center_of_norm_le (x₁ := x) (r' := r') (by
    rw [mem_closedBall] at hx
    have hx_le : dist x x₀ ≤ (ρ : ℝ) := hx
    linarith)
  exact hasFDerivAt_flow_jointly_of_isLocalFlow hΦ' hf_C1 hT hM hMT hsub
    (fun τ hτ => hA_bd x hx τ hτ) hr' ht

end JointPointwise

section GronwallCompare

variable {f : ℝ → E → E} {t₀ : ℝ}

omit [CompleteSpace E] in
theorem variationalSolution_compare_norm
    {α₁ α₂ : ℝ → E} {T M ε : ℝ}
    (hT : 0 < T) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hA₂_bd : ∀ τ ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f τ) (α₂ τ)‖ ≤ M)
    (hA₁_bd : ∀ τ ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f τ) (α₁ τ)‖ ≤ M)
    (hA_diff : ∀ τ ∈ Icc (t₀ - T) (t₀ + T),
      ‖fderiv ℝ (f τ) (α₁ τ) - fderiv ℝ (f τ) (α₂ τ)‖ ≤ ε)
    {δ : E} {y₁ y₂ : ℝ → E}
    (h₁ : IsVariationalSolutionOn f α₁ δ t₀ y₁ (Icc (t₀ - T) (t₀ + T)))
    (h₂ : IsVariationalSolutionOn f α₂ δ t₀ y₂ (Icc (t₀ - T) (t₀ + T))) :
    ∀ t ∈ Icc (t₀ - T) (t₀ + T),
      ‖y₁ t - y₂ t‖ ≤ ε * ‖δ‖ * exp (M * T) * T * exp (M * T) := by
  intro t ht
  set A₁ : ℝ → E →L[ℝ] E := fun τ => fderiv ℝ (f τ) (α₁ τ)
  set A₂ : ℝ → E →L[ℝ] E := fun τ => fderiv ℝ (f τ) (α₂ τ)
  have hy₁_bd : ∀ τ ∈ Icc (t₀ - T) (t₀ + T), ‖y₁ τ‖ ≤ ‖δ‖ * exp (M * T) :=
    IsVariationalSolutionOn.norm_le_exp_of_mem_Icc (le_of_lt hT) hM h₁ hA₁_bd
  set w : ℝ → E := fun τ => y₁ τ - y₂ τ
  have hbound_aux : ∀ τ ∈ Icc (t₀ - T) (t₀ + T),
      ‖A₁ τ (y₁ τ) - A₂ τ (y₂ τ)‖ ≤ M * ‖w τ‖ + ε * (‖δ‖ * exp (M * T)) := by
    intro τ hτ
    have hsplit : A₁ τ (y₁ τ) - A₂ τ (y₂ τ)
        = A₂ τ (y₁ τ - y₂ τ) + (A₁ τ - A₂ τ) (y₁ τ) := by
      rw [sub_apply, ContinuousLinearMap.map_sub]
      abel
    rw [hsplit]
    have h_nrm := norm_add_le (A₂ τ (y₁ τ - y₂ τ)) ((A₁ τ - A₂ τ) (y₁ τ))
    have h_A₂ : ‖A₂ τ (y₁ τ - y₂ τ)‖ ≤ M * ‖w τ‖ := by
      calc ‖A₂ τ (y₁ τ - y₂ τ)‖ ≤ ‖A₂ τ‖ * ‖y₁ τ - y₂ τ‖ := (A₂ τ).le_opNorm _
        _ ≤ M * ‖y₁ τ - y₂ τ‖ := by have := hA₂_bd τ hτ; gcongr
        _ = M * ‖w τ‖ := rfl
    have h_diff : ‖(A₁ τ - A₂ τ) (y₁ τ)‖ ≤ ε * (‖δ‖ * exp (M * T)) := by
      calc ‖(A₁ τ - A₂ τ) (y₁ τ)‖ ≤ ‖A₁ τ - A₂ τ‖ * ‖y₁ τ‖ := (A₁ τ - A₂ τ).le_opNorm _
        _ ≤ ε * (‖δ‖ * exp (M * T)) := by
            have h1 := hA_diff τ hτ
            have h2 := hy₁_bd τ hτ
            exact mul_le_mul h1 h2 (norm_nonneg _) hε
    linarith
  have heps_nn : 0 ≤ ε * (‖δ‖ * exp (M * T)) :=
    mul_nonneg hε (mul_nonneg (norm_nonneg _) (le_of_lt (exp_pos _)))
  have hreduce : ∀ {s : ℝ}, 0 ≤ s → s ≤ T → s * exp (M * s) ≤ T * exp (M * T) := by
    intro s hs₀ hsT
    have hexp_le : exp (M * s) ≤ exp (M * T) := by
      apply exp_le_exp.mpr; nlinarith
    calc s * exp (M * s) ≤ T * exp (M * s) := by
          apply mul_le_mul_of_nonneg_right hsT (le_of_lt (exp_pos _))
      _ ≤ T * exp (M * T) := by
          apply mul_le_mul_of_nonneg_left hexp_le (le_of_lt hT)
  have hreduce_full : ∀ {s : ℝ}, 0 ≤ s → s ≤ T →
      gronwallBound 0 M (ε * (‖δ‖ * exp (M * T))) s
        ≤ ε * ‖δ‖ * exp (M * T) * T * exp (M * T) := by
    intro s hs₀ hsT
    rcases lt_or_eq_of_le hM with hM_pos | hM_zero
    · have hgb := gronwallBound_zero_le hM_pos heps_nn hs₀
      have hred := hreduce hs₀ hsT
      have hbase_nn : 0 ≤ ε * (‖δ‖ * exp (M * T)) := heps_nn
      have hbd : ε * (‖δ‖ * exp (M * T)) * s * exp (M * s)
          = ε * (‖δ‖ * exp (M * T)) * (s * exp (M * s)) := by ring
      have hbd2 : ε * (‖δ‖ * exp (M * T)) * (s * exp (M * s))
          ≤ ε * (‖δ‖ * exp (M * T)) * (T * exp (M * T)) :=
        mul_le_mul_of_nonneg_left hred hbase_nn
      have hfinal : ε * (‖δ‖ * exp (M * T)) * (T * exp (M * T))
          = ε * ‖δ‖ * exp (M * T) * T * exp (M * T) := by ring
      linarith
    · have hM_eq : M = 0 := hM_zero.symm
      subst hM_eq
      have hgb : gronwallBound 0 0 (ε * (‖δ‖ * exp (0 * T))) s
          = ε * (‖δ‖ * exp (0 * T)) * s := by
        rw [gronwallBound_K0]; simp
      rw [hgb]
      have hexp0 : exp (0 * T) = 1 := by rw [zero_mul, exp_zero]
      rw [hexp0, mul_one]
      have hgoal : ε * ‖δ‖ * exp (0 * T) * T * exp (0 * T) = ε * ‖δ‖ * T := by
        rw [hexp0]; ring
      have h1 : ε * ‖δ‖ * s ≤ ε * ‖δ‖ * T :=
        mul_le_mul_of_nonneg_left hsT (mul_nonneg hε (norm_nonneg _))
      linarith
  rcases le_or_gt t₀ t with htge | htlt
  · have hsub_R : Icc t₀ (t₀ + T) ⊆ Icc (t₀ - T) (t₀ + T) := Icc_subset_Icc_left (by linarith)
    have hw_cont : ContinuousOn w (Icc t₀ (t₀ + T)) :=
      (h₁.continuousOn.sub h₂.continuousOn).mono hsub_R
    have hw_d : ∀ τ ∈ Ico t₀ (t₀ + T),
        HasDerivWithinAt w (A₁ τ (y₁ τ) - A₂ τ (y₂ τ)) (Ici τ) τ := by
      intro τ hτ
      have hτ_in : τ ∈ Icc (t₀ - T) (t₀ + T) := hsub_R ⟨hτ.1, le_of_lt hτ.2⟩
      have hτ_Ico : τ ∈ Ico (t₀ - T) (t₀ + T) := ⟨hτ_in.1, hτ.2⟩
      have hd₁ : HasDerivWithinAt y₁ (A₁ τ (y₁ τ)) (Ici τ) τ :=
        hasDerivWithinAt_Ici_of_Icc (h₁.2 τ hτ_in) hτ_Ico
      have hd₂ : HasDerivWithinAt y₂ (A₂ τ (y₂ τ)) (Ici τ) τ :=
        hasDerivWithinAt_Ici_of_Icc (h₂.2 τ hτ_in) hτ_Ico
      exact hd₁.sub hd₂
    have hbound_R : ∀ τ ∈ Ico t₀ (t₀ + T),
        ‖A₁ τ (y₁ τ) - A₂ τ (y₂ τ)‖ ≤ M * ‖w τ‖ + ε * (‖δ‖ * exp (M * T)) :=
      fun τ hτ => hbound_aux τ (hsub_R ⟨hτ.1, le_of_lt hτ.2⟩)
    have hw_initial : ‖w t₀‖ ≤ 0 := by
      simp [w, h₁.1, h₂.1]
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := w) (f' := fun τ => A₁ τ (y₁ τ) - A₂ τ (y₂ τ))
      (δ := 0) (K := M) (ε := ε * (‖δ‖ * exp (M * T)))
      hw_cont hw_d hw_initial hbound_R
    have ht_R : t ∈ Icc t₀ (t₀ + T) := ⟨htge, ht.2⟩
    have hgr_t := hgr t ht_R
    have hx_nn : 0 ≤ t - t₀ := by linarith
    have hx_le_T : t - t₀ ≤ T := by linarith [ht.2]
    exact le_trans hgr_t (hreduce_full hx_nn hx_le_T)
  · have hsub_L : Icc (t₀ - T) t₀ ⊆ Icc (t₀ - T) (t₀ + T) := Icc_subset_Icc_right (by linarith)
    set φ : ℝ → ℝ := fun s => 2 * t₀ - s
    set z : ℝ → E := w ∘ φ
    have hφ_cont : Continuous φ := by
      change Continuous (fun s : ℝ => 2 * t₀ - s); fun_prop
    have hφ_map : ∀ s ∈ Icc t₀ (t₀ + T), φ s ∈ Icc (t₀ - T) t₀ := by
      intro s hs
      refine ⟨?_, ?_⟩
      · change t₀ - T ≤ 2 * t₀ - s; linarith [hs.2]
      · change 2 * t₀ - s ≤ t₀; linarith [hs.1]
    have hz_cont : ContinuousOn z (Icc t₀ (t₀ + T)) := by
      apply ((h₁.continuousOn.sub h₂.continuousOn).mono hsub_L).comp hφ_cont.continuousOn
      intro s hs; exact hφ_map s hs
    have hw_dL : ∀ τ ∈ Ioc (t₀ - T) t₀,
        HasDerivWithinAt w (A₁ τ (y₁ τ) - A₂ τ (y₂ τ)) (Iic τ) τ := by
      intro τ hτ
      have hτ_in : τ ∈ Icc (t₀ - T) (t₀ + T) := hsub_L ⟨le_of_lt hτ.1, hτ.2⟩
      have hτ_Ioc : τ ∈ Ioc (t₀ - T) (t₀ + T) := ⟨hτ.1, by linarith [hτ.2]⟩
      have hd₁ : HasDerivWithinAt y₁ (A₁ τ (y₁ τ)) (Iic τ) τ :=
        hasDerivWithinAt_Iic_of_Icc (h₁.2 τ hτ_in) hτ_Ioc
      have hd₂ : HasDerivWithinAt y₂ (A₂ τ (y₂ τ)) (Iic τ) τ :=
        hasDerivWithinAt_Iic_of_Icc (h₂.2 τ hτ_in) hτ_Ioc
      exact hd₁.sub hd₂
    have hz_d : ∀ τ ∈ Ico t₀ (t₀ + T),
        HasDerivWithinAt z (-(A₁ (φ τ) (y₁ (φ τ)) - A₂ (φ τ) (y₂ (φ τ)))) (Ici τ) τ := by
      intro τ hτ
      have hreflect : φ τ ∈ Ioc (t₀ - T) t₀ := by
        refine ⟨?_, ?_⟩
        · change t₀ - T < 2 * t₀ - τ; linarith [hτ.2]
        · change 2 * t₀ - τ ≤ t₀; linarith [hτ.1]
      have hw_d_τ := hw_dL (φ τ) hreflect
      have hφ_d : HasDerivWithinAt φ (-1 : ℝ) (Ici τ) τ := by
        have h1 : HasDerivAt φ (-1 : ℝ) τ := by
          have h2 : HasDerivAt (fun s : ℝ => 2 * t₀ - s) (-1 : ℝ) τ := by
            exact (((hasDerivAt_const τ (2 * t₀)).sub (hasDerivAt_id τ)).congr_deriv
              (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
          exact h2
        exact h1.hasDerivWithinAt
      have hmaps : MapsTo φ (Ici τ) (Iic (φ τ)) := by
        intro s hs
        have hs_le : τ ≤ s := hs
        change 2 * t₀ - s ≤ 2 * t₀ - τ
        linarith
      have hcomp := HasDerivWithinAt.scomp (g₁ := w) (h := φ) τ hw_d_τ hφ_d hmaps
      convert hcomp using 1
      module
    have hbound_L : ∀ τ ∈ Ico t₀ (t₀ + T),
        ‖-(A₁ (φ τ) (y₁ (φ τ)) - A₂ (φ τ) (y₂ (φ τ)))‖
          ≤ M * ‖z τ‖ + ε * (‖δ‖ * exp (M * T)) := by
      intro τ hτ
      have hreflect : φ τ ∈ Icc (t₀ - T) (t₀ + T) := by
        refine ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      rw [norm_neg]
      have h := hbound_aux (φ τ) hreflect
      change ‖A₁ (φ τ) (y₁ (φ τ)) - A₂ (φ τ) (y₂ (φ τ))‖ ≤ M * ‖z τ‖ + ε * (‖δ‖ * exp (M * T))
      have h_w_z : w (φ τ) = z τ := rfl
      rw [h_w_z] at h
      exact h
    have hz_initial : ‖z t₀‖ ≤ 0 := by
      change ‖w (2 * t₀ - t₀)‖ ≤ 0
      have h0 : 2 * t₀ - t₀ = t₀ := by ring
      simp [w, h0, h₁.1, h₂.1]
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := z) (f' := fun τ => -(A₁ (φ τ) (y₁ (φ τ)) - A₂ (φ τ) (y₂ (φ τ))))
      (δ := 0) (K := M) (ε := ε * (‖δ‖ * exp (M * T)))
      hz_cont hz_d hz_initial hbound_L
    set τ' := 2 * t₀ - t
    have hτ'_in : τ' ∈ Icc t₀ (t₀ + T) := ⟨by linarith [htlt.le], by linarith [ht.1]⟩
    have hgr_τ' := hgr τ' hτ'_in
    have hz_τ' : z τ' = y₁ t - y₂ t := by
      change w (2 * t₀ - τ') = y₁ t - y₂ t
      have h0 : 2 * t₀ - τ' = t := by change 2 * t₀ - (2 * t₀ - t) = t; ring
      rw [h0]
    rw [hz_τ'] at hgr_τ'
    have hx_nn : 0 ≤ τ' - t₀ := by linarith [htlt.le]
    have hx_le_T : τ' - t₀ ≤ T := by change 2 * t₀ - t - t₀ ≤ T; linarith [ht.1]
    exact le_trans hgr_τ' (hreduce_full hx_nn hx_le_T)

omit [CompleteSpace E] in
theorem opNorm_sub_le_of_var
    {α₁ α₂ : ℝ → E} {T M ε : ℝ}
    (hT : 0 < T) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hA₂_bd : ∀ τ ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f τ) (α₂ τ)‖ ≤ M)
    (hA₁_bd : ∀ τ ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f τ) (α₁ τ)‖ ≤ M)
    (hA_diff : ∀ τ ∈ Icc (t₀ - T) (t₀ + T),
      ‖fderiv ℝ (f τ) (α₁ τ) - fderiv ℝ (f τ) (α₂ τ)‖ ≤ ε)
    {Y₁ Y₂ : ℝ → E →L[ℝ] E}
    (h₁ : ∀ δ, IsVariationalSolutionOn f α₁ δ t₀ (fun s => Y₁ s δ)
      (Icc (t₀ - T) (t₀ + T)))
    (h₂ : ∀ δ, IsVariationalSolutionOn f α₂ δ t₀ (fun s => Y₂ s δ)
      (Icc (t₀ - T) (t₀ + T))) :
    ∀ t ∈ Icc (t₀ - T) (t₀ + T),
      ‖Y₁ t - Y₂ t‖ ≤ ε * exp (M * T) * T * exp (M * T) := by
  intro t ht
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (mul_nonneg hε (le_of_lt (exp_pos _))) hT.le)
      (le_of_lt (exp_pos _)))
  intro δ
  rw [sub_apply]
  have hcompare := variationalSolution_compare_norm hT hM hε
    hA₂_bd hA₁_bd hA_diff (h₁ δ) (h₂ δ) t ht
  calc
    ‖Y₁ t δ - Y₂ t δ‖ ≤
        ε * ‖δ‖ * exp (M * T) * T * exp (M * T) := hcompare
    _ = (ε * exp (M * T) * T * exp (M * T)) * ‖δ‖ := by ring

end GronwallCompare

section VariationalCLMContinuity

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

lemma variationalLinearMapAt_opNorm_sub_bound
    {α₁ α₂ : ℝ → E} {T M ε : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1) (hε : 0 ≤ ε)
    (hA₁_cont : ContinuousOn (fun τ => fderiv ℝ (f τ) (α₁ τ)) (Icc (t₀ - T) (t₀ + T)))
    (hA₂_cont : ContinuousOn (fun τ => fderiv ℝ (f τ) (α₂ τ)) (Icc (t₀ - T) (t₀ + T)))
    (hA₁_bd : ∀ τ ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f τ) (α₁ τ)‖ ≤ M)
    (hA₂_bd : ∀ τ ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f τ) (α₂ τ)‖ ≤ M)
    (hA_diff : ∀ τ ∈ Icc (t₀ - T) (t₀ + T),
      ‖fderiv ℝ (f τ) (α₁ τ) - fderiv ℝ (f τ) (α₂ τ)‖ ≤ ε)
    {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) :
    ‖variationalLinearMapAt (f := f) (α := α₁) (t₀ := t₀) hT hM hMT hA₁_cont hA₁_bd ht
      - variationalLinearMapAt (f := f) (α := α₂) (t₀ := t₀) hT hM hMT hA₂_cont hA₂_bd ht‖
      ≤ ε * exp (M * T) * T * exp (M * T) := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (mul_nonneg hε (le_of_lt (exp_pos _))) (le_of_lt hT))
      (le_of_lt (exp_pos _)))
  intro δ
  set L₁ := variationalLinearMapAt (f := f) (α := α₁) (t₀ := t₀) hT hM hMT hA₁_cont hA₁_bd ht
  set L₂ := variationalLinearMapAt (f := f) (α := α₂) (t₀ := t₀) hT hM hMT hA₂_cont hA₂_bd ht
  set y₁ : ℝ → E := variationalSolutionFun (f := f) (α := α₁) hT hM hMT hA₁_cont hA₁_bd δ
  set y₂ : ℝ → E := variationalSolutionFun (f := f) (α := α₂) hT hM hMT hA₂_cont hA₂_bd δ
  have hL₁_eq : L₁ δ = y₁ t :=
    variationalLinearMapAt_apply hT hM hMT hA₁_cont hA₁_bd ht δ
  have hL₂_eq : L₂ δ = y₂ t :=
    variationalLinearMapAt_apply hT hM hMT hA₂_cont hA₂_bd ht δ
  have h_sub : (L₁ - L₂) δ = y₁ t - y₂ t := by
    rw [sub_apply, hL₁_eq, hL₂_eq]
  rw [h_sub]
  have h₁ := variationalSolutionFun_isSolution hT hM hMT hA₁_cont hA₁_bd δ
  have h₂ := variationalSolutionFun_isSolution hT hM hMT hA₂_cont hA₂_bd δ
  have hcompare := variationalSolution_compare_norm hT hM hε
    hA₂_bd hA₁_bd hA_diff h₁ h₂ t ht
  have hgoal :
      ε * ‖δ‖ * exp (M * T) * T * exp (M * T)
        = ε * exp (M * T) * T * exp (M * T) * ‖δ‖ := by ring
  linarith [hcompare, hgoal]

lemma variationalLinearMapAt_opNorm_time_lipschitz
    {α : ℝ → E} {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hA_cont : ContinuousOn (fun τ => fderiv ℝ (f τ) (α τ)) (Icc (t₀ - T) (t₀ + T)))
    (hA_bd : ∀ τ ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f τ) (α τ)‖ ≤ M)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (t₀ - T) (t₀ + T)) (ht₂ : t₂ ∈ Icc (t₀ - T) (t₀ + T)) :
    ‖variationalLinearMapAt (f := f) (α := α) (t₀ := t₀) hT hM hMT hA_cont hA_bd ht₁
      - variationalLinearMapAt (f := f) (α := α) (t₀ := t₀) hT hM hMT hA_cont hA_bd ht₂‖
      ≤ M * exp (M * T) * |t₁ - t₂| := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg hM (le_of_lt (exp_pos _))) (abs_nonneg _))
  intro δ
  set L₁ := variationalLinearMapAt (f := f) (α := α) (t₀ := t₀) hT hM hMT hA_cont hA_bd ht₁
  set L₂ := variationalLinearMapAt (f := f) (α := α) (t₀ := t₀) hT hM hMT hA_cont hA_bd ht₂
  set y : ℝ → E := variationalSolutionFun (f := f) (α := α) hT hM hMT hA_cont hA_bd δ
  have hL₁_eq : L₁ δ = y t₁ :=
    variationalLinearMapAt_apply hT hM hMT hA_cont hA_bd ht₁ δ
  have hL₂_eq : L₂ δ = y t₂ :=
    variationalLinearMapAt_apply hT hM hMT hA_cont hA_bd ht₂ δ
  have h_sub : (L₁ - L₂) δ = y t₁ - y t₂ := by
    rw [sub_apply, hL₁_eq, hL₂_eq]
  rw [h_sub]
  have hy_solution := variationalSolutionFun_isSolution hT hM hMT hA_cont hA_bd δ
  have hy_bd := fun τ (hτ : τ ∈ Icc (t₀ - T) (t₀ + T)) =>
    variationalSolutionFun_norm_le hT hM hMT hA_cont hA_bd δ hτ
  have hy_deriv_bd : ∀ τ ∈ Icc (t₀ - T) (t₀ + T),
      ‖(fderiv ℝ (f τ) (α τ)) (y τ)‖ ≤ M * exp (M * T) * ‖δ‖ := by
    intro τ hτ
    calc ‖(fderiv ℝ (f τ) (α τ)) (y τ)‖
        ≤ ‖fderiv ℝ (f τ) (α τ)‖ * ‖y τ‖ := (fderiv ℝ (f τ) (α τ)).le_opNorm _
      _ ≤ M * (exp (M * T) * ‖δ‖) := by
          apply mul_le_mul (hA_bd τ hτ) (hy_bd τ hτ) (norm_nonneg _) hM
      _ = M * exp (M * T) * ‖δ‖ := by ring
  set tlo : ℝ := min t₁ t₂
  set thi : ℝ := max t₁ t₂
  have htlo_le_thi : tlo ≤ thi := min_le_max
  have htlo_in : tlo ∈ Icc (t₀ - T) (t₀ + T) :=
    ⟨le_min ht₁.1 ht₂.1, (min_le_left _ _).trans ht₁.2⟩
  have hthi_in : thi ∈ Icc (t₀ - T) (t₀ + T) :=
    ⟨ht₁.1.trans (le_max_left _ _), max_le ht₁.2 ht₂.2⟩
  have hseg_sub : Icc tlo thi ⊆ Icc (t₀ - T) (t₀ + T) := fun τ hτ =>
    ⟨htlo_in.1.trans hτ.1, hτ.2.trans hthi_in.2⟩
  have hy_d_segment : ∀ τ ∈ Icc tlo thi,
      HasDerivWithinAt y ((fderiv ℝ (f τ) (α τ)) (y τ)) (Icc tlo thi) τ := fun τ hτ =>
    (hy_solution.2 τ (hseg_sub hτ)).mono hseg_sub
  have hy_d_segment_bd : ∀ τ ∈ Ico tlo thi,
      ‖(fderiv ℝ (f τ) (α τ)) (y τ)‖ ≤ M * exp (M * T) * ‖δ‖ := fun τ hτ =>
    hy_deriv_bd τ (hseg_sub ⟨hτ.1, le_of_lt hτ.2⟩)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := y) (f' := fun τ => (fderiv ℝ (f τ) (α τ)) (y τ))
    (C := M * exp (M * T) * ‖δ‖) (a := tlo) (b := thi)
    hy_d_segment hy_d_segment_bd thi (right_mem_Icc.mpr htlo_le_thi)
  have h_diff_eq : thi - tlo = |t₁ - t₂| := by
    rcases le_or_gt t₁ t₂ with h | h
    · have htlo : tlo = t₁ := min_eq_left h
      have hthi : thi = t₂ := max_eq_right h
      rw [htlo, hthi]
      rw [abs_sub_comm, abs_of_nonneg]; linarith
    · have htlo : tlo = t₂ := min_eq_right (le_of_lt h)
      have hthi : thi = t₁ := max_eq_left (le_of_lt h)
      rw [htlo, hthi, abs_of_nonneg]; linarith
  have h_y_diff_le : ‖y t₁ - y t₂‖ ≤ ‖y thi - y tlo‖ := by
    rcases le_or_gt t₁ t₂ with h | h
    · have htlo : tlo = t₁ := min_eq_left h
      have hthi : thi = t₂ := max_eq_right h
      rw [htlo, hthi]
      rw [show y t₁ - y t₂ = -(y t₂ - y t₁) by abel, norm_neg]
    · have htlo : tlo = t₂ := min_eq_right (le_of_lt h)
      have hthi : thi = t₁ := max_eq_left (le_of_lt h)
      rw [htlo, hthi]
  rw [h_diff_eq] at hmvt
  have hgoal : M * exp (M * T) * ‖δ‖ * |t₁ - t₂|
      = M * exp (M * T) * |t₁ - t₂| * ‖δ‖ := by ring
  linarith [hmvt, h_y_diff_le, hgoal]

end VariationalCLMContinuity

section JointContinuity

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

omit [CompleteSpace E] in
lemma continuousOn_fderiv_jointly
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {T : ℝ}
    (hsub : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin tmax)
    {ρ : ℝ} (hρ_le : ρ ≤ (r : ℝ)) :
    ContinuousOn (fun p : E × ℝ => fderiv ℝ (f p.2) (Φ ⟨p.1, p.2⟩))
      (closedBall x₀ ρ ×ˢ Icc (t₀ - T) (t₀ + T)) := by
  have hpartial : ContinuousOn (fun p : ℝ × E => fderiv ℝ (f p.1) p.2)
      (Set.univ : Set (ℝ × E)) := by
    have h := continuousOn_partialFDeriv_uncurry (f := f)
      (s := (Set.univ : Set ℝ)) (u := (Set.univ : Set E))
      (by rwa [Set.univ_prod_univ]) isOpen_univ isOpen_univ
    rwa [Set.univ_prod_univ] at h
  set K : Set (E × ℝ) := closedBall x₀ ρ ×ˢ Icc (t₀ - T) (t₀ + T)
  have hK_sub : K ⊆ closedBall x₀ r ×ˢ Icc tmin tmax := by
    intro p hp
    refine ⟨closedBall_subset_closedBall hρ_le hp.1, hsub hp.2⟩
  have hΦ_cont : ContinuousOn Φ K := hΦ.continuousOn.mono hK_sub
  have hmap : ContinuousOn (fun p : E × ℝ => ((p.2, Φ ⟨p.1, p.2⟩) : ℝ × E)) K := by
    apply ContinuousOn.prodMk
    · exact continuousOn_snd
    · exact hΦ_cont
  have hmt : MapsTo (fun p : E × ℝ => ((p.2, Φ ⟨p.1, p.2⟩) : ℝ × E)) K
      (Set.univ : Set (ℝ × E)) := fun _ _ => mem_univ _
  exact hpartial.comp hmap hmt

end JointContinuity

section ContDiffOnUpgrade

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

lemma differentiableOn_flow_of_isLocalFlow
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hsub : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin tmax)
    {ρ r' : ℝ≥0} (hr' : 0 < r')
    (hρρ' : (ρ : ℝ) + (r' : ℝ) ≤ (r : ℝ))
    (hA_bd : ∀ x ∈ closedBall x₀ (ρ : ℝ), ∀ τ ∈ Icc (t₀ - T) (t₀ + T),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M) :
    DifferentiableOn ℝ Φ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) := by
  intro p hp
  rcases hp with ⟨hp_x, hp_t⟩
  rw [mem_ball] at hp_x
  obtain ⟨x, t⟩ := p
  have hx_cb : x ∈ closedBall x₀ (ρ : ℝ) := mem_closedBall.mpr (le_of_lt hp_x)
  have h := hasFDerivAt_flow_jointly_at hΦ hf_C1 hT hM hMT hsub hr' hρρ' hA_bd hx_cb hp_t
  exact h.differentiableAt.differentiableWithinAt

omit [CompleteSpace E] in
lemma continuousOn_timePiece
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {T : ℝ}
    (hsub : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin tmax)
    {ρ : ℝ} (hρ_le : ρ ≤ (r : ℝ)) :
    ContinuousOn (fun q : E × ℝ => f q.2 (Φ ⟨q.1, q.2⟩))
      (closedBall x₀ ρ ×ˢ Icc (t₀ - T) (t₀ + T)) := by
  set K : Set (E × ℝ) := closedBall x₀ ρ ×ˢ Icc (t₀ - T) (t₀ + T)
  have hK_sub : K ⊆ closedBall x₀ r ×ˢ Icc tmin tmax := fun p hp =>
    ⟨closedBall_subset_closedBall hρ_le hp.1, hsub hp.2⟩
  have hΦ_cont : ContinuousOn Φ K := hΦ.continuousOn.mono hK_sub
  have hmap : ContinuousOn (fun q : E × ℝ => ((q.2, Φ ⟨q.1, q.2⟩) : ℝ × E)) K :=
    ContinuousOn.prodMk continuousOn_snd hΦ_cont
  have hf_cont : Continuous (uncurry f) :=
    continuousOn_univ.mp hf_C1.continuousOn
  have hmt : MapsTo (fun q : E × ℝ => ((q.2, Φ ⟨q.1, q.2⟩) : ℝ × E)) K
      (Set.univ : Set (ℝ × E)) := fun _ _ => mem_univ _
  exact hf_cont.continuousOn.comp hmap hmt

omit [CompleteSpace E] in
lemma uniformly_close_fderiv_in_x
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {T T' : ℝ} (hT'_lt : T' < T)
    (hsub : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin tmax)
    {ρ ρ' : ℝ} (hρ_le : ρ ≤ (r : ℝ)) (hρ'_lt : ρ' < ρ)
    {x : E} (hx : dist x x₀ < ρ')
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ xq : E, dist xq x < δ →
      ∀ τ ∈ Icc (t₀ - T') (t₀ + T'),
        ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩) - fderiv ℝ (f τ) (Φ ⟨xq, τ⟩)‖ < ε := by
  set Kc : Set (E × ℝ) := closedBall x₀ ρ ×ˢ Icc (t₀ - T) (t₀ + T) with hKc_def
  set F : E × ℝ → (E →L[ℝ] E) := fun q => fderiv ℝ (f q.2) (Φ ⟨q.1, q.2⟩)
  have hF_cont_slab : ContinuousOn F Kc :=
    continuousOn_fderiv_jointly hΦ hf_C1 hsub hρ_le
  set L : Set (E × ℝ) := {x} ×ˢ Icc (t₀ - T') (t₀ + T')
  have hL_compact : IsCompact L :=
    (isCompact_singleton (x := x)).prod isCompact_Icc
  set Uo : Set (E × ℝ) := ball x₀ ρ ×ˢ Ioo (t₀ - T) (t₀ + T)
  have hUo_open : IsOpen Uo := isOpen_ball.prod isOpen_Ioo
  have hUo_sub_Kc : Uo ⊆ Kc := fun p hp =>
    ⟨(mem_ball.mp hp.1).le |> mem_closedBall.mpr, Ioo_subset_Icc_self hp.2⟩
  have hL_sub_Uo : L ⊆ Uo := by
    intro p hp
    rcases hp with ⟨hp_x, hp_t⟩
    rw [mem_singleton_iff] at hp_x
    refine ⟨?_, ?_⟩
    · rw [hp_x, mem_ball]
      exact lt_of_lt_of_le hx (by linarith)
    · exact ⟨lt_of_lt_of_le (by linarith) hp_t.1,
        lt_of_le_of_lt hp_t.2 (by linarith)⟩
  have hF_at_L : ∀ p ∈ L, ContinuousAt F p := by
    intro p hp
    have hp_Uo : p ∈ Uo := hL_sub_Uo hp
    have hp_Kc : p ∈ Kc := hUo_sub_Kc hp_Uo
    have hUo_nhds : Uo ∈ nhds p := IsOpen.mem_nhds hUo_open hp_Uo
    have hKc_nhds : Kc ∈ nhds p := Filter.mem_of_superset hUo_nhds hUo_sub_Kc
    exact (hF_cont_slab p hp_Kc).continuousAt hKc_nhds
  have hr_uniform : { y : (E →L[ℝ] E) × (E →L[ℝ] E) | dist y.1 y.2 < ε / 2 } ∈
      uniformity (E →L[ℝ] E) := Metric.dist_mem_uniformity (by positivity)
  have hL_uniform := hL_compact.uniformContinuousAt_of_continuousAt F hF_at_L hr_uniform
  rcases Metric.mem_uniformity_dist.mp hL_uniform with ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, fun xq hxq τ hτ => ?_⟩
  set p₁ : E × ℝ := (x, τ)
  set p₂ : E × ℝ := (xq, τ)
  have hp₁_L : p₁ ∈ L := ⟨mem_singleton x, hτ⟩
  have h_dist : dist p₁ p₂ < δ := by
    rw [Prod.dist_eq]
    have h1 : dist τ τ = 0 := dist_self _
    rw [h1]
    have h2 : max (dist x xq) 0 = dist x xq := by
      apply max_eq_left dist_nonneg
    rw [h2, dist_comm]
    exact hxq
  have hpair_d : (F p₁, F p₂) ∈ { y : (E →L[ℝ] E) × (E →L[ℝ] E) | dist y.1 y.2 < ε / 2 } :=
    hδ h_dist hp₁_L
  change dist (F p₁) (F p₂) < ε / 2 at hpair_d
  rw [dist_eq_norm] at hpair_d
  change ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩) - fderiv ℝ (f τ) (Φ ⟨xq, τ⟩)‖ < ε
  linarith

private lemma opNorm_coprod_le {F G H : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L₁ : F →L[ℝ] H) (L₂ : G →L[ℝ] H) :
    ‖L₁.coprod L₂‖ ≤ ‖L₁‖ + ‖L₂‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro p
  rw [ContinuousLinearMap.coprod_apply]
  calc ‖L₁ p.1 + L₂ p.2‖ ≤ ‖L₁ p.1‖ + ‖L₂ p.2‖ := norm_add_le _ _
    _ ≤ ‖L₁‖ * ‖p.1‖ + ‖L₂‖ * ‖p.2‖ := by
        gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖L₁‖ * ‖p‖ + ‖L₂‖ * ‖p‖ := by
        have h1 : ‖p.1‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_left _ _
        have h2 : ‖p.2‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_right _ _
        gcongr
    _ = (‖L₁‖ + ‖L₂‖) * ‖p‖ := by ring


theorem continuousOn_fderiv_flow_of_isLocalFlow
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {T_out T_mid T M : ℝ} (hT : 0 < T) (hT_lt_mid : T < T_mid) (hT_mid_lt_out : T_mid < T_out)
    (hM : 0 ≤ M) (hMT_mid : M * T_mid < 1)
    (hsub : Icc (t₀ - T_out) (t₀ + T_out) ⊆ Icc tmin tmax)
    {ρ_out ρ_mid ρ : ℝ≥0} {r' : ℝ≥0} (hr' : 0 < r')
    (hρ_lt_mid : (ρ : ℝ) < (ρ_mid : ℝ)) (hρ_mid_lt_out : (ρ_mid : ℝ) < (ρ_out : ℝ))
    (hρρ' : (ρ_mid : ℝ) + (r' : ℝ) ≤ (r : ℝ))
    (hρ_out_le_r : (ρ_out : ℝ) ≤ (r : ℝ))
    (hA_bd : ∀ x ∈ closedBall x₀ (ρ_out : ℝ), ∀ τ ∈ Icc (t₀ - T_out) (t₀ + T_out),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M) :
    ContinuousOn (fderiv ℝ Φ)
      ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) := by
  have hT_mid_pos : 0 < T_mid := lt_trans hT hT_lt_mid
  have hT_out_pos : 0 < T_out := lt_trans hT_mid_pos hT_mid_lt_out
  have hρ_mid_pos : 0 < (ρ_mid : ℝ) := lt_of_le_of_lt (ρ.coe_nonneg) hρ_lt_mid
  have hρ_out_pos : 0 < (ρ_out : ℝ) := lt_trans hρ_mid_pos hρ_mid_lt_out
  have hρ_mid_le_r : (ρ_mid : ℝ) ≤ (r : ℝ) := le_trans (le_of_lt hρ_mid_lt_out) hρ_out_le_r
  have hsub_mid_out : Icc (t₀ - T_mid) (t₀ + T_mid) ⊆ Icc (t₀ - T_out) (t₀ + T_out) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hsub_mid : Icc (t₀ - T_mid) (t₀ + T_mid) ⊆ Icc tmin tmax := hsub_mid_out.trans hsub
  have hA_bd_mid : ∀ x ∈ closedBall x₀ (ρ_mid : ℝ), ∀ τ ∈ Icc (t₀ - T_mid) (t₀ + T_mid),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M := fun x hx τ hτ =>
    hA_bd x (closedBall_subset_closedBall (le_of_lt hρ_mid_lt_out) hx) τ (hsub_mid_out hτ)
  set ETT : ℝ := exp (M * T_mid) * T_mid * exp (M * T_mid) with hETT_def
  have hETT_nn : 0 ≤ ETT :=
    mul_nonneg (mul_nonneg (le_of_lt (exp_pos _)) (le_of_lt hT_mid_pos)) (le_of_lt (exp_pos _))
  set ETM : ℝ := M * exp (M * T_mid) with hETM_def
  have hETM_nn : 0 ≤ ETM := mul_nonneg hM (le_of_lt (exp_pos _))
  have htp_cont := continuousOn_timePiece hΦ hf_C1 hsub_mid hρ_mid_le_r
  intro p hp
  rcases hp with ⟨hp_x, hp_t⟩
  rw [mem_ball] at hp_x
  obtain ⟨x, t⟩ := p
  have hx_cb_ρ : x ∈ closedBall x₀ (ρ : ℝ) := mem_closedBall.mpr (le_of_lt hp_x)
  have hx_cb_mid : x ∈ closedBall x₀ (ρ_mid : ℝ) :=
    closedBall_subset_closedBall (le_of_lt hρ_lt_mid) hx_cb_ρ
  have hp_t_mid : t ∈ Ioo (t₀ - T_mid) (t₀ + T_mid) :=
    ⟨by linarith [hp_t.1], by linarith [hp_t.2]⟩
  have hA_cont_x : ContinuousOn (fun τ => fderiv ℝ (f τ) (Φ ⟨x, τ⟩))
      (Icc (t₀ - T_mid) (t₀ + T_mid)) :=
    (hΦ.continuousOn_fderiv_along_orbit hf_C1 x
      (closedBall_subset_closedBall hρ_mid_le_r hx_cb_mid)).mono hsub_mid
  set Lsp_p : E →L[ℝ] E :=
    variationalLinearMapAt (f := f) (α := fun s => Φ ⟨x, s⟩) (t₀ := t₀)
      hT_mid_pos hM hMT_mid hA_cont_x (hA_bd_mid x hx_cb_mid) (Ioo_subset_Icc_self hp_t_mid)
  set Lti_p : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight (f t (Φ ⟨x, t⟩))
  have hfd_at_p :=
    hasFDerivAt_flow_jointly_at hΦ hf_C1 hT_mid_pos hM hMT_mid hsub_mid hr' hρρ' hA_bd_mid
      hx_cb_mid hp_t_mid
  have hfd_p_eq : fderiv ℝ Φ (x, t) = Lsp_p.coprod Lti_p := hfd_at_p.fderiv
  rw [Metric.continuousWithinAt_iff]
  intro c hc
  set ε_spatial : ℝ := c / (4 * (ETT + 1)) with hε_spatial_def
  have hε_spatial_pos : 0 < ε_spatial := by positivity
  set δ_lip_t : ℝ := c / (4 * (ETM + 1)) with hδ_lip_t_def
  have hδ_lip_t_pos : 0 < δ_lip_t := by positivity
  rcases uniformly_close_fderiv_in_x hΦ hf_C1 hT_mid_lt_out hsub
    hρ_out_le_r hρ_mid_lt_out
    (show dist x x₀ < (ρ_mid : ℝ) from lt_trans hp_x hρ_lt_mid) hε_spatial_pos
    with ⟨δ_fd, hδ_fd_pos, hδ_fd⟩
  have hp_Kc_mid : (x, t) ∈ closedBall x₀ (ρ_mid : ℝ) ×ˢ Icc (t₀ - T_mid) (t₀ + T_mid) :=
    ⟨hx_cb_mid, Ioo_subset_Icc_self hp_t_mid⟩
  rcases Metric.continuousOn_iff.mp htp_cont (x, t) hp_Kc_mid (c / 2) (by positivity)
    with ⟨δ_tp, hδ_tp_pos, hδ_tp⟩
  have hρgap_pos : 0 < ((ρ : ℝ) - dist x x₀) / 2 := by linarith
  set δ_p : ℝ := min (min δ_fd δ_tp) (min δ_lip_t (((ρ : ℝ) - dist x x₀) / 2)) with hδ_p_def
  have hδ_p_pos : 0 < δ_p :=
    lt_min (lt_min hδ_fd_pos hδ_tp_pos) (lt_min hδ_lip_t_pos hρgap_pos)
  refine ⟨δ_p, hδ_p_pos, ?_⟩
  intro q hq hqdist
  obtain ⟨xq, tq⟩ := q
  rcases hq with ⟨hq_x, hq_t⟩
  rw [mem_ball] at hq_x
  have hxq_cb_ρ : xq ∈ closedBall x₀ (ρ : ℝ) := mem_closedBall.mpr (le_of_lt hq_x)
  have hxq_cb_mid : xq ∈ closedBall x₀ (ρ_mid : ℝ) :=
    closedBall_subset_closedBall (le_of_lt hρ_lt_mid) hxq_cb_ρ
  have hq_t_mid : tq ∈ Ioo (t₀ - T_mid) (t₀ + T_mid) :=
    ⟨by linarith [hq_t.1], by linarith [hq_t.2]⟩
  have hq_Kc_mid : (xq, tq) ∈ closedBall x₀ (ρ_mid : ℝ) ×ˢ Icc (t₀ - T_mid) (t₀ + T_mid) :=
    ⟨hxq_cb_mid, Ioo_subset_Icc_self hq_t_mid⟩
  have hA_cont_xq : ContinuousOn (fun τ => fderiv ℝ (f τ) (Φ ⟨xq, τ⟩))
      (Icc (t₀ - T_mid) (t₀ + T_mid)) :=
    (hΦ.continuousOn_fderiv_along_orbit hf_C1 xq
      (closedBall_subset_closedBall hρ_mid_le_r hxq_cb_mid)).mono hsub_mid
  set Lsp_q : E →L[ℝ] E :=
    variationalLinearMapAt (f := f) (α := fun s => Φ ⟨xq, s⟩) (t₀ := t₀)
      hT_mid_pos hM hMT_mid hA_cont_xq (hA_bd_mid xq hxq_cb_mid) (Ioo_subset_Icc_self hq_t_mid)
  set Lti_q : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight (f tq (Φ ⟨xq, tq⟩))
  have hfd_at_q :=
    hasFDerivAt_flow_jointly_at hΦ hf_C1 hT_mid_pos hM hMT_mid hsub_mid hr' hρρ' hA_bd_mid
      hxq_cb_mid hq_t_mid
  have hfd_q_eq : fderiv ℝ Φ (xq, tq) = Lsp_q.coprod Lti_q := hfd_at_q.fderiv
  rw [dist_eq_norm, hfd_q_eq, hfd_p_eq]
  have hcoprod_diff :
      Lsp_q.coprod Lti_q - Lsp_p.coprod Lti_p = (Lsp_q - Lsp_p).coprod (Lti_q - Lti_p) := by
    apply ContinuousLinearMap.ext
    rintro ⟨a, b⟩
    simp [sub_apply, ContinuousLinearMap.coprod_apply]
    abel
  rw [hcoprod_diff]
  have hcoprod_norm :
      ‖(Lsp_q - Lsp_p).coprod (Lti_q - Lti_p)‖
        ≤ ‖Lsp_q - Lsp_p‖ + ‖Lti_q - Lti_p‖ :=
    opNorm_coprod_le _ _
  set Lsp_q_t : E →L[ℝ] E :=
    variationalLinearMapAt (f := f) (α := fun s => Φ ⟨xq, s⟩) (t₀ := t₀)
      hT_mid_pos hM hMT_mid hA_cont_xq (hA_bd_mid xq hxq_cb_mid)
      (Ioo_subset_Icc_self hp_t_mid)
  have hxq_dist : dist xq x < δ_fd := by
    have hd_pair : dist ((x, t) : E × ℝ) (xq, tq) < δ_p := by rw [dist_comm]; exact hqdist
    have hd_x : dist x xq ≤ dist ((x, t) : E × ℝ) (xq, tq) := by
      rw [Prod.dist_eq]; exact le_max_left _ _
    have hδ_p_le_δ_fd : δ_p ≤ δ_fd := le_trans (min_le_left _ _) (min_le_left _ _)
    rw [dist_comm]; linarith
  have h_sp_bound : ‖Lsp_p - Lsp_q_t‖ ≤ ε_spatial * ETT := by
    have h_A_diff : ∀ τ ∈ Icc (t₀ - T_mid) (t₀ + T_mid),
        ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩) - fderiv ℝ (f τ) (Φ ⟨xq, τ⟩)‖ ≤ ε_spatial :=
      fun τ hτ => le_of_lt (hδ_fd xq hxq_dist τ hτ)
    have h := variationalLinearMapAt_opNorm_sub_bound hT_mid_pos hM hMT_mid
      (le_of_lt hε_spatial_pos) hA_cont_x hA_cont_xq (hA_bd_mid x hx_cb_mid)
      (hA_bd_mid xq hxq_cb_mid) h_A_diff (Ioo_subset_Icc_self hp_t_mid)
    change ‖Lsp_p - Lsp_q_t‖ ≤ ε_spatial * (exp (M * T_mid) * T_mid * exp (M * T_mid))
    have : ε_spatial * (exp (M * T_mid) * T_mid * exp (M * T_mid))
        = ε_spatial * exp (M * T_mid) * T_mid * exp (M * T_mid) := by ring
    linarith
  have h_sp_time_bound : ‖Lsp_q_t - Lsp_q‖ ≤ ETM * |t - tq| := by
    exact variationalLinearMapAt_opNorm_time_lipschitz hT_mid_pos hM hMT_mid hA_cont_xq
      (hA_bd_mid xq hxq_cb_mid) (Ioo_subset_Icc_self hp_t_mid)
      (Ioo_subset_Icc_self hq_t_mid)
  have h_sp_total : ‖Lsp_q - Lsp_p‖ ≤ ε_spatial * ETT + ETM * |t - tq| := by
    have h1 : ‖Lsp_q - Lsp_p‖ ≤ ‖Lsp_p - Lsp_q_t‖ + ‖Lsp_q_t - Lsp_q‖ := by
      have heq : Lsp_q - Lsp_p = -(Lsp_p - Lsp_q_t) + -(Lsp_q_t - Lsp_q) := by abel
      rw [heq]
      have := norm_add_le (-(Lsp_p - Lsp_q_t)) (-(Lsp_q_t - Lsp_q))
      rw [norm_neg, norm_neg] at this
      exact this
    linarith
  have h_tdist_bd : |t - tq| < δ_lip_t := by
    have hd_pair : dist ((x, t) : E × ℝ) (xq, tq) < δ_p := by rw [dist_comm]; exact hqdist
    have hd_t : dist t tq ≤ dist ((x, t) : E × ℝ) (xq, tq) := by
      rw [Prod.dist_eq]; exact le_max_right _ _
    have hδ_p_le : δ_p ≤ δ_lip_t := le_trans (min_le_right _ _) (min_le_left _ _)
    have h : dist t tq < δ_lip_t := by linarith
    rwa [Real.dist_eq] at h
  have h_ETM_lip : ETM * |t - tq| < c / 4 := by
    have h1 : ETM * |t - tq| ≤ ETM * δ_lip_t :=
      mul_le_mul_of_nonneg_left (le_of_lt h_tdist_bd) hETM_nn
    have hETM1_pos : 0 < ETM + 1 := by linarith
    have hETMle : ETM * δ_lip_t ≤ (ETM + 1) * δ_lip_t :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hδ_lip_t_pos)
    have key : (ETM + 1) * δ_lip_t = c / 4 := by rw [hδ_lip_t_def]; field_simp
    linarith
  have h_eps_ETT : ε_spatial * ETT < c / 4 := by
    have hETT1_pos : 0 < ETT + 1 := by linarith
    have hETTle : ε_spatial * ETT ≤ ε_spatial * (ETT + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hε_spatial_pos)
    have key : ε_spatial * (ETT + 1) = c / 4 := by rw [hε_spatial_def]; field_simp
    linarith
  have h_ti_bound : ‖Lti_q - Lti_p‖ ≤ c / 2 := by
    have hdiff : Lti_q - Lti_p = (ContinuousLinearMap.id ℝ ℝ).smulRight
        (f tq (Φ ⟨xq, tq⟩) - f t (Φ ⟨x, t⟩)) := by
      apply ContinuousLinearMap.ext
      intro s
      change s • f tq (Φ ⟨xq, tq⟩) - s • f t (Φ ⟨x, t⟩)
        = (ContinuousLinearMap.id ℝ ℝ).smulRight
            (f tq (Φ ⟨xq, tq⟩) - f t (Φ ⟨x, t⟩)) s
      rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_sub]
    rw [hdiff]
    have hnorm_eq : ‖(ContinuousLinearMap.id ℝ ℝ).smulRight
          (f tq (Φ ⟨xq, tq⟩) - f t (Φ ⟨x, t⟩))‖
        = ‖ContinuousLinearMap.id ℝ ℝ‖ * ‖f tq (Φ ⟨xq, tq⟩) - f t (Φ ⟨x, t⟩)‖ :=
      ContinuousLinearMap.norm_smulRight_apply _ _
    rw [hnorm_eq]
    have hid_norm : ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have h_le : ‖ContinuousLinearMap.id ℝ ℝ‖ * ‖f tq (Φ ⟨xq, tq⟩) - f t (Φ ⟨x, t⟩)‖
        ≤ ‖f tq (Φ ⟨xq, tq⟩) - f t (Φ ⟨x, t⟩)‖ := by
      have h2 : ‖ContinuousLinearMap.id ℝ ℝ‖ * ‖f tq (Φ ⟨xq, tq⟩) - f t (Φ ⟨x, t⟩)‖
          ≤ 1 * ‖f tq (Φ ⟨xq, tq⟩) - f t (Φ ⟨x, t⟩)‖ :=
        mul_le_mul_of_nonneg_right hid_norm (norm_nonneg _)
      rw [one_mul] at h2; exact h2
    have h_dist_tp : dist ((xq, tq) : E × ℝ) (x, t) < δ_tp := by
      have hδ_p_le : δ_p ≤ δ_tp := le_trans (min_le_left _ _) (min_le_right _ _)
      linarith
    have h_tp := hδ_tp (xq, tq) hq_Kc_mid h_dist_tp
    rw [dist_eq_norm] at h_tp; linarith
  have hgoal : ‖Lsp_q - Lsp_p‖ + ‖Lti_q - Lti_p‖ < c := by
    have hsum : ε_spatial * ETT + ETM * |t - tq| < c / 2 := by
      have : c / 4 + c / 4 = c / 2 := by ring
      linarith [h_eps_ETT, h_ETM_lip]
    linarith
  linarith [hcoprod_norm, hgoal]

theorem contDiffOn_flow_of_isLocalFlow
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {T_out T_mid T M : ℝ} (hT : 0 < T) (hT_lt_mid : T < T_mid) (hT_mid_lt_out : T_mid < T_out)
    (hM : 0 ≤ M) (hMT_mid : M * T_mid < 1)
    (hsub : Icc (t₀ - T_out) (t₀ + T_out) ⊆ Icc tmin tmax)
    {ρ_out ρ_mid ρ : ℝ≥0} {r' : ℝ≥0} (hr' : 0 < r')
    (hρ_lt_mid : (ρ : ℝ) < (ρ_mid : ℝ)) (hρ_mid_lt_out : (ρ_mid : ℝ) < (ρ_out : ℝ))
    (hρρ' : (ρ_mid : ℝ) + (r' : ℝ) ≤ (r : ℝ))
    (hρ_out_le_r : (ρ_out : ℝ) ≤ (r : ℝ))
    (hA_bd : ∀ x ∈ closedBall x₀ (ρ_out : ℝ), ∀ τ ∈ Icc (t₀ - T_out) (t₀ + T_out),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M) :
    ContDiffOn ℝ 1 Φ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) := by
  have hT_mid_pos : 0 < T_mid := lt_trans hT hT_lt_mid
  have hsub_mid_out : Icc (t₀ - T_mid) (t₀ + T_mid) ⊆ Icc (t₀ - T_out) (t₀ + T_out) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hsub_mid : Icc (t₀ - T_mid) (t₀ + T_mid) ⊆ Icc tmin tmax := hsub_mid_out.trans hsub
  have hA_bd_mid : ∀ x ∈ closedBall x₀ (ρ_mid : ℝ), ∀ τ ∈ Icc (t₀ - T_mid) (t₀ + T_mid),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M := fun x hx τ hτ =>
    hA_bd x (closedBall_subset_closedBall (le_of_lt hρ_mid_lt_out) hx) τ (hsub_mid_out hτ)
  set U : Set (E × ℝ) := (ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)
  have hU_open : IsOpen U := isOpen_ball.prod isOpen_Ioo
  rw [show (1 : WithTop ℕ∞) = (0 + 1 : WithTop ℕ∞) by simp,
      contDiffOn_succ_iff_fderiv_of_isOpen hU_open]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rcases hp with ⟨hp_x, hp_t⟩
    rw [mem_ball] at hp_x
    obtain ⟨x, t⟩ := p
    have hx_cb_mid : x ∈ closedBall x₀ (ρ_mid : ℝ) :=
      mem_closedBall.mpr (le_of_lt (lt_trans hp_x hρ_lt_mid))
    have hp_t_mid : t ∈ Ioo (t₀ - T_mid) (t₀ + T_mid) :=
      ⟨by linarith [hp_t.1], by linarith [hp_t.2]⟩
    have h := hasFDerivAt_flow_jointly_at hΦ hf_C1 hT_mid_pos hM hMT_mid hsub_mid hr' hρρ'
      hA_bd_mid hx_cb_mid hp_t_mid
    exact h.differentiableAt.differentiableWithinAt
  · intro h; exact absurd h (by decide)
  · rw [contDiffOn_zero]
    exact continuousOn_fderiv_flow_of_isLocalFlow hΦ hf_C1 hT hT_lt_mid hT_mid_lt_out hM
      hMT_mid hsub hr' hρ_lt_mid hρ_mid_lt_out hρρ' hρ_out_le_r hA_bd

end ContDiffOnUpgrade

end Flow
end ODE
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/C1Regularity/ContDiffOnOne.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/HigherRegularity/FiniteOrder.lean ======
section



noncomputable section

open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal

namespace DifferentialGeometry
namespace Analysis
namespace ODE
namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

section TimePieceSmoothness

variable {f : ℝ → E → E} {Φ : E × ℝ → E}

omit [CompleteSpace E] in
lemma contDiffOn_graphMap_of_contDiffOn_flow
    {k : ℕ∞} {U : Set (E × ℝ)} (hΦ_Ck : ContDiffOn ℝ k Φ U) :
    ContDiffOn ℝ k (fun q : E × ℝ => ((q.2, Φ q) : ℝ × E)) U := by
  refine ContDiffOn.prodMk ?_ hΦ_Ck
  exact contDiff_snd.contDiffOn

omit [CompleteSpace E] in
theorem contDiffOn_orbit_composition
    {k : ℕ∞} {U : Set (E × ℝ)}
    (hf_Ck : ContDiffOn ℝ k (uncurry f) (Set.univ : Set (ℝ × E)))
    (hΦ_Ck : ContDiffOn ℝ k Φ U) :
    ContDiffOn ℝ k (fun q : E × ℝ => f q.2 (Φ q)) U := by
  set g : E × ℝ → ℝ × E := fun q => (q.2, Φ q) with hg_def
  have hg : ContDiffOn ℝ k g U := contDiffOn_graphMap_of_contDiffOn_flow hΦ_Ck
  have hmaps : MapsTo g U (Set.univ : Set (ℝ × E)) := fun _ _ => mem_univ _
  have hcomp : ContDiffOn ℝ k (uncurry f ∘ g) U := hf_Ck.comp hg hmaps
  exact hcomp.congr (by intro q hq; rfl)

omit [CompleteSpace E] in
theorem contDiffOn_timePiece_CLM
    {k : ℕ∞} {U : Set (E × ℝ)}
    (hf_Ck : ContDiffOn ℝ k (uncurry f) (Set.univ : Set (ℝ × E)))
    (hΦ_Ck : ContDiffOn ℝ k Φ U) :
    ContDiffOn ℝ k (fun q : E × ℝ =>
      (ContinuousLinearMap.id ℝ ℝ).smulRight (f q.2 (Φ q))) U := by
  set h : E × ℝ → E := fun q => f q.2 (Φ q) with hh_def
  have hh : ContDiffOn ℝ k h U := contDiffOn_orbit_composition hf_Ck hΦ_Ck
  set S : E →L[ℝ] (ℝ →L[ℝ] E) :=
    ContinuousLinearMap.smulRightL ℝ ℝ E (ContinuousLinearMap.id ℝ ℝ) with hS_def
  have hSeq : (fun v : E => (ContinuousLinearMap.id ℝ ℝ).smulRight v) = fun v => S v := by
    funext v
    simp [S]
  have heq : (fun q : E × ℝ => (ContinuousLinearMap.id ℝ ℝ).smulRight (f q.2 (Φ q)))
      = S ∘ h := by
    funext q
    change (ContinuousLinearMap.id ℝ ℝ).smulRight (f q.2 (Φ q))
      = S (f q.2 (Φ q))
    simp [S]
  rw [heq]
  exact ContDiffOn.continuousLinearMap_comp S hh

end TimePieceSmoothness

section MainTheorem

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

theorem contDiffOn_flow_of_isLocalFlow_of_contDiff
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    {k : ℕ∞} (hk : 1 ≤ k)
    (hf_Ck : ContDiffOn ℝ k (uncurry f) (Set.univ : Set (ℝ × E)))
    {T_out T_mid T M : ℝ} (hT : 0 < T) (hT_lt_mid : T < T_mid) (hT_mid_lt_out : T_mid < T_out)
    (hM : 0 ≤ M) (hMT_mid : M * T_mid < 1)
    (hsub : Icc (t₀ - T_out) (t₀ + T_out) ⊆ Icc tmin tmax)
    {ρ_out ρ_mid ρ : ℝ≥0} {r' : ℝ≥0} (hr' : 0 < r')
    (hρ_lt_mid : (ρ : ℝ) < (ρ_mid : ℝ)) (hρ_mid_lt_out : (ρ_mid : ℝ) < (ρ_out : ℝ))
    (hρρ' : (ρ_mid : ℝ) + (r' : ℝ) ≤ (r : ℝ))
    (hρ_out_le_r : (ρ_out : ℝ) ≤ (r : ℝ))
    (hA_bd : ∀ x ∈ closedBall x₀ (ρ_out : ℝ), ∀ τ ∈ Icc (t₀ - T_out) (t₀ + T_out),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M) :
    ContDiffOn ℝ 1 Φ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) := by
  have hk' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((k : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast hk
  have hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)) := by
    have h := hf_Ck.of_le hk'
    simpa using h
  exact contDiffOn_flow_of_isLocalFlow (f := f) (t₀ := t₀) (x₀ := x₀) (r := r)
    (tmin := tmin) (tmax := tmax) (Φ := Φ) hΦ hf_C1 hT hT_lt_mid hT_mid_lt_out hM hMT_mid
    hsub hr' hρ_lt_mid hρ_mid_lt_out hρρ' hρ_out_le_r hA_bd

theorem exists_contDiffOn_flow_of_contDiff
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    {k : ℕ∞} (hk : 1 ≤ k)
    (hf_Ck : ContDiffOn ℝ k (uncurry f) (Set.univ : Set (ℝ × E)))
    {T_out T_mid T M : ℝ} (hT : 0 < T) (hT_lt_mid : T < T_mid) (hT_mid_lt_out : T_mid < T_out)
    (hM : 0 ≤ M) (hMT_mid : M * T_mid < 1)
    (hsub : Icc (t₀ - T_out) (t₀ + T_out) ⊆ Icc tmin tmax)
    {ρ_out ρ_mid ρ : ℝ≥0} {r' : ℝ≥0} (hr' : 0 < r') (hρ_pos : 0 < (ρ : ℝ))
    (hρ_lt_mid : (ρ : ℝ) < (ρ_mid : ℝ)) (hρ_mid_lt_out : (ρ_mid : ℝ) < (ρ_out : ℝ))
    (hρρ' : (ρ_mid : ℝ) + (r' : ℝ) ≤ (r : ℝ))
    (hρ_out_le_r : (ρ_out : ℝ) ≤ (r : ℝ))
    (hA_bd : ∀ x ∈ closedBall x₀ (ρ_out : ℝ), ∀ τ ∈ Icc (t₀ - T_out) (t₀ + T_out),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M) :
    ∃ U : Set (E × ℝ), IsOpen U ∧ (x₀, t₀) ∈ U ∧
      ContDiffOn ℝ 1 Φ U := by
  set U : Set (E × ℝ) := ball x₀ (ρ : ℝ) ×ˢ Ioo (t₀ - T) (t₀ + T) with hU_def
  refine ⟨U, ?_, ?_, ?_⟩
  · exact isOpen_ball.prod isOpen_Ioo
  · refine ⟨?_, ?_⟩
    · exact mem_ball_self hρ_pos
    · exact ⟨by linarith, by linarith⟩
  · exact contDiffOn_flow_of_isLocalFlow_of_contDiff hΦ hk hf_Ck hT hT_lt_mid hT_mid_lt_out
      hM hMT_mid hsub hr' hρ_lt_mid hρ_mid_lt_out hρρ' hρ_out_le_r hA_bd

end MainTheorem

section InductiveStep

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

def timePieceFn (f : ℝ → E → E) (Φ : E × ℝ → E) : E × ℝ → (ℝ →L[ℝ] E) :=
  fun q => (ContinuousLinearMap.id ℝ ℝ).smulRight (f q.2 (Φ q))

omit [CompleteSpace E] in
@[simp]
lemma timePieceFn_apply (f : ℝ → E → E) (Φ : E × ℝ → E) (q : E × ℝ) :
    timePieceFn f Φ q = (ContinuousLinearMap.id ℝ ℝ).smulRight (f q.2 (Φ q)) := rfl

omit [CompleteSpace E] in
theorem contDiffOn_timePieceFn
    {k : ℕ∞} {U : Set (E × ℝ)}
    (hf_Ck : ContDiffOn ℝ k (uncurry f) (Set.univ : Set (ℝ × E)))
    (hΦ_Ck : ContDiffOn ℝ k Φ U) :
    ContDiffOn ℝ k (timePieceFn f Φ) U :=
  contDiffOn_timePiece_CLM hf_Ck hΦ_Ck

omit [CompleteSpace E] in
theorem contDiffOn_succ_of_contDiffOn_fderiv
    {U : Set (E × ℝ)} (hU_open : IsOpen U) {j : ℕ∞}
    (hΦ_diff : DifferentiableOn ℝ Φ U)
    (h_fderiv : ContDiffOn ℝ j (fderiv ℝ Φ) U) :
    ContDiffOn ℝ (j + 1) Φ U := by
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hU_open]
  refine ⟨hΦ_diff, ?_, h_fderiv⟩
  intro h
  exact absurd h (by exact_mod_cast WithTop.coe_ne_top)

omit [CompleteSpace E] in
theorem contDiffOn_succ_of_fderiv_coprod_smooth
    {U : Set (E × ℝ)} (hU_open : IsOpen U) {k : ℕ∞}
    {Lsp : E × ℝ → (E →L[ℝ] E)}
    (hΦ_diff : DifferentiableOn ℝ Φ U)
    (hLsp_Ck : ContDiffOn ℝ k Lsp U)
    (hLti_Ck : ContDiffOn ℝ k (timePieceFn f Φ) U)
    (h_fderiv_eq : ∀ q ∈ U, fderiv ℝ Φ q = (Lsp q).coprod (timePieceFn f Φ q)) :
    ContDiffOn ℝ (k + 1) Φ U := by
  set coprodCLM : ((E →L[ℝ] E) × (ℝ →L[ℝ] E)) →L[ℝ] ((E × ℝ) →L[ℝ] E) :=
    (ContinuousLinearMap.coprodEquivL (𝕜 := ℝ) (E := E) (F := ℝ) (G := E) ℝ
      : ((E →L[ℝ] E) × (ℝ →L[ℝ] E)) ≃L[ℝ] ((E × ℝ) →L[ℝ] E)).toContinuousLinearMap
    with hcoprodCLM_def
  have hcoprod_apply :
      ∀ (a : E →L[ℝ] E) (b : ℝ →L[ℝ] E), coprodCLM (a, b) = a.coprod b := by
    intro a b
    change (ContinuousLinearMap.coprodEquivL ℝ (a, b) : (E × ℝ) →L[ℝ] E) = a.coprod b
    rfl
  have hpair_Ck : ContDiffOn ℝ k (fun q : E × ℝ => (Lsp q, timePieceFn f Φ q)) U :=
    hLsp_Ck.prodMk hLti_Ck
  have hcomp_Ck : ContDiffOn ℝ k
      (fun q : E × ℝ => coprodCLM (Lsp q, timePieceFn f Φ q)) U :=
    hpair_Ck.continuousLinearMap_comp coprodCLM
  have heq : ∀ q ∈ U, fderiv ℝ Φ q = coprodCLM (Lsp q, timePieceFn f Φ q) := by
    intro q hq
    rw [hcoprod_apply]
    exact h_fderiv_eq q hq
  have h_fderiv_Ck : ContDiffOn ℝ k (fderiv ℝ Φ) U := hcomp_Ck.congr heq
  exact contDiffOn_succ_of_contDiffOn_fderiv hU_open hΦ_diff h_fderiv_Ck

end InductiveStep

section GeneralHeadline

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

theorem contDiffOn_flow_succ_of_spatial_smooth
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    {T_out T_mid T M : ℝ} (hT : 0 < T) (hT_lt_mid : T < T_mid) (hT_mid_lt_out : T_mid < T_out)
    (hM : 0 ≤ M) (hMT_mid : M * T_mid < 1)
    (hsub : Icc (t₀ - T_out) (t₀ + T_out) ⊆ Icc tmin tmax)
    {ρ_out ρ_mid ρ : ℝ≥0} {r' : ℝ≥0} (hr' : 0 < r')
    (hρ_lt_mid : (ρ : ℝ) < (ρ_mid : ℝ)) (hρ_mid_lt_out : (ρ_mid : ℝ) < (ρ_out : ℝ))
    (hρρ' : (ρ_mid : ℝ) + (r' : ℝ) ≤ (r : ℝ))
    (hρ_out_le_r : (ρ_out : ℝ) ≤ (r : ℝ))
    (hA_bd : ∀ x ∈ closedBall x₀ (ρ_out : ℝ), ∀ τ ∈ Icc (t₀ - T_out) (t₀ + T_out),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M)
    {k : ℕ∞}
    (hf_Csucc : ContDiffOn ℝ (k + 1) (uncurry f) (Set.univ : Set (ℝ × E)))
    (hΦ_Ck : ContDiffOn ℝ k Φ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)))
    {Lsp : E × ℝ → (E →L[ℝ] E)}
    (hLsp_Ck : ContDiffOn ℝ k Lsp ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)))
    (hLsp_eq : ∀ q ∈ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)),
      fderiv ℝ Φ q = (Lsp q).coprod (timePieceFn f Φ q)) :
    ContDiffOn ℝ (k + 1) Φ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) := by
  set U : Set (E × ℝ) := (ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)
  have hU_open : IsOpen U := isOpen_ball.prod isOpen_Ioo
  have hk_one : (1 : WithTop ℕ∞) ≤ ((k + 1 : ℕ∞) : WithTop ℕ∞) := by
    have hone_le : (1 : ℕ∞) ≤ k + 1 := by
      calc (1 : ℕ∞) = 0 + 1 := by simp
        _ ≤ k + 1 := by gcongr; exact bot_le
    exact_mod_cast hone_le
  have hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)) := by
    have h := hf_Csucc.of_le hk_one
    simpa using h
  have hΦ_C1 : ContDiffOn ℝ 1 Φ U :=
    contDiffOn_flow_of_isLocalFlow hΦ hf_C1 hT hT_lt_mid hT_mid_lt_out hM hMT_mid hsub hr'
      hρ_lt_mid hρ_mid_lt_out hρρ' hρ_out_le_r hA_bd
  have hΦ_diff : DifferentiableOn ℝ Φ U :=
    hΦ_C1.differentiableOn (by decide)
  have hf_Ck : ContDiffOn ℝ k (uncurry f) (Set.univ : Set (ℝ × E)) := by
    have h_le : ((k : ℕ∞) : WithTop ℕ∞) ≤ ((k + 1 : ℕ∞) : WithTop ℕ∞) := by
      have hk_le : (k : ℕ∞) ≤ k + 1 := le_self_add
      exact_mod_cast hk_le
    exact hf_Csucc.of_le h_le
  have hLti_Ck : ContDiffOn ℝ k (timePieceFn f Φ) U :=
    contDiffOn_timePieceFn hf_Ck hΦ_Ck
  exact contDiffOn_succ_of_fderiv_coprod_smooth hU_open hΦ_diff hLsp_Ck hLti_Ck hLsp_eq

theorem contDiffOn_flow_of_spatial_smooth_seq
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    {T_out T_mid T M : ℝ} (hT : 0 < T) (hT_lt_mid : T < T_mid) (hT_mid_lt_out : T_mid < T_out)
    (hM : 0 ≤ M) (hMT_mid : M * T_mid < 1)
    (hsub : Icc (t₀ - T_out) (t₀ + T_out) ⊆ Icc tmin tmax)
    {ρ_out ρ_mid ρ : ℝ≥0} {r' : ℝ≥0} (hr' : 0 < r')
    (hρ_lt_mid : (ρ : ℝ) < (ρ_mid : ℝ)) (hρ_mid_lt_out : (ρ_mid : ℝ) < (ρ_out : ℝ))
    (hρρ' : (ρ_mid : ℝ) + (r' : ℝ) ≤ (r : ℝ))
    (hρ_out_le_r : (ρ_out : ℝ) ≤ (r : ℝ))
    (hA_bd : ∀ x ∈ closedBall x₀ (ρ_out : ℝ), ∀ τ ∈ Icc (t₀ - T_out) (t₀ + T_out),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M)
    (k : ℕ)
    (hf_Ck : ContDiffOn ℝ (k : ℕ∞) (uncurry f) (Set.univ : Set (ℝ × E)))
    (Lsp_seq : ℕ → E × ℝ → (E →L[ℝ] E))
    (hLsp_smooth : ∀ j : ℕ, j + 1 ≤ k →
      ContDiffOn ℝ (j : ℕ∞) (Lsp_seq j)
        ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)))
    (hLsp_eq : ∀ j : ℕ, j + 1 ≤ k →
      ∀ q ∈ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)),
      fderiv ℝ Φ q = (Lsp_seq j q).coprod (timePieceFn f Φ q)) :
    ContDiffOn ℝ (k : ℕ∞) Φ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) := by
  induction k with
  | zero =>
    show ContDiffOn ℝ (((0 : ℕ) : ℕ∞)) Φ _
    have h_ρ_r : (ρ : ℝ) ≤ (r : ℝ) :=
      le_trans (le_of_lt hρ_lt_mid) (le_trans (le_of_lt hρ_mid_lt_out) hρ_out_le_r)
    have h_T_out : Icc (t₀ - T) (t₀ + T) ⊆ Icc (t₀ - T_out) (t₀ + T_out) :=
      Icc_subset_Icc (by linarith) (by linarith)
    have hsub_U : (ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)
        ⊆ closedBall x₀ (r : ℝ) ×ˢ Icc tmin tmax := by
      intro q hq
      refine ⟨?_, ?_⟩
      · exact closedBall_subset_closedBall h_ρ_r
          (mem_closedBall.mpr (le_of_lt (mem_ball.mp hq.1)))
      · exact hsub (h_T_out (Ioo_subset_Icc_self hq.2))
    have hcont : ContinuousOn Φ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) :=
      hΦ.continuousOn.mono hsub_U
    have hzero : ((0 : ℕ) : ℕ∞) = (0 : ℕ∞) := by simp
    rw [hzero]
    exact contDiffOn_zero.mpr hcont
  | succ k ih =>
    have hf_Csucc : ContDiffOn ℝ (((k : ℕ∞)) + 1) (uncurry f) (Set.univ : Set (ℝ × E)) := by
      have hconv : ((k + 1 : ℕ) : ℕ∞) = (k : ℕ∞) + 1 := by push_cast; rfl
      rw [hconv] at hf_Ck
      exact hf_Ck
    have hf_Ck' : ContDiffOn ℝ (k : ℕ∞) (uncurry f) (Set.univ : Set (ℝ × E)) := by
      have h_le : ((k : ℕ∞) : WithTop ℕ∞) ≤ (((k : ℕ∞) + 1 : ℕ∞) : WithTop ℕ∞) := by
        have hk_le : (k : ℕ∞) ≤ (k : ℕ∞) + 1 := le_self_add
        exact_mod_cast hk_le
      exact hf_Csucc.of_le h_le
    have hLsp_smooth' : ∀ j : ℕ, j + 1 ≤ k →
        ContDiffOn ℝ (j : ℕ∞) (Lsp_seq j)
          ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) := by
      intro j hj
      exact hLsp_smooth j (by omega)
    have hLsp_eq' : ∀ j : ℕ, j + 1 ≤ k →
        ∀ q ∈ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)),
        fderiv ℝ Φ q = (Lsp_seq j q).coprod (timePieceFn f Φ q) := by
      intro j hj q hq
      exact hLsp_eq j (by omega) q hq
    have hΦ_Ck := ih hf_Ck' hLsp_smooth' hLsp_eq'
    have h_at_k_smooth : ContDiffOn ℝ (k : ℕ∞) (Lsp_seq k)
        ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) := hLsp_smooth k (le_refl _)
    have h_at_k_eq : ∀ q ∈ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)),
        fderiv ℝ Φ q = (Lsp_seq k q).coprod (timePieceFn f Φ q) :=
      hLsp_eq k (le_refl _)
    have h_succ := contDiffOn_flow_succ_of_spatial_smooth hΦ hT hT_lt_mid hT_mid_lt_out hM
      hMT_mid hsub hr' hρ_lt_mid hρ_mid_lt_out hρρ' hρ_out_le_r hA_bd
      (k := (k : ℕ∞)) hf_Csucc hΦ_Ck h_at_k_smooth h_at_k_eq
    have hconv : ((k + 1 : ℕ) : ℕ∞) = (k : ℕ∞) + 1 := by push_cast; rfl
    rw [hconv]; exact h_succ

end GeneralHeadline

end Flow
end ODE
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/HigherRegularity/FiniteOrder.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/HigherRegularity/Variational/FiniteOrder.lean ======
section



noncomputable section

open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal ContDiff

namespace DifferentialGeometry
namespace Analysis
namespace ODE
namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

section AugmentedVectorFieldDefinition

def augmentedVectorField (f : ℝ → E → E) : ℝ → (E × (E →L[ℝ] E)) → (E × (E →L[ℝ] E)) :=
  fun t p => (f t p.1, ((fderiv ℝ (f t) p.1).comp p.2))

omit [CompleteSpace E] in
@[simp]
lemma augmentedVectorField_apply (f : ℝ → E → E) (t : ℝ) (x : E) (Z : E →L[ℝ] E) :
    augmentedVectorField f t (x, Z) = (f t x, ((fderiv ℝ (f t) x).comp Z)) := rfl

end AugmentedVectorFieldDefinition

section PartialFDerivSmoothness

variable {f : ℝ → E → E}

omit [CompleteSpace E] in
lemma partial_fderiv_eq_comp_inr_on_univ
    (hf : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E))) :
    ∀ p : ℝ × E, fderiv ℝ (f p.1) p.2
      = (fderiv ℝ (uncurry f) p).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  intro p
  have hdiff_joint : DifferentiableAt ℝ (uncurry f) p := by
    have hp_open : (Set.univ : Set (ℝ × E)) ∈ 𝓝 p := isOpen_univ.mem_nhds (mem_univ _)
    exact (hf.contDiffAt hp_open).differentiableAt one_ne_zero
  exact fderiv_eq_comp_inr hdiff_joint

omit [CompleteSpace E] in
theorem contDiffOn_partial_fderiv_of_succ
    {k : ℕ∞} (hf_succ : ContDiffOn ℝ (k + 1) (uncurry f) (Set.univ : Set (ℝ × E))) :
    ContDiffOn ℝ k (fun p : ℝ × E => fderiv ℝ (f p.1) p.2) (Set.univ : Set (ℝ × E)) := by
  have hfderiv_Ck : ContDiffOn ℝ k (fderiv ℝ (uncurry f)) (Set.univ : Set (ℝ × E)) := by
    have h : ContDiffOn ℝ k (fderiv ℝ (uncurry f)) (Set.univ : Set (ℝ × E)) :=
      hf_succ.fderiv_of_isOpen isOpen_univ le_rfl
    exact h
  set postL : ((ℝ × E) →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip
      (ContinuousLinearMap.inr ℝ ℝ E) with hpostL_def
  have hpostL_apply : ∀ R : (ℝ × E) →L[ℝ] E,
      postL R = R.comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    intro R
    rfl
  have hcomp_Ck : ContDiffOn ℝ k
      (fun p : ℝ × E => postL (fderiv ℝ (uncurry f) p)) (Set.univ : Set (ℝ × E)) :=
    hfderiv_Ck.continuousLinearMap_comp postL
  have heq : ∀ p ∈ (Set.univ : Set (ℝ × E)),
      fderiv ℝ (f p.1) p.2 = postL (fderiv ℝ (uncurry f) p) := by
    intro p _
    have hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)) := by
      have h1 : (1 : ℕ∞) ≤ k + 1 := by
        calc (1 : ℕ∞) = 0 + 1 := by simp
          _ ≤ k + 1 := by gcongr; exact bot_le
      have h1' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((k + 1 : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast h1
      have := hf_succ.of_le h1'
      simpa using this
    have h := partial_fderiv_eq_comp_inr_on_univ hf_C1 p
    rw [hpostL_apply]
    exact h
  exact hcomp_Ck.congr heq


omit [CompleteSpace E] in
lemma partial_fderiv_eq_comp_inr_on_open
    {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 1 (uncurry f) Ω) :
    ∀ p ∈ Ω, fderiv ℝ (f p.1) p.2
      = (fderiv ℝ (uncurry f) p).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  intro p hp
  have hp_open : Ω ∈ 𝓝 p := hΩ.mem_nhds hp
  have hdiff_joint : DifferentiableAt ℝ (uncurry f) p :=
    ((hf.contDiffAt hp_open).differentiableAt one_ne_zero)
  exact fderiv_eq_comp_inr hdiff_joint

omit [CompleteSpace E] in
theorem contDiffOn_partial_fderiv_of_succ_local
    {k : ℕ∞} {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    (hf_succ : ContDiffOn ℝ (k + 1) (uncurry f) Ω) :
    ContDiffOn ℝ k (fun p : ℝ × E => fderiv ℝ (f p.1) p.2) Ω := by
  have hfderiv_Ck : ContDiffOn ℝ k (fderiv ℝ (uncurry f)) Ω :=
    hf_succ.fderiv_of_isOpen hΩ le_rfl
  set postL : ((ℝ × E) →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip
      (ContinuousLinearMap.inr ℝ ℝ E) with hpostL_def
  have hpostL_apply : ∀ R : (ℝ × E) →L[ℝ] E,
      postL R = R.comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    intro R
    rfl
  have hcomp_Ck : ContDiffOn ℝ k
      (fun p : ℝ × E => postL (fderiv ℝ (uncurry f) p)) Ω :=
    hfderiv_Ck.continuousLinearMap_comp postL
  have heq : ∀ p ∈ Ω,
      fderiv ℝ (f p.1) p.2 = postL (fderiv ℝ (uncurry f) p) := by
    intro p hp
    have hf_C1 : ContDiffOn ℝ 1 (uncurry f) Ω := by
      have h1 : (1 : ℕ∞) ≤ k + 1 := by
        calc (1 : ℕ∞) = 0 + 1 := by simp
          _ ≤ k + 1 := by gcongr; exact bot_le
      have h1' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((k + 1 : ℕ∞) : WithTop ℕ∞) := by
        exact_mod_cast h1
      exact hf_succ.of_le h1'
    have h := partial_fderiv_eq_comp_inr_on_open hΩ hf_C1 p hp
    rw [hpostL_apply]
    exact h
  exact hcomp_Ck.congr heq

end PartialFDerivSmoothness

section AugmentedVectorFieldSmoothness

variable {f : ℝ → E → E}

omit [CompleteSpace E] in
theorem augmentedVectorField_uncurry_contDiff
    {k : ℕ∞} (hf_succ : ContDiffOn ℝ (k + 1) (uncurry f) (Set.univ : Set (ℝ × E))) :
    ContDiffOn ℝ k (uncurry (augmentedVectorField f))
      (Set.univ : Set (ℝ × (E × (E →L[ℝ] E)))) := by
  set proj1 : ℝ × (E × (E →L[ℝ] E)) → ℝ × E := fun q => (q.1, q.2.1) with hproj1_def
  have hproj1_Ck : ContDiffOn ℝ k proj1 (Set.univ : Set (ℝ × (E × (E →L[ℝ] E)))) := by
    refine ContDiffOn.prodMk ?_ ?_
    · exact contDiff_fst.contDiffOn
    · exact (contDiff_fst.comp contDiff_snd).contDiffOn
  have hmaps1 : MapsTo proj1 (Set.univ : Set (ℝ × (E × (E →L[ℝ] E))))
      (Set.univ : Set (ℝ × E)) := fun _ _ => mem_univ _
  have hf_Ck : ContDiffOn ℝ k (uncurry f) (Set.univ : Set (ℝ × E)) := by
    have h_le : ((k : ℕ∞) : WithTop ℕ∞) ≤ ((k + 1 : ℕ∞) : WithTop ℕ∞) := by
      have hk_le : (k : ℕ∞) ≤ k + 1 := le_self_add
      exact_mod_cast hk_le
    exact hf_succ.of_le h_le
  have hcomp1 : ContDiffOn ℝ k (uncurry f ∘ proj1)
      (Set.univ : Set (ℝ × (E × (E →L[ℝ] E)))) := hf_Ck.comp hproj1_Ck hmaps1
  have heq1 : (fun q : ℝ × (E × (E →L[ℝ] E)) => f q.1 q.2.1) = uncurry f ∘ proj1 := by
    funext q; rfl
  have hC1 : ContDiffOn ℝ k (fun q : ℝ × (E × (E →L[ℝ] E)) => f q.1 q.2.1)
      (Set.univ : Set (ℝ × (E × (E →L[ℝ] E)))) := by rw [heq1]; exact hcomp1
  have hpartial_Ck := contDiffOn_partial_fderiv_of_succ hf_succ
  have hA_Ck : ContDiffOn ℝ k (fun q : ℝ × (E × (E →L[ℝ] E)) =>
      fderiv ℝ (f q.1) q.2.1) (Set.univ : Set (ℝ × (E × (E →L[ℝ] E)))) := by
    have hcomp := hpartial_Ck.comp hproj1_Ck hmaps1
    have heq : (fun p : ℝ × E => fderiv ℝ (f p.1) p.2) ∘ proj1
        = (fun q : ℝ × (E × (E →L[ℝ] E)) => fderiv ℝ (f q.1) q.2.1) := by
      funext q; rfl
    rw [← heq]; exact hcomp
  have hZ_Ck : ContDiffOn ℝ k (fun q : ℝ × (E × (E →L[ℝ] E)) => q.2.2)
      (Set.univ : Set (ℝ × (E × (E →L[ℝ] E)))) :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have hpair_Ck : ContDiffOn ℝ k
      (fun q : ℝ × (E × (E →L[ℝ] E)) =>
        ((fderiv ℝ (f q.1) q.2.1, q.2.2) : (E →L[ℝ] E) × (E →L[ℝ] E)))
      (Set.univ : Set (ℝ × (E × (E →L[ℝ] E)))) := hA_Ck.prodMk hZ_Ck
  have hbilin_smooth : ContDiff ℝ (k : ℕ∞)
      (fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => p.1.comp p.2) :=
    (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := E) (F := E) (G := E)).contDiff
  have hbilin_Ck : ContDiffOn ℝ k
      (fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => p.1.comp p.2)
      (Set.univ : Set ((E →L[ℝ] E) × (E →L[ℝ] E))) := hbilin_smooth.contDiffOn
  have hmaps_pair : MapsTo (fun q : ℝ × (E × (E →L[ℝ] E)) =>
      ((fderiv ℝ (f q.1) q.2.1, q.2.2) : (E →L[ℝ] E) × (E →L[ℝ] E)))
      (Set.univ : Set (ℝ × (E × (E →L[ℝ] E))))
      (Set.univ : Set ((E →L[ℝ] E) × (E →L[ℝ] E))) := fun _ _ => mem_univ _
  have hC2_pre : ContDiffOn ℝ k
      ((fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => p.1.comp p.2) ∘
       (fun q : ℝ × (E × (E →L[ℝ] E)) =>
        ((fderiv ℝ (f q.1) q.2.1, q.2.2) : (E →L[ℝ] E) × (E →L[ℝ] E))))
      (Set.univ : Set (ℝ × (E × (E →L[ℝ] E)))) :=
    hbilin_Ck.comp hpair_Ck hmaps_pair
  have heq2 : ((fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => p.1.comp p.2) ∘
        (fun q : ℝ × (E × (E →L[ℝ] E)) =>
         ((fderiv ℝ (f q.1) q.2.1, q.2.2) : (E →L[ℝ] E) × (E →L[ℝ] E))))
      = (fun q : ℝ × (E × (E →L[ℝ] E)) =>
          (fderiv ℝ (f q.1) q.2.1).comp q.2.2) := by
    funext q; rfl
  have hC2 : ContDiffOn ℝ k (fun q : ℝ × (E × (E →L[ℝ] E)) =>
      (fderiv ℝ (f q.1) q.2.1).comp q.2.2)
      (Set.univ : Set (ℝ × (E × (E →L[ℝ] E)))) := by rw [heq2] at hC2_pre; exact hC2_pre
  have hpair_final : ContDiffOn ℝ k
      (fun q : ℝ × (E × (E →L[ℝ] E)) => (f q.1 q.2.1, (fderiv ℝ (f q.1) q.2.1).comp q.2.2))
      (Set.univ : Set (ℝ × (E × (E →L[ℝ] E)))) := hC1.prodMk hC2
  have heq_final : (fun q : ℝ × (E × (E →L[ℝ] E)) =>
      (f q.1 q.2.1, (fderiv ℝ (f q.1) q.2.1).comp q.2.2))
      = uncurry (augmentedVectorField f) := by
    funext q; rfl
  rw [heq_final] at hpair_final
  exact hpair_final

omit [CompleteSpace E] in
theorem augmentedVectorField_uncurry_continuousOn_of_C1
    (hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E))) :
    ContinuousOn (uncurry (augmentedVectorField f))
      (Set.univ : Set (ℝ × (E × (E →L[ℝ] E)))) := by
  have hf_succ : ContDiffOn ℝ ((0 : ℕ∞) + 1) (uncurry f) (Set.univ : Set (ℝ × E)) := by
    simpa using hf_C1
  have h := augmentedVectorField_uncurry_contDiff (k := (0 : ℕ∞)) hf_succ
  exact contDiffOn_zero.mp h

end AugmentedVectorFieldSmoothness

section NestingData

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

omit [CompleteSpace E] in
theorem continuousOn_fderiv_along_flow_joint
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {ρ : ℝ} (hρ : ρ ≤ (r : ℝ)) :
    ContinuousOn (fun p : E × ℝ => fderiv ℝ (f p.2) (Φ p))
      ((closedBall x₀ ρ) ×ˢ (Icc tmin tmax)) := by
  have hpartial : ContinuousOn (fun p : ℝ × E => fderiv ℝ (f p.1) p.2)
      (Set.univ : Set (ℝ × E)) := by
    have h := continuousOn_partialFDeriv_uncurry (f := f)
      (s := (Set.univ : Set ℝ)) (u := (Set.univ : Set E))
      (by rwa [Set.univ_prod_univ]) isOpen_univ isOpen_univ
    rwa [Set.univ_prod_univ] at h
  have hΦcont : ContinuousOn Φ ((closedBall x₀ ρ) ×ˢ Icc tmin tmax) :=
    hΦ.continuousOn.mono (Set.prod_mono (closedBall_subset_closedBall hρ) (le_refl _))
  have hmap : ContinuousOn (fun p : E × ℝ => (p.2, Φ p))
      ((closedBall x₀ ρ) ×ˢ Icc tmin tmax) :=
    (continuousOn_snd).prodMk hΦcont
  have hmaps : MapsTo (fun p : E × ℝ => (p.2, Φ p))
      ((closedBall x₀ ρ) ×ˢ Icc tmin tmax) (Set.univ : Set (ℝ × E)) := fun _ _ => mem_univ _
  exact hpartial.comp hmap hmaps

variable [FiniteDimensional ℝ E]

omit [CompleteSpace E] in
set_option maxHeartbeats 900000 in
theorem exists_norm_fderiv_le_along_flow_joint
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {ρ : ℝ} (hρ_nonneg : 0 ≤ ρ) (hρ : ρ ≤ (r : ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ closedBall x₀ ρ, ∀ τ ∈ Icc tmin tmax,
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M := by
  have hcont := continuousOn_fderiv_along_flow_joint hΦ hf hρ
  have hcontN : ContinuousOn (fun p : E × ℝ => ‖fderiv ℝ (f p.2) (Φ p)‖)
      ((closedBall x₀ ρ) ×ˢ (Icc tmin tmax)) := continuous_norm.comp_continuousOn hcont
  have hcompact : IsCompact ((closedBall x₀ ρ) ×ˢ (Icc tmin tmax)) :=
    (isCompact_closedBall x₀ ρ).prod isCompact_Icc
  have hne : ((closedBall x₀ ρ) ×ˢ (Icc tmin tmax)).Nonempty :=
    ⟨(x₀, t₀), ⟨mem_closedBall_self hρ_nonneg, hΦ.t₀_mem_Icc⟩⟩
  obtain ⟨p, hp, hp_max⟩ := hcompact.exists_isMaxOn hne hcontN
  use ‖fderiv ℝ (f p.2) (Φ p)‖, norm_nonneg _
  intro x hx τ hτ
  have hmem : ((x, τ) : E × ℝ) ∈ (closedBall x₀ ρ) ×ˢ (Icc tmin tmax) := ⟨hx, hτ⟩
  exact hp_max hmem

omit [CompleteSpace E] in
set_option maxHeartbeats 900000 in
theorem exists_lipschitzOnWith_closedBall_of_C1
    (hf : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    (x₀ : E) (ρ : ℝ) (a b : ℝ) (hab : a ≤ b) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc a b, LipschitzOnWith K (f t) (closedBall x₀ ρ) := by
  have hpartial : ContinuousOn (fun p : ℝ × E => fderiv ℝ (f p.1) p.2)
      (Set.univ : Set (ℝ × E)) := by
    have h := continuousOn_partialFDeriv_uncurry (f := f)
      (s := (Set.univ : Set ℝ)) (u := (Set.univ : Set E))
      (by rwa [Set.univ_prod_univ]) isOpen_univ isOpen_univ
    rwa [Set.univ_prod_univ] at h
  have hcontN : ContinuousOn (fun p : ℝ × E => ‖fderiv ℝ (f p.1) p.2‖)
      ((Icc a b) ×ˢ (closedBall x₀ ρ)) :=
    (continuous_norm.comp_continuousOn (hpartial.mono (subset_univ _)))
  have hcompact : IsCompact ((Icc a b) ×ˢ (closedBall x₀ ρ)) :=
    isCompact_Icc.prod (isCompact_closedBall x₀ ρ)
  have hdiff : ∀ t : ℝ, ∀ x : E, DifferentiableAt ℝ (f t) x := by
    intro t x
    have hDiff_joint : DifferentiableAt ℝ (uncurry f) (t, x) :=
      (hf.contDiffAt (isOpen_univ.mem_nhds (mem_univ _))).differentiableAt one_ne_zero
    have hg : DifferentiableAt ℝ (fun y : E => (t, y)) x :=
      (differentiableAt_const t).prodMk differentiableAt_id
    exact hDiff_joint.comp x hg
  by_cases hball : (closedBall x₀ ρ).Nonempty
  · obtain ⟨x₁, hx₁⟩ := hball
    have hne : ((Icc a b) ×ˢ (closedBall x₀ ρ)).Nonempty := ⟨(a, x₁), ⟨⟨le_rfl, hab⟩, hx₁⟩⟩
    obtain ⟨p, hp, hp_max⟩ := hcompact.exists_isMaxOn hne hcontN
    set C : ℝ := ‖fderiv ℝ (f p.1) p.2‖ with hC_def
    let K : ℝ≥0 := ⟨C, norm_nonneg _⟩
    have hK : ∀ t ∈ Icc a b, LipschitzOnWith K (f t) (closedBall x₀ ρ) := by
      intro t ht
      apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
        (fun x _ => hdiff t x) ?_ (convex_closedBall x₀ ρ)
      intro x hx
      have hmem : ((t, x) : ℝ × E) ∈ (Icc a b) ×ˢ (closedBall x₀ ρ) :=
        Set.mem_prod.mpr ⟨ht, hx⟩
      have : ‖fderiv ℝ (f t) x‖ ≤ C := hp_max hmem
      rw [← NNReal.coe_le_coe]
      change ‖fderiv ℝ (f t) x‖ ≤ C
      exact this
    exact Exists.intro K hK
  · have hK : ∀ t ∈ Icc a b, LipschitzOnWith 0 (f t) (closedBall x₀ ρ) := by
      intro t _
      rw [not_nonempty_iff_eq_empty] at hball
      rw [hball]
      exact lipschitzOnWith_empty 0 (f t)
    exact Exists.intro 0 hK

omit [CompleteSpace E] in
theorem exists_flow_nesting_parameters
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    (ht₀ : t₀ ∈ Ioo tmin tmax) (hr_pos : 0 < (r : ℝ)) :
    ∃ (T_out T_mid T M : ℝ) (ρ_out ρ_mid ρ r' : ℝ≥0),
      0 < T ∧ T < T_mid ∧ T_mid < T_out ∧ 0 ≤ M ∧ M * T_mid < 1 ∧ 0 < (r' : ℝ) ∧
      0 < (ρ : ℝ) ∧ (ρ : ℝ) < (ρ_mid : ℝ) ∧ (ρ_mid : ℝ) < (ρ_out : ℝ) ∧
      (ρ_mid : ℝ) + (r' : ℝ) ≤ (r : ℝ) ∧ (ρ_out : ℝ) ≤ (r : ℝ) ∧
      Icc (t₀ - T_out) (t₀ + T_out) ⊆ Icc tmin tmax ∧
      (∀ x ∈ closedBall x₀ (ρ_out : ℝ), ∀ τ ∈ Icc (t₀ - T_out) (t₀ + T_out),
        ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M) := by
  let ρ_out : ℝ≥0 := r / 2
  let ρ_mid : ℝ≥0 := r / 4
  let ρ : ℝ≥0 := r / 8
  let r' : ℝ≥0 := r / 2
  have hρ_out_coe : (ρ_out : ℝ) = (r : ℝ) / 2 := by simp only [ρ_out]; push_cast; ring
  have hρ_mid_coe : (ρ_mid : ℝ) = (r : ℝ) / 4 := by simp only [ρ_mid]; push_cast; ring
  have hρ_coe : (ρ : ℝ) = (r : ℝ) / 8 := by simp only [ρ]; push_cast; ring
  have hr'_coe : (r' : ℝ) = (r : ℝ) / 2 := by simp only [r']; push_cast; ring
  have hρ_pos : 0 < (ρ : ℝ) := by rw [hρ_coe]; linarith
  have hρ_lt_mid : (ρ : ℝ) < (ρ_mid : ℝ) := by rw [hρ_coe, hρ_mid_coe]; linarith
  have hρ_mid_lt_out : (ρ_mid : ℝ) < (ρ_out : ℝ) := by rw [hρ_mid_coe, hρ_out_coe]; linarith
  have hρρ' : (ρ_mid : ℝ) + (r' : ℝ) ≤ (r : ℝ) := by rw [hρ_mid_coe, hr'_coe]; linarith
  have hρ_out_le_r : (ρ_out : ℝ) ≤ (r : ℝ) := by rw [hρ_out_coe]; linarith
  have hr'_pos : 0 < (r' : ℝ) := by rw [hr'_coe]; linarith
  set d : ℝ := min (t₀ - tmin) (tmax - t₀) with hd_def
  have hd_pos : 0 < d := lt_min (by linarith [ht₀.1]) (by linarith [ht₀.2])
  set T_out : ℝ := d / 2 with hT_out_def
  have hT_out_pos : 0 < T_out := by rw [hT_out_def]; linarith
  have hsub : Icc (t₀ - T_out) (t₀ + T_out) ⊆ Icc tmin tmax := by
    apply Icc_subset_Icc
    · have : d ≤ t₀ - tmin := min_le_left _ _
      rw [hT_out_def]; linarith
    · have : d ≤ tmax - t₀ := min_le_right _ _
      rw [hT_out_def]; linarith
  obtain ⟨M, hM_nonneg, hM_bd⟩ :=
    exists_norm_fderiv_le_along_flow_joint hΦ hf (ρ := (ρ_out : ℝ))
      (NNReal.coe_nonneg ρ_out) hρ_out_le_r
  have hA_bd : ∀ x ∈ closedBall x₀ (ρ_out : ℝ), ∀ τ ∈ Icc (t₀ - T_out) (t₀ + T_out),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M := by
    intro x hx τ hτ
    exact hM_bd x hx τ (hsub hτ)
  set T_mid : ℝ := min (T_out / 2) (1 / (2 * (M + 1))) with hT_mid_def
  have hM1_pos : 0 < 2 * (M + 1) := by linarith
  have hT_mid_pos : 0 < T_mid := lt_min (by linarith) (by positivity)
  have hT_mid_lt_out : T_mid < T_out := by
    calc T_mid ≤ T_out / 2 := min_le_left _ _
      _ < T_out := by linarith
  set T : ℝ := T_mid / 2 with hT_def
  have hT_pos : 0 < T := by rw [hT_def]; linarith
  have hT_lt_mid : T < T_mid := by rw [hT_def]; linarith
  have hMT_mid : M * T_mid < 1 := by
    have hle : T_mid ≤ 1 / (2 * (M + 1)) := min_le_right _ _
    have hM_T_mid : M * T_mid ≤ M * (1 / (2 * (M + 1))) := by
      apply mul_le_mul_of_nonneg_left hle hM_nonneg
    calc M * T_mid ≤ M * (1 / (2 * (M + 1))) := hM_T_mid
      _ = M / (2 * (M + 1)) := by ring
      _ < 1 := by
          rw [div_lt_one hM1_pos]; linarith
  exact ⟨T_out, T_mid, T, M, ρ_out, ρ_mid, ρ, r', hT_pos, hT_lt_mid, hT_mid_lt_out,
    hM_nonneg, hMT_mid, hr'_pos, hρ_pos, hρ_lt_mid, hρ_mid_lt_out, hρρ', hρ_out_le_r,
    hsub, hA_bd⟩

end NestingData

section ProjectionPredicate

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

structure IsVariationalFlowProjection
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ) (T : ℝ) (ρ : ℝ≥0)
    (Y : E × ℝ → (E →L[ℝ] E)) (k : ℕ∞) : Prop where
  contDiffOn : ContDiffOn ℝ k Y ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T))
  fderiv_eq : ∀ q ∈ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)),
    fderiv ℝ Φ q = (Y q).coprod (timePieceFn f Φ q)

omit [CompleteSpace E] in
lemma IsVariationalFlowProjection.of_le {hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ}
    {T : ℝ} {ρ : ℝ≥0} {Y : E × ℝ → (E →L[ℝ] E)} {k j : ℕ∞}
    (hY : IsVariationalFlowProjection hΦ T ρ Y k) (hjk : j ≤ k) :
    IsVariationalFlowProjection hΦ T ρ Y j := by
  refine
  { contDiffOn := ?_,
    fderiv_eq := hY.fderiv_eq }
  have hjk' : (j : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hjk
  exact hY.contDiffOn.of_le hjk'

end ProjectionPredicate

section RecursiveFlow

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

theorem contDiffOn_flow_succ_of_isVariationalFlowProjection
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    {T_out T_mid T M : ℝ} (hT : 0 < T) (hT_lt_mid : T < T_mid) (hT_mid_lt_out : T_mid < T_out)
    (hM : 0 ≤ M) (hMT_mid : M * T_mid < 1)
    (hsub : Icc (t₀ - T_out) (t₀ + T_out) ⊆ Icc tmin tmax)
    {ρ_out ρ_mid ρ : ℝ≥0} {r' : ℝ≥0} (hr' : 0 < r')
    (hρ_lt_mid : (ρ : ℝ) < (ρ_mid : ℝ)) (hρ_mid_lt_out : (ρ_mid : ℝ) < (ρ_out : ℝ))
    (hρρ' : (ρ_mid : ℝ) + (r' : ℝ) ≤ (r : ℝ))
    (hρ_out_le_r : (ρ_out : ℝ) ≤ (r : ℝ))
    (hA_bd : ∀ x ∈ closedBall x₀ (ρ_out : ℝ), ∀ τ ∈ Icc (t₀ - T_out) (t₀ + T_out),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M)
    {k : ℕ∞}
    (hf_succ : ContDiffOn ℝ (k + 1) (uncurry f) (Set.univ : Set (ℝ × E)))
    (hΦ_Ck : ContDiffOn ℝ k Φ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)))
    {Y : E × ℝ → (E →L[ℝ] E)}
    (hY : IsVariationalFlowProjection hΦ T ρ Y k) :
    ContDiffOn ℝ (k + 1) Φ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) :=
  contDiffOn_flow_succ_of_spatial_smooth hΦ hT hT_lt_mid hT_mid_lt_out hM hMT_mid
    hsub hr' hρ_lt_mid hρ_mid_lt_out hρρ' hρ_out_le_r hA_bd hf_succ hΦ_Ck
    hY.contDiffOn hY.fderiv_eq

theorem contDiffOn_flow_of_isVariationalFlowProjection_seq
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    {T_out T_mid T M : ℝ} (hT : 0 < T) (hT_lt_mid : T < T_mid) (hT_mid_lt_out : T_mid < T_out)
    (hM : 0 ≤ M) (hMT_mid : M * T_mid < 1)
    (hsub : Icc (t₀ - T_out) (t₀ + T_out) ⊆ Icc tmin tmax)
    {ρ_out ρ_mid ρ : ℝ≥0} {r' : ℝ≥0} (hr' : 0 < r')
    (hρ_lt_mid : (ρ : ℝ) < (ρ_mid : ℝ)) (hρ_mid_lt_out : (ρ_mid : ℝ) < (ρ_out : ℝ))
    (hρρ' : (ρ_mid : ℝ) + (r' : ℝ) ≤ (r : ℝ))
    (hρ_out_le_r : (ρ_out : ℝ) ≤ (r : ℝ))
    (hA_bd : ∀ x ∈ closedBall x₀ (ρ_out : ℝ), ∀ τ ∈ Icc (t₀ - T_out) (t₀ + T_out),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M)
    (k : ℕ)
    (hf_Ck : ContDiffOn ℝ (k : ℕ∞) (uncurry f) (Set.univ : Set (ℝ × E)))
    (Y_seq : ℕ → E × ℝ → (E →L[ℝ] E))
    (hY_seq : ∀ j : ℕ, j + 1 ≤ k →
      IsVariationalFlowProjection hΦ T ρ (Y_seq j) (j : ℕ∞)) :
    ContDiffOn ℝ (k : ℕ∞) Φ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) := by
  refine contDiffOn_flow_of_spatial_smooth_seq hΦ hT hT_lt_mid hT_mid_lt_out hM hMT_mid hsub hr'
    hρ_lt_mid hρ_mid_lt_out hρρ' hρ_out_le_r hA_bd k hf_Ck Y_seq ?_ ?_
  · intro j hj
    exact (hY_seq j hj).contDiffOn
  · intro j hj
    exact (hY_seq j hj).fderiv_eq

theorem contDiffOn_flow_of_isVariationalFlowProjection_top
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    {T_out T_mid T M : ℝ} (hT : 0 < T) (hT_lt_mid : T < T_mid) (hT_mid_lt_out : T_mid < T_out)
    (hM : 0 ≤ M) (hMT_mid : M * T_mid < 1)
    (hsub : Icc (t₀ - T_out) (t₀ + T_out) ⊆ Icc tmin tmax)
    {ρ_out ρ_mid ρ : ℝ≥0} {r' : ℝ≥0} (hr' : 0 < r')
    (hρ_lt_mid : (ρ : ℝ) < (ρ_mid : ℝ)) (hρ_mid_lt_out : (ρ_mid : ℝ) < (ρ_out : ℝ))
    (hρρ' : (ρ_mid : ℝ) + (r' : ℝ) ≤ (r : ℝ))
    (hρ_out_le_r : (ρ_out : ℝ) ≤ (r : ℝ))
    (hA_bd : ∀ x ∈ closedBall x₀ (ρ_out : ℝ), ∀ τ ∈ Icc (t₀ - T_out) (t₀ + T_out),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M)
    (k : ℕ) (hk : 1 ≤ k)
    (hf_Ck : ContDiffOn ℝ (k : ℕ∞) (uncurry f) (Set.univ : Set (ℝ × E)))
    {Y : E × ℝ → (E →L[ℝ] E)}
    (hY : IsVariationalFlowProjection hΦ T ρ Y ((k - 1 : ℕ) : ℕ∞)) :
    ContDiffOn ℝ (k : ℕ∞) Φ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) := by
  set Y_seq : ℕ → E × ℝ → (E →L[ℝ] E) := fun _ => Y with hY_seq_def
  refine contDiffOn_flow_of_isVariationalFlowProjection_seq hΦ hT hT_lt_mid hT_mid_lt_out hM
    hMT_mid hsub hr' hρ_lt_mid hρ_mid_lt_out hρρ' hρ_out_le_r hA_bd k hf_Ck Y_seq ?_
  intro j hj
  have hj_le : (j : ℕ∞) ≤ ((k - 1 : ℕ) : ℕ∞) := by
    have h : j ≤ k - 1 := by omega
    exact_mod_cast h
  exact hY.of_le hj_le

end RecursiveFlow

section FderivCoprodIdentity

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

def spatialPieceFn (Φ : E × ℝ → E) : E × ℝ → (E →L[ℝ] E) :=
  fun q => (fderiv ℝ Φ q).comp (ContinuousLinearMap.inl ℝ E ℝ)

omit [CompleteSpace E] in
@[simp]
lemma spatialPieceFn_apply (Φ : E × ℝ → E) (q : E × ℝ) :
    spatialPieceFn Φ q = (fderiv ℝ Φ q).comp (ContinuousLinearMap.inl ℝ E ℝ) := rfl

theorem fderiv_flow_eq_coprod_spatialPiece
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {T_out T_mid T M : ℝ} (hT : 0 < T) (hT_lt_mid : T < T_mid) (hT_mid_lt_out : T_mid < T_out)
    (hM : 0 ≤ M) (hMT_mid : M * T_mid < 1)
    (hsub : Icc (t₀ - T_out) (t₀ + T_out) ⊆ Icc tmin tmax)
    {ρ_out ρ_mid ρ : ℝ≥0} {r' : ℝ≥0} (hr' : 0 < r')
    (hρ_lt_mid : (ρ : ℝ) < (ρ_mid : ℝ)) (hρ_mid_lt_out : (ρ_mid : ℝ) < (ρ_out : ℝ))
    (hρρ' : (ρ_mid : ℝ) + (r' : ℝ) ≤ (r : ℝ))
    (hA_bd : ∀ x ∈ closedBall x₀ (ρ_out : ℝ), ∀ τ ∈ Icc (t₀ - T_out) (t₀ + T_out),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M) :
    ∀ q ∈ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)),
      fderiv ℝ Φ q = (spatialPieceFn Φ q).coprod (timePieceFn f Φ q) := by
  have hT_mid_pos : 0 < T_mid := lt_trans hT hT_lt_mid
  have hρ_mid_pos : 0 < (ρ_mid : ℝ) := lt_of_le_of_lt (ρ.coe_nonneg) hρ_lt_mid
  have hsub_mid_out : Icc (t₀ - T_mid) (t₀ + T_mid) ⊆ Icc (t₀ - T_out) (t₀ + T_out) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hsub_mid : Icc (t₀ - T_mid) (t₀ + T_mid) ⊆ Icc tmin tmax := hsub_mid_out.trans hsub
  have hA_bd_mid : ∀ x ∈ closedBall x₀ (ρ_mid : ℝ), ∀ τ ∈ Icc (t₀ - T_mid) (t₀ + T_mid),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M := fun x hx τ hτ =>
    hA_bd x (closedBall_subset_closedBall (le_of_lt hρ_mid_lt_out) hx) τ (hsub_mid_out hτ)
  intro q hq
  rcases hq with ⟨hq_x, hq_t⟩
  rw [mem_ball] at hq_x
  obtain ⟨x, t⟩ := q
  have hx_cb_mid : x ∈ closedBall x₀ (ρ_mid : ℝ) :=
    mem_closedBall.mpr (le_of_lt (lt_trans hq_x hρ_lt_mid))
  have hq_t_mid : t ∈ Ioo (t₀ - T_mid) (t₀ + T_mid) :=
    ⟨by linarith [hq_t.1], by linarith [hq_t.2]⟩
  have hfd_at := hasFDerivAt_flow_jointly_at hΦ hf_C1 hT_mid_pos hM hMT_mid hsub_mid hr' hρρ'
    hA_bd_mid hx_cb_mid hq_t_mid
  have hfd_eq := hfd_at.fderiv
  set Lsp : E →L[ℝ] E :=
    variationalLinearMapAt (f := f) (α := fun s => Φ ⟨x, s⟩) (t₀ := t₀)
      hT_mid_pos hM hMT_mid
      (((hΦ.restrict_center_of_norm_le (x₁ := x) (r' := r') (by
          rw [mem_closedBall] at hx_cb_mid; linarith)).continuousOn_fderiv_along_orbit hf_C1 x
        (Metric.mem_closedBall_self (by exact_mod_cast (le_of_lt hr')))).mono hsub_mid)
      (fun τ hτ => hA_bd_mid x hx_cb_mid τ hτ) (Ioo_subset_Icc_self hq_t_mid) with hLsp_def
  set Lti : ℝ →L[ℝ] E :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (f t (Φ ⟨x, t⟩)) with hLti_def
  have hti_eq : timePieceFn f Φ (x, t) = Lti := rfl
  have hsp_eq : spatialPieceFn Φ (x, t) = Lsp := by
    rw [spatialPieceFn_apply, hfd_eq]
    exact ContinuousLinearMap.coprod_comp_inl Lsp Lti
  rw [hsp_eq, hti_eq, hfd_eq]

end FderivCoprodIdentity

section LevelTwo

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

theorem exists_isLocalFlow_augmentedVectorField_of_C2
    (hf_C2 : ContDiffOn ℝ 2 (uncurry f) (Set.univ : Set (ℝ × E)))
    (t₀ : ℝ) (p₀ : E × (E →L[ℝ] E)) :
    ∃ (R : ℝ≥0) (ε : ℝ) (_ : 0 < R) (_ : 0 < ε)
      (aΦ : (E × (E →L[ℝ] E)) × ℝ → E × (E →L[ℝ] E)),
      IsLocalFlow (augmentedVectorField f) t₀ p₀ R (t₀ - ε) (t₀ + ε) aΦ := by
  have hf_succ : ContDiffOn ℝ ((1 : ℕ∞) + 1) (uncurry f) (Set.univ : Set (ℝ × E)) := by
    norm_num
    exact hf_C2
  have h_augmentedVectorField_C1 : ContDiffOn ℝ 1 (uncurry (augmentedVectorField f))
      (Set.univ : Set (ℝ × (E × (E →L[ℝ] E)))) :=
    augmentedVectorField_uncurry_contDiff (k := (1 : ℕ∞)) hf_succ
  exact exists_isLocalFlow_of_contDiffOn_univ (augmentedVectorField f) h_augmentedVectorField_C1 t₀ p₀

theorem contDiffOn_flow_of_isLocalFlow_C2_of_isVariationalFlowProjection
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf_C2 : ContDiffOn ℝ 2 (uncurry f) (Set.univ : Set (ℝ × E)))
    {T_out T_mid T M : ℝ} (hT : 0 < T) (hT_lt_mid : T < T_mid) (hT_mid_lt_out : T_mid < T_out)
    (hM : 0 ≤ M) (hMT_mid : M * T_mid < 1)
    (hsub : Icc (t₀ - T_out) (t₀ + T_out) ⊆ Icc tmin tmax)
    {ρ_out ρ_mid ρ : ℝ≥0} {r' : ℝ≥0} (hr' : 0 < r')
    (hρ_lt_mid : (ρ : ℝ) < (ρ_mid : ℝ)) (hρ_mid_lt_out : (ρ_mid : ℝ) < (ρ_out : ℝ))
    (hρρ' : (ρ_mid : ℝ) + (r' : ℝ) ≤ (r : ℝ))
    (hρ_out_le_r : (ρ_out : ℝ) ≤ (r : ℝ))
    (hA_bd : ∀ x ∈ closedBall x₀ (ρ_out : ℝ), ∀ τ ∈ Icc (t₀ - T_out) (t₀ + T_out),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M)
    {Y : E × ℝ → (E →L[ℝ] E)}
    (hY : IsVariationalFlowProjection hΦ T ρ Y 1) :
    ContDiffOn ℝ 2 Φ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) := by
  have hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)) := by
    have h_le : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((2 : ℕ∞) : WithTop ℕ∞) := by
      exact_mod_cast (by decide : (1 : ℕ∞) ≤ 2)
    exact hf_C2.of_le h_le
  have hΦ_C1 : ContDiffOn ℝ 1 Φ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) :=
    contDiffOn_flow_of_isLocalFlow hΦ hf_C1 hT hT_lt_mid hT_mid_lt_out hM hMT_mid hsub hr'
      hρ_lt_mid hρ_mid_lt_out hρρ' hρ_out_le_r hA_bd
  have hf_succ : ContDiffOn ℝ ((1 : ℕ∞) + 1) (uncurry f) (Set.univ : Set (ℝ × E)) := by
    norm_num
    exact hf_C2
  have h_step := contDiffOn_flow_succ_of_isVariationalFlowProjection hΦ hT hT_lt_mid
    hT_mid_lt_out hM hMT_mid hsub hr' hρ_lt_mid hρ_mid_lt_out hρρ' hρ_out_le_r hA_bd
    (k := (1 : ℕ∞)) hf_succ hΦ_C1 hY
  norm_num at h_step
  exact h_step

end LevelTwo

section AugmentedFlowProjection

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

def fromAugmentedFlow (aΦ : (E × (E →L[ℝ] E)) × ℝ → E × (E →L[ℝ] E)) :
    E × ℝ → (E →L[ℝ] E) :=
  fun q => (aΦ ⟨(q.1, ContinuousLinearMap.id ℝ E), q.2⟩).2

omit [CompleteSpace E] in
@[simp]
lemma fromAugmentedFlow_apply (aΦ : (E × (E →L[ℝ] E)) × ℝ → E × (E →L[ℝ] E))
    (x : E) (t : ℝ) :
    fromAugmentedFlow aΦ (x, t) = (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), t⟩).2 := rfl

omit [CompleteSpace E] in
theorem contDiffOn_fromAugmentedFlow
    {aΦ : (E × (E →L[ℝ] E)) × ℝ → E × (E →L[ℝ] E)}
    {k : ℕ∞} {Ω : Set ((E × (E →L[ℝ] E)) × ℝ)} {U : Set (E × ℝ)}
    (haΦ : ContDiffOn ℝ k aΦ Ω)
    (hmap : MapsTo (fun q : E × ℝ => ((q.1, ContinuousLinearMap.id ℝ E), q.2)) U Ω) :
    ContDiffOn ℝ k (fromAugmentedFlow aΦ) U := by
  have h_embed_smooth : ContDiff ℝ (k : ℕ∞)
      (fun q : E × ℝ => ((q.1, ContinuousLinearMap.id ℝ E), q.2) :
        E × ℝ → (E × (E →L[ℝ] E)) × ℝ) := by
    refine ContDiff.prodMk ?_ contDiff_snd
    refine ContDiff.prodMk contDiff_fst ?_
    exact contDiff_const
  have h_embed_Ck : ContDiffOn ℝ k
      (fun q : E × ℝ => ((q.1, ContinuousLinearMap.id ℝ E), q.2) :
        E × ℝ → (E × (E →L[ℝ] E)) × ℝ) U :=
    h_embed_smooth.contDiffOn
  have hcomp : ContDiffOn ℝ k (aΦ ∘ (fun q : E × ℝ =>
      ((q.1, ContinuousLinearMap.id ℝ E), q.2))) U :=
    haΦ.comp h_embed_Ck hmap
  have hsnd_smooth : ContDiff ℝ (k : ℕ∞)
      (fun p : E × (E →L[ℝ] E) => p.2) := contDiff_snd
  have hsnd_Ck : ContDiffOn ℝ k (fun p : E × (E →L[ℝ] E) => p.2)
      (Set.univ : Set (E × (E →L[ℝ] E))) := hsnd_smooth.contDiffOn
  have hmaps : MapsTo (aΦ ∘ (fun q : E × ℝ =>
      ((q.1, ContinuousLinearMap.id ℝ E), q.2))) U
      (Set.univ : Set (E × (E →L[ℝ] E))) := fun _ _ => mem_univ _
  have hfinal : ContDiffOn ℝ k
      ((fun p : E × (E →L[ℝ] E) => p.2) ∘ (aΦ ∘ (fun q : E × ℝ =>
        ((q.1, ContinuousLinearMap.id ℝ E), q.2)))) U :=
    hsnd_Ck.comp hcomp hmaps
  have heq : ((fun p : E × (E →L[ℝ] E) => p.2) ∘ (aΦ ∘ (fun q : E × ℝ =>
        ((q.1, ContinuousLinearMap.id ℝ E), q.2))))
      = fromAugmentedFlow aΦ := by
    funext q
    rfl
  rw [heq] at hfinal
  exact hfinal

end AugmentedFlowProjection

section Abstract

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

theorem contDiffOn_flow_succ_of_augmentedFlow
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    {T_out T_mid T M : ℝ} (hT : 0 < T) (hT_lt_mid : T < T_mid) (hT_mid_lt_out : T_mid < T_out)
    (hM : 0 ≤ M) (hMT_mid : M * T_mid < 1)
    (hsub : Icc (t₀ - T_out) (t₀ + T_out) ⊆ Icc tmin tmax)
    {ρ_out ρ_mid ρ : ℝ≥0} {r' : ℝ≥0} (hr' : 0 < r')
    (hρ_lt_mid : (ρ : ℝ) < (ρ_mid : ℝ)) (hρ_mid_lt_out : (ρ_mid : ℝ) < (ρ_out : ℝ))
    (hρρ' : (ρ_mid : ℝ) + (r' : ℝ) ≤ (r : ℝ))
    (hρ_out_le_r : (ρ_out : ℝ) ≤ (r : ℝ))
    (hA_bd : ∀ x ∈ closedBall x₀ (ρ_out : ℝ), ∀ τ ∈ Icc (t₀ - T_out) (t₀ + T_out),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M)
    {k : ℕ∞}
    (hf_succ : ContDiffOn ℝ (k + 1) (uncurry f) (Set.univ : Set (ℝ × E)))
    (hΦ_Ck : ContDiffOn ℝ k Φ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)))
    {aΦ : (E × (E →L[ℝ] E)) × ℝ → E × (E →L[ℝ] E)}
    {Ω : Set ((E × (E →L[ℝ] E)) × ℝ)}
    (haΦ_Ck : ContDiffOn ℝ k aΦ Ω)
    (hmap : MapsTo (fun q : E × ℝ => ((q.1, ContinuousLinearMap.id ℝ E), q.2))
      ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) Ω)
    (h_fderiv_eq : ∀ q ∈ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)),
      fderiv ℝ Φ q = (fromAugmentedFlow aΦ q).coprod (timePieceFn f Φ q)) :
    ContDiffOn ℝ (k + 1) Φ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) := by
  have hY_Ck : ContDiffOn ℝ k (fromAugmentedFlow aΦ)
      ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) := contDiffOn_fromAugmentedFlow haΦ_Ck hmap
  have hY : IsVariationalFlowProjection hΦ T ρ (fromAugmentedFlow aΦ) k :=
    { contDiffOn := hY_Ck, fderiv_eq := h_fderiv_eq }
  exact contDiffOn_flow_succ_of_isVariationalFlowProjection hΦ hT hT_lt_mid hT_mid_lt_out hM
    hMT_mid hsub hr' hρ_lt_mid hρ_mid_lt_out hρρ' hρ_out_le_r hA_bd hf_succ hΦ_Ck hY

end Abstract

section AggregatedPublic

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

theorem contDiffOn_flow_of_augmentedFlow_seq
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    {T_out T_mid T M : ℝ} (hT : 0 < T) (hT_lt_mid : T < T_mid) (hT_mid_lt_out : T_mid < T_out)
    (hM : 0 ≤ M) (hMT_mid : M * T_mid < 1)
    (hsub : Icc (t₀ - T_out) (t₀ + T_out) ⊆ Icc tmin tmax)
    {ρ_out ρ_mid ρ : ℝ≥0} {r' : ℝ≥0} (hr' : 0 < r')
    (hρ_lt_mid : (ρ : ℝ) < (ρ_mid : ℝ)) (hρ_mid_lt_out : (ρ_mid : ℝ) < (ρ_out : ℝ))
    (hρρ' : (ρ_mid : ℝ) + (r' : ℝ) ≤ (r : ℝ))
    (hρ_out_le_r : (ρ_out : ℝ) ≤ (r : ℝ))
    (hA_bd : ∀ x ∈ closedBall x₀ (ρ_out : ℝ), ∀ τ ∈ Icc (t₀ - T_out) (t₀ + T_out),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M)
    (k : ℕ)
    (hf_Ck : ContDiffOn ℝ (k : ℕ∞) (uncurry f) (Set.univ : Set (ℝ × E)))
    (aΦ_seq : ℕ → (E × (E →L[ℝ] E)) × ℝ → E × (E →L[ℝ] E))
    (Ω_seq : ℕ → Set ((E × (E →L[ℝ] E)) × ℝ))
    (haΦ_Ck : ∀ j : ℕ, j + 1 ≤ k →
      ContDiffOn ℝ (j : ℕ∞) (aΦ_seq j) (Ω_seq j))
    (hmap_seq : ∀ j : ℕ, j + 1 ≤ k →
      MapsTo (fun q : E × ℝ => ((q.1, ContinuousLinearMap.id ℝ E), q.2))
        ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) (Ω_seq j))
    (h_fderiv_eq_seq : ∀ j : ℕ, j + 1 ≤ k →
      ∀ q ∈ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)),
      fderiv ℝ Φ q = (fromAugmentedFlow (aΦ_seq j) q).coprod (timePieceFn f Φ q)) :
    ContDiffOn ℝ (k : ℕ∞) Φ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) := by
  set Y_seq : ℕ → E × ℝ → (E →L[ℝ] E) := fun j => fromAugmentedFlow (aΦ_seq j) with hY_seq_def
  refine contDiffOn_flow_of_isVariationalFlowProjection_seq hΦ hT hT_lt_mid hT_mid_lt_out hM
    hMT_mid hsub hr' hρ_lt_mid hρ_mid_lt_out hρρ' hρ_out_le_r hA_bd k hf_Ck Y_seq ?_
  intro j hj
  refine
  { contDiffOn := contDiffOn_fromAugmentedFlow (haΦ_Ck j hj) (hmap_seq j hj),
    fderiv_eq := h_fderiv_eq_seq j hj }

end AggregatedPublic

section OperatorVariational

variable {f : ℝ → E → E} {α : ℝ → E} {t₀ : ℝ}

omit [CompleteSpace E] in
lemma hasDerivWithinAt_apply {Z Z' : ℝ → (E →L[ℝ] E)} {s : Set ℝ} {t : ℝ} {δ : E}
    (hZ : HasDerivWithinAt Z (Z' t) s t) :
    HasDerivWithinAt (fun τ => Z τ δ) ((Z' t) δ) s t := by
  set applyδ : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E δ
  have happ : HasFDerivAt applyδ applyδ (Z t) := applyδ.hasFDerivAt
  have hZ_fd : HasFDerivWithinAt Z
      (ContinuousLinearMap.toSpanSingleton ℝ (Z' t)) s t := hZ.hasFDerivWithinAt
  have happ_fd := happ.comp_hasFDerivWithinAt t hZ_fd
  have heq : applyδ.comp (ContinuousLinearMap.toSpanSingleton ℝ (Z' t))
      = ContinuousLinearMap.toSpanSingleton ℝ ((Z' t) δ) := by
    apply ContinuousLinearMap.ext
    intro r
    simp [applyδ, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply]
  rw [heq] at happ_fd
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  exact happ_fd

omit [CompleteSpace E] in
theorem isVariationalSolutionOn_apply
    {T : ℝ}
    {Z : ℝ → E →L[ℝ] E}
    (hZ_initial : Z t₀ = ContinuousLinearMap.id ℝ E)
    (hZ_deriv : ∀ t ∈ Icc (t₀ - T) (t₀ + T),
      HasDerivWithinAt Z ((fderiv ℝ (f t) (α t)).comp (Z t))
        (Icc (t₀ - T) (t₀ + T)) t)
    (δ : E) :
    IsVariationalSolutionOn f α δ t₀ (fun s => Z s δ) (Icc (t₀ - T) (t₀ + T)) := by
  refine ⟨?_, ?_⟩
  · have : Z t₀ δ = ContinuousLinearMap.id ℝ E δ := by rw [hZ_initial]
    simpa using this
  · intro t ht
    have hZ_d := hZ_deriv t ht
    have happ := hasDerivWithinAt_apply (Z := Z)
      (Z' := fun s => (fderiv ℝ (f s) (α s)).comp (Z s)) (δ := δ) hZ_d
    have hsimp : ((fderiv ℝ (f t) (α t)).comp (Z t)) δ
        = (fderiv ℝ (f t) (α t)) (Z t δ) := by rfl
    rw [hsimp] at happ
    exact happ

theorem Z_eq_variationalLinearMapAt
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hA_cont : ContinuousOn (fun t => fderiv ℝ (f t) (α t)) (Icc (t₀ - T) (t₀ + T)))
    (hA_bd : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α t)‖ ≤ M)
    {Z : ℝ → E →L[ℝ] E}
    (hZ_initial : Z t₀ = ContinuousLinearMap.id ℝ E)
    (hZ_deriv : ∀ t ∈ Icc (t₀ - T) (t₀ + T),
      HasDerivWithinAt Z ((fderiv ℝ (f t) (α t)).comp (Z t))
        (Icc (t₀ - T) (t₀ + T)) t)
    {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) :
    Z t = variationalLinearMapAt (f := f) (α := α) (t₀ := t₀) hT hM hMT hA_cont hA_bd ht := by
  apply ContinuousLinearMap.ext
  intro δ
  have h_Z_solution := isVariationalSolutionOn_apply (T := T) (Z := Z) hZ_initial hZ_deriv δ
  have h_var_solution := variationalSolutionFun_isSolution hT hM hMT hA_cont hA_bd δ
  have h_eq := IsVariationalSolutionOn.unique_Icc hT hA_cont h_Z_solution h_var_solution
  have hZδ_t : Z t δ
      = variationalSolutionFun (f := f) (α := α) (t₀ := t₀) hT hM hMT hA_cont hA_bd δ t :=
    h_eq ht
  rw [hZδ_t]
  exact (variationalLinearMapAt_apply hT hM hMT hA_cont hA_bd ht δ).symm

end OperatorVariational

section AugmentedFlowVariationalIdentification

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

theorem augmentedFlow_snd_eq_variationalLinearMapAt
    {aΦ : (E × (E →L[ℝ] E)) × ℝ → E × (E →L[ℝ] E)}
    {R : ℝ≥0} {tmin' tmax' : ℝ}
    {p₀ : E × (E →L[ℝ] E)}
    (haΦ : IsLocalFlow (augmentedVectorField f) t₀ p₀ R tmin' tmax' aΦ)
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hsub : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin' tmax')
    {x : E} (hx : (x, ContinuousLinearMap.id ℝ E) ∈ closedBall p₀ (R : ℝ))
    (hA_cont : ContinuousOn (fun t => fderiv ℝ (f t)
      ((aΦ ⟨(x, ContinuousLinearMap.id ℝ E), t⟩).1)) (Icc (t₀ - T) (t₀ + T)))
    (hA_bd : ∀ t ∈ Icc (t₀ - T) (t₀ + T),
      ‖fderiv ℝ (f t) ((aΦ ⟨(x, ContinuousLinearMap.id ℝ E), t⟩).1)‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) :
    (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), t⟩).2
      = variationalLinearMapAt (f := f)
          (α := fun s => (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩).1) (t₀ := t₀)
          hT hM hMT hA_cont hA_bd ht := by
  set p : E × (E →L[ℝ] E) := (x, ContinuousLinearMap.id ℝ E) with hp_def
  set orbit : ℝ → E × (E →L[ℝ] E) := fun s => aΦ ⟨p, s⟩ with horbit_def
  set Z : ℝ → E →L[ℝ] E := fun s => (orbit s).2 with hZ_def
  set α : ℝ → E := fun s => (orbit s).1 with hα_def
  have hZ_initial : Z t₀ = ContinuousLinearMap.id ℝ E := by
    have h_initial : orbit t₀ = p := haΦ.apply_initial p hx
    change (orbit t₀).2 = ContinuousLinearMap.id ℝ E
    rw [h_initial]
  have h_orbit_deriv : ∀ s ∈ Icc tmin' tmax',
      HasDerivWithinAt orbit (augmentedVectorField f s (orbit s)) (Icc tmin' tmax') s :=
    fun s hs => haΦ.hasDerivWithinAt p hx s hs
  have h_orbit_deriv' : ∀ s ∈ Icc (t₀ - T) (t₀ + T),
      HasDerivWithinAt orbit (augmentedVectorField f s (orbit s)) (Icc (t₀ - T) (t₀ + T)) s := by
    intro s hs
    exact (h_orbit_deriv s (hsub hs)).mono hsub
  have hZ_deriv : ∀ s ∈ Icc (t₀ - T) (t₀ + T),
      HasDerivWithinAt Z ((fderiv ℝ (f s) (α s)).comp (Z s))
        (Icc (t₀ - T) (t₀ + T)) s := by
    intro s hs
    have h := h_orbit_deriv' s hs
    set sndCLM : (E × (E →L[ℝ] E)) →L[ℝ] (E →L[ℝ] E) :=
      ContinuousLinearMap.snd ℝ E (E →L[ℝ] E)
    have h_fd := h.hasFDerivWithinAt
    have h_snd_at := (sndCLM.hasFDerivAt).comp_hasFDerivWithinAt s h_fd
    have heq : sndCLM.comp (ContinuousLinearMap.toSpanSingleton ℝ
      (augmentedVectorField f s (orbit s)))
        = ContinuousLinearMap.toSpanSingleton ℝ ((augmentedVectorField f s (orbit s)).2) := by
      apply ContinuousLinearMap.ext
      intro r
      change (sndCLM (r • augmentedVectorField f s (orbit s)))
        = r • (augmentedVectorField f s (orbit s)).2
      change (r • augmentedVectorField f s (orbit s)).2 = r • (augmentedVectorField f s (orbit s)).2
      rfl
    rw [heq] at h_snd_at
    have h_aug_snd : (augmentedVectorField f s (orbit s)).2
        = (fderiv ℝ (f s) (α s)).comp (Z s) := rfl
    rw [h_aug_snd] at h_snd_at
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
    exact h_snd_at
  exact Z_eq_variationalLinearMapAt hT hM hMT hA_cont hA_bd hZ_initial hZ_deriv ht

end AugmentedFlowVariationalIdentification

section UniformContainment

variable [FiniteDimensional ℝ E]
variable {x₀ : E} {t₀ tmin tmax : ℝ}

omit [CompleteSpace E] in
theorem exists_uniform_time_containment
    {ρ₀ : ℝ} (Ψ : E × ℝ → E)
    (hΨ_cont : ContinuousOn Ψ (closedBall x₀ ρ₀ ×ˢ Icc tmin tmax))
    (hΨ_initial : ∀ x ∈ closedBall x₀ ρ₀, Ψ (x, t₀) = x)
    (ht₀ : t₀ ∈ Ioo tmin tmax) (hρ₀_pos : 0 < ρ₀)
    {ρ_b : ℝ} (hρ_b_pos : 0 < ρ_b) :
    ∃ ρ_c > 0, ∃ T_c > 0, ρ_c ≤ ρ₀ ∧ Icc (t₀ - T_c) (t₀ + T_c) ⊆ Icc tmin tmax ∧
      ∀ x ∈ closedBall x₀ ρ_c, ∀ t ∈ Ioo (t₀ - T_c) (t₀ + T_c),
        Ψ (x, t) ∈ closedBall x₀ ρ_b := by
  have hcompact : IsCompact (closedBall x₀ ρ₀ ×ˢ Icc tmin tmax) :=
    (isCompact_closedBall x₀ ρ₀).prod isCompact_Icc
  have huc : UniformContinuousOn Ψ (closedBall x₀ ρ₀ ×ˢ Icc tmin tmax) :=
    hcompact.uniformContinuousOn_of_continuous hΨ_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ρ_b / 2) (by positivity)
  set ρ_c : ℝ := min ρ₀ (ρ_b / 2) with hρ_c_def
  have hρ_c_pos : 0 < ρ_c := lt_min hρ₀_pos (by positivity)
  have hρ_c_le : ρ_c ≤ ρ₀ := min_le_left _ _
  have hρ_c_le_b : ρ_c ≤ ρ_b / 2 := min_le_right _ _
  set d : ℝ := min (t₀ - tmin) (tmax - t₀) with hd_def
  have hd_pos : 0 < d := lt_min (by linarith [ht₀.1]) (by linarith [ht₀.2])
  set T_c : ℝ := min (δ / 2) (d / 2) with hT_c_def
  have hT_c_pos : 0 < T_c := lt_min (by linarith) (by linarith)
  have hT_c_lt_δ : T_c < δ := by
    calc T_c ≤ δ / 2 := min_le_left _ _
      _ < δ := by linarith
  have hsub : Icc (t₀ - T_c) (t₀ + T_c) ⊆ Icc tmin tmax := by
    apply Icc_subset_Icc
    · have hh : d ≤ t₀ - tmin := min_le_left _ _
      have ht : T_c ≤ d / 2 := min_le_right _ _
      linarith
    · have hh : d ≤ tmax - t₀ := min_le_right _ _
      have ht : T_c ≤ d / 2 := min_le_right _ _
      linarith
  refine ⟨ρ_c, hρ_c_pos, T_c, hT_c_pos, hρ_c_le, hsub, ?_⟩
  intro x hx t ht
  have hx₀ : x ∈ closedBall x₀ ρ₀ := closedBall_subset_closedBall hρ_c_le hx
  have ht_Icc : t ∈ Icc tmin tmax := hsub (Ioo_subset_Icc_self ht)
  have ht₀_Icc : t₀ ∈ Icc tmin tmax := ⟨le_of_lt ht₀.1, le_of_lt ht₀.2⟩
  have hmem1 : ((x, t) : E × ℝ) ∈ closedBall x₀ ρ₀ ×ˢ Icc tmin tmax := ⟨hx₀, ht_Icc⟩
  have hmem2 : ((x, t₀) : E × ℝ) ∈ closedBall x₀ ρ₀ ×ˢ Icc tmin tmax := ⟨hx₀, ht₀_Icc⟩
  have hdist_xt : dist ((x, t) : E × ℝ) (x, t₀) < δ := by
    rw [Prod.dist_eq]
    simp only [dist_self, max_eq_right (dist_nonneg)]
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1, hT_c_lt_δ], by linarith [ht.2, hT_c_lt_δ]⟩
  have hclose : dist (Ψ (x, t)) (Ψ (x, t₀)) < ρ_b / 2 := hδ _ hmem1 _ hmem2 hdist_xt
  rw [hΨ_initial x hx₀] at hclose
  rw [mem_closedBall]
  have hx_dist : dist x x₀ ≤ ρ_b / 2 := le_trans (mem_closedBall.mp hx) hρ_c_le_b
  calc dist (Ψ (x, t)) x₀ ≤ dist (Ψ (x, t)) x + dist x x₀ := dist_triangle _ _ _
    _ ≤ ρ_b / 2 + ρ_b / 2 := add_le_add (le_of_lt hclose) hx_dist
    _ = ρ_b := by ring

end UniformContainment

section OrbitUniqueness

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

omit [CompleteSpace E] in
theorem orbit_unique_Ioo
    {a b : ℝ} {y₁ y₂ : ℝ → E} {K : ℝ≥0} {c : E} {ρ : ℝ}
    (ht₀ : t₀ ∈ Ioo a b)
    (hLip : ∀ t ∈ Ioo a b, LipschitzOnWith K (f t) (closedBall c ρ))
    (hy₁ : ∀ t ∈ Ioo a b, HasDerivAt y₁ (f t (y₁ t)) t)
    (hy₂ : ∀ t ∈ Ioo a b, HasDerivAt y₂ (f t (y₂ t)) t)
    (hy₁_mem : ∀ t ∈ Ioo a b, y₁ t ∈ closedBall c ρ)
    (hy₂_mem : ∀ t ∈ Ioo a b, y₂ t ∈ closedBall c ρ)
    (hinit : y₁ t₀ = y₂ t₀) :
    EqOn y₁ y₂ (Ioo a b) := by
  exact ODE_solution_unique_of_mem_Ioo (v := fun t y => f t y)
    (s := fun _ => closedBall c ρ) (K := K)
    hLip ht₀
    (fun t ht => ⟨hy₁ t ht, hy₁_mem t ht⟩)
    (fun t ht => ⟨hy₂ t ht, hy₂_mem t ht⟩)
    hinit

omit [CompleteSpace E] in
theorem augmentedFlow_fst_eq_flow
    {aΦ : (E × (E →L[ℝ] E)) × ℝ → E × (E →L[ℝ] E)}
    {R : ℝ≥0} {tmin' tmax' : ℝ} {p₀ : E × (E →L[ℝ] E)}
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (haΦ : IsLocalFlow (augmentedVectorField f) t₀ p₀ R tmin' tmax' aΦ)
    {a b : ℝ} {K : ℝ≥0} {c : E} {ρ_b : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (ha_sub : Ioo a b ⊆ Icc tmin tmax) (ha_sub' : Ioo a b ⊆ Icc tmin' tmax')
    (hLip : ∀ t ∈ Ioo a b, LipschitzOnWith K (f t) (closedBall c ρ_b))
    {x : E} (hx : x ∈ closedBall x₀ (r : ℝ))
    (hxp : (x, ContinuousLinearMap.id ℝ E) ∈ closedBall p₀ (R : ℝ))
    (hy₁_mem : ∀ t ∈ Ioo a b, (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), t⟩).1 ∈ closedBall c ρ_b)
    (hy₂_mem : ∀ t ∈ Ioo a b, Φ ⟨x, t⟩ ∈ closedBall c ρ_b) :
    ∀ t ∈ Ioo a b, (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), t⟩).1 = Φ ⟨x, t⟩ := by
  set p : E × (E →L[ℝ] E) := (x, ContinuousLinearMap.id ℝ E) with hp_def
  set y₁ : ℝ → E := fun s => (aΦ ⟨p, s⟩).1 with hy₁_def
  set y₂ : ℝ → E := fun s => Φ ⟨x, s⟩ with hy₂_def
  have hy₁_deriv : ∀ t ∈ Ioo a b, HasDerivAt y₁ (f t (y₁ t)) t := by
    intro t ht
    have h_orbit := haΦ.hasDerivWithinAt p hxp t (ha_sub' ht)
    set fstCLM : (E × (E →L[ℝ] E)) →L[ℝ] E := ContinuousLinearMap.fst ℝ E (E →L[ℝ] E)
    have h_fd := h_orbit.hasFDerivWithinAt
    have h_fst_at := (fstCLM.hasFDerivAt).comp_hasFDerivWithinAt t h_fd
    have heq : fstCLM.comp
        (ContinuousLinearMap.toSpanSingleton ℝ (augmentedVectorField f t (aΦ ⟨p, t⟩)))
        = ContinuousLinearMap.toSpanSingleton ℝ ((augmentedVectorField f t (aΦ ⟨p, t⟩)).1) := by
      apply ContinuousLinearMap.ext
      intro s
      change fstCLM (s • augmentedVectorField f t (aΦ ⟨p, t⟩)) = s •
        (augmentedVectorField f t (aΦ ⟨p, t⟩)).1
      change (s • augmentedVectorField f t (aΦ ⟨p, t⟩)).1 = s •
        (augmentedVectorField f t (aΦ ⟨p, t⟩)).1
      rfl
    rw [heq] at h_fst_at
    have h_aug_fst : (augmentedVectorField f t (aΦ ⟨p, t⟩)).1 = f t (y₁ t) := rfl
    rw [h_aug_fst] at h_fst_at
    have h_within : HasDerivWithinAt y₁ (f t (y₁ t)) (Icc tmin' tmax') t := by
      rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
      exact h_fst_at
    exact (h_within.mono ha_sub').hasDerivAt (isOpen_Ioo.mem_nhds ht)
  have hy₂_deriv : ∀ t ∈ Ioo a b, HasDerivAt y₂ (f t (y₂ t)) t := by
    intro t ht
    have h_within := hΦ.hasDerivWithinAt x hx t (ha_sub ht)
    exact (h_within.mono ha_sub).hasDerivAt (isOpen_Ioo.mem_nhds ht)
  have hinit : y₁ t₀ = y₂ t₀ := by
    have h1 : y₁ t₀ = x := by
      change (aΦ ⟨p, t₀⟩).1 = x
      rw [haΦ.apply_initial p hxp]
    have h2 : y₂ t₀ = x := by
      change Φ ⟨x, t₀⟩ = x
      exact hΦ.apply_initial x hx
    rw [h1, h2]
  exact orbit_unique_Ioo ht₀ hLip hy₁_deriv hy₂_deriv hy₁_mem hy₂_mem hinit

end OrbitUniqueness

section VariationalLinearMapCongr

variable {f : ℝ → E → E} {α₁ α₂ : ℝ → E} {t₀ : ℝ}

omit [CompleteSpace E] in
theorem IsVariationalSolutionOn.congr_central
    {T : ℝ} {δ : E} {y : ℝ → E}
    (hαeq : EqOn α₁ α₂ (Icc (t₀ - T) (t₀ + T)))
    (hy : IsVariationalSolutionOn f α₁ δ t₀ y (Icc (t₀ - T) (t₀ + T))) :
    IsVariationalSolutionOn f α₂ δ t₀ y (Icc (t₀ - T) (t₀ + T)) := by
  refine ⟨hy.1, ?_⟩
  intro t ht
  have hd := hy.2 t ht
  rwa [hαeq ht] at hd

theorem variationalLinearMapAt_congr_central
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hαeq : EqOn α₁ α₂ (Icc (t₀ - T) (t₀ + T)))
    (hA_cont₁ : ContinuousOn (fun t => fderiv ℝ (f t) (α₁ t)) (Icc (t₀ - T) (t₀ + T)))
    (hA_bd₁ : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α₁ t)‖ ≤ M)
    (hA_cont₂ : ContinuousOn (fun t => fderiv ℝ (f t) (α₂ t)) (Icc (t₀ - T) (t₀ + T)))
    (hA_bd₂ : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α₂ t)‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) :
    variationalLinearMapAt (f := f) (α := α₁) (t₀ := t₀) hT hM hMT hA_cont₁ hA_bd₁ ht
      = variationalLinearMapAt (f := f) (α := α₂) (t₀ := t₀) hT hM hMT hA_cont₂ hA_bd₂ ht := by
  apply ContinuousLinearMap.ext
  intro δ
  have h₁ := variationalSolutionFun_isSolution hT hM hMT hA_cont₁ hA_bd₁ δ
  have h₂ := variationalSolutionFun_isSolution hT hM hMT hA_cont₂ hA_bd₂ δ
  have h₁' : IsVariationalSolutionOn f α₂ δ t₀
      (variationalSolutionFun hT hM hMT hA_cont₁ hA_bd₁ δ) (Icc (t₀ - T) (t₀ + T)) :=
    IsVariationalSolutionOn.congr_central hαeq h₁
  have h_eq := IsVariationalSolutionOn.unique_Icc hT hA_cont₂ h₁' h₂
  rw [variationalLinearMapAt_apply, variationalLinearMapAt_apply]
  exact h_eq ht

end VariationalLinearMapCongr

section SpatialPieceVariational

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

theorem spatialPieceFn_eq_variationalLinearMapAt
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hsub : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin tmax)
    {ρ r' : ℝ≥0} (hr' : 0 < r')
    (hρρ' : (ρ : ℝ) + (r' : ℝ) ≤ (r : ℝ))
    (hA_bd : ∀ x ∈ closedBall x₀ (ρ : ℝ), ∀ τ ∈ Icc (t₀ - T) (t₀ + T),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M)
    {x : E} (hx : x ∈ closedBall x₀ (ρ : ℝ))
    {t : ℝ} (ht : t ∈ Ioo (t₀ - T) (t₀ + T)) :
    spatialPieceFn Φ (x, t)
      = variationalLinearMapAt (f := f) (α := fun s => Φ ⟨x, s⟩) (t₀ := t₀) hT hM hMT
          (((hΦ.restrict_center_of_norm_le (x₁ := x) (r' := r') (by
              rw [mem_closedBall] at hx; linarith)).continuousOn_fderiv_along_orbit hf_C1 x
            (Metric.mem_closedBall_self (by exact_mod_cast (le_of_lt hr')))).mono hsub)
          (fun τ hτ => hA_bd x hx τ hτ) (Ioo_subset_Icc_self ht) := by
  have hfd_at := hasFDerivAt_flow_jointly_at hΦ hf_C1 hT hM hMT hsub hr' hρρ' hA_bd hx ht
  have hfd_eq := hfd_at.fderiv
  rw [spatialPieceFn_apply, hfd_eq]
  exact ContinuousLinearMap.coprod_comp_inl _ _

end SpatialPieceVariational

section SpatialPieceAugmentedFlow

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

theorem spatialPieceFn_eq_fromAugmentedFlow
    {aΦ : (E × (E →L[ℝ] E)) × ℝ → E × (E →L[ℝ] E)}
    {R : ℝ≥0} {tmin' tmax' : ℝ}
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (haΦ : IsLocalFlow (augmentedVectorField f) t₀ (x₀, ContinuousLinearMap.id ℝ E) R tmin' tmax'
      aΦ)
    (hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {T T' M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1) (hTT' : T < T')
    (hsub : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin tmax)
    (hsub' : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin' tmax')
    (hsubO : Ioo (t₀ - T') (t₀ + T') ⊆ Icc tmin tmax)
    (hsubO' : Ioo (t₀ - T') (t₀ + T') ⊆ Icc tmin' tmax')
    {K : ℝ≥0} {ρ_b : ℝ}
    (hLip : ∀ t ∈ Ioo (t₀ - T') (t₀ + T'), LipschitzOnWith K (f t) (closedBall x₀ ρ_b))
    {ρ r' : ℝ≥0} (hr' : 0 < r')
    (hρρ' : (ρ : ℝ) + (r' : ℝ) ≤ (r : ℝ)) (hρR : (ρ : ℝ) ≤ (R : ℝ))
    (hA_bd : ∀ x ∈ closedBall x₀ (ρ : ℝ), ∀ τ ∈ Icc (t₀ - T) (t₀ + T),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M)
    {x : E} (hx : x ∈ closedBall x₀ (ρ : ℝ))
    (hy₁_mem : ∀ s ∈ Ioo (t₀ - T') (t₀ + T'),
      (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩).1 ∈ closedBall x₀ ρ_b)
    (hy₂_mem : ∀ s ∈ Ioo (t₀ - T') (t₀ + T'), Φ ⟨x, s⟩ ∈ closedBall x₀ ρ_b)
    {t : ℝ} (ht : t ∈ Ioo (t₀ - T) (t₀ + T)) :
    spatialPieceFn Φ (x, t) = fromAugmentedFlow aΦ (x, t) := by
  have hx_le : dist x x₀ ≤ (ρ : ℝ) := by rw [mem_closedBall] at hx; exact hx
  have hx_r : x ∈ closedBall x₀ (r : ℝ) :=
    mem_closedBall.mpr (by linarith [r'.coe_nonneg])
  have hxp : (x, ContinuousLinearMap.id ℝ E) ∈ closedBall (x₀, ContinuousLinearMap.id ℝ E)
    (R : ℝ) := by
    rw [mem_closedBall, Prod.dist_eq]
    simp only [dist_self, max_eq_left (dist_nonneg)]
    calc dist x x₀ ≤ (ρ : ℝ) := hx_le
      _ ≤ (R : ℝ) := hρR
  set α₁ : ℝ → E := fun s => Φ ⟨x, s⟩ with hα₁_def
  set α₂ : ℝ → E := fun s => (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩).1 with hα₂_def
  have ht₀_O : t₀ ∈ Ioo (t₀ - T') (t₀ + T') := ⟨by linarith, by linarith⟩
  have h_orbit_eq : ∀ s ∈ Ioo (t₀ - T') (t₀ + T'), α₂ s = α₁ s :=
    augmentedFlow_fst_eq_flow hΦ haΦ ht₀_O hsubO hsubO' hLip hx_r hxp hy₁_mem hy₂_mem
  have hαeq : EqOn α₂ α₁ (Icc (t₀ - T) (t₀ + T)) := by
    intro s hs
    have hs_O : s ∈ Ioo (t₀ - T') (t₀ + T') :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact h_orbit_eq s hs_O
  have h_sp := spatialPieceFn_eq_variationalLinearMapAt hΦ hf_C1 hT hM hMT hsub hr' hρρ' hA_bd hx ht
  set hA_cont₁ : ContinuousOn (fun s => fderiv ℝ (f s) (α₁ s)) (Icc (t₀ - T) (t₀ + T)) :=
    (((hΦ.restrict_center_of_norm_le (x₁ := x) (r' := r') (by
        rw [mem_closedBall] at hx; linarith)).continuousOn_fderiv_along_orbit hf_C1 x
      (Metric.mem_closedBall_self (by exact_mod_cast (le_of_lt hr')))).mono hsub) with hA_cont₁_def
  set hA_bd₁ : ∀ s ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f s) (α₁ s)‖ ≤ M :=
    (fun τ hτ => hA_bd x hx τ hτ) with hA_bd₁_def
  have hA_cont₂ : ContinuousOn (fun s => fderiv ℝ (f s) (α₂ s)) (Icc (t₀ - T) (t₀ + T)) := by
    apply hA_cont₁.congr
    intro s hs
    change fderiv ℝ (f s) (α₂ s) = fderiv ℝ (f s) (α₁ s)
    rw [hαeq hs]
  have hA_bd₂ : ∀ s ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f s) (α₂ s)‖ ≤ M := by
    intro s hs
    rw [hαeq hs]
    exact hA_bd₁ s hs
  have h_aug := augmentedFlow_snd_eq_variationalLinearMapAt haΦ hT hM hMT hsub'
    hxp hA_cont₂ hA_bd₂ (Ioo_subset_Icc_self ht)
  have h_congr := variationalLinearMapAt_congr_central hT hM hMT hαeq
    hA_cont₂ hA_bd₂ hA_cont₁ hA_bd₁ (Ioo_subset_Icc_self ht)
  rw [fromAugmentedFlow_apply]
  rw [h_sp]
  rw [h_aug, h_congr]

end SpatialPieceAugmentedFlow

section VariationalLinearMapSmooth

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

theorem contDiffOn_variationalLinearMap
    {aΦ : (E × (E →L[ℝ] E)) × ℝ → E × (E →L[ℝ] E)}
    {R : ℝ≥0} {tmin' tmax' : ℝ} {Ω : Set ((E × (E →L[ℝ] E)) × ℝ)}
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (haΦ : IsLocalFlow (augmentedVectorField f) t₀ (x₀, ContinuousLinearMap.id ℝ E) R tmin' tmax'
      aΦ)
    (hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {k : ℕ∞} (haΦ_Ck : ContDiffOn ℝ k aΦ Ω)
    {T T' M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1) (hTT' : T < T')
    (hsub : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin tmax)
    (hsub' : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin' tmax')
    (hsubO : Ioo (t₀ - T') (t₀ + T') ⊆ Icc tmin tmax)
    (hsubO' : Ioo (t₀ - T') (t₀ + T') ⊆ Icc tmin' tmax')
    {K : ℝ≥0} {ρ_b : ℝ}
    (hLip : ∀ t ∈ Ioo (t₀ - T') (t₀ + T'), LipschitzOnWith K (f t) (closedBall x₀ ρ_b))
    {ρ r' : ℝ≥0} (hr' : 0 < r')
    (hρρ' : (ρ : ℝ) + (r' : ℝ) ≤ (r : ℝ)) (hρR : (ρ : ℝ) ≤ (R : ℝ))
    (hmap : MapsTo (fun q : E × ℝ => ((q.1, ContinuousLinearMap.id ℝ E), q.2))
      ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) Ω)
    (hcontain₁ : ∀ x ∈ closedBall x₀ (ρ : ℝ), ∀ s ∈ Ioo (t₀ - T') (t₀ + T'),
      (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩).1 ∈ closedBall x₀ ρ_b)
    (hcontain₂ : ∀ x ∈ closedBall x₀ (ρ : ℝ), ∀ s ∈ Ioo (t₀ - T') (t₀ + T'),
      Φ ⟨x, s⟩ ∈ closedBall x₀ ρ_b)
    (hA_bd : ∀ x ∈ closedBall x₀ (ρ : ℝ), ∀ τ ∈ Icc (t₀ - T) (t₀ + T),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M) :
    ContDiffOn ℝ k (spatialPieceFn Φ) ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) := by
  have h_fromAug_Ck : ContDiffOn ℝ k (fromAugmentedFlow aΦ)
      ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) := contDiffOn_fromAugmentedFlow haΦ_Ck hmap
  have h_eq : ∀ q ∈ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)),
      spatialPieceFn Φ q = fromAugmentedFlow aΦ q := by
    intro q hq
    rcases hq with ⟨hq_x, hq_t⟩
    rw [mem_ball] at hq_x
    obtain ⟨x, t⟩ := q
    have hx_cb : x ∈ closedBall x₀ (ρ : ℝ) := mem_closedBall.mpr (le_of_lt hq_x)
    exact spatialPieceFn_eq_fromAugmentedFlow hΦ haΦ hf_C1 hT hM hMT hTT' hsub hsub' hsubO hsubO'
      hLip hr' hρρ' hρR hA_bd hx_cb (hcontain₁ x hx_cb) (hcontain₂ x hx_cb) hq_t
  exact h_fromAug_Ck.congr h_eq

theorem contDiffOn_flow_succ_of_augmented_flow
    {aΦ : (E × (E →L[ℝ] E)) × ℝ → E × (E →L[ℝ] E)}
    {R : ℝ≥0} {tmin' tmax' : ℝ} {Ω : Set ((E × (E →L[ℝ] E)) × ℝ)}
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (haΦ : IsLocalFlow (augmentedVectorField f) t₀ (x₀, ContinuousLinearMap.id ℝ E) R tmin' tmax'
      aΦ)
    {k : ℕ∞} (haΦ_Ck : ContDiffOn ℝ k aΦ Ω)
    (hf_succ : ContDiffOn ℝ (k + 1) (uncurry f) (Set.univ : Set (ℝ × E)))
    {T_out T_mid T T' M : ℝ} (hT : 0 < T) (hT_lt_mid : T < T_mid) (hT_mid_lt_out : T_mid < T_out)
    (hM : 0 ≤ M) (hMT_mid : M * T_mid < 1) (hT_lt' : T < T') (hTT'_out : T' ≤ T_out)
    (hsub : Icc (t₀ - T_out) (t₀ + T_out) ⊆ Icc tmin tmax)
    (hsub' : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin' tmax')
    (hsubO' : Ioo (t₀ - T') (t₀ + T') ⊆ Icc tmin' tmax')
    {K : ℝ≥0} {ρ_b : ℝ}
    (hLip : ∀ t ∈ Ioo (t₀ - T') (t₀ + T'), LipschitzOnWith K (f t) (closedBall x₀ ρ_b))
    {ρ_out ρ_mid ρ : ℝ≥0} {r' : ℝ≥0} (hr' : 0 < r')
    (hρ_lt_mid : (ρ : ℝ) < (ρ_mid : ℝ)) (hρ_mid_lt_out : (ρ_mid : ℝ) < (ρ_out : ℝ))
    (hρρ' : (ρ_mid : ℝ) + (r' : ℝ) ≤ (r : ℝ))
    (hρ_out_le_r : (ρ_out : ℝ) ≤ (r : ℝ)) (hρR : (ρ : ℝ) ≤ (R : ℝ))
    (hmap : MapsTo (fun q : E × ℝ => ((q.1, ContinuousLinearMap.id ℝ E), q.2))
      ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) Ω)
    (hcontain₁ : ∀ x ∈ closedBall x₀ (ρ : ℝ), ∀ s ∈ Ioo (t₀ - T') (t₀ + T'),
      (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩).1 ∈ closedBall x₀ ρ_b)
    (hcontain₂ : ∀ x ∈ closedBall x₀ (ρ : ℝ), ∀ s ∈ Ioo (t₀ - T') (t₀ + T'),
      Φ ⟨x, s⟩ ∈ closedBall x₀ ρ_b)
    (hA_bd : ∀ x ∈ closedBall x₀ (ρ_out : ℝ), ∀ τ ∈ Icc (t₀ - T_out) (t₀ + T_out),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M)
    (hΦ_Ck : ContDiffOn ℝ k Φ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T))) :
    ContDiffOn ℝ (k + 1) Φ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) := by
  have hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)) := by
    have h_le : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((k + 1 : ℕ∞) : WithTop ℕ∞) := by
      have : (1 : ℕ∞) ≤ k + 1 := by
        calc (1 : ℕ∞) = 0 + 1 := by simp
          _ ≤ k + 1 := by gcongr; exact bot_le
      exact_mod_cast this
    have h := hf_succ.of_le h_le
    simpa using h
  have hT_pos : 0 < T := hT
  have hsub_T : Icc (t₀ - T) (t₀ + T) ⊆ Icc (t₀ - T_out) (t₀ + T_out) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hsub_T_tmax : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin tmax := hsub_T.trans hsub
  have hsubO_tmax : Ioo (t₀ - T') (t₀ + T') ⊆ Icc tmin tmax := by
    intro s hs
    exact hsub (Icc_subset_Icc (by linarith [hs.1]) (by linarith [hs.2]) (Ioo_subset_Icc_self hs))
  have hMT : M * T < 1 := lt_of_le_of_lt (by nlinarith [hM, le_of_lt hT_lt_mid]) hMT_mid
  have hA_bd_inner : ∀ x ∈ closedBall x₀ (ρ : ℝ), ∀ τ ∈ Icc (t₀ - T) (t₀ + T),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M := by
    intro x hx τ hτ
    refine hA_bd x ?_ τ (hsub_T hτ)
    exact closedBall_subset_closedBall
      (le_trans (le_of_lt hρ_lt_mid) (le_of_lt hρ_mid_lt_out)) hx
  have hρρ'_inner : (ρ : ℝ) + (r' : ℝ) ≤ (r : ℝ) := by
    have := hρ_lt_mid; linarith
  have hLsp_Ck : ContDiffOn ℝ k (spatialPieceFn Φ)
      ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) :=
    contDiffOn_variationalLinearMap hΦ haΦ hf_C1 haΦ_Ck hT hM hMT hT_lt' hsub_T_tmax hsub'
      hsubO_tmax hsubO' hLip hr' hρρ'_inner hρR hmap hcontain₁ hcontain₂ hA_bd_inner
  have hLsp_eq : ∀ q ∈ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)),
      fderiv ℝ Φ q = (spatialPieceFn Φ q).coprod (timePieceFn f Φ q) :=
    fderiv_flow_eq_coprod_spatialPiece hΦ hf_C1 hT hT_lt_mid hT_mid_lt_out hM hMT_mid hsub hr'
      hρ_lt_mid hρ_mid_lt_out hρρ' hA_bd
  exact contDiffOn_flow_succ_of_spatial_smooth hΦ hT hT_lt_mid hT_mid_lt_out hM hMT_mid hsub hr'
    hρ_lt_mid hρ_mid_lt_out hρρ' hρ_out_le_r hA_bd hf_succ hΦ_Ck hLsp_Ck hLsp_eq

end VariationalLinearMapSmooth

section C1

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

theorem exists_contDiffOn_flow_C1 [FiniteDimensional ℝ E]
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    (ht₀ : t₀ ∈ Ioo tmin tmax) (hr_pos : 0 < (r : ℝ)) :
    ∃ U : Set (E × ℝ), IsOpen U ∧ (x₀, t₀) ∈ U ∧ ContDiffOn ℝ 1 Φ U := by
  obtain ⟨T_out, T_mid, T, M, ρ_out, ρ_mid, ρ, r',
    hT, hT_lt_mid, hT_mid_lt_out, hM, hMT_mid, hr', hρ_pos, hρ_lt_mid, hρ_mid_lt_out,
    hρρ', hρ_out_le_r, hsub, hA_bd⟩ := exists_flow_nesting_parameters hΦ hf ht₀ hr_pos
  exact exists_contDiffOn_flow_of_contDiff hΦ (le_refl 1) hf hT hT_lt_mid hT_mid_lt_out hM hMT_mid
    hsub hr' hρ_pos hρ_lt_mid hρ_mid_lt_out hρρ' hρ_out_le_r hA_bd

end C1

section NeighbourhoodReconciliation

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem exists_ball_prod_Ioo_subset_of_mem_open {U : Set (E × ℝ)}
    (hU_open : IsOpen U) (hU_mem : (x₀, t₀) ∈ U) :
    ∃ ρ₁ > 0, ∃ T₁ > 0, ball x₀ ρ₁ ×ˢ Ioo (t₀ - T₁) (t₀ + T₁) ⊆ U := by
  have hU_nhds : U ∈ 𝓝 ((x₀, t₀) : E × ℝ) := hU_open.mem_nhds hU_mem
  rw [nhds_prod_eq] at hU_nhds
  obtain ⟨S, hS, V, hV, hSV⟩ := Filter.mem_prod_iff.mp hU_nhds
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.mem_nhds_iff.mp hS
  obtain ⟨T₁, hT₁_pos, hT₁_sub⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨ρ₁, hρ₁_pos, T₁, hT₁_pos, ?_⟩
  intro p hp; apply hSV; rcases hp with ⟨hp1, hp2⟩
  refine ⟨hρ₁_sub hp1, hT₁_sub ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hp2.1], by linarith [hp2.2]⟩

omit [CompleteSpace E] in
theorem exists_ball_prod_Ioo_mapsTo_insert_id_of_mem_open
    {Ω : Set ((E × (E →L[ℝ] E)) × ℝ)} (hΩ_open : IsOpen Ω)
    (hΩ_mem : ((x₀, ContinuousLinearMap.id ℝ E), t₀) ∈ Ω) :
    ∃ ρ_a > 0, ∃ T_a > 0, ∀ (ρ T : ℝ), ρ ≤ ρ_a → T ≤ T_a →
      MapsTo (fun q : E × ℝ => ((q.1, ContinuousLinearMap.id ℝ E), q.2))
        (ball x₀ ρ ×ˢ Ioo (t₀ - T) (t₀ + T)) Ω := by
  have hΩ_nhds : Ω ∈ 𝓝 (((x₀, ContinuousLinearMap.id ℝ E), t₀)) := hΩ_open.mem_nhds hΩ_mem
  rw [nhds_prod_eq] at hΩ_nhds
  obtain ⟨S, hS, V, hV, hSV⟩ := Filter.mem_prod_iff.mp hΩ_nhds
  obtain ⟨ρ_a, hρ_a_pos, hρ_a_sub⟩ := Metric.mem_nhds_iff.mp hS
  obtain ⟨T_a, hT_a_pos, hT_a_sub⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨ρ_a, hρ_a_pos, T_a, hT_a_pos, ?_⟩
  intro ρ T hρ hT p hp; apply hSV; rcases hp with ⟨hp1, hp2⟩
  rw [Metric.mem_ball] at hp1
  refine ⟨hρ_a_sub ?_, hT_a_sub ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq]
    simp only [dist_self, max_eq_left (dist_nonneg)]
    calc dist p.1 x₀ < ρ := hp1
      _ ≤ ρ_a := hρ
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hp2.1, hT], by linarith [hp2.2, hT]⟩

variable [FiniteDimensional ℝ E]

omit [CompleteSpace E] in
theorem exists_capped_flow_nesting_parameters
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    (ht₀ : t₀ ∈ Ioo tmin tmax) (hr_pos : 0 < (r : ℝ))
    {ρcap Tcap : ℝ} (hρcap : 0 < ρcap) (hTcap : 0 < Tcap) :
    ∃ (T_out T_mid T M : ℝ) (ρ_out ρ_mid ρ r' : ℝ≥0),
      0 < T ∧ T < T_mid ∧ T_mid < T_out ∧ 0 ≤ M ∧ M * T_mid < 1 ∧ 0 < (r' : ℝ) ∧
      0 < (ρ : ℝ) ∧ (ρ : ℝ) < (ρ_mid : ℝ) ∧ (ρ_mid : ℝ) < (ρ_out : ℝ) ∧
      (ρ_mid : ℝ) + (r' : ℝ) ≤ (r : ℝ) ∧ (ρ_out : ℝ) ≤ (r : ℝ) ∧
      (ρ_out : ℝ) ≤ ρcap ∧ T_out ≤ Tcap ∧
      Icc (t₀ - T_out) (t₀ + T_out) ⊆ Icc tmin tmax ∧
      (∀ x ∈ closedBall x₀ (ρ_out : ℝ), ∀ τ ∈ Icc (t₀ - T_out) (t₀ + T_out),
        ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M) := by
  set rb : ℝ := min (r : ℝ) ρcap with hrb_def
  have hrb_pos : 0 < rb := lt_min hr_pos hρcap
  have hrb_le_r : rb ≤ (r : ℝ) := min_le_left _ _
  have hrb_le_cap : rb ≤ ρcap := min_le_right _ _
  set ρ_out : ℝ≥0 := ⟨rb / 2, by positivity⟩ with hρout_def
  set ρ_mid : ℝ≥0 := ⟨rb / 4, by positivity⟩ with hρmid_def
  set ρ : ℝ≥0 := ⟨rb / 8, by positivity⟩ with hρ_def
  set r' : ℝ≥0 := ⟨rb / 2, by positivity⟩ with hr'_def
  have hρ_out_coe : (ρ_out : ℝ) = rb / 2 := rfl
  have hρ_mid_coe : (ρ_mid : ℝ) = rb / 4 := rfl
  have hρ_coe : (ρ : ℝ) = rb / 8 := rfl
  have hr'_coe : (r' : ℝ) = rb / 2 := rfl
  have hρ_pos : 0 < (ρ : ℝ) := by rw [hρ_coe]; linarith
  have hρ_lt_mid : (ρ : ℝ) < (ρ_mid : ℝ) := by rw [hρ_coe, hρ_mid_coe]; linarith
  have hρ_mid_lt_out : (ρ_mid : ℝ) < (ρ_out : ℝ) := by rw [hρ_mid_coe, hρ_out_coe]; linarith
  have hρρ' : (ρ_mid : ℝ) + (r' : ℝ) ≤ (r : ℝ) := by
    rw [hρ_mid_coe, hr'_coe]; nlinarith [hrb_le_r, hrb_pos]
  have hρ_out_le_r : (ρ_out : ℝ) ≤ (r : ℝ) := by rw [hρ_out_coe]; nlinarith [hrb_le_r, hrb_pos]
  have hρ_out_le_cap : (ρ_out : ℝ) ≤ ρcap := by rw [hρ_out_coe]; nlinarith [hrb_le_cap, hrb_pos]
  have hr'_pos : 0 < (r' : ℝ) := by rw [hr'_coe]; linarith
  set d : ℝ := min (t₀ - tmin) (tmax - t₀) with hd_def
  have hd_pos : 0 < d := lt_min (by linarith [ht₀.1]) (by linarith [ht₀.2])
  set T_out : ℝ := min (d / 2) (Tcap / 2) with hT_out_def
  have hT_out_pos : 0 < T_out := lt_min (by linarith) (by linarith)
  have hT_out_le_cap : T_out ≤ Tcap := by
    calc T_out ≤ Tcap / 2 := min_le_right _ _
      _ ≤ Tcap := by linarith
  have hsub : Icc (t₀ - T_out) (t₀ + T_out) ⊆ Icc tmin tmax := by
    apply Icc_subset_Icc
    · have hh : d ≤ t₀ - tmin := min_le_left _ _
      have ht : T_out ≤ d / 2 := min_le_left _ _
      linarith
    · have hh : d ≤ tmax - t₀ := min_le_right _ _
      have ht : T_out ≤ d / 2 := min_le_left _ _
      linarith
  obtain ⟨M, hM_nonneg, hM_bd⟩ :=
    exists_norm_fderiv_le_along_flow_joint hΦ hf (ρ := (ρ_out : ℝ))
      (NNReal.coe_nonneg ρ_out) hρ_out_le_r
  have hA_bd : ∀ x ∈ closedBall x₀ (ρ_out : ℝ), ∀ τ ∈ Icc (t₀ - T_out) (t₀ + T_out),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M := fun x hx τ hτ => hM_bd x hx τ (hsub hτ)
  set T_mid : ℝ := min (T_out / 2) (1 / (2 * (M + 1))) with hT_mid_def
  have hM1_pos : 0 < 2 * (M + 1) := by linarith
  have hT_mid_pos : 0 < T_mid := lt_min (by linarith) (by positivity)
  have hT_mid_lt_out : T_mid < T_out := by
    calc T_mid ≤ T_out / 2 := min_le_left _ _
      _ < T_out := by linarith
  set T : ℝ := T_mid / 2 with hT_def
  have hT_pos : 0 < T := by rw [hT_def]; linarith
  have hT_lt_mid : T < T_mid := by rw [hT_def]; linarith
  have hMT_mid : M * T_mid < 1 := by
    have hle : T_mid ≤ 1 / (2 * (M + 1)) := min_le_right _ _
    calc M * T_mid ≤ M * (1 / (2 * (M + 1))) := mul_le_mul_of_nonneg_left hle hM_nonneg
      _ = M / (2 * (M + 1)) := by ring
      _ < 1 := by rw [div_lt_one hM1_pos]; linarith
  exact ⟨T_out, T_mid, T, M, ρ_out, ρ_mid, ρ, r', hT_pos, hT_lt_mid, hT_mid_lt_out,
    hM_nonneg, hMT_mid, hr'_pos, hρ_pos, hρ_lt_mid, hρ_mid_lt_out, hρρ', hρ_out_le_r,
    hρ_out_le_cap, hT_out_le_cap, hsub, hA_bd⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem continuousOn_augmentedFlow_fst
    {aΦ : (E × (E →L[ℝ] E)) × ℝ → E × (E →L[ℝ] E)}
    {R : ℝ≥0} {tmin' tmax' : ℝ}
    (haΦ : IsLocalFlow (augmentedVectorField f) t₀ (x₀, ContinuousLinearMap.id ℝ E) R tmin' tmax'
      aΦ)
    {ρ₀ : ℝ} (hρ₀_le : ρ₀ ≤ (R : ℝ)) :
    ContinuousOn (fun q : E × ℝ => (aΦ ⟨(q.1, ContinuousLinearMap.id ℝ E), q.2⟩).1)
      (closedBall x₀ ρ₀ ×ˢ Icc tmin' tmax') := by
  have hembed : ContinuousOn (fun q : E × ℝ => ((q.1, ContinuousLinearMap.id ℝ E), q.2))
      (closedBall x₀ ρ₀ ×ˢ Icc tmin' tmax') :=
    ((continuousOn_fst).prodMk continuousOn_const).prodMk continuousOn_snd
  have hmaps : MapsTo (fun q : E × ℝ => ((q.1, ContinuousLinearMap.id ℝ E), q.2))
      (closedBall x₀ ρ₀ ×ˢ Icc tmin' tmax')
      (closedBall (x₀, ContinuousLinearMap.id ℝ E) (R : ℝ) ×ˢ Icc tmin' tmax') := by
    intro p hp; rcases hp with ⟨hp1, hp2⟩
    refine ⟨?_, hp2⟩
    rw [Metric.mem_closedBall, Prod.dist_eq]
    simp only [dist_self, max_eq_left (dist_nonneg)]
    calc dist p.1 x₀ ≤ ρ₀ := mem_closedBall.mp hp1
      _ ≤ (R : ℝ) := hρ₀_le
  exact continuous_fst.comp_continuousOn (haΦ.continuousOn.comp hembed hmaps)

end NeighbourhoodReconciliation

section CkDriver

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}
variable [FiniteDimensional ℝ E]

private theorem exists_contDiffOn_flow_succ_driver
    {aΦ : (E × (E →L[ℝ] E)) × ℝ → E × (E →L[ℝ] E)}
    {R : ℝ≥0} {tmin' tmax' : ℝ} {Ω : Set ((E × (E →L[ℝ] E)) × ℝ)}
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (haΦ : IsLocalFlow (augmentedVectorField f) t₀ (x₀, ContinuousLinearMap.id ℝ E) R tmin' tmax'
      aΦ)
    (ht₀' : t₀ ∈ Ioo tmin' tmax') (hR_pos : 0 < (R : ℝ))
    {k : ℕ∞} (haΦ_Ck : ContDiffOn ℝ k aΦ Ω)
    (hΩ_open : IsOpen Ω) (hΩ_mem : ((x₀, ContinuousLinearMap.id ℝ E), t₀) ∈ Ω)
    (hf_succ : ContDiffOn ℝ (k + 1) (uncurry f) (Set.univ : Set (ℝ × E)))
    (ht₀ : t₀ ∈ Ioo tmin tmax) (hr_pos : 0 < (r : ℝ))
    (hΦ_prev : ∃ U : Set (E × ℝ), IsOpen U ∧ (x₀, t₀) ∈ U ∧ ContDiffOn ℝ k Φ U) :
    ∃ U : Set (E × ℝ), IsOpen U ∧ (x₀, t₀) ∈ U ∧ ContDiffOn ℝ (k + 1) Φ U := by
  have hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)) := by
    have h_le : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((k + 1 : ℕ∞) : WithTop ℕ∞) := by
      have : (1 : ℕ∞) ≤ k + 1 := by
        calc (1 : ℕ∞) = 0 + 1 := by simp
          _ ≤ k + 1 := by gcongr; exact bot_le
      exact_mod_cast this
    simpa using hf_succ.of_le h_le
  obtain ⟨U, hU_open, hU_mem, hU_Ck⟩ := hΦ_prev
  obtain ⟨ρ_p, hρ_p_pos, T_p, hT_p_pos, hbox_p⟩ :=
    exists_ball_prod_Ioo_subset_of_mem_open hU_open hU_mem
  obtain ⟨ρ_a, hρ_a_pos, T_a, hT_a_pos, hembed⟩ :=
    exists_ball_prod_Ioo_mapsTo_insert_id_of_mem_open hΩ_open hΩ_mem
  have hΦ_cont_box : ContinuousOn Φ (closedBall x₀ (r : ℝ) ×ˢ Icc tmin tmax) := hΦ.continuousOn
  have hΦ_initial : ∀ x ∈ closedBall x₀ (r : ℝ), Φ (x, t₀) = x := hΦ.apply_initial
  obtain ⟨ρ_c2, hρ_c2_pos, T_c2, hT_c2_pos, hρ_c2_le, hsub_c2, hcontain_Φ⟩ :=
    exists_uniform_time_containment (x₀ := x₀) (ρ₀ := (r : ℝ)) (ρ_b := (r : ℝ)) Φ
      hΦ_cont_box hΦ_initial ht₀ hr_pos hr_pos
  set Ψaug : E × ℝ → E := fun q => (aΦ ⟨(q.1, ContinuousLinearMap.id ℝ E), q.2⟩).1 with hΨaug_def
  have hΨaug_cont : ContinuousOn Ψaug (closedBall x₀ (R : ℝ) ×ˢ Icc tmin' tmax') :=
    continuousOn_augmentedFlow_fst haΦ (le_refl _)
  have hΨaug_initial : ∀ x ∈ closedBall x₀ (R : ℝ), Ψaug (x, t₀) = x := by
    intro x hx
    have hxp : (x, ContinuousLinearMap.id ℝ E) ∈
        closedBall (x₀, ContinuousLinearMap.id ℝ E) (R : ℝ) := by
      rw [mem_closedBall, Prod.dist_eq]
      simp only [dist_self, max_eq_left (dist_nonneg)]
      exact mem_closedBall.mp hx
    change (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), t₀⟩).1 = x
    rw [haΦ.apply_initial _ hxp]
  obtain ⟨ρ_c1, hρ_c1_pos, T_c1, hT_c1_pos, hρ_c1_le, hsub_c1, hcontain_aug⟩ :=
    exists_uniform_time_containment (x₀ := x₀) (ρ₀ := (R : ℝ)) (ρ_b := (r : ℝ)) Ψaug
      hΨaug_cont hΨaug_initial ht₀' hR_pos hr_pos
  set ρcap : ℝ := min (min ρ_a ρ_p) (min ρ_c1 ρ_c2) with hρcap_def
  have hρcap_pos : 0 < ρcap := lt_min (lt_min hρ_a_pos hρ_p_pos) (lt_min hρ_c1_pos hρ_c2_pos)
  set Tcap : ℝ := min (min T_a T_p) (min T_c1 T_c2) with hTcap_def
  have hTcap_pos : 0 < Tcap := lt_min (lt_min hT_a_pos hT_p_pos) (lt_min hT_c1_pos hT_c2_pos)
  obtain ⟨T_out, T_mid, T, M, ρ_out, ρ_mid, ρ, r', hT, hT_lt_mid, hT_mid_lt_out, hM, hMT_mid,
    hr', hρ_pos, hρ_lt_mid, hρ_mid_lt_out, hρρ', hρ_out_le_r, hρ_out_le_cap, hT_out_le_cap,
    hsub_out, hA_bd⟩ := exists_capped_flow_nesting_parameters hΦ hf_C1 ht₀ hr_pos hρcap_pos hTcap_pos
  have hρcap_le_ρa : ρcap ≤ ρ_a := le_trans (min_le_left _ _) (min_le_left _ _)
  have hρcap_le_ρp : ρcap ≤ ρ_p := le_trans (min_le_left _ _) (min_le_right _ _)
  have hρcap_le_ρc1 : ρcap ≤ ρ_c1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hρcap_le_ρc2 : ρcap ≤ ρ_c2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hTcap_le_Ta : Tcap ≤ T_a := le_trans (min_le_left _ _) (min_le_left _ _)
  have hTcap_le_Tp : Tcap ≤ T_p := le_trans (min_le_left _ _) (min_le_right _ _)
  have hTcap_le_Tc1 : Tcap ≤ T_c1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hTcap_le_Tc2 : Tcap ≤ T_c2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hρ_lt_out : (ρ : ℝ) < (ρ_out : ℝ) := lt_trans hρ_lt_mid hρ_mid_lt_out
  have hρ_le_cap : (ρ : ℝ) ≤ ρcap := le_trans (le_of_lt hρ_lt_out) hρ_out_le_cap
  have hT_lt_out : T < T_out := lt_trans hT_lt_mid hT_mid_lt_out
  have hT_le_cap : T ≤ Tcap := le_trans (le_of_lt hT_lt_out) hT_out_le_cap
  have hTmid_le_cap : T_mid ≤ Tcap := le_trans (le_of_lt hT_mid_lt_out) hT_out_le_cap
  have hρR : (ρ : ℝ) ≤ (R : ℝ) := le_trans (le_trans hρ_le_cap hρcap_le_ρc1) hρ_c1_le
  have hT_le_Tc1 : T ≤ T_c1 := le_trans hT_le_cap hTcap_le_Tc1
  have hsub' : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin' tmax' :=
    (Icc_subset_Icc (by linarith) (by linarith)).trans hsub_c1
  have hTmid_le_Tc1 : T_mid ≤ T_c1 := le_trans hTmid_le_cap hTcap_le_Tc1
  have hsubO' : Ioo (t₀ - T_mid) (t₀ + T_mid) ⊆ Icc tmin' tmax' := by
    intro s hs
    exact hsub_c1 (Icc_subset_Icc (by linarith) (by linarith) (Ioo_subset_Icc_self hs))
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_closedBall_of_C1 hf_C1 x₀ (r : ℝ)
    (t₀ - T_out) (t₀ + T_out) (by linarith)
  have hLip : ∀ t ∈ Ioo (t₀ - T_mid) (t₀ + T_mid),
      LipschitzOnWith K (f t) (closedBall x₀ (r : ℝ)) := by
    intro t ht
    exact hK t ⟨by linarith [ht.1, hT_mid_lt_out], by linarith [ht.2, hT_mid_lt_out]⟩
  have hmap : MapsTo (fun q : E × ℝ => ((q.1, ContinuousLinearMap.id ℝ E), q.2))
      ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) Ω := by
    apply hembed (ρ : ℝ) T
    · exact le_trans hρ_le_cap hρcap_le_ρa
    · exact le_trans hT_le_cap hTcap_le_Ta
  have hcontain₁ : ∀ x ∈ closedBall x₀ (ρ : ℝ), ∀ s ∈ Ioo (t₀ - T_mid) (t₀ + T_mid),
      (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩).1 ∈ closedBall x₀ (r : ℝ) := by
    intro x hx s hs
    have hx' : x ∈ closedBall x₀ ρ_c1 :=
      closedBall_subset_closedBall (le_trans hρ_le_cap hρcap_le_ρc1) hx
    have hs' : s ∈ Ioo (t₀ - T_c1) (t₀ + T_c1) :=
      ⟨by linarith [hs.1, hTmid_le_Tc1], by linarith [hs.2, hTmid_le_Tc1]⟩
    exact hcontain_aug x hx' s hs'
  have hcontain₂ : ∀ x ∈ closedBall x₀ (ρ : ℝ), ∀ s ∈ Ioo (t₀ - T_mid) (t₀ + T_mid),
      Φ ⟨x, s⟩ ∈ closedBall x₀ (r : ℝ) := by
    intro x hx s hs
    have hx' : x ∈ closedBall x₀ ρ_c2 :=
      closedBall_subset_closedBall (le_trans hρ_le_cap hρcap_le_ρc2) hx
    have hTmid_le_Tc2 : T_mid ≤ T_c2 := le_trans hTmid_le_cap hTcap_le_Tc2
    have hs' : s ∈ Ioo (t₀ - T_c2) (t₀ + T_c2) :=
      ⟨by linarith [hs.1, hTmid_le_Tc2], by linarith [hs.2, hTmid_le_Tc2]⟩
    exact hcontain_Φ x hx' s hs'
  have hbox_sub : (ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T) ⊆ U := by
    refine subset_trans ?_ hbox_p
    apply Set.prod_mono
    · exact ball_subset_ball (le_trans hρ_le_cap hρcap_le_ρp)
    · exact Ioo_subset_Ioo (by linarith [hT_le_cap, hTcap_le_Tp])
        (by linarith [hT_le_cap, hTcap_le_Tp])
  have hΦ_Ck : ContDiffOn ℝ k Φ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) :=
    hU_Ck.mono hbox_sub
  have hfinal : ContDiffOn ℝ (k + 1) Φ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) :=
    contDiffOn_flow_succ_of_augmented_flow hΦ haΦ haΦ_Ck hf_succ hT hT_lt_mid hT_mid_lt_out hM hMT_mid
      hT_lt_mid (le_of_lt hT_mid_lt_out) hsub_out hsub' hsubO' hLip hr' hρ_lt_mid hρ_mid_lt_out
      hρρ' hρ_out_le_r hρR hmap hcontain₁ hcontain₂ hA_bd hΦ_Ck
  refine ⟨(ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T), isOpen_ball.prod isOpen_Ioo, ?_, hfinal⟩
  exact ⟨mem_ball_self hρ_pos, by constructor <;> linarith⟩

end CkDriver

section CkInduction

universe u

private def flowCkPred (n : ℕ) : Prop :=
  ∀ {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    [FiniteDimensional ℝ E'] {g : ℝ → E' → E'} {t₀ : ℝ} {x₀ : E'} {r : ℝ≥0}
    {tmin tmax : ℝ} {Ψ : E' × ℝ → E'},
    IsLocalFlow g t₀ x₀ r tmin tmax Ψ →
    ContDiffOn ℝ (n : ℕ∞) (uncurry g) (Set.univ : Set (ℝ × E')) →
    t₀ ∈ Ioo tmin tmax → 0 < (r : ℝ) →
    ∃ U : Set (E' × ℝ), IsOpen U ∧ (x₀, t₀) ∈ U ∧ ContDiffOn ℝ (n : ℕ∞) Ψ U

private theorem flowCkPred_base : flowCkPred.{u} 1 := by
  intro E' _ _ _ _ g t₀ x₀ r tmin tmax Ψ hΨ hg ht₀ hr
  have hg1 : ContDiffOn ℝ 1 (uncurry g) (Set.univ : Set (ℝ × E')) := by simpa using hg
  exact exists_contDiffOn_flow_C1 hΨ hg1 ht₀ hr

private theorem flowCkPred_step {n : ℕ} (hn : 1 ≤ n) (IH : flowCkPred.{u} n) :
    flowCkPred.{u} (n + 1) := by
  intro E' _ _ _ _ g t₀ x₀ r tmin tmax Ψ hΨ hg ht₀ hr
  have horder : ((((n + 1 : ℕ) : ℕ∞) : WithTop ℕ∞)) =
      (((n : ℕ∞) : WithTop ℕ∞) + 1) := by norm_num
  have hg_succ : ContDiffOn ℝ ((n : ℕ∞) + 1) (uncurry g) (Set.univ : Set (ℝ × E')) := by
    rw [← horder]
    exact hg
  have h_augmentedVectorField_Cn : ContDiffOn ℝ (n : ℕ∞) (uncurry (augmentedVectorField g))
      (Set.univ : Set (ℝ × (E' × (E' →L[ℝ] E')))) :=
    augmentedVectorField_uncurry_contDiff (k := (n : ℕ∞)) hg_succ
  have h_augmentedVectorField_C1 : ContDiffOn ℝ 1 (uncurry (augmentedVectorField g))
      (Set.univ : Set (ℝ × (E' × (E' →L[ℝ] E')))) := by
    have h_le : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((n : ℕ∞) : WithTop ℕ∞) := by
      have : (1 : ℕ∞) ≤ (n : ℕ∞) := by exact_mod_cast hn
      exact_mod_cast this
    simpa using h_augmentedVectorField_Cn.of_le h_le
  obtain ⟨R, ε, hR_pos, hε_pos, aΨ, haΨ⟩ :=
    exists_isLocalFlow_of_contDiffOn_univ (augmentedVectorField g) h_augmentedVectorField_C1 t₀
      (x₀, ContinuousLinearMap.id ℝ E')
  have ht₀_aug : t₀ ∈ Ioo (t₀ - ε) (t₀ + ε) := ⟨by linarith, by linarith⟩
  obtain ⟨Ω, hΩ_open, hΩ_mem, haΨ_Cn⟩ := IH haΨ h_augmentedVectorField_Cn ht₀_aug hR_pos
  have hg_Cn : ContDiffOn ℝ (n : ℕ∞) (uncurry g) (Set.univ : Set (ℝ × E')) := by
    have h_le : ((n : ℕ∞) : WithTop ℕ∞) ≤ (((n + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
      have : (n : ℕ∞) ≤ ((n + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.le_succ n
      exact_mod_cast this
    exact hg.of_le h_le
  have hΨ_prev := IH hΨ hg_Cn ht₀ hr
  obtain ⟨U, hU_open, hU_mem, hU_C⟩ := exists_contDiffOn_flow_succ_driver hΨ haΨ ht₀_aug hR_pos
    haΨ_Cn hΩ_open hΩ_mem hg_succ ht₀ hr hΨ_prev
  refine ⟨U, hU_open, hU_mem, ?_⟩
  rw [horder]
  exact hU_C

private theorem flowCkPred_all (n : ℕ) (hn : 1 ≤ n) : flowCkPred.{u} n := by
  induction n, hn using Nat.le_induction with
  | base => exact flowCkPred_base
  | succ m hm IH => exact flowCkPred_step hm IH

section Headline

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]
variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

theorem exists_contDiffOn_flow_Cnat
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    {n : ℕ} (hn : 1 ≤ n) (hf : ContDiffOn ℝ (n : ℕ∞) (uncurry f) (Set.univ : Set (ℝ × E)))
    (ht₀ : t₀ ∈ Ioo tmin tmax) (hr : 0 < (r : ℝ)) :
    ∃ U : Set (E × ℝ), IsOpen U ∧ (x₀, t₀) ∈ U ∧ ContDiffOn ℝ (n : ℕ∞) Φ U :=
  flowCkPred_all n hn hΦ hf ht₀ hr

theorem exists_contDiffOn_flow_C2
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf : ContDiffOn ℝ 2 (uncurry f) (Set.univ : Set (ℝ × E)))
    (ht₀ : t₀ ∈ Ioo tmin tmax) (hr : 0 < (r : ℝ)) :
    ∃ U : Set (E × ℝ), IsOpen U ∧ (x₀, t₀) ∈ U ∧ ContDiffOn ℝ 2 Φ U := by
  obtain ⟨U, hU1, hU2, hU3⟩ :=
    exists_contDiffOn_flow_Cnat hΦ (n := 2) (by norm_num) (by exact_mod_cast hf) ht₀ hr
  exact ⟨U, hU1, hU2, by exact_mod_cast hU3⟩

omit [FiniteDimensional ℝ E] in
theorem contDiffOn_flow_infty_of_spatial_smooth_all
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    {T_out T_mid T M : ℝ} (hT : 0 < T) (hT_lt_mid : T < T_mid) (hT_mid_lt_out : T_mid < T_out)
    (hM : 0 ≤ M) (hMT_mid : M * T_mid < 1)
    (hsub : Icc (t₀ - T_out) (t₀ + T_out) ⊆ Icc tmin tmax)
    {ρ_out ρ_mid ρ : ℝ≥0} {r' : ℝ≥0} (hr' : 0 < r')
    (hρ_lt_mid : (ρ : ℝ) < (ρ_mid : ℝ)) (hρ_mid_lt_out : (ρ_mid : ℝ) < (ρ_out : ℝ))
    (hρρ' : (ρ_mid : ℝ) + (r' : ℝ) ≤ (r : ℝ))
    (hρ_out_le_r : (ρ_out : ℝ) ≤ (r : ℝ))
    (hA_bd : ∀ x ∈ closedBall x₀ (ρ_out : ℝ), ∀ τ ∈ Icc (t₀ - T_out) (t₀ + T_out),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M)
    (hf_Cinfty : ContDiffOn ℝ ∞ (uncurry f) (Set.univ : Set (ℝ × E)))
    (hLsp_smooth : ∀ j : ℕ,
      ContDiffOn ℝ (j : ℕ∞) (spatialPieceFn Φ)
        ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T))) :
    ContDiffOn ℝ ∞ Φ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) := by
  have hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)) := by
    have h_le : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ (⊤ : ℕ∞))
    simpa using hf_Cinfty.of_le h_le
  have hLsp_eq : ∀ q ∈ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)),
      fderiv ℝ Φ q = (spatialPieceFn Φ q).coprod (timePieceFn f Φ q) :=
    fderiv_flow_eq_coprod_spatialPiece hΦ hf_C1 hT hT_lt_mid hT_mid_lt_out hM hMT_mid hsub hr'
      hρ_lt_mid hρ_mid_lt_out hρρ' hA_bd
  rw [contDiffOn_infty]
  intro k
  have hf_Ck : ContDiffOn ℝ (k : ℕ∞) (uncurry f) (Set.univ : Set (ℝ × E)) := by
    have h_le : ((k : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (k : ℕ∞) ≤ (⊤ : ℕ∞))
    exact hf_Cinfty.of_le h_le
  exact contDiffOn_flow_of_spatial_smooth_seq hΦ hT hT_lt_mid hT_mid_lt_out hM hMT_mid hsub hr'
    hρ_lt_mid hρ_mid_lt_out hρρ' hρ_out_le_r hA_bd k hf_Ck (fun _ => spatialPieceFn Φ)
    (fun j _ => hLsp_smooth j) (fun _ _ => hLsp_eq)

theorem exists_contDiffOn_flow_smooth
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf : ContDiffOn ℝ ∞ (uncurry f) (Set.univ : Set (ℝ × E)))
    (ht₀ : t₀ ∈ Ioo tmin tmax) (hr : 0 < (r : ℝ))
    (hLsp : ∀ ⦃ρ : ℝ≥0⦄ ⦃T : ℝ⦄, 0 < T →
      ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T) ⊆ closedBall x₀ (r : ℝ) ×ˢ Icc tmin tmax) →
      ∀ j : ℕ, ContDiffOn ℝ (j : ℕ∞) (spatialPieceFn Φ)
        ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T))) :
    ∃ U : Set (E × ℝ), IsOpen U ∧ (x₀, t₀) ∈ U ∧ ContDiffOn ℝ ∞ Φ U := by
  have hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)) := by
    have h_le : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ (⊤ : ℕ∞))
    simpa using hf.of_le h_le
  obtain ⟨T_out, T_mid, T, M, ρ_out, ρ_mid, ρ, r',
    hT, hT_lt_mid, hT_mid_lt_out, hM, hMT_mid, hr', hρ_pos, hρ_lt_mid, hρ_mid_lt_out,
    hρρ', hρ_out_le_r, hsub, hA_bd⟩ := exists_flow_nesting_parameters hΦ hf_C1 ht₀ hr
  have h_ρ_r : (ρ : ℝ) ≤ (r : ℝ) :=
    le_trans (le_of_lt hρ_lt_mid) (le_trans (le_of_lt hρ_mid_lt_out) hρ_out_le_r)
  have h_T_out : Icc (t₀ - T) (t₀ + T) ⊆ Icc (t₀ - T_out) (t₀ + T_out) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hbox_sub : (ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)
      ⊆ closedBall x₀ (r : ℝ) ×ˢ Icc tmin tmax := by
    intro q hq
    refine ⟨?_, ?_⟩
    · exact closedBall_subset_closedBall h_ρ_r
        (mem_closedBall.mpr (le_of_lt (mem_ball.mp hq.1)))
    · exact hsub (h_T_out (Ioo_subset_Icc_self hq.2))
  refine ⟨(ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T), isOpen_ball.prod isOpen_Ioo,
    ⟨mem_ball_self hρ_pos, ⟨by linarith, by linarith⟩⟩, ?_⟩
  exact contDiffOn_flow_infty_of_spatial_smooth_all hΦ hT hT_lt_mid hT_mid_lt_out hM hMT_mid hsub
    hr' hρ_lt_mid hρ_mid_lt_out hρρ' hρ_out_le_r hA_bd hf (hLsp hT hbox_sub)

end Headline

end CkInduction

end Flow
end ODE
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/HigherRegularity/Variational/FiniteOrder.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/HigherRegularity/Variational/OrbitComparison.lean ======
section


noncomputable section

open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal

namespace DifferentialGeometry
namespace Analysis
namespace ODE
namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable local instance variationalAugmentedEndNormedAddCommGroup :
    NormedAddCommGroup
      ((E × (E →L[ℝ] E)) →L[ℝ] (E × (E →L[ℝ] E))) :=
  ContinuousLinearMap.toNormedAddCommGroup

section OrbitEquality

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ}
  {Φ : E × ℝ → E}

omit [CompleteSpace E] in
theorem orbit_eq_of_augmentedFlow_isLocalFlow
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {R_aug : ℝ≥0} {tmin_a tmax_a : ℝ}
    {aΦ : (E × (E →L[ℝ] E)) × ℝ → E × (E →L[ℝ] E)}
    (haΦ : IsLocalFlow (augmentedVectorField f) t₀ (x₀, ContinuousLinearMap.id ℝ E) R_aug
      tmin_a tmax_a aΦ)
    {x : E} (hx_Φ : x ∈ closedBall x₀ (r : ℝ))
    (hx_a : (x, ContinuousLinearMap.id ℝ E) ∈ closedBall
      ((x₀, ContinuousLinearMap.id ℝ E) : E × (E →L[ℝ] E)) (R_aug : ℝ))
    (ht₀_Φ : t₀ ∈ Ioo tmin tmax) (ht₀_a : t₀ ∈ Ioo tmin_a tmax_a) :
    (fun s => Φ ⟨x, s⟩) =ᶠ[𝓝 t₀]
      (fun s => (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩).1) := by
  have hcd_at : ContDiffAt ℝ 1 (uncurry f) (t₀, x) :=
    hf_C1.contDiffAt (IsOpen.mem_nhds isOpen_univ (mem_univ _))
  obtain ⟨K, sNhd, hsNhd, hl⟩ := hcd_at.exists_lipschitzOnWith
  obtain ⟨ρ_Lip, hρ_Lip_pos, hρ_Lip_sub⟩ := Metric.mem_nhds_iff.mp hsNhd
  set α_Φ : ℝ → E := fun s => Φ ⟨x, s⟩ with hα_Φ_def
  set α_a : ℝ → E := fun s => (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩).1
    with hα_a_def
  have hα_Φ_initial : α_Φ t₀ = x := hΦ.apply_initial x hx_Φ
  have hα_a_initial : α_a t₀ = x := by
    change (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), t₀⟩).1 = x
    rw [haΦ.apply_initial _ hx_a]
  have hIcc_nhds_Φ : Icc tmin tmax ∈ 𝓝 t₀ :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht₀_Φ) Ioo_subset_Icc_self
  have hIcc_nhds_a : Icc tmin_a tmax_a ∈ 𝓝 t₀ :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht₀_a) Ioo_subset_Icc_self
  have hα_Φ_cont_on : ContinuousOn α_Φ (Icc tmin tmax) := hΦ.orbit_continuousOn x hx_Φ
  have hα_Φ_cont : ContinuousAt α_Φ t₀ :=
    hα_Φ_cont_on.continuousAt hIcc_nhds_Φ
  have h_orbit_cont_on : ContinuousOn
      (fun s => aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩)
      (Icc tmin_a tmax_a) :=
    haΦ.orbit_continuousOn (x, ContinuousLinearMap.id ℝ E) hx_a
  have hα_a_cont : ContinuousAt α_a t₀ := by
    have h_pair_cont_at : ContinuousAt
        (fun s => aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩) t₀ :=
      h_orbit_cont_on.continuousAt hIcc_nhds_a
    exact continuous_fst.continuousAt.comp h_pair_cont_at
  set ρ' : ℝ := ρ_Lip / 2 with hρ'_def
  have hρ'_pos : 0 < ρ' := by positivity
  have hρ'_lt_Lip : ρ' < ρ_Lip := by rw [hρ'_def]; linarith
  set S : Set E := ball x ρ' with hS_def
  have hS_nhds_x : S ∈ 𝓝 x := ball_mem_nhds x hρ'_pos
  have hα_Φ_eventually : ∀ᶠ t in 𝓝 t₀, α_Φ t ∈ S := by
    have h := hα_Φ_cont (show S ∈ 𝓝 (α_Φ t₀) by rw [hα_Φ_initial]; exact hS_nhds_x)
    exact h
  have hα_a_eventually : ∀ᶠ t in 𝓝 t₀, α_a t ∈ S := by
    have h := hα_a_cont (show S ∈ 𝓝 (α_a t₀) by rw [hα_a_initial]; exact hS_nhds_x)
    exact h
  have h_v_lip_event : ∀ᶠ t in 𝓝 t₀, LipschitzOnWith K (f t) S := by
    rw [eventually_iff_exists_mem]
    refine ⟨ball t₀ ρ', ball_mem_nhds t₀ hρ'_pos, ?_⟩
    intro t ht
    rw [mem_ball] at ht
    refine LipschitzOnWith.of_dist_le_mul ?_
    intro y₁ hy₁ y₂ hy₂
    have h_pair₁ : ((t, y₁) : ℝ × E) ∈ ball (t₀, x) ρ_Lip := by
      rw [mem_ball, Prod.dist_eq]
      rw [mem_ball] at hy₁
      have hmax_le_ρ' : max (dist t t₀) (dist y₁ x) ≤ ρ' :=
        max_le (le_of_lt ht) (le_of_lt hy₁)
      exact lt_of_le_of_lt hmax_le_ρ' hρ'_lt_Lip
    have h_pair₂ : ((t, y₂) : ℝ × E) ∈ ball (t₀, x) ρ_Lip := by
      rw [mem_ball, Prod.dist_eq]
      rw [mem_ball] at hy₂
      have hmax_le_ρ' : max (dist t t₀) (dist y₂ x) ≤ ρ' :=
        max_le (le_of_lt ht) (le_of_lt hy₂)
      exact lt_of_le_of_lt hmax_le_ρ' hρ'_lt_Lip
    have h_in_S₁ : ((t, y₁) : ℝ × E) ∈ sNhd := hρ_Lip_sub h_pair₁
    have h_in_S₂ : ((t, y₂) : ℝ × E) ∈ sNhd := hρ_Lip_sub h_pair₂
    have hd : dist (uncurry f (t, y₁)) (uncurry f (t, y₂))
        ≤ K * dist ((t, y₁) : ℝ × E) (t, y₂) :=
      hl.dist_le_mul _ h_in_S₁ _ h_in_S₂
    have hdist_eq : dist ((t, y₁) : ℝ × E) (t, y₂) = dist y₁ y₂ := by
      rw [Prod.dist_eq]; simp [dist_self]
    rw [hdist_eq] at hd
    change dist (uncurry f (t, y₁)) (uncurry f (t, y₂)) ≤ K * dist y₁ y₂
    exact hd
  have hα_Φ_deriv_event : ∀ᶠ t in 𝓝 t₀,
      HasDerivAt α_Φ (f t (α_Φ t)) t ∧ α_Φ t ∈ S := by
    have h_int : Ioo tmin tmax ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ht₀_Φ
    refine Filter.eventually_of_mem (Filter.inter_mem h_int hα_Φ_eventually) ?_
    intro t ht
    rcases ht with ⟨ht_int, ht_S⟩
    refine ⟨?_, ht_S⟩
    have h_dw : HasDerivWithinAt (fun s => Φ ⟨x, s⟩) (f t (Φ ⟨x, t⟩))
        (Icc tmin tmax) t :=
      hΦ.hasDerivWithinAt x hx_Φ t (Ioo_subset_Icc_self ht_int)
    have hIcc_nhds_t : Icc tmin tmax ∈ 𝓝 t :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht_int) Ioo_subset_Icc_self
    exact h_dw.hasDerivAt hIcc_nhds_t
  have hα_a_deriv_event : ∀ᶠ t in 𝓝 t₀,
      HasDerivAt α_a (f t (α_a t)) t ∧ α_a t ∈ S := by
    have h_int : Ioo tmin_a tmax_a ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ht₀_a
    refine Filter.eventually_of_mem (Filter.inter_mem h_int hα_a_eventually) ?_
    intro t ht
    rcases ht with ⟨ht_int, ht_S⟩
    refine ⟨?_, ht_S⟩
    have h_orbit_dw : HasDerivWithinAt
        (fun s => aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩)
        (augmentedVectorField f t (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), t⟩))
        (Icc tmin_a tmax_a) t :=
      haΦ.hasDerivWithinAt _ hx_a t (Ioo_subset_Icc_self ht_int)
    have hIcc_a_nhds_t : Icc tmin_a tmax_a ∈ 𝓝 t :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht_int) Ioo_subset_Icc_self
    have h_orbit_at : HasDerivAt
        (fun s => aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩)
        (augmentedVectorField f t (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), t⟩)) t :=
      h_orbit_dw.hasDerivAt hIcc_a_nhds_t
    have h_fst_fd : HasFDerivAt
        (fun p : E × (E →L[ℝ] E) => p.1)
        (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E))
        (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), t⟩) :=
      (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E)).hasFDerivAt
    have h_comp : HasDerivAt α_a
        ((ContinuousLinearMap.fst ℝ E (E →L[ℝ] E))
          (augmentedVectorField f t (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), t⟩))) t :=
      h_fst_fd.comp_hasDerivAt t h_orbit_at
    have h_first_eq :
        (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E))
          (augmentedVectorField f t (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), t⟩))
        = f t (α_a t) := by
      change (augmentedVectorField f t (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), t⟩)).1
        = f t (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), t⟩).1
      rfl
    rw [h_first_eq] at h_comp
    exact h_comp
  have h_initial_eq : α_Φ t₀ = α_a t₀ := by rw [hα_Φ_initial, hα_a_initial]
  exact ODE_solution_unique_of_eventually
    (K := K) (v := fun t y => f t y) (s := fun _ => S)
    h_v_lip_event hα_Φ_deriv_event hα_a_deriv_event h_initial_eq

end OrbitEquality

section SmoothnessInheritance

variable {f : ℝ → E → E} {x₀ : E} {t₀ : ℝ}

omit [CompleteSpace E] in
theorem contDiffOn_fromAugmentedFlow_inherits
    {aΦ : (E × (E →L[ℝ] E)) × ℝ → E × (E →L[ℝ] E)}
    {ρ_a ρ : ℝ≥0} {T_a T : ℝ}
    (hρ_le : (ρ : ℝ) ≤ (ρ_a : ℝ)) (hT_le : T ≤ T_a)
    (haΦ_C1 : ContDiffOn ℝ 1 aΦ
      ((ball ((x₀, ContinuousLinearMap.id ℝ E) : E × (E →L[ℝ] E))
          (ρ_a : ℝ)) ×ˢ Ioo (t₀ - T_a) (t₀ + T_a))) :
    ContDiffOn ℝ 1 (fromAugmentedFlow aΦ)
      ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) := by
  set p₀ : E × (E →L[ℝ] E) := (x₀, ContinuousLinearMap.id ℝ E) with hp₀_def
  set U : Set (E × ℝ) := ball x₀ (ρ : ℝ) ×ˢ Ioo (t₀ - T) (t₀ + T) with hU_def
  set U_a : Set ((E × (E →L[ℝ] E)) × ℝ) :=
    ball p₀ (ρ_a : ℝ) ×ˢ Ioo (t₀ - T_a) (t₀ + T_a) with hU_a_def
  have hmap : MapsTo (fun q : E × ℝ => ((q.1, ContinuousLinearMap.id ℝ E), q.2)) U U_a := by
    intro q hq
    rcases hq with ⟨hq_x, hq_t⟩
    refine ⟨?_, ?_⟩
    · rw [mem_ball] at hq_x ⊢
      have hd : dist ((q.1, ContinuousLinearMap.id ℝ E) : E × (E →L[ℝ] E)) p₀
          = dist q.1 x₀ := by
        change max (dist q.1 x₀) (dist (ContinuousLinearMap.id ℝ E)
          (ContinuousLinearMap.id ℝ E)) = dist q.1 x₀
        rw [dist_self, max_eq_left dist_nonneg]
      rw [hd]
      exact lt_of_lt_of_le hq_x hρ_le
    · rcases hq_t with ⟨h1, h2⟩
      refine ⟨?_, ?_⟩ <;> linarith
  exact contDiffOn_fromAugmentedFlow (k := (1 : ℕ∞)) (Ω := U_a) (U := U) haΦ_C1 hmap

end SmoothnessInheritance

section OrbitEqualityIcc

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ}
  {Φ : E × ℝ → E}

omit [CompleteSpace E] in
theorem orbit_eq_Icc_of_augmentedFlow_isLocalFlow
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    {R_aug : ℝ≥0} {tmin_a tmax_a : ℝ}
    {aΦ : (E × (E →L[ℝ] E)) × ℝ → E × (E →L[ℝ] E)}
    (haΦ : IsLocalFlow (augmentedVectorField f) t₀ (x₀, ContinuousLinearMap.id ℝ E) R_aug
      tmin_a tmax_a aΦ)
    {x : E} (hx_Φ : x ∈ closedBall x₀ (r : ℝ))
    (hx_a : (x, ContinuousLinearMap.id ℝ E) ∈ closedBall
      ((x₀, ContinuousLinearMap.id ℝ E) : E × (E →L[ℝ] E)) (R_aug : ℝ))
    {T : ℝ} (hT_sub_Φ : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin tmax)
    (hT_sub_a : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin_a tmax_a)
    (ht₀_Ioo : t₀ ∈ Ioo (t₀ - T) (t₀ + T))
    {r₀ : ℝ} {K : ℝ≥0}
    (h_Φ_in : ∀ t ∈ Ioo (t₀ - T) (t₀ + T), Φ ⟨x, t⟩ ∈ closedBall x₀ r₀)
    (h_a_in : ∀ t ∈ Ioo (t₀ - T) (t₀ + T),
      (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), t⟩).1 ∈ closedBall x₀ r₀)
    (h_lip : ∀ t ∈ Ioo (t₀ - T) (t₀ + T),
      LipschitzOnWith K (f t) (closedBall x₀ r₀)) :
    EqOn (fun s => Φ ⟨x, s⟩)
      (fun s => (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩).1)
      (Icc (t₀ - T) (t₀ + T)) := by
  set α_Φ : ℝ → E := fun s => Φ ⟨x, s⟩ with hα_Φ_def
  set α_a : ℝ → E := fun s => (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩).1
    with hα_a_def
  have hα_Φ_initial : α_Φ t₀ = x := hΦ.apply_initial x hx_Φ
  have hα_a_initial : α_a t₀ = x := by
    change (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), t₀⟩).1 = x
    rw [haΦ.apply_initial _ hx_a]
  have hα_Φ_cont : ContinuousOn α_Φ (Icc (t₀ - T) (t₀ + T)) :=
    (hΦ.orbit_continuousOn x hx_Φ).mono hT_sub_Φ
  have hα_a_cont : ContinuousOn α_a (Icc (t₀ - T) (t₀ + T)) := by
    have h_pair_cont : ContinuousOn
        (fun s => aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩)
        (Icc tmin_a tmax_a) :=
      haΦ.orbit_continuousOn (x, ContinuousLinearMap.id ℝ E) hx_a
    have h_fst_cont : ContinuousOn α_a (Icc tmin_a tmax_a) :=
      continuous_fst.continuousOn.comp h_pair_cont (fun _ _ => mem_univ _)
    exact h_fst_cont.mono hT_sub_a
  have hα_Φ_deriv : ∀ s ∈ Ioo (t₀ - T) (t₀ + T),
      HasDerivAt α_Φ (f s (α_Φ s)) s := by
    intro s hs
    have h_in_Icc_Φ : s ∈ Icc tmin tmax := hT_sub_Φ (Ioo_subset_Icc_self hs)
    have h_dw : HasDerivWithinAt (fun u => Φ ⟨x, u⟩) (f s (Φ ⟨x, s⟩))
        (Icc tmin tmax) s := hΦ.hasDerivWithinAt x hx_Φ s h_in_Icc_Φ
    have h_nhds : Icc tmin tmax ∈ 𝓝 s :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs)
        (fun u hu => hT_sub_Φ (Ioo_subset_Icc_self hu))
    exact h_dw.hasDerivAt h_nhds
  have hα_a_deriv : ∀ s ∈ Ioo (t₀ - T) (t₀ + T),
      HasDerivAt α_a (f s (α_a s)) s := by
    intro s hs
    have h_in_Icc_a : s ∈ Icc tmin_a tmax_a := hT_sub_a (Ioo_subset_Icc_self hs)
    have h_orbit_dw : HasDerivWithinAt
        (fun u => aΦ ⟨(x, ContinuousLinearMap.id ℝ E), u⟩)
        (augmentedVectorField f s (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩))
        (Icc tmin_a tmax_a) s :=
      haΦ.hasDerivWithinAt _ hx_a s h_in_Icc_a
    have h_nhds : Icc tmin_a tmax_a ∈ 𝓝 s :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs)
        (fun u hu => hT_sub_a (Ioo_subset_Icc_self hu))
    have h_orbit_at : HasDerivAt
        (fun u => aΦ ⟨(x, ContinuousLinearMap.id ℝ E), u⟩)
        (augmentedVectorField f s (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩)) s :=
      h_orbit_dw.hasDerivAt h_nhds
    have h_fst_fd : HasFDerivAt
        (fun p : E × (E →L[ℝ] E) => p.1)
        (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E))
        (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩) :=
      (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E)).hasFDerivAt
    have h_comp : HasDerivAt α_a
        ((ContinuousLinearMap.fst ℝ E (E →L[ℝ] E))
          (augmentedVectorField f s (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩))) s :=
      h_fst_fd.comp_hasDerivAt s h_orbit_at
    have h_first_eq :
        (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E))
          (augmentedVectorField f s (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩))
        = f s (α_a s) := rfl
    rw [h_first_eq] at h_comp
    exact h_comp
  have h_initial_eq : α_Φ t₀ = α_a t₀ := by rw [hα_Φ_initial, hα_a_initial]
  exact ODE_solution_unique_of_mem_Icc
    (v := fun t y => f t y)
    (s := fun _ => closedBall x₀ r₀)
    (K := K)
    (fun t ht => h_lip t ht)
    ht₀_Ioo hα_Φ_cont
    (fun t ht => hα_Φ_deriv t ht)
    (fun t ht => h_Φ_in t ht)
    hα_a_cont
    (fun t ht => hα_a_deriv t ht)
    (fun t ht => h_a_in t ht)
    h_initial_eq

end OrbitEqualityIcc

end Flow
end ODE
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/HigherRegularity/Variational/OrbitComparison.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/HigherRegularity/Variational/FirstOrderSmoothness.lean ======
section



noncomputable section

open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal

namespace DifferentialGeometry
namespace Analysis
namespace ODE
namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

attribute [local instance] variationalAugmentedEndNormedAddCommGroup

section LevelOneSmoothnessClause

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E}

theorem exists_isLocalFlow_augmentedVectorField_and_contDiffOn_fromAugmentedFlow_one_of_C2
    [FiniteDimensional ℝ E]
    (hf_C2 : ContDiffOn ℝ 2 (uncurry f) (Set.univ : Set (ℝ × E)))
    (t₀ : ℝ) (x₀ : E) :
    ∃ (R_aug : ℝ≥0) (ε_aug : ℝ) (_hR_aug : 0 < R_aug) (_hε_aug : 0 < ε_aug)
      (aΦ : (E × (E →L[ℝ] E)) × ℝ → E × (E →L[ℝ] E))
      (T : ℝ) (ρ : ℝ≥0) (_hT : 0 < T) (_hρ : 0 < (ρ : ℝ)),
      IsLocalFlow (augmentedVectorField f) t₀ (x₀, ContinuousLinearMap.id ℝ E) R_aug
          (t₀ - ε_aug) (t₀ + ε_aug) aΦ ∧
        ContDiffOn ℝ 1 (fromAugmentedFlow aΦ)
          ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) := by
  set p₀ : E × (E →L[ℝ] E) := (x₀, ContinuousLinearMap.id ℝ E) with hp₀_def
  obtain ⟨R_aug, ε_aug, hR_aug_pos, hε_aug_pos, aΦ, haΦ⟩ :=
    exists_isLocalFlow_augmentedVectorField_of_C2 hf_C2 t₀ p₀
  have hf_succ : ContDiffOn ℝ ((1 : ℕ∞) + 1) (uncurry f) (Set.univ : Set (ℝ × E)) := by
    norm_num
    exact hf_C2
  have h_augmentedVectorField_C1 : ContDiffOn ℝ 1 (uncurry (augmentedVectorField f))
      (Set.univ : Set (ℝ × (E × (E →L[ℝ] E)))) :=
    augmentedVectorField_uncurry_contDiff (k := (1 : ℕ∞)) hf_succ
  set R_a_out : ℝ := (R_aug : ℝ) / 2 with hR_a_out_def
  have hR_aug_R : (0 : ℝ) < (R_aug : ℝ) := by exact_mod_cast hR_aug_pos
  have hR_a_out_pos : 0 < R_a_out := by rw [hR_a_out_def]; linarith
  have hR_a_out_lt : R_a_out < (R_aug : ℝ) := by rw [hR_a_out_def]; linarith
  set T_a_out : ℝ := ε_aug / 2 with hT_a_out_def
  have hT_a_out_pos : 0 < T_a_out := by rw [hT_a_out_def]; linarith
  have hT_a_out_lt : T_a_out < ε_aug := by rw [hT_a_out_def]; linarith
  have hslab_sub_a : closedBall p₀ R_a_out ×ˢ Icc (t₀ - T_a_out) (t₀ + T_a_out)
      ⊆ closedBall p₀ (R_aug : ℝ) ×ˢ Icc (t₀ - ε_aug) (t₀ + ε_aug) := by
    refine Set.prod_mono ?_ ?_
    · exact closedBall_subset_closedBall (le_of_lt hR_a_out_lt)
    · exact Icc_subset_Icc (by linarith) (by linarith)
  have hpartial_a : ContDiffOn ℝ 0 (fun p : ℝ × (E × (E →L[ℝ] E)) =>
      fderiv ℝ (augmentedVectorField f p.1) p.2)
      (Set.univ : Set (ℝ × (E × (E →L[ℝ] E)))) :=
    contDiffOn_partial_fderiv_of_succ (f := augmentedVectorField f) (k := (0 : ℕ∞))
      (by simpa using h_augmentedVectorField_C1)
  have hpartial_a_cont : ContinuousOn (fun p : ℝ × (E × (E →L[ℝ] E)) =>
      fderiv ℝ (augmentedVectorField f p.1) p.2) (Set.univ : Set (ℝ × (E × (E →L[ℝ] E)))) :=
    hpartial_a.continuousOn
  have haΦ_cont_full : ContinuousOn aΦ
      (closedBall p₀ (R_aug : ℝ) ×ˢ Icc (t₀ - ε_aug) (t₀ + ε_aug)) :=
    haΦ.continuousOn
  have haΦ_cont : ContinuousOn aΦ
      (closedBall p₀ R_a_out ×ˢ Icc (t₀ - T_a_out) (t₀ + T_a_out)) :=
    haΦ_cont_full.mono hslab_sub_a
  set Slab : Set ((E × (E →L[ℝ] E)) × ℝ) :=
    closedBall p₀ R_a_out ×ˢ Icc (t₀ - T_a_out) (t₀ + T_a_out) with hSlab_def
  have hSlab_compact : IsCompact Slab :=
    (isCompact_closedBall (p₀ : E × (E →L[ℝ] E)) R_a_out).prod isCompact_Icc
  have hSlab_ne : Slab.Nonempty :=
    ⟨(p₀, t₀), Metric.mem_closedBall_self (le_of_lt hR_a_out_pos),
      ⟨by linarith, by linarith⟩⟩
  have h_aΦ_pair_cont : ContinuousOn
      (fun q : (E × (E →L[ℝ] E)) × ℝ => (q.2, aΦ q)) Slab :=
    ContinuousOn.prodMk continuous_snd.continuousOn haΦ_cont
  have h_fderiv_along_cont : ContinuousOn
      (fun q : (E × (E →L[ℝ] E)) × ℝ => fderiv ℝ (augmentedVectorField f q.2) (aΦ q))
      Slab := by
    have hmaps : MapsTo (fun q : (E × (E →L[ℝ] E)) × ℝ => (q.2, aΦ q))
        Slab (Set.univ : Set (ℝ × (E × (E →L[ℝ] E)))) := fun _ _ => mem_univ _
    exact hpartial_a_cont.comp h_aΦ_pair_cont hmaps
  have h_norm_cont : ContinuousOn
      (fun q : (E × (E →L[ℝ] E)) × ℝ => ‖fderiv ℝ (augmentedVectorField f q.2) (aΦ q)‖)
      Slab := by
    have hnorm : Continuous
        (fun A : (E × (E →L[ℝ] E)) →L[ℝ] (E × (E →L[ℝ] E)) => ‖A‖) :=
      continuous_norm
    exact hnorm.comp_continuousOn h_fderiv_along_cont
  rcases hSlab_compact.exists_isMaxOn hSlab_ne h_norm_cont with ⟨qmax, _, hqmax⟩
  set M_aug_pre : ℝ := ‖fderiv ℝ (augmentedVectorField f qmax.2) (aΦ qmax)‖ with hM_aug_pre_def
  have hM_aug_pre_nn : 0 ≤ M_aug_pre := norm_nonneg _
  have hM_aug_pre_bd : ∀ q ∈ Slab, ‖fderiv ℝ (augmentedVectorField f q.2) (aΦ q)‖ ≤ M_aug_pre :=
    fun q hq => hqmax hq
  set M_aug : ℝ := M_aug_pre + 1 with hM_aug_def
  have hM_aug_nn : 0 ≤ M_aug := by rw [hM_aug_def]; linarith
  have hM_aug_pos : 0 < M_aug := by rw [hM_aug_def]; linarith
  set T_a_mid' : ℝ := min (T_a_out * 3 / 4) (1 / (2 * M_aug)) with hT_a_mid'_def
  have hT_a_mid'_pos : 0 < T_a_mid' := by
    refine lt_min ?_ ?_
    · positivity
    · have : 0 < 2 * M_aug := by linarith
      positivity
  have hT_a_mid'_lt_out : T_a_mid' < T_a_out := by
    have h1 : T_a_mid' ≤ T_a_out * 3 / 4 := min_le_left _ _
    have h2 : T_a_out * 3 / 4 < T_a_out := by linarith
    linarith
  have hMTmid' : M_aug * T_a_mid' < 1 := by
    have h1 : T_a_mid' ≤ 1 / (2 * M_aug) := min_le_right _ _
    have h2 : M_aug * T_a_mid' ≤ M_aug * (1 / (2 * M_aug)) :=
      mul_le_mul_of_nonneg_left h1 hM_aug_nn
    have h3 : M_aug * (1 / (2 * M_aug)) = 1 / 2 := by field_simp
    linarith
  set T_a : ℝ := T_a_mid' / 2 with hT_a_def
  have hT_a_pos : 0 < T_a := by rw [hT_a_def]; linarith
  have hT_a_lt_mid' : T_a < T_a_mid' := by rw [hT_a_def]; linarith
  set R_a_mid : ℝ := R_a_out * 3 / 4 with hR_a_mid_def
  have hR_a_mid_pos : 0 < R_a_mid := by rw [hR_a_mid_def]; positivity
  have hR_a_mid_lt_out : R_a_mid < R_a_out := by rw [hR_a_mid_def]; linarith
  set R_a : ℝ := R_a_mid / 2 with hR_a_def
  have hR_a_pos : 0 < R_a := by rw [hR_a_def]; linarith
  have hR_a_lt_mid : R_a < R_a_mid := by rw [hR_a_def]; linarith
  set R_aN : ℝ≥0 := ⟨R_a, le_of_lt hR_a_pos⟩ with hR_aN_def
  set R_a_midN : ℝ≥0 := ⟨R_a_mid, le_of_lt hR_a_mid_pos⟩ with hR_a_midN_def
  set R_a_outN : ℝ≥0 := ⟨R_a_out, le_of_lt hR_a_out_pos⟩ with hR_a_outN_def
  set r'a : ℝ≥0 := ⟨R_aug / 8, by positivity⟩ with hr'a_def
  have hr'a_pos : (0 : ℝ) < (r'a : ℝ) := by
    rw [hr'a_def]
    change 0 < (R_aug : ℝ) / 8
    linarith
  have hR_a_outN_eq : (R_a_outN : ℝ) = R_a_out := rfl
  have hR_a_midN_eq : (R_a_midN : ℝ) = R_a_mid := rfl
  have hR_aN_eq : (R_aN : ℝ) = R_a := rfl
  have hρρ_aux : (R_a_midN : ℝ) + (r'a : ℝ) ≤ (R_aug : ℝ) := by
    rw [hR_a_midN_eq, hR_a_mid_def, hR_a_out_def]
    have : (r'a : ℝ) = (R_aug : ℝ) / 8 := rfl
    linarith
  have hR_a_out_le_R_aug : (R_a_outN : ℝ) ≤ (R_aug : ℝ) := by
    rw [hR_a_outN_eq, hR_a_out_def]; linarith
  have hA_bd_a : ∀ p ∈ closedBall p₀ (R_a_outN : ℝ),
      ∀ τ ∈ Icc (t₀ - T_a_out) (t₀ + T_a_out),
        ‖fderiv ℝ (augmentedVectorField f τ) (aΦ ⟨p, τ⟩)‖ ≤ M_aug := by
    intro p hp τ hτ
    have hq_in : ((p, τ) : (E × (E →L[ℝ] E)) × ℝ) ∈ Slab := ⟨hp, hτ⟩
    have h_pre : ‖fderiv ℝ (augmentedVectorField f τ) (aΦ ⟨p, τ⟩)‖ ≤ M_aug_pre :=
      hM_aug_pre_bd ((p, τ) : (E × (E →L[ℝ] E)) × ℝ) hq_in
    exact h_pre.trans (le_add_of_nonneg_right zero_le_one)
  have hsub_a : Icc (t₀ - T_a_out) (t₀ + T_a_out) ⊆ Icc (t₀ - ε_aug) (t₀ + ε_aug) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have h_aug_C1 : ContDiffOn ℝ 1 aΦ ((ball p₀ (R_aN : ℝ))
      ×ˢ Ioo (t₀ - T_a) (t₀ + T_a)) := by
    have hk_aug : (1 : ℕ∞) ≤ 1 := le_refl _
    refine contDiffOn_flow_of_isLocalFlow_of_contDiff (f := augmentedVectorField f)
      (t₀ := t₀) (x₀ := p₀) (r := R_aug) (tmin := t₀ - ε_aug) (tmax := t₀ + ε_aug)
      (Φ := aΦ) haΦ hk_aug h_augmentedVectorField_C1 hT_a_pos hT_a_lt_mid' hT_a_mid'_lt_out
      hM_aug_nn hMTmid' hsub_a (ρ_out := R_a_outN) (ρ_mid := R_a_midN) (ρ := R_aN)
      (NNReal.coe_pos.mp hr'a_pos)
      ?_ ?_ ?_ ?_ hA_bd_a
    · rw [hR_aN_eq, hR_a_midN_eq]; linarith [hR_a_lt_mid]
    · rw [hR_a_midN_eq, hR_a_outN_eq]; linarith [hR_a_mid_lt_out]
    · exact hρρ_aux
    · exact hR_a_out_le_R_aug
  set T : ℝ := T_a / 2 with hT_def
  have hT_pos : 0 < T := by rw [hT_def]; linarith
  have hT_le_T_a : T ≤ T_a := by rw [hT_def]; linarith
  set ρ : ℝ := R_a / 2 with hρ_def
  have hρ_pos : 0 < ρ := by rw [hρ_def]; linarith
  have hρ_le_R_a : ρ ≤ R_a := by rw [hρ_def]; linarith
  set ρN : ℝ≥0 := ⟨ρ, le_of_lt hρ_pos⟩ with hρN_def
  have hρN_eq : (ρN : ℝ) = ρ := rfl
  have hρN_le_R_aN : (ρN : ℝ) ≤ (R_aN : ℝ) := by rw [hρN_eq, hR_aN_eq]; exact hρ_le_R_a
  refine ⟨R_aug, ε_aug, hR_aug_pos, hε_aug_pos, aΦ, T, ρN, hT_pos, hρ_pos, haΦ, ?_⟩
  exact contDiffOn_fromAugmentedFlow_inherits (ρ_a := R_aN) (ρ := ρN) (T_a := T_a) (T := T)
    hρN_le_R_aN hT_le_T_a h_aug_C1

theorem exists_contDiffOn_fromAugmentedFlow_one_of_C2
    [FiniteDimensional ℝ E]
    (hf_C2 : ContDiffOn ℝ 2 (uncurry f) (Set.univ : Set (ℝ × E)))
    (t₀ : ℝ) (x₀ : E) :
    ∃ (T : ℝ) (ρ : ℝ≥0) (_hT : 0 < T) (_hρ : 0 < (ρ : ℝ))
      (aΦ : (E × (E →L[ℝ] E)) × ℝ → E × (E →L[ℝ] E)),
      ContDiffOn ℝ 1 (fromAugmentedFlow aΦ)
        ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) := by
  obtain ⟨_, _, _, _, aΦ, T, ρ, hT, hρ, _, h_smooth⟩ :=
    exists_isLocalFlow_augmentedVectorField_and_contDiffOn_fromAugmentedFlow_one_of_C2
      hf_C2 t₀ x₀
  exact ⟨T, ρ, hT, hρ, aΦ, h_smooth⟩

end LevelOneSmoothnessClause

end Flow
end ODE
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/HigherRegularity/Variational/FirstOrderSmoothness.lean ======
