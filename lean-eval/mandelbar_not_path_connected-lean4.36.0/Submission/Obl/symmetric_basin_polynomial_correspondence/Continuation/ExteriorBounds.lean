import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.ExteriorArea

open Set Filter Function Topology Metric Complex MeasureTheory
open scoped Real ContDiff

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

noncomputable section

/-- A first derivative gives a concrete linear bound in a small disk. -/
theorem exists_linear_bound_at_zero {h : ℂ → ℂ} (hh : DifferentiableAt ℂ h 0) :
    ∃ δ > (0 : ℝ), ∀ w : ℂ, ‖w‖ < δ →
      ‖h w - h 0‖ ≤ (‖deriv h 0‖ + 1) * ‖w‖ := by
  have he := hh.hasDerivAt.isLittleO.bound (c := (1 : ℝ)) one_pos
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨δ, hδ, fun w hw => ?_⟩
  have hb' := hb (by simpa only [dist_zero_right] using hw)
  simp only [sub_zero, smul_eq_mul, one_mul] at hb'
  calc
    ‖h w - h 0‖ ≤ ‖h w - h 0 - w * deriv h 0‖ + ‖w * deriv h 0‖ := norm_le_norm_sub_add _ _
    _ ≤ ‖w‖ + ‖w‖ * ‖deriv h 0‖ := by
      rw [norm_mul]
      exact add_le_add hb' le_rfl
    _ = (‖deriv h 0‖ + 1) * ‖w‖ := by ring

/-- The boundary of a closed annulus lies on its two circles. -/
theorem frontier_closedAnnulus_subset {r R : ℝ} (hr : r ≠ 0) (hR : R ≠ 0) :
    frontier (closedAnnulus r R) ⊆ sphere (0 : ℂ) R ∪ sphere (0 : ℂ) r := by
  change frontier (closedBall (0 : ℂ) R ∩ (ball (0 : ℂ) r)ᶜ) ⊆ _
  intro z hz
  rcases frontier_inter_subset (closedBall (0 : ℂ) R) (ball (0 : ℂ) r)ᶜ hz with hz | hz
  · exact Or.inl (by simpa only [frontier_closedBall (0 : ℂ) hR] using hz.1)
  · exact Or.inr (by simpa only [frontier_compl, frontier_ball (0 : ℂ) hr] using hz.2)

/-- A holomorphic exterior map with a normalized expansion has its image
of every sufficiently large annulus in a quantitatively bounded disk. -/
theorem exterior_annulus_image_bound {g h : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g {z | 1 < ‖z‖})
    (hh : AnalyticOnNhd ℂ h (ball 0 1))
    (he : ∀ z, 1 < ‖z‖ → g z = z + h z⁻¹) :
    ∃ R₀ > (0 : ℝ), ∀ R : ℝ, R₀ ≤ R → ∀ z ∈ closedAnnulus 2 R,
      ‖g z - h 0‖ ≤ R + (‖deriv h 0‖ + 1) / R := by
  obtain ⟨δ, hδ, hb⟩ := exists_linear_bound_at_zero
    (hh 0 (mem_ball_self one_pos)).differentiableAt
  have hc : ContinuousOn (fun z => g z - h 0) (sphere (0 : ℂ) 2) := by
    intro z hz
    have hn : ‖z‖ = 2 := by simpa only [mem_sphere, dist_zero_right] using hz
    exact ((hg z (by simp only [mem_setOf_eq, hn]; norm_num)).continuousAt.sub
      continuousAt_const).continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) 2).exists_bound_of_continuousOn hc
  let R₀ := max 4 (max M (2 / δ))
  have h4 : 4 ≤ R₀ := le_max_left _ _
  have hM₀ : M ≤ R₀ := (le_max_left M (2 / δ)).trans (le_max_right _ _)
  have hδ₀ : 2 / δ ≤ R₀ := (le_max_right M (2 / δ)).trans (le_max_right _ _)
  refine ⟨R₀, by linarith, fun R hR z hz => ?_⟩
  have hR4 : 4 ≤ R := h4.trans hR
  have hRpos : 0 < R := by linarith
  have hiδ : R⁻¹ < δ := by
    have ht : 2 / δ ≤ R := hδ₀.trans hR
    have hm : 2 ≤ R * δ := (div_le_iff₀ hδ).mp ht
    rw [inv_eq_one_div]
    apply (div_lt_iff₀ hRpos).mpr
    nlinarith
  have hbound (w : ℂ) (hw : w ∈ frontier (closedAnnulus 2 R)) :
      ‖g w - h 0‖ ≤ R + (‖deriv h 0‖ + 1) / R := by
    rcases frontier_closedAnnulus_subset (by norm_num) hRpos.ne' hw with hw | hw
    · have hn : ‖w‖ = R := by simpa only [mem_sphere, dist_zero_right] using hw
      have hwi : ‖w⁻¹‖ < δ := by rw [norm_inv, hn]; exact hiδ
      rw [he w (by rw [hn]; linarith)]
      calc
        ‖w + h w⁻¹ - h 0‖ = ‖w + (h w⁻¹ - h 0)‖ := by rw [add_sub_assoc]
        _ ≤ ‖w‖ + ‖h w⁻¹ - h 0‖ := norm_add_le _ _
        _ ≤ R + (‖deriv h 0‖ + 1) / R := by
          have := hb w⁻¹ hwi
          rw [norm_inv, hn] at this
          rw [hn, div_eq_mul_inv]
          exact add_le_add_right this R
    · exact (hM w hw).trans ((hM₀.trans hR).trans
        (le_add_of_nonneg_right (div_nonneg (by positivity) hRpos.le)))
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (isCompact_closedAnnulus 2 R).isBounded (f := fun w => g w - h 0) _ hbound
    (subset_closure hz)
  apply DifferentiableOn.diffContOnCl
  rw [(isCompact_closedAnnulus 2 R).isClosed.closure_eq]
  intro w hw
  exact ((hg w (by
    have := (closedAnnulus_norm.mp hw).1
    simp only [mem_setOf_eq]
    linarith)).differentiableAt.sub_const _).differentiableWithinAt

/-- Differentiating the exterior expansion isolates precisely the
inverse-coordinate term appearing in the area estimate. -/
theorem deriv_exterior_expansion {g h : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball 0 1))
    (he : ∀ z, 1 < ‖z‖ → g z = z + h z⁻¹) {z : ℂ} (hz : 1 < ‖z‖) :
    deriv g z = 1 - inverseQuadraticTerm (deriv h) z := by
  have hn : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
  have hd := (hasDerivAt_id z).add
    ((hh z⁻¹ (inv_mem_unitBall_of_one_lt_norm hz)).differentiableAt.hasDerivAt.comp z
      (hasDerivAt_inv hn))
  have heq : g =ᶠ[𝓝 z] (fun w => w + h w⁻¹) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (show z ∈ {b : ℂ | 1 < ‖b‖} from hz)] with w hw
    exact he w hw
  change HasDerivAt (fun w => w + h w⁻¹) _ z at hd
  rw [heq.deriv_eq, hd.deriv]
  dsimp [inverseQuadraticTerm]
  rw [inv_pow]
  ring

end

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
