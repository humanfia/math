import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.NormalCoordinates

open Set Metric
open scoped Topology NNReal ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma normalCoordinateMap_approximation (Γ : E →L[ℝ] E →L[ℝ] E)
    {R : ℝ} (hR : 0 ≤ R) (hΓ : ‖Γ‖ * R ≤ 1 / 2) :
    ApproximatesLinearOn (normalCoordinateMap Γ) (ContinuousLinearMap.id ℝ E)
      (ball (0 : E) R) (1 / 2) := by
  intro x hx y hy
  have hxR : ‖x‖ ≤ R := (mem_ball_zero_iff.mp hx).le
  have hyR : ‖y‖ ≤ R := (mem_ball_zero_iff.mp hy).le
  have he : normalCoordinateMap Γ x - normalCoordinateMap Γ y -
      ContinuousLinearMap.id ℝ E (x - y) =
      -(1 / 2 : ℝ) • (Γ (x - y) x + Γ y (x - y)) := by
    simp only [normalCoordinateMap, map_sub, sub_apply, ContinuousLinearMap.id_apply]
    module
  rw [he, norm_smul, Real.norm_eq_abs]
  simp only [show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  calc
    _ ≤ (1 / 2 : ℝ) * (‖Γ (x - y) x‖ + ‖Γ y (x - y)‖) := by
      gcongr
      exact norm_add_le _ _
    _ ≤ (1 / 2 : ℝ) * (‖Γ‖ * ‖x - y‖ * ‖x‖ + ‖Γ‖ * ‖y‖ * ‖x - y‖) := by
      gcongr
      · exact Γ.le_opNorm₂ _ _
      · exact Γ.le_opNorm₂ _ _
    _ ≤ (1 / 2 : ℝ) * (‖Γ‖ * ‖x - y‖ * R + ‖Γ‖ * R * ‖x - y‖) := by gcongr
    _ = (‖Γ‖ * R) * ‖x - y‖ := by ring
    _ ≤ (1 / 2 : ℝ) * ‖x - y‖ := mul_le_mul_of_nonneg_right hΓ (norm_nonneg _)

/-- Quantitative inverse neighborhoods for the quadratic normal-coordinate
correction. The radius and inverse bound depend only on its coefficient norm. -/
theorem normalCoordinateMap_quantitative_inverse [CompleteSpace E] [Nontrivial E]
    (Γ : E →L[ℝ] E →L[ℝ] E) {R : ℝ} (hR : 0 < R)
    (hΓ : ‖Γ‖ * R ≤ 1 / 2) :
    ∃ e : OpenPartialHomeomorph E E,
      (e : E → E) = normalCoordinateMap Γ ∧ e.source = ball (0 : E) R ∧
      closedBall (0 : E) (R / 4) ⊆ e.target ∧
      ∀ y ∈ e.target, ‖e.symm y‖ ≤ 2 * ‖y‖ := by
  have ha := normalCoordinateMap_approximation Γ hR.le hΓ
  have hc : Subsingleton E ∨ (1 / 2 : ℝ≥0) <
      ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    right
    norm_num
  let e := ha.toOpenPartialHomeomorph (normalCoordinateMap Γ) (ball (0 : E) R)
    (f' := ContinuousLinearEquiv.refl ℝ E) hc isOpen_ball
  refine ⟨e, rfl, rfl, ?_, ?_⟩
  · have hsmall : closedBall (0 : E) (R / 2) ⊆ ball (0 : E) R :=
      closedBall_subset_ball (by linarith)
    have hb := ha.closedBall_subset_target (f' := ContinuousLinearEquiv.refl ℝ E)
      hc isOpen_ball (show 0 ≤ R / 2 by positivity) hsmall
    convert hb using 1 <;> simp [normalCoordinateMap_zero, e]
    congr 1
    ring
  · intro y hy
    have hz : (0 : E) ∈ e.source := by
      change (0 : E) ∈ ball (0 : E) R
      exact mem_ball_self hR
    have h := (ha.antilipschitz (f' := ContinuousLinearEquiv.refl ℝ E) hc).le_mul_dist
      ⟨e.symm y, e.map_target hy⟩ ⟨0, hz⟩
    have he : normalCoordinateMap Γ (e.symm y) = y := e.right_inv hy
    norm_num [he, normalCoordinateMap_zero, Subtype.dist_eq, dist_zero_right] at h
    exact h

lemma normalCoordinateMap_fderiv_injective
    (Γ : E →L[ℝ] E →L[ℝ] E) (hsym : ∀ a b, Γ a b = Γ b a)
    {R : ℝ} (hΓ : ‖Γ‖ * R ≤ 1 / 2) {v : E} (hv : v ∈ ball (0 : E) R) :
    Function.Injective (fderiv ℝ (normalCoordinateMap Γ) v) := by
  have hsmall : ‖Γ v‖ < 1 := calc
    ‖Γ v‖ ≤ ‖Γ‖ * ‖v‖ := Γ.le_opNorm v
    _ ≤ ‖Γ‖ * R := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hv).le (norm_nonneg Γ)
    _ < 1 := lt_of_le_of_lt hΓ (by norm_num)
  intro a b hab
  rw [(normalCoordinateMap_hasFDerivAt Γ hsym v).fderiv] at hab
  have hz : (ContinuousLinearMap.id ℝ E - Γ v) (a - b) = 0 := by
    rw [map_sub, hab, sub_self]
  have heq : a - b = Γ v (a - b) := sub_eq_zero.mp hz
  have hn := (Γ v).le_opNorm (a - b)
  rw [← heq] at hn
  apply sub_eq_zero.mp
  by_contra hne
  have hlt := mul_lt_mul_of_pos_right hsmall (norm_pos_iff.mpr hne)
  exact (not_lt_of_ge hn) (by simpa only [one_mul] using hlt)

theorem normalCoordinateMap_inverse_contDiff [CompleteSpace E] [FiniteDimensional ℝ E]
    (Γ : E →L[ℝ] E →L[ℝ] E) (hsym : ∀ a b, Γ a b = Γ b a)
    {R : ℝ} (hΓ : ‖Γ‖ * R ≤ 1 / 2) (e : OpenPartialHomeomorph E E)
    (he : (e : E → E) = normalCoordinateMap Γ) (hsource : e.source ⊆ ball (0 : E) R) :
    ContDiffOn ℝ ∞ e.symm e.target := by
  intro y hy
  have hi := normalCoordinateMap_fderiv_injective Γ hsym hΓ (hsource (e.map_target hy))
  let A := fderiv ℝ (normalCoordinateMap Γ) (e.symm y)
  have hbij : Function.Bijective A :=
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  let L : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  have hd : HasFDerivAt e (L : E →L[ℝ] E) (e.symm y) := by
    rw [he]
    exact (normalCoordinateMap_contDiff Γ).differentiable (by simp) _ |>.hasFDerivAt
  exact (e.contDiffAt_symm hy hd (by
    rw [he]
    exact (normalCoordinateMap_contDiff Γ).contDiffAt)).contDiffWithinAt

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
