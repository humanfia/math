import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.EuclideanLength

open Set
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
namespace CoordinateLength

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Reversing the parameter interval preserves coordinate Riemannian length. -/
theorem reverse_length (g : E → E →L[ℝ] E →L[ℝ] ℝ) (σ : ℝ → E) (a b : ℝ) :
    (∫ t in a..b, Real.sqrt (g (σ (a + b - t))
      (deriv (fun u => σ (a + b - u)) t) (deriv (fun u => σ (a + b - u)) t))) =
      ∫ t in a..b, Real.sqrt (g (σ t) (deriv σ t) (deriv σ t)) := by
  simp only [deriv_comp_const_sub, map_neg, neg_apply, neg_neg]
  simpa only [add_sub_cancel_right, add_sub_cancel_left] using
    intervalIntegral.integral_comp_sub_left
      (fun t => Real.sqrt (g (σ t) (deriv σ t) (deriv σ t))) (a := a) (b := b) (a + b)

/-- Reversing an interval preserves the C1 competitor class and its image. -/
theorem reverse_contDiffOn {σ : ℝ → E} {a b : ℝ}
    (hσ : ContDiffOn ℝ 1 σ (Icc a b)) :
    ContDiffOn ℝ 1 (fun t => σ (a + b - t)) (Icc a b) := by
  apply hσ.comp (contDiffOn_const.sub contDiffOn_id)
  intro t ht
  change a + b - t ∈ Icc a b
  constructor <;> linarith [ht.1, ht.2]

theorem reverse_mapsTo {σ : ℝ → E} {U : Set E} {a b : ℝ}
    (hσ : MapsTo σ (Icc a b) U) : MapsTo (fun t => σ (a + b - t)) (Icc a b) U := by
  intro t ht
  apply hσ
  constructor <;> linarith [ht.1, ht.2]

end CoordinateLength
end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
