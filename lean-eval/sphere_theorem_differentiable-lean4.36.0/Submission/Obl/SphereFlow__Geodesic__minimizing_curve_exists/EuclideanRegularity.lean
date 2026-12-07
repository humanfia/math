import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.SegmentLocalODE
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.SmoothExtension

open Set
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
namespace CoordinateSpray

/-- Every continuous minimizing segment for a smooth positive coordinate metric is the
restriction of a globally smooth curve, of unit speed on the original interval. -/
theorem segment_smooth_extension
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (Γ : E → E →L[ℝ] E →L[ℝ] E)
    {U : Set E} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hΓ : ContDiffOn ℝ ∞ Γ U)
    (hsymm : ∀ z ∈ U, ∀ a b, g z a b = g z b a)
    (hpos : ∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 < g z v v)
    (hΓsymm : ∀ z ∈ U, ∀ a b, Γ z a b = Γ z b a)
    (hcompat : ∀ z ∈ U, ∀ a b c,
      fderiv ℝ g z a b c = g z (Γ z a b) c + g z b (Γ z a c))
    {γ : ℝ → E} {L : ℝ} (H : CoordinateLength.IsSegment g U γ L) (hL : 0 < L) :
    ∃ c : ℝ → E, ContDiff ℝ ∞ c ∧ EqOn c γ (Icc 0 L) ∧
      (∀ t, c t ∈ U) ∧ ∀ t ∈ Icc 0 L, g (c t) (deriv c t) (deriv c t) = 1 := by
  apply exists_smooth_unit_extension g hL
  intro t ht
  exact segment_locally_solves_smooth_ode g Γ hU hg hΓ hsymm hpos hΓsymm hcompat H hL ht

end CoordinateSpray
end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
