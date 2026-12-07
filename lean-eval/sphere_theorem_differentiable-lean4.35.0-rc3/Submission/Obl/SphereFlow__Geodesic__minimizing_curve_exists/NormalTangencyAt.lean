import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.NormalTangency
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.ShiftCurve

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
namespace CoordinateSpray

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E}
  {U : Set E}

theorem hasDerivWithinAt_of_normal_radii_of_eq
    (hg : ∀ z ∈ U, DifferentiableAt ℝ g z)
    (hcompat : ∀ z ∈ U, ∀ a b c,
      fderiv ℝ g z a b c = g z (Γ z a b) c + g z b (Γ z a c))
    (hsymm : ∀ z ∈ U, ∀ a b, g z a b = g z b a)
    (hpos : ∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 < g z v v)
    {γ : ℝ → E} {S : Set ℝ} (hγ : ContinuousWithinAt γ S 0)
    {p : E} (hbase : γ 0 = p) (P : NormalNeighborhood g Γ U p) {q : E} (Q : NormalNeighborhood g Γ U q)
    (hpQ : γ 0 ∈ Q.chart.target) (hpq : γ 0 ≠ q)
    {a : ℝ} (ha : a ^ 2 = 1)
    (himage : ∀ᶠ t in 𝓝[S] (0 : ℝ), γ t ∈ P.chart.target)
    (hradius : ∀ᶠ t in 𝓝[S] (0 : ℝ), P.radius (γ t) = |t|)
    (hsupport : ∀ᶠ t in 𝓝[S] (0 : ℝ), Q.radius (γ t) = Q.radius (γ 0) + a * t) :
    HasDerivWithinAt γ (a • Q.unitRadial (γ 0)) S 0 := by
  subst p
  exact hasDerivWithinAt_of_normal_radii hg hcompat hsymm hpos hγ P Q hpQ hpq ha
    himage hradius hsupport

/-- The normal-radius tangency criterion at an arbitrary time. -/
theorem hasDerivWithinAt_of_normal_radii_at
    (hg : ∀ z ∈ U, DifferentiableAt ℝ g z)
    (hcompat : ∀ z ∈ U, ∀ a b c,
      fderiv ℝ g z a b c = g z (Γ z a b) c + g z b (Γ z a c))
    (hsymm : ∀ z ∈ U, ∀ a b, g z a b = g z b a)
    (hpos : ∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 < g z v v)
    {γ : ℝ → E} {S : Set ℝ} {t : ℝ} (hγ : ContinuousWithinAt γ S t)
    (P : NormalNeighborhood g Γ U (γ t)) {q : E} (Q : NormalNeighborhood g Γ U q)
    (hpQ : γ t ∈ Q.chart.target) (hpq : γ t ≠ q)
    {a : ℝ} (ha : a ^ 2 = 1)
    (himage : ∀ᶠ r in 𝓝[S] t, γ r ∈ P.chart.target)
    (hradius : ∀ᶠ r in 𝓝[S] t, P.radius (γ r) = |r - t|)
    (hsupport : ∀ᶠ r in 𝓝[S] t, Q.radius (γ r) = Q.radius (γ t) + a * (r - t)) :
    HasDerivWithinAt γ (a • Q.unitRadial (γ t)) S t := by
  let T := (fun h : ℝ => t + h) ⁻¹' S
  have hshift := tendsto_shift_within S t
  have hγshift : ContinuousWithinAt (fun h => γ (t + h)) T 0 := by
    change Tendsto γ (𝓝[S] t) (𝓝 (γ t)) at hγ
    change Tendsto (fun h => γ (t + h)) (𝓝[T] 0) (𝓝 (γ (t + 0)))
    simpa only [add_zero, Function.comp_def, T] using hγ.comp hshift
  have himage' : ∀ᶠ h in 𝓝[T] (0 : ℝ), γ (t + h) ∈ P.chart.target :=
    hshift.eventually himage
  have hradius' : ∀ᶠ h in 𝓝[T] (0 : ℝ), P.radius (γ (t + h)) = |h| := by
    filter_upwards [hshift.eventually hradius] with h hh
    simpa only [add_sub_cancel_left] using hh
  have hsupport' : ∀ᶠ h in 𝓝[T] (0 : ℝ),
      Q.radius (γ (t + h)) = Q.radius (γ (t + 0)) + a * h := by
    filter_upwards [hshift.eventually hsupport] with h hh
    simpa only [add_sub_cancel_left, add_zero] using hh
  have hder := hasDerivWithinAt_of_normal_radii_of_eq hg hcompat hsymm hpos hγshift
    (p := γ t) (by simp) P Q (by simpa only [add_zero] using hpQ)
    (by simpa only [add_zero] using hpq) ha himage' hradius' hsupport'
  apply hasDerivWithinAt_of_shift
  simpa only [add_zero] using hder

end CoordinateSpray
end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
