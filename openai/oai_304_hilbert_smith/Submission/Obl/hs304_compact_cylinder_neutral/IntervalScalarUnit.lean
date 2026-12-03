import Submission.Obl.hs304_compact_cylinder_neutral.CanonicalScalarUnit
import Submission.Lib.HS304CompactSourceFunctors.CanonicalConstants
import Submission.Lib.HS304DerivedSheaves.SheafComposition

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits Metric
open Submission.Lib.HS304SheafWitt
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance intervalScalarDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

/-- The actual closed Euclidean one-ball is homeomorphic to the literal
interval used by the cylinder statement. -/
def ballOneIntervalHomeomorph : (TestSpace.closedBall 1).top ≃ₜ unitInterval where
  toFun v := ⟨(v.val 0 + 1) / 2, by
    have hv : |v.val 0| ≤ 1 := by
      exact (PiLp.norm_apply_le v.val 0).trans (by
        simpa only [mem_closedBall, dist_zero_right] using v.property)
    constructor <;> linarith [(abs_le.mp hv).1, (abs_le.mp hv).2]⟩
  invFun t := ⟨EuclideanSpace.single 0 (2 * t.val - 1), by
    change dist (EuclideanSpace.single 0 (2 * t.val - 1)) 0 ≤ 1
    rw [dist_zero_right]
    simp only [PiLp.norm_single, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [t.property.1], by linarith [t.property.2]⟩⟩
  left_inv v := by
    apply Subtype.ext
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp <;> ring
  right_inv t := by
    apply Subtype.ext
    simp
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    simpa using (show Continuous (fun t : unitInterval => 2 * (t : ℝ) - 1) by fun_prop)

/-- Transfer only cohomology across a homeomorphism, then recover
invertibility of the canonical coefficient-one map on the target itself. -/
theorem canonicalConstantPush_isIso_of_homeomorph
    {X Y : TopCat.{0}} [PreconnectedSpace Y] [Nonempty Y]
    (e : X ≃ₜ Y) (q : Y ⟶ TestSpace.point.top)
    (h : ∀ r : ℤ, r ≠ 0 → IsZero (cohomologySheaf TestSpace.point.top
      ((derivedPush (TopCat.ofHom (e : C(X, Y)) ≫ q)).obj
        (realConstantComplex X)) r)) :
    IsIso (canonicalConstantPush q) := by
  let f := TopCat.ofHom (e : C(X, Y))
  haveI : IsIso (canonicalConstantPush f) :=
    Submission.Lib.HS304CompactSourceFunctors.canonicalConstantPush_isIso_of_iso
      (TopCat.isoOfHomeo e)
  let u : (derivedPush q).obj (realConstantComplex Y) ≅
      (derivedPush (f ≫ q)).obj (realConstantComplex X) :=
    (derivedPush q).mapIso (asIso (canonicalConstantPush f)) ≪≫
      ((Submission.Lib.HS304DerivedSheaves.derivedPushforwardCompIso ℝ f q).symm.app _)
  apply canonicalConstantPush_isIso_of_cohomology_vanishing q
  intro r hr
  exact (h r hr).of_iso
    ((DerivedCategory.Plus.homologyFunctor (RealSheaf TestSpace.point.top) r).mapIso u)

/-- Scalar interval acyclicity implies invertibility of its actual
coefficient-one unit, using the normalized one-ball calculation. -/
theorem interval_canonicalConstantPush_isIso_of_ballOne
    (q : TopCat.of unitInterval ⟶ TestSpace.point.top)
    (h : ∀ (p : (TestSpace.closedBall 1).top ⟶ TestSpace.point.top)
      (r : ℤ), r ≠ 0 → IsZero (cohomologySheaf TestSpace.point.top
        ((derivedPush p).obj (realConstantComplex (TestSpace.closedBall 1).top)) r)) :
    IsIso (canonicalConstantPush q) := by
  apply canonicalConstantPush_isIso_of_homeomorph
    (X := (TestSpace.closedBall 1).top) (Y := TopCat.of unitInterval)
    ballOneIntervalHomeomorph q
  intro r hr
  exact h _ r hr

end
end Submission.Obl.hs304_compact_cylinder_neutral
