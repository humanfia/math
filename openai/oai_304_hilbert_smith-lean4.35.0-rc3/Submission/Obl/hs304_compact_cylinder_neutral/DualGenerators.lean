import Submission.Obl.hs304_verdier_core_stability.BallSpan
import Submission.Obl.hs304_verdier_core_stability.ClosedUnion

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_verdier_core_stability

noncomputable section

local instance dualGeneratorsDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance dualGeneratorsTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance dualGeneratorsRetracts (X : TopCat.{0}) : (testObjects X).IsStableUnderRetracts := by
  dsimp [testObjects]
  infer_instance

/-- A retract-closed property of the fixed full core remains retract-closed
when expressed as an ambient essential-image property. -/
theorem corePropertyImage_retracts (X : TestSpace)
    (Q : ObjectProperty (TestCategory X.top)) [Q.IsStableUnderRetracts] :
    (Q.map (testInclusion X.top)).IsStableUnderRetracts where
  of_retract := by
    rintro A B r ⟨B', hB', ⟨e⟩⟩
    have hB : testObjects X.top B := (testObjects X.top).prop_of_iso e B'.property
    have hA : testObjects X.top A := (testObjects X.top).prop_of_retract r hB
    let A' : TestCategory X.top := ⟨A, hA⟩
    let r' : Retract A' B' :=
      { i := ObjectProperty.homMk (r.i ≫ e.inv)
        r := ObjectProperty.homMk (e.hom ≫ r.r)
        retract := by apply ObjectProperty.hom_ext; simp }
    exact ⟨A', Q.prop_of_retract r' hB', ⟨Iso.refl _⟩⟩

/-- Proper images of the pinned constant balls generate every object of the
literal core. The polyhedral-to-ball descent is imported from accepted o182. -/
theorem property_on_core_of_ballImages (X : TestSpace)
    (v : ∀ n : ℕ, TestCategory (TestSpace.closedBall n).top)
    (vi : ∀ n : ℕ, (v n).obj ≅ realConstantComplex (TestSpace.closedBall n).top)
    (Push : ∀ (n : ℕ) (f : C((TestSpace.closedBall n).top, X.top)),
      TestCategory (TestSpace.closedBall n).top ⥤ TestCategory X.top)
    (pi : ∀ (n : ℕ) (f : C((TestSpace.closedBall n).top, X.top)),
      Push n f ⋙ testInclusion X.top ≅ testInclusion (TestSpace.closedBall n).top ⋙
        derivedPush (TopCat.ofHom f))
    (Q : ObjectProperty (TestCategory X.top)) [Q.IsTriangulated] [Q.IsStableUnderRetracts]
    (hQ : ∀ (n : ℕ) (f : C((TestSpace.closedBall n).top, X.top)), Q ((Push n f).obj (v n)))
    (A : TestCategory X.top) : Q A := by
  let P := Q.map (testInclusion X.top)
  letI : P.IsTriangulated := by dsimp [P]; infer_instance
  letI : P.IsStableUnderRetracts := corePropertyImage_retracts X Q
  have hb : ballImages X.top ≤ P := by
    intro B hB
    rcases hB with rfl | ⟨n, f, ⟨e⟩⟩
    · exact P.prop_zero
    · exact ⟨(Push n f).obj (v n), hQ n f,
        ⟨(pi n f).app (v n) ≪≫ (derivedPush (TopCat.ofHom f)).mapIso (vi n) ≪≫ e.symm⟩⟩
  have hMV : ClosedUnionCondition := by
    intro Y _ R _ _
    exact closed_union_constant_descent Y R
  have hg : generators X.top ≤ P :=
    (generators_ball_envelope hMV X).trans ((ObjectProperty.triangEnvelope_le_iff _).mpr hb)
  have hA : P A.obj := (ObjectProperty.triangEnvelope_le_iff _).mpr hg A.obj A.property
  rcases hA with ⟨B, hB, ⟨e⟩⟩
  exact Q.prop_of_iso (ObjectProperty.isoMk (testObjects X.top) e) hB

/-- It suffices to check a thick property on the DUALS of proper ball-image
constants. For the interval comparison these are the generators whose two
object normal forms follow directly from ball and prism normalization. -/
theorem property_on_core_of_dual_ballImages (X : TestSpace)
    (D : Duality (TestCategory X.top)) (hD : D.IsExact)
    (v : ∀ n : ℕ, TestCategory (TestSpace.closedBall n).top)
    (vi : ∀ n : ℕ, (v n).obj ≅ realConstantComplex (TestSpace.closedBall n).top)
    (Push : ∀ (n : ℕ) (f : C((TestSpace.closedBall n).top, X.top)),
      TestCategory (TestSpace.closedBall n).top ⥤ TestCategory X.top)
    (pi : ∀ (n : ℕ) (f : C((TestSpace.closedBall n).top, X.top)),
      Push n f ⋙ testInclusion X.top ≅ testInclusion (TestSpace.closedBall n).top ⋙
        derivedPush (TopCat.ofHom f))
    (Q : ObjectProperty (TestCategory X.top)) [Q.IsTriangulated] [Q.IsStableUnderRetracts]
    (hQ : ∀ (n : ℕ) (f : C((TestSpace.closedBall n).top, X.top)),
      Q (D.obj ((Push n f).obj (v n)))) (A : TestCategory X.top) : Q A := by
  letI := D.commShift
  letI := duality_isTriangulated D hD
  let R := (Q.inverseImage D.functor).unop
  letI : R.IsTriangulated := by dsimp [R]; infer_instance
  letI : R.IsStableUnderRetracts :=
    ⟨fun r hr => Q.prop_of_retract (r.op.map D.functor) hr⟩
  have h : R (D.obj A) :=
    property_on_core_of_ballImages X v vi Push pi R hQ (D.obj A)
  exact Q.prop_of_iso (D.eta A).symm h

end
end Submission.Obl.hs304_compact_cylinder_neutral
