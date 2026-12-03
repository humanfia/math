/-
Adapted from session x0733 of this LOT tree, obligation o204, commit 6659a03,
Submission/Obl/hs304_local_ball_dual_interior_constant/SphereCohomologyStep.lean.
The source's accepted o172/o167/library APIs remain imports. Hemisphere geometry
is imported from CylinderHemisphere, which preserves its LeanPool attribution.
-/
import Submission.Obl.hs304_ball_basis_compact_cohomology.CylinderHemisphere
import Submission.Obl.hs304_ball_basis_compact_cohomology.SphereClosedCoverCohomology
import Submission.Obl.hs304_verdier_core_stability.ClosedUnion
import Submission.Obl.hs304_ball_basis_compact_cohomology.Acyclicity

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_ball_basis_compact_cohomology.SphereCalculation

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance SphereStepDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance SphereStepSphereT2 (n : ℕ) : T2Space (TestSpace.sphere n).top := by
  change T2Space ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  infer_instance

/-- Remove a source parameterization using the accepted o182 comparison. -/
def derivedConstantHomeomorphIso {X Y Z : TopCat.{0}} (e : X ≃ₜ Y) (f : Y ⟶ Z) :
    (derivedPush (TopCat.ofHom (e : C(X, Y)) ≫ f)).obj (realConstantComplex X) ≅
      (derivedPush f).obj (realConstantComplex Y) :=
  Submission.Obl.hs304_verdier_core_stability.constantImageIsoOfIso f
    (TopCat.isoOfHomeo e) (TopCat.ofHom (e : C(X, Y)) ≫ f) rfl

/-- The positive-degree sphere recurrence uses only acyclicity of its two
literal ball parameterizations. No singular/sheaf comparison is required. -/
def sphereCohomologyStep {Y : TopCat.{0}} (n : ℕ)
    (f : (TestSpace.sphere (n + 1)).top ⟶ Y) (r : ℤ)
    (hball : ∀ (b : Bool) (k : ℤ), k = r ∨ k = r + 1 →
      IsZero (cohomologySheaf Y
        ((derivedPush (TopCat.ofHom ⟨Cylinder.Hemispheres.point (n := n + 1) b,
          Cylinder.Hemispheres.continuous_point b⟩ ≫ f)).obj
          (realConstantComplex (TestSpace.closedBall (n + 1)).top)) k)) :
    cohomologySheaf Y
      ((derivedPush (TopCat.ofHom
        ((Cylinder.Hemispheres.equatorHomeomorph (n + 1) :
          (TestSpace.sphere n).top ≃ₜ _ ) : C(_, _)) ≫
        subsetInclusion (Cylinder.Hemispheres.upper (n + 1) ∩ Cylinder.Hemispheres.lower (n + 1)) ≫ f)).obj
          (realConstantComplex (TestSpace.sphere n).top)) r ≅
    cohomologySheaf Y ((derivedPush f).obj (realConstantComplex (TestSpace.sphere (n + 1)).top))
      (r + 1) := by
  let A := Cylinder.Hemispheres.upper (n + 1)
  let B := Cylinder.Hemispheres.lower (n + 1)
  let eA := Cylinder.Hemispheres.upperHomeomorph (n + 1)
  let eB := Cylinder.Hemispheres.lowerHomeomorph (n + 1)
  let eC := Cylinder.Hemispheres.equatorHomeomorph (n + 1)
  have hmapA : TopCat.ofHom (eA : C(_, _)) ≫ (subsetInclusion A ≫ f) =
      TopCat.ofHom ⟨Cylinder.Hemispheres.point (n := n + 1) true,
        Cylinder.Hemispheres.continuous_point true⟩ ≫ f := by
    ext x
    rfl
  have hmapB : TopCat.ofHom (eB : C(_, _)) ≫ (subsetInclusion B ≫ f) =
      TopCat.ofHom ⟨Cylinder.Hemispheres.point (n := n + 1) false,
        Cylinder.Hemispheres.continuous_point false⟩ ≫ f := by
    ext x
    rfl
  have ea := derivedConstantHomeomorphIso eA (subsetInclusion A ≫ f)
  have eb := derivedConstantHomeomorphIso eB (subsetInclusion B ≫ f)
  rw [hmapA] at ea
  rw [hmapB] at eb
  have hvan (k : ℤ) (hk : k = r ∨ k = r + 1) :
      IsZero (cohomologySheaf Y ((derivedPush (subsetInclusion A ≫ f)).obj
        (realConstantComplex (TopCat.of A))) k) ∧
      IsZero (cohomologySheaf Y ((derivedPush (subsetInclusion B ≫ f)).obj
        (realConstantComplex (TopCat.of B))) k) := by
    constructor
    · exact (hball true k hk).of_iso
        ((DerivedCategory.Plus.homologyFunctor (RealSheaf Y) k).mapIso ea).symm
    · exact (hball false k hk).of_iso
        ((DerivedCategory.Plus.homologyFunctor (RealSheaf Y) k).mapIso eb).symm
  exact (DerivedCategory.Plus.homologyFunctor (RealSheaf Y) r).mapIso
      (derivedConstantHomeomorphIso (X := (TestSpace.sphere n).top)
        (Y := TopCat.of ↥(A ∩ B)) eC (subsetInclusion (A ∩ B) ≫ f)) ≪≫
    closedCoverConnectingIso f A B (Cylinder.Hemispheres.upper_closed (n + 1))
      (Cylinder.Hemispheres.lower_closed (n + 1)) (Cylinder.Hemispheres.cover (n + 1)) r hvan


/-- The actual positive sphere recurrence with the ball terms discharged by
accepted compact-convex acyclicity. -/
def spherePositiveStep (n : ℕ) (r : ℤ) (hr : 0 < r) :
    cohomologySheaf TestSpace.point.top
      ((derivedPush (toPoint (TestSpace.sphere n).top)).obj
        (realConstantComplex (TestSpace.sphere n).top)) r ≅
    cohomologySheaf TestSpace.point.top
      ((derivedPush (toPoint (TestSpace.sphere (n + 1)).top)).obj
        (realConstantComplex (TestSpace.sphere (n + 1)).top)) (r + 1) := by
  exact sphereCohomologyStep n (toPoint (TestSpace.sphere (n + 1)).top) r (by
    intro b k hk
    exact closedBall_directImage_positiveCohomology (n + 1) k
      (by rcases hk with hk | hk <;> omega))

end
end Submission.Obl.hs304_ball_basis_compact_cohomology.SphereCalculation
