/-
Adapted from session x0733 of this LOT tree, obligation o204, commit 1692c15,
Submission/Obl/hs304_local_ball_dual_interior_constant/SphereZero.lean.
All accepted PointWitt, o172, o203 and library APIs remain imports. The
shared CylinderHemisphere import preserves the original LeanPool attribution.
-/
import Submission.Obl.hs304_ball_basis_compact_cohomology.CylinderHemisphere
import Submission.Obl.hs304_ball_basis_compact_cohomology.SphereTwoPointCokernel
import Submission.Lib.HS304CoefficientSheaf.ExactDirectImage
import Submission.Lib.HS304DerivedSheaves.ExactDerived

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology.SphereCalculation

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_semialgebraic_sphere_duality
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance sphereZeroDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

local instance sphereZeroBallSubsingleton : Subsingleton (Cylinder.Hemispheres.Ball 0) := by
  constructor
  intro a b
  apply Subtype.ext
  ext i
  exact Fin.elim0 i

def sphereZeroBallOrigin : Cylinder.Hemispheres.Ball 0 := ⟨0, by simp⟩

def sphereZeroPositive : Cylinder.Hemispheres.Sphere 0 := Cylinder.Hemispheres.point true sphereZeroBallOrigin

def sphereZeroNegative : Cylinder.Hemispheres.Sphere 0 := Cylinder.Hemispheres.point false sphereZeroBallOrigin

theorem sphereZero_points_ne : sphereZeroPositive ≠ sphereZeroNegative := by
  intro h
  have he := congrArg (fun y : Cylinder.Hemispheres.Sphere 0 => y.val 0) h
  norm_num [sphereZeroPositive, sphereZeroNegative, Cylinder.Hemispheres.point_zero,
    Cylinder.Hemispheres.radius, sphereZeroBallOrigin] at he

theorem sphereZero_two_points (y : Cylinder.Hemispheres.Sphere 0) :
    y = sphereZeroPositive ∨ y = sphereZeroNegative := by
  rcases le_total 0 (y.val 0) with h | h
  · left
    have he := (Cylinder.Hemispheres.point_disk_of_nonneg y h).symm
    rw [show Cylinder.Hemispheres.disk y = sphereZeroBallOrigin from Subsingleton.elim _ _] at he
    exact he
  · right
    have he := (Cylinder.Hemispheres.point_disk_of_nonpos y h).symm
    rw [show Cylinder.Hemispheres.disk y = sphereZeroBallOrigin from Subsingleton.elim _ _] at he
    exact he

local instance sphereZeroFinite : Finite (Cylinder.Hemispheres.Sphere 0) := by
  apply Finite.of_finite_univ
  refine ((Set.finite_singleton sphereZeroNegative).insert sphereZeroPositive).subset ?_
  intro y _
  exact sphereZero_two_points y

local instance sphereZeroT2 : T2Space (Cylinder.Hemispheres.Sphere 0) := by
  change T2Space ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
  infer_instance

local instance sphereZeroDiscrete : DiscreteTopology (Cylinder.Hemispheres.Sphere 0) := inferInstance

/-- The canonical point-to-boundary coefficient map for the literal zero
sphere has the exact one-copy cokernel needed by the relative interval. -/
def sphereZeroLocallyConstantCokernelIso {Y : TopCat.{0}} [Subsingleton Y]
    (f : (TestSpace.sphere 0).top ⟶ Y)
    (u : LC Y ⟶ (TopCat.Sheaf.pushforward (ModuleCat ℝ) f).obj (LC (TestSpace.sphere 0).top))
    (hu : ∀ (s : LocallyConstant (⊤ : Opens Y) ℝ) (x : (TestSpace.sphere 0).top),
      (show LocallyConstant ((Opens.map f).obj ⊤) ℝ from u.hom.app (op ⊤) s)
        ⟨x, trivial⟩ = s ⟨f x, trivial⟩) :
    cokernel u ≅ realConstant Y :=
  twoPointLocallyConstantCokernelIso f sphereZeroPositive sphereZeroNegative
    sphereZero_points_ne sphereZero_two_points u hu

/-- The literal zero sphere has no nonzero-degree actual derived direct
image cohomology, since its finite discrete fibers make direct image exact. -/
theorem sphereZero_derivedCohomology_isZero {Y : TopCat.{0}} [T2Space Y]
    (f : (TestSpace.sphere 0).top ⟶ Y) (r : ℤ) (hr : r ≠ 0) :
    IsZero (cohomologySheaf Y
      ((derivedPush f).obj (realConstantComplex (TestSpace.sphere 0).top)) r) := by
  let F := TopCat.Sheaf.pushforward (ModuleCat ℝ) f
  have : F.Additive := ⟨by intros; rfl⟩
  have hf : IsProperMap f := f.hom.continuous.isProperMap
  have : F.PreservesHomology :=
    Submission.Lib.HS304CoefficientSheaf.closed_zeroDimensional_pushforward_exact ℝ f
      hf.isClosedMap (fun y => hf.isCompact_preimage isCompact_singleton)
      (fun _ => inferInstance)
  let e := Submission.Lib.HS304DerivedSheaves.exactDerivedSingleIso F 0
    (realConstant (TestSpace.sphere 0).top)
  apply IsZero.of_iso _ ((DerivedCategory.Plus.homologyFunctor (RealSheaf Y) r).mapIso e)
  rcases lt_or_gt_of_ne hr with hr | hr
  · exact DerivedCategory.Plus.isZero_homology_of_isGE _ 0 r hr
  · exact DerivedCategory.Plus.isZero_homology_of_isLE _ 0 r hr

end
end Submission.Obl.hs304_ball_basis_compact_cohomology.SphereCalculation
