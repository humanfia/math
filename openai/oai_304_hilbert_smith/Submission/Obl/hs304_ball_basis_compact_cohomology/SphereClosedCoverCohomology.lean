/-
Adapted from session x0733 of this LOT tree, obligation o204, commit 6659a03,
Submission/Obl/hs304_local_ball_dual_interior_constant/ClosedCoverCohomology.lean.
The source's accepted o172/o167/library APIs remain imports. Hemisphere geometry
is imported from CylinderHemisphere, which preserves its LeanPool attribution.
-/
import Submission.Obl.hs304_ball_basis_compact_cohomology.SphereClosedCover
import Submission.Obl.hs304_ball_basis_compact_cohomology.RelativeCohomology

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology.SphereCalculation

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_semialgebraic_sphere_duality
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance SphereClosedCoverCohomologyDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance SphereClosedCoverCohomologyAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) : (derivedPush f).Additive := by
  dsimp [derivedPush]
  infer_instance

abbrev subsetInclusion {X : TopCat.{0}} (A : Set X) : TopCat.of A ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- Removing the intermediate closed inclusion computes the actual direct image
of its degree-zero coefficient sheaf. -/
def derivedSubsetDirectIso {X Y : TopCat.{0}} [T2Space X]
    (f : X ⟶ Y) (A : Set X) (hA : IsClosed A) :
    (derivedPush f).obj ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj
      (subsetCoefficientSheaf A)) ≅
    (derivedPush (subsetInclusion A ≫ f)).obj (realConstantComplex (TopCat.of A)) :=
  (derivedPush f).mapIso (closedSubsetConstantIso A hA).symm ≪≫
    (Submission.Lib.HS304DerivedSheaves.derivedPushforwardCompIso
      (R := ℝ) (subsetInclusion A) f).symm.app _

/-- Closed-cover Mayer-Vietoris gives a cohomology isomorphism in each positive
range where the two patch cohomology objects vanish. -/
def closedCoverConnectingIso {X Y : TopCat.{0}} [T2Space X]
    (f : X ⟶ Y) (A B : Set X) (hA : IsClosed A) (hB : IsClosed B)
    (hcover : A ∪ B = Set.univ) (r : ℤ)
    (hvan : ∀ (k : ℤ), k = r ∨ k = r + 1 →
      IsZero (cohomologySheaf Y
        ((derivedPush (subsetInclusion A ≫ f)).obj (realConstantComplex (TopCat.of A))) k) ∧
      IsZero (cohomologySheaf Y
        ((derivedPush (subsetInclusion B ≫ f)).obj (realConstantComplex (TopCat.of B))) k)) :
    cohomologySheaf Y
      ((derivedPush (subsetInclusion (A ∩ B) ≫ f)).obj
        (realConstantComplex (TopCat.of ↥(A ∩ B)))) r ≅
    cohomologySheaf Y ((derivedPush f).obj (realConstantComplex X)) (r + 1) := by
  let J := DerivedCategory.Plus.singleFunctor (RealSheaf X) 0
  let T := derivedClosedCoverTriangle f A B hA hB hcover
  have hzero (k : ℤ) (hk : k = r ∨ k = r + 1) :
      IsZero ((DerivedCategory.Plus.homologyFunctor (RealSheaf Y) k).obj T.obj₂) := by
    let H := DerivedCategory.Plus.homologyFunctor (RealSheaf Y) k
    let G := J ⋙ derivedPush f ⋙ H
    haveI : PreservesBinaryBiproducts G :=
      preservesBinaryBiproducts_of_preservesBinaryProducts G
    have hzA : IsZero (G.obj (subsetCoefficientSheaf A)) :=
      IsZero.of_iso (hvan k hk).1 (H.mapIso (derivedSubsetDirectIso f A hA))
    have hzB : IsZero (G.obj (subsetCoefficientSheaf B)) :=
      IsZero.of_iso (hvan k hk).2 (H.mapIso (derivedSubsetDirectIso f B hB))
    exact IsZero.of_iso ((biprod_isZero_iff _ _).mpr ⟨hzA, hzB⟩)
      (G.mapBiprod (subsetCoefficientSheaf A) (subsetCoefficientSheaf B))
  exact ((DerivedCategory.Plus.homologyFunctor (RealSheaf Y) r).mapIso
      (derivedSubsetDirectIso f (A ∩ B) (hA.inter hB))).symm ≪≫
    Submission.Obl.hs304_ball_basis_compact_cohomology.relativeConnectingIso T (derivedClosedCoverTriangle_distinguished f A B hA hB hcover)
      r (hzero r (Or.inl rfl)) (hzero (r + 1) (Or.inr rfl)) ≪≫
    (DerivedCategory.Plus.homologyFunctor (RealSheaf Y) (r + 1)).mapIso
      ((derivedPush f).mapIso (J.mapIso (realConstantLCIso X).symm))

end
end Submission.Obl.hs304_ball_basis_compact_cohomology.SphereCalculation
