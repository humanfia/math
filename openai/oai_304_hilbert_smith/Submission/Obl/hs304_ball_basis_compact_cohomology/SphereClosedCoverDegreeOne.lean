/-
Adapted from session x0733 of this LOT tree, obligation o204, commit 6659a03,
Submission/Obl/hs304_local_ball_dual_interior_constant/ClosedCoverDegreeOne.lean.
The existing owned degree-zero and connecting comparisons are reused, and
accepted o172/o167 APIs remain imports.
-/
import Submission.Obl.hs304_ball_basis_compact_cohomology.SphereClosedCoverCohomology
import Submission.Obl.hs304_ball_basis_compact_cohomology.DegreeZero

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_ball_basis_compact_cohomology.SphereCalculation

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_semialgebraic_sphere_duality
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance sphereDegreeOneDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance sphereDegreeOneAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) : (derivedPush f).Additive := by
  dsimp [derivedPush]
  infer_instance

/-- The degree-one closed-cover calculation is the cokernel of the ordinary
restriction-difference map, with the actual maps recovered by the natural
degree-zero comparison. -/
def closedCoverFirstCohomologyIso {X Y : TopCat.{0}} [T2Space X]
    (f : X ⟶ Y) (A B : Set X) (hA : IsClosed A) (hB : IsClosed B)
    (hcover : A ∪ B = Set.univ)
    (hzA : IsZero (cohomologySheaf Y
      ((derivedPush (subsetInclusion A ≫ f)).obj (realConstantComplex (TopCat.of A))) 1))
    (hzB : IsZero (cohomologySheaf Y
      ((derivedPush (subsetInclusion B ≫ f)).obj (realConstantComplex (TopCat.of B))) 1)) :
    cokernel ((TopCat.Sheaf.pushforward (ModuleCat ℝ) f).map
      (closedCoverSheafComplex A B).g) ≅
    cohomologySheaf Y ((derivedPush f).obj (realConstantComplex X)) 1 := by
  let P := TopCat.Sheaf.pushforward (ModuleCat ℝ) f
  let J := DerivedCategory.Plus.singleFunctor (RealSheaf X) 0
  let H := DerivedCategory.Plus.homologyFunctor (RealSheaf Y) 0
  let H₁ := DerivedCategory.Plus.homologyFunctor (RealSheaf Y) 1
  let G := J ⋙ derivedPush f ⋙ H
  let G₁ := J ⋙ derivedPush f ⋙ H₁
  let S := closedCoverSheafComplex A B
  let T := derivedClosedCoverTriangle f A B hA hB hcover
  let e : G ≅ P := DegreeZero.derivedSingleZeroCohomologyNatIso P
  have : PreservesBinaryBiproducts G₁ :=
    preservesBinaryBiproducts_of_preservesBinaryProducts G₁
  have hzero : IsZero (H₁.obj T.obj₂) := by
    have ha : IsZero (G₁.obj (subsetCoefficientSheaf A)) :=
      IsZero.of_iso hzA (H₁.mapIso (derivedSubsetDirectIso f A hA))
    have hb : IsZero (G₁.obj (subsetCoefficientSheaf B)) :=
      IsZero.of_iso hzB (H₁.mapIso (derivedSubsetDirectIso f B hB))
    exact IsZero.of_iso ((biprod_isZero_iff _ _).mpr ⟨ha, hb⟩)
      (G₁.mapBiprod (subsetCoefficientSheaf A) (subsetCoefficientSheaf B))
  let c : cokernel (G.map S.g) ≅ cokernel (P.map S.g) :=
    cokernel.mapIso (G.map S.g) (P.map S.g) (e.app S.X₂) (e.app S.X₃)
      (e.hom.naturality S.g)
  exact c.symm ≪≫
    relativeFirstCohomologyCokernelIso T (derivedClosedCoverTriangle_distinguished f A B hA hB hcover)
      hzero ≪≫ H₁.mapIso
        ((derivedPush f).mapIso (J.mapIso (realConstantLCIso X).symm))

end
end Submission.Obl.hs304_ball_basis_compact_cohomology.SphereCalculation
