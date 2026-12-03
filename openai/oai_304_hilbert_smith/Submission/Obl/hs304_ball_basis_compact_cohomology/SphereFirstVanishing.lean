import Submission.Obl.hs304_ball_basis_compact_cohomology.SphereStep
import Submission.Obl.hs304_ball_basis_compact_cohomology.SphereClosedCoverDegreeOne
import Submission.Obl.hs304_ball_basis_compact_cohomology.AcyclicRestriction
import Submission.Obl.hs304_local_sphere_pairing_symmetry.SphereCharts

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology.SphereCalculation

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_semialgebraic_sphere_duality

noncomputable section

local instance sphereFirstDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance sphereFirstPushAdditive {X Y : TopCat.{0}} (q : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat ℝ) q).Additive where
  map_add := by intros; rfl
local instance sphereFirstPointSubsingleton : Subsingleton TestSpace.point.top := by
  constructor
  intro x y
  apply Subtype.ext
  exact (Set.mem_singleton_iff.mp x.property).trans (Set.mem_singleton_iff.mp y.property).symm
local instance sphereFirstBallPreconnected (n : ℕ) :
    PreconnectedSpace (TestSpace.closedBall n).top :=
  isPreconnected_iff_preconnectedSpace.mp (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).isPreconnected
local instance sphereFirstSphereT2 (n : ℕ) : T2Space (TestSpace.sphere n).top := by
  change T2Space ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  infer_instance

/-- Above the circle, the equator is connected, so its ordinary restriction
from a hemisphere is surjective. The actual Mayer-Vietoris cokernel is zero. -/
theorem higherSphere_firstCohomologyIsZero (n : ℕ) :
    IsZero (cohomologySheaf TestSpace.point.top
      ((derivedPush (toPoint (TestSpace.sphere (n + 2)).top)).obj
        (realConstantComplex (TestSpace.sphere (n + 2)).top)) 1) := by
  let X := (TestSpace.sphere (n + 2)).top
  let q := toPoint X
  let P := TopCat.Sheaf.pushforward (ModuleCat ℝ) q
  let A := Cylinder.Hemispheres.upper (n + 2)
  let B := Cylinder.Hemispheres.lower (n + 2)
  let C := A ∩ B
  let eA := Cylinder.Hemispheres.upperHomeomorph (n + 2)
  let eB := Cylinder.Hemispheres.lowerHomeomorph (n + 2)
  let eC : (TestSpace.sphere (n + 1)).top ≃ₜ C :=
    Cylinder.Hemispheres.equatorHomeomorph (n + 2)
  letI : PreconnectedSpace A := eA.surjective.denseRange.preconnectedSpace eA.continuous
  letI := Submission.Obl.hs304_local_sphere_pairing_symmetry.sphere_connectedSpace
    (n + 1) (by omega)
  letI : ConnectedSpace C := eC.connectedSpace_iff.mp inferInstance
  have hC : C.Nonempty := by
    let x := eC (Submission.Obl.hs304_local_sphere_pairing_symmetry.spherePole (n + 1))
    exact ⟨x.val, x.property⟩
  haveI : IsIso (P.map (subsetCoefficientRestriction A C Set.inter_subset_left)) := by
    change IsIso (P.map
      (Submission.Obl.hs304_compact_source_germ_calculus.Poly.subsetCoefficientRestriction
        ℝ X A C Set.inter_subset_left))
    exact Cylinder.ordinarySubsetRestriction_isIso q Set.inter_subset_left hC
  let S := closedCoverSheafComplex A B
  have hfac : P.map (biprod.inl : subsetCoefficientSheaf A ⟶ S.X₂) ≫ P.map S.g =
      P.map (subsetCoefficientRestriction A C Set.inter_subset_left) := by
    rw [← Functor.map_comp]
    congr 1
    simp [S, closedCoverSheafComplex, Preadditive.comp_sub, C]
  haveI : Epi (P.map S.g) := epi_of_epi_fac hfac
  let H := DerivedCategory.Plus.homologyFunctor (RealSheaf TestSpace.point.top) 1
  let ea := derivedConstantHomeomorphIso eA (subsetInclusion A ≫ q)
  let eb := derivedConstantHomeomorphIso eB (subsetInclusion B ≫ q)
  have hA : IsZero (cohomologySheaf TestSpace.point.top
      ((derivedPush (subsetInclusion A ≫ q)).obj (realConstantComplex (TopCat.of A))) 1) :=
    (closedBall_directImage_positiveCohomology (n + 2) 1 (by norm_num)).of_iso (H.mapIso ea).symm
  have hB : IsZero (cohomologySheaf TestSpace.point.top
      ((derivedPush (subsetInclusion B ≫ q)).obj (realConstantComplex (TopCat.of B))) 1) :=
    (closedBall_directImage_positiveCohomology (n + 2) 1 (by norm_num)).of_iso (H.mapIso eb).symm
  let e := closedCoverFirstCohomologyIso q A B
    (Cylinder.Hemispheres.upper_closed (n + 2))
    (Cylinder.Hemispheres.lower_closed (n + 2)) (Cylinder.Hemispheres.cover (n + 2)) hA hB
  exact (isZero_cokernel_of_epi (P.map S.g)).of_iso e.symm

end
end Submission.Obl.hs304_ball_basis_compact_cohomology.SphereCalculation
