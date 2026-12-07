import Submission.Obl.hs304_ball_basis_compact_cohomology.InteriorCalculation
import Submission.Obl.hs304_ball_basis_compact_cohomology.DegreeZero
import Submission.Obl.hs304_ball_basis_compact_cohomology.PointSections
import Submission.Obl.hs304_semialgebraic_sphere_duality.BallSimplexModel
import Submission.Obl.hs304_local_sphere_pairing_symmetry.SphereCharts

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_semialgebraic_sphere_duality

noncomputable section

local instance interiorDegreeZeroDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance interiorDegreeZeroPushAdditive {X Y : TopCat.{0}} (q : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat ℝ) q).Additive where
  map_add := by intros; rfl
local instance interiorDegreeZeroPointSubsingleton : Subsingleton TestSpace.point.top := by
  constructor
  intro x y
  apply Subtype.ext
  exact (Set.mem_singleton_iff.mp x.property).trans (Set.mem_singleton_iff.mp y.property).symm
local instance interiorDegreeZeroBallNonempty (n : ℕ) : Nonempty (TestSpace.closedBall n).top :=
  ⟨⟨0, by simp⟩⟩
local instance interiorDegreeZeroBallPreconnected (n : ℕ) : PreconnectedSpace (TestSpace.closedBall n).top :=
  isPreconnected_iff_preconnectedSpace.mp (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).isPreconnected

/-- The accepted literal sphere/boundary identification, with the closed
complement used by the canonical relative sequence as its target. -/
def interiorBoundarySphereHomeomorph (n : ℕ) :
    (TestSpace.sphere n).top ≃ₜ interiorBoundaryTop (n + 1) :=
  (sphereBallBoundaryHomeomorph (n + 1)).trans
    (Homeomorph.setCongr (ballInterior_compl (n + 1)).symm)

theorem interiorBoundary_nonempty (n : ℕ) :
    ((ballInteriorOpen (n + 1) : Set (TestSpace.closedBall (n + 1)).top)ᶜ).Nonempty := by
  let x := interiorBoundarySphereHomeomorph n
    (Submission.Obl.hs304_local_sphere_pairing_symmetry.spherePole n)
  exact ⟨x.val, x.property⟩

/-- In ball dimension at least two the closed boundary is connected. -/
theorem interiorBoundary_connectedSpace (n : ℕ) :
    ConnectedSpace (interiorBoundaryTop (n + 2)) := by
  letI := Submission.Obl.hs304_local_sphere_pairing_symmetry.sphere_connectedSpace
    (n + 1) (by omega)
  exact (interiorBoundarySphereHomeomorph (n + 1)).connectedSpace_iff.mp inferInstance

/-- The actual relative degree-zero restriction is a monomorphism for every
positive-dimensional ball. -/
theorem compactInteriorDegreeZero_mono (n : ℕ) :
    Mono ((DerivedCategory.Plus.homologyFunctor (RealSheaf TestSpace.point.top) 0).map
      (compactInteriorTriangle (n + 1)).mor₂) := by
  let X := (TestSpace.closedBall (n + 1)).top
  let q := toPoint X
  let P := TopCat.Sheaf.pushforward (ModuleCat ℝ) q
  let S := freeOpenShortComplex X (ballInteriorOpen (n + 1))
  let G := DerivedCategory.Plus.singleFunctor (RealSheaf X) 0 ⋙ derivedPush q ⋙
    DerivedCategory.Plus.homologyFunctor (RealSheaf TestSpace.point.top) 0
  let e : G ≅ P := DegreeZero.derivedSingleZeroCohomologyNatIso P
  haveI : Mono (P.map S.g) := pointRestriction_mono q _ (interiorBoundary_nonempty n)
  haveI : Mono (e.hom.app S.X₂) :=
    (show SplitMono (e.hom.app S.X₂) from
      ⟨e.inv.app S.X₂, e.hom_inv_id_app S.X₂⟩).mono
  haveI : Mono (e.inv.app S.X₃) :=
    (show SplitMono (e.inv.app S.X₃) from
      ⟨e.hom.app S.X₃, e.inv_hom_id_app S.X₃⟩).mono
  have hleft : Mono (e.hom.app S.X₂ ≫ P.map S.g) := mono_comp _ _
  letI := hleft
  have hright : Mono ((e.hom.app S.X₂ ≫ P.map S.g) ≫ e.inv.app S.X₃) := mono_comp _ _
  change Mono (G.map S.g)
  rw [← NatIso.naturality_2 e S.g, ← Category.assoc]
  exact hright

/-- Connectedness makes the actual degree-zero boundary restriction an
isomorphism in every ball dimension at least two. -/
theorem compactInteriorDegreeZero_isIso (n : ℕ) :
    IsIso ((DerivedCategory.Plus.homologyFunctor (RealSheaf TestSpace.point.top) 0).map
      (compactInteriorTriangle (n + 2)).mor₂) := by
  letI := interiorBoundary_connectedSpace n
  let X := (TestSpace.closedBall (n + 2)).top
  let q := toPoint X
  let P := TopCat.Sheaf.pushforward (ModuleCat ℝ) q
  let S := freeOpenShortComplex X (ballInteriorOpen (n + 2))
  let G := DerivedCategory.Plus.singleFunctor (RealSheaf X) 0 ⋙ derivedPush q ⋙
    DerivedCategory.Plus.homologyFunctor (RealSheaf TestSpace.point.top) 0
  let e : G ≅ P := DegreeZero.derivedSingleZeroCohomologyNatIso P
  haveI : IsIso (P.map S.g) := pointRestriction_isIso q _ (interiorBoundary_nonempty (n + 1))
  change IsIso (G.map S.g)
  rw [← NatIso.naturality_2 e S.g]
  infer_instance

/-- The remaining degree-one quotient is the cokernel of ordinary locally
constant restriction; the natural degree-zero comparison fixes this map. -/
def compactInteriorDegreeZeroCokernelIso (n : ℕ) :
    cokernel ((DerivedCategory.Plus.homologyFunctor (RealSheaf TestSpace.point.top) 0).map
      (compactInteriorTriangle n).mor₂) ≅
    cokernel ((TopCat.Sheaf.pushforward (ModuleCat ℝ) (toPoint (TestSpace.closedBall n).top)).map
      (ambientCoefficientRestriction ((ballInteriorOpen n : Set (TestSpace.closedBall n).top)ᶜ))) := by
  let X := (TestSpace.closedBall n).top
  let q := toPoint X
  let P := TopCat.Sheaf.pushforward (ModuleCat ℝ) q
  let S := freeOpenShortComplex X (ballInteriorOpen n)
  let G := DerivedCategory.Plus.singleFunctor (RealSheaf X) 0 ⋙ derivedPush q ⋙
    DerivedCategory.Plus.homologyFunctor (RealSheaf TestSpace.point.top) 0
  let e : G ≅ P := DegreeZero.derivedSingleZeroCohomologyNatIso P
  exact cokernel.mapIso (G.map S.g) (P.map S.g) (e.app S.X₂) (e.app S.X₃)
    (e.hom.naturality S.g)


/-- The one-dimensional quotient uses precisely the reduced ordinary
coefficient quotient of the standard zero-sphere. -/
def compactInteriorOneReducedCokernelIso :
    cokernel ((DerivedCategory.Plus.homologyFunctor (RealSheaf TestSpace.point.top) 0).map
      (compactInteriorTriangle 1).mor₂) ≅
    cokernel (locallyConstantDirectUnit (toPoint (TestSpace.sphere 0).top)) := by
  let A : Set (TestSpace.closedBall 1).top := (ballInteriorOpen 1 : Set _)ᶜ
  let e := locallyConstantPushIsoOfHomeomorph (interiorBoundarySphereHomeomorph 0)
    (toPoint (TestSpace.sphere 0).top) (toPoint (interiorBoundaryTop 1)) (fun _ => rfl)
  let c : cokernel (locallyConstantDirectUnit (toPoint (interiorBoundaryTop 1))) ≅
      cokernel (locallyConstantDirectUnit (toPoint (TestSpace.sphere 0).top)) :=
    cokernel.mapIso _ _ (Iso.refl _) e.symm (by
      apply CategoryTheory.Sheaf.hom_ext
      apply NatTrans.ext
      funext U
      ext f x
      rfl)
  exact compactInteriorDegreeZeroCokernelIso 1 ≪≫
    pointRestrictionCokernelIso (toPoint (TestSpace.closedBall 1).top) A ≪≫ c

/-- The literal zero-dimensional interior is the entire point ball. -/
theorem ballInteriorOpen_zero_eq_top : ballInteriorOpen 0 = ⊤ := by
  apply top_unique
  intro x hx
  change dist x.val 0 < 1
  rw [Subsingleton.elim x.val 0, dist_self]
  norm_num

/-- The exact full-interior value in dimension zero. -/
def compactInteriorZeroIso : compactInteriorValue 0 ≅ compactValue 0 := by
  let a := toPoint (TestSpace.closedBall 0).top
  let s := DerivedCategory.Plus.singleFunctor (RealSheaf (TestSpace.closedBall 0).top) 0
  let f : (freeOpenSheaf (TestSpace.closedBall 0).top).obj (ballInteriorOpen 0) ≅
      realConstant (TestSpace.closedBall 0).top :=
    (freeOpenSheaf _).mapIso (eqToIso ballInteriorOpen_zero_eq_top) ≪≫ freeOpenTopIso _
  let p := Submission.Lib.HS304TestTopology.canonicalConstantDerivedPush ℝ
    (ModuleCat.of ℝ ℝ) zeroBallPointIso.hom
  haveI : IsIso p :=
    Submission.Lib.HS304TestTopology.canonicalConstantDerivedPush_isIso_of_iso ℝ
      (ModuleCat.of ℝ ℝ) zeroBallPointIso
  exact (derivedPush a).mapIso (s.mapIso f) ≪≫ (asIso p).symm ≪≫
    (shiftFunctorZero (Ambient TestSpace.point.top) ℤ).symm.app _

end
end Submission.Obl.hs304_ball_basis_compact_cohomology
