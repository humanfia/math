import Submission.Obl.hs304_ball_basis_compact_cohomology.Reduction
import Submission.Obl.hs304_ball_basis_compact_cohomology.RelativeCohomology
import Submission.Lib.HS304DerivedSheaves.SheafComposition

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_semialgebraic_sphere_duality

noncomputable section

local instance interiorCalculationDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance interiorCalculationPushAdditive {X Y : TopCat.{0}} (q : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat ℝ) q).Additive where
  map_add := by intros; rfl
local instance interiorCalculationCommShift {X Y : TopCat.{0}} (q : X ⟶ Y) : (derivedPush q).CommShift ℤ := by
  dsimp [derivedPush]
  infer_instance
local instance interiorCalculationTriangulated {X Y : TopCat.{0}} (q : X ⟶ Y) : (derivedPush q).IsTriangulated := by
  dsimp [derivedPush]
  infer_instance
local instance interiorCalculationBallT2 (n : ℕ) : T2Space (TestSpace.closedBall n).top := by
  change T2Space ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  infer_instance

/-- The actual derived relative triangle of the whole literal ball interior. -/
def compactInteriorTriangle (n : ℕ) : Triangle (Ambient TestSpace.point.top) :=
  (derivedPush (toPoint (TestSpace.closedBall n).top)).mapTriangle.obj
    (singleTrianglePlus
      (freeOpenShortComplex_shortExact (TestSpace.closedBall n).top (ballInteriorOpen n)))

theorem compactInteriorTriangle_distinguished (n : ℕ) :
    compactInteriorTriangle n ∈ distTriang _ :=
  (derivedPush (toPoint (TestSpace.closedBall n).top)).map_distinguished _
    (singleTrianglePlus_distinguished
      (freeOpenShortComplex_shortExact (TestSpace.closedBall n).top (ballInteriorOpen n)))

/-- Its middle term is the actual direct image of the constant ball complex. -/
def compactInteriorTriangleBallIso (n : ℕ) :
    (compactInteriorTriangle n).obj₂ ≅
      (derivedPush (toPoint (TestSpace.closedBall n).top)).obj
        (realConstantComplex (TestSpace.closedBall n).top) :=
  (derivedPush (toPoint (TestSpace.closedBall n).top)).mapIso
    ((DerivedCategory.Plus.singleFunctor (RealSheaf (TestSpace.closedBall n).top) 0).mapIso
      (realConstantLCIso (TestSpace.closedBall n).top).symm)

/-- The closed complement occurring in the relative coefficient sequence. -/
abbrev interiorBoundaryTop (n : ℕ) : TopCat.{0} :=
  TopCat.of ↥((ballInteriorOpen n : Set (TestSpace.closedBall n).top)ᶜ)

/-- Its last term is the actual derived direct image of the boundary constants,
with the intermediate closed direct image removed. -/
def compactInteriorTriangleBoundaryIso (n : ℕ) :
    (compactInteriorTriangle n).obj₃ ≅
      (derivedPush (toPoint (interiorBoundaryTop n))).obj
        (realConstantComplex (interiorBoundaryTop n)) := by
  let A : Set (TestSpace.closedBall n).top := (ballInteriorOpen n : Set _)ᶜ
  let i : TopCat.of A ⟶ (TestSpace.closedBall n).top :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let a := toPoint (TestSpace.closedBall n).top
  have ha : i ≫ a = toPoint (interiorBoundaryTop n) := rfl
  exact (derivedPush a).mapIso
      (closedSubsetConstantIso A (ballInteriorOpen n).isOpen.isClosed_compl).symm ≪≫
    (Submission.Lib.HS304DerivedSheaves.derivedPushforwardCompIso (R := ℝ) i a).symm.app _ ≪≫
    eqToIso (by rw [ha]; rfl)

/-- The sphere cohomology data yield the exact requested full-interior value
in dimensions at least two. All maps in the hypotheses are the canonical
maps of its relative sequence. -/
def compactInteriorValueIsoOfBoundary (n : ℕ) (hn : 1 < n)
    (hball : ∀ r : ℤ, r ≠ 0 → IsZero (cohomologySheaf TestSpace.point.top
      ((derivedPush (toPoint (TestSpace.closedBall n).top)).obj
        (realConstantComplex (TestSpace.closedBall n).top)) r))
    (hboundary : ∀ r : ℤ, r ≠ 0 → r ≠ (n : ℤ) - 1 →
      IsZero (cohomologySheaf TestSpace.point.top
        ((derivedPush (toPoint (interiorBoundaryTop n))).obj
          (realConstantComplex (interiorBoundaryTop n))) r))
    (hlow : IsIso ((DerivedCategory.Plus.homologyFunctor (RealSheaf TestSpace.point.top) 0).map
      (compactInteriorTriangle n).mor₂))
    (htop : cohomologySheaf TestSpace.point.top
      ((derivedPush (toPoint (interiorBoundaryTop n))).obj
        (realConstantComplex (interiorBoundaryTop n))) ((n : ℤ) - 1) ≅
          realConstant TestSpace.point.top) :
    compactInteriorValue n ≅ compactValue n := by
  apply relativeIsoSingleOfSphere (compactInteriorTriangle n)
    (compactInteriorTriangle_distinguished n) (n : ℤ) (by exact_mod_cast hn)
    (realConstant TestSpace.point.top)
  · intro r hr
    exact (hball r hr).of_iso
      ((DerivedCategory.Plus.homologyFunctor (RealSheaf TestSpace.point.top) r).mapIso
        (compactInteriorTriangleBallIso n))
  · intro r hr hnr
    exact (hboundary r hr hnr).of_iso
      ((DerivedCategory.Plus.homologyFunctor (RealSheaf TestSpace.point.top) r).mapIso
        (compactInteriorTriangleBoundaryIso n))
  · exact hlow
  · exact (DerivedCategory.Plus.homologyFunctor (RealSheaf TestSpace.point.top)
      ((n : ℤ) - 1)).mapIso (compactInteriorTriangleBoundaryIso n) ≪≫ htop

/-- The one-dimensional full-interior value is determined by the cokernel of
restriction to its zero-dimensional boundary. -/
def compactInteriorValueOneIsoOfBoundary
    (hball : ∀ r : ℤ, r ≠ 0 → IsZero (cohomologySheaf TestSpace.point.top
      ((derivedPush (toPoint (TestSpace.closedBall 1).top)).obj
        (realConstantComplex (TestSpace.closedBall 1).top)) r))
    (hboundary : ∀ r : ℤ, r ≠ 0 →
      IsZero (cohomologySheaf TestSpace.point.top
        ((derivedPush (toPoint (interiorBoundaryTop 1))).obj
          (realConstantComplex (interiorBoundaryTop 1))) r))
    (hlow : Mono ((DerivedCategory.Plus.homologyFunctor (RealSheaf TestSpace.point.top) 0).map
      (compactInteriorTriangle 1).mor₂))
    (hcoker : cokernel
      ((DerivedCategory.Plus.homologyFunctor (RealSheaf TestSpace.point.top) 0).map
        (compactInteriorTriangle 1).mor₂) ≅ realConstant TestSpace.point.top) :
    compactInteriorValue 1 ≅ compactValue 1 := by
  apply relativeIsoSingleOfZeroDimensionalBoundary (compactInteriorTriangle 1)
    (compactInteriorTriangle_distinguished 1) (realConstant TestSpace.point.top)
  · intro r hr
    exact (hball r hr).of_iso
      ((DerivedCategory.Plus.homologyFunctor (RealSheaf TestSpace.point.top) r).mapIso
        (compactInteriorTriangleBallIso 1))
  · intro r hr
    exact (hboundary r hr).of_iso
      ((DerivedCategory.Plus.homologyFunctor (RealSheaf TestSpace.point.top) r).mapIso
        (compactInteriorTriangleBoundaryIso 1))
  · exact hlow
  · exact hcoker

end
end Submission.Obl.hs304_ball_basis_compact_cohomology
