import Submission.Obl.hs304_ball_basis_test_objects.FreeOpen
import Submission.Obl.hs304_verdier_core_stability.RelativeBall
import Submission.Obl.hs304_verdier_core_stability.ClosedSheaves
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.PointStalks
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.PushforwardSupport
import Submission.Lib.HS304DerivedSheaves.ExactDerived

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_ball_basis_test_objects

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CompactSourceFunctors
open Submission.Obl.hs304_verdier_core_stability

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X
local instance (X : TopCat.{0}) : (testObjects X).IsClosedUnderIsomorphisms := by
  dsimp [testObjects]
  infer_instance
local instance {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).Additive where
  map_add := by intros; rfl

variable {X Y : TopCat.{0}}

/-- Stalkwise invertibility over an open gives an isomorphism on its whole over-site. -/
def onOpenIsoOfStalkIso {F G : RealSheaf X} (a : F ⟶ G) (U : Opens X)
    (ha : ∀ x ∈ U, IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x).map a.hom)) :
    (Over.forget U).op ⋙ F.obj ≅ (Over.forget U).op ⋙ G.obj := by
  let a' := Functor.whiskerLeft (Over.forget U).op a.hom
  haveI : ∀ W, IsIso (a'.app W) := fun W => by
    letI : ∀ x : W.unop.left,
        IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x.val).map a.hom) :=
      fun x => ha x.val (W.unop.hom.le x.property)
    exact TopCat.Presheaf.app_isIso_of_stalkFunctor_map_iso a W.unop.left
  haveI : IsIso a' := NatIso.isIso_of_isIso_app _
  exact asIso a'

/-- A sheaf supported on a closed embedded subspace is reconstructed by the
actual inverse-image/direct-image adjunction unit. -/
lemma supportedClosedUnit_isIso (f : X ⟶ Y) (hf : IsClosedEmbedding f)
    (F : RealSheaf Y)
    (hF : ∀ y, y ∉ Set.range f → IsZero (sheafStalk Y F y)) :
    IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℝ) f).unit.app F) := by
  let P := (TopCat.Sheaf.pullback (ModuleCat.{0} ℝ) f).obj F
  let a := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℝ) f).unit.app F
  haveI : ∀ y, IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) y).map a.hom) :=
    fun y => by
      by_cases hy : y ∈ Set.range f
      · obtain ⟨x, rfl⟩ := hy
        exact Submission.Obl.hs304_open_core_image_duality.AmbientSupport.sheafPullback_unit_stalk_isIso_of_isInducing
          f hf.isEmbedding.isInducing F x
      · exact (hF y hy).isIso
          (Submission.Obl.hs304_open_core_image_duality.AmbientSupport.pushforward_stalk_isZero_of_not_mem_range
            f hf.isClosed_range P y hy) _
  exact TopCat.Presheaf.isIso_of_stalkFunctor_map_iso a

/-- Compact-source membership transfers from an embedded relative ball to a
sheaf with the same closed support in the ambient space. -/
lemma testOfBallPullback (n : ℕ) (f : (TestSpace.closedBall n).top ⟶ Y)
    (hf : IsClosedEmbedding f) (F : RealSheaf Y)
    (hF : ∀ y, y ∉ Set.range f → IsZero (sheafStalk Y F y))
    (hi : Nonempty (onBallInterior n
      ((TopCat.Sheaf.pullback (ModuleCat.{0} ℝ) f).obj F) ≅
        onBallInterior n (realConstant (TestSpace.closedBall n).top)))
    (hb : ∀ x : (TestSpace.closedBall n).top,
      x.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      IsZero (sheafStalk _ ((TopCat.Sheaf.pullback (ModuleCat.{0} ℝ) f).obj F) x)) :
    testObjects Y ((DerivedCategory.Plus.singleFunctor (RealSheaf Y) 0).obj F) := by
  letI : T2Space (TestSpace.closedBall n).top := by
    change T2Space ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    infer_instance
  let P := (TopCat.Sheaf.pullback (ModuleCat.{0} ℝ) f).obj F
  have hP : testObjects _ ((DerivedCategory.Plus.singleFunctor (RealSheaf _) 0).obj P) :=
    relative_ball_test n P hi hb
  haveI := supportedClosedUnit_isIso f hf F hF
  haveI := Submission.Obl.hs304_ball_dual_constant_envelope.closed_injective_pushforward_exact
    f hf.isClosedMap hf.injective
  apply (testObjects Y).prop_of_iso
    ((DerivedCategory.Plus.singleFunctor (RealSheaf Y) 0).mapIso
      (asIso ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℝ) f).unit.app F)).symm)
  apply (testObjects Y).prop_of_iso
    (Submission.Lib.HS304DerivedSheaves.exactDerivedSingleIso
      (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f) 0 P)
  exact derivedPush_testObjects f _ hP

/-- A free-on-open sheaf is a test object if its open has a closed unit-ball
model whose interior maps precisely to that open. -/
theorem freeOpenSheaf_test_of_ball (n : ℕ) (U : Opens Y)
    (f : (TestSpace.closedBall n).top ⟶ Y) (hf : IsClosedEmbedding f)
    (hU : (U : Set Y) ⊆ Set.range f)
    (hinterior : ∀ x : (TestSpace.closedBall n).top,
      f x ∈ U ↔ x ∈ ballInteriorOpen n) :
    testObjects Y ((DerivedCategory.Plus.singleFunctor (RealSheaf Y) 0).obj
      (freeOpenSheaf U)) := by
  let pb := TopCat.Sheaf.pullback (ModuleCat.{0} ℝ) f
  let a : pb.obj (freeOpenSheaf U) ⟶ realConstant (TestSpace.closedBall n).top :=
    pb.map (freeOpenToConstant U) ≫ (constantPullbackIso f).hom
  apply testOfBallPullback n f hf (freeOpenSheaf U)
  · intro y hy
    exact freeOpenSheaf_stalk_zero U y (fun h => hy (hU h))
  · refine ⟨onOpenIsoOfStalkIso a (ballInteriorOpen n) ?_⟩
    intro x hx
    haveI := freeOpenToConstant_stalk_isIso U (f x) ((hinterior x).mpr hx)
    have he := Submission.Obl.hs304_open_core_image_duality.AmbientSupport.sheafPullbackStalkNatIso
      (K := ℝ) f x
    haveI : IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x).map
        (pb.map (freeOpenToConstant U)).hom) :=
      (NatIso.isIso_map_iff he (freeOpenToConstant U)).mp
        (freeOpenToConstant_stalk_isIso U (f x) ((hinterior x).mpr hx))
    change IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x).map
      ((pb.map (freeOpenToConstant U)).hom ≫ (constantPullbackIso f).hom.hom))
    rw [Functor.map_comp]
    infer_instance
  · intro x hx
    have hxnot : f x ∉ U := by
      intro hxU
      have hi := (hinterior x).mp hxU
      change x.val ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 at hi
      exact (ne_of_lt (Metric.mem_ball.mp hi)) (Metric.mem_sphere.mp hx)
    exact (freeOpenSheaf_stalk_zero U (f x) hxnot).of_iso
      ((Submission.Obl.hs304_open_core_image_duality.AmbientSupport.sheafPullbackStalkNatIso
        (K := ℝ) f x).app (freeOpenSheaf U)).symm

end

end Submission.Obl.hs304_ball_basis_test_objects
