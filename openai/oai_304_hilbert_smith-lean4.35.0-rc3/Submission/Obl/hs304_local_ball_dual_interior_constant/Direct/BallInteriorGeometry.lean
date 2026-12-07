-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/BallInteriorGeometry.lean. Original source credits are retained below.
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.LineAtlas
import Submission.Obl.hs304_verdier_sphere_line.ConstantSheaf
import Mathlib.Topology.Sheaves.Over
import Mathlib.Analysis.Convex.Contractible

/-! The actual ball interior and its preconnected Euclidean chart basis. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open Submission.Lib.HS304SheafWitt

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct

noncomputable section

def ballInteriorHomeomorph (n : ℕ) :
    (ballInteriorOpen n) ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, Metric.ball_subset_closedBall x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

def ballInteriorTest (n : ℕ) : TestSpace where
  top := TopCat.of (ballInteriorOpen n)
  euclidean := ⟨n, Metric.ball 0 1, Metric.isOpen_ball.isLocallyClosed,
    ⟨ballInteriorHomeomorph n⟩⟩

def ballInteriorSiteInclusion (n : ℕ) :
    C((ballInteriorTest n).top, (TestSpace.closedBall n).top) :=
  ⟨Subtype.val, continuous_subtype_val⟩

theorem ballInteriorSiteInclusion_open (n : ℕ) : IsOpenEmbedding (ballInteriorSiteInclusion n) :=
  (ballInteriorOpen n).isOpenEmbedding'

def ballInteriorCoordinate (n : ℕ) :
    C((ballInteriorTest n).top, EuclideanSpace ℝ (Fin n)) :=
  ⟨fun x => x.val.val, continuous_subtype_val.comp continuous_subtype_val⟩

theorem ballInteriorCoordinate_open (n : ℕ) : IsOpenEmbedding (ballInteriorCoordinate n) :=
  Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp (ballInteriorHomeomorph n).isOpenEmbedding

theorem ballInterior_contractible (n : ℕ) : ContractibleSpace (ballInteriorTest n).top := by
  letI : ContractibleSpace (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 1).contractibleSpace
      ⟨0, Metric.mem_ball_self zero_lt_one⟩
  exact (ballInteriorHomeomorph n).contractibleSpace

theorem ballInterior_locallyPathConnected (n : ℕ) :
    LocallyPathConnectedSpace (ballInteriorTest n).top :=
  (ballInteriorCoordinate_open n).locallyPathConnectedSpace

/-- The chart basis is indexed by actual open Euclidean test spaces. -/
theorem euclidean_chart_basis {X : TopCat.{0}} {n : ℕ}
    (a : C(X, EuclideanSpace ℝ (Fin n))) (ha : IsOpenEmbedding a)
    (x : X) (N : Opens X) (hx : x ∈ N) :
    ∃ (U : Opens (EuclideanSpace ℝ (Fin n))) (i : TopCat.of U ⟶ X) (hi : IsOpenEmbedding i),
      PreconnectedSpace U ∧ x ∈ hi.functor.obj ⊤ ∧ hi.functor.obj ⊤ ≤ N := by
  classical
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (ha.isOpenMap N N.isOpen)
    (a x) ⟨x, hx, rfl⟩
  let U : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Metric.ball (a x) r, Metric.isOpen_ball⟩
  let e := ha.toIsEmbedding.toHomeomorph
  let b : C(U, Set.range a) :=
    ⟨fun y => ⟨y.val, Set.image_subset_range a N (hsub y.property)⟩,
      continuous_subtype_val.subtype_mk _⟩
  let i : TopCat.of U ⟶ X := TopCat.ofHom
    ⟨fun y => e.symm (b y), e.symm.continuous.comp b.continuous⟩
  have hai (y : U) : a (i y) = y.val := by
    exact congrArg Subtype.val (e.apply_symm_apply (b y))
  have hi : IsOpenEmbedding i := by
    apply ha.of_comp i
    have heq : (a : X → EuclideanSpace ℝ (Fin n)) ∘ i = Subtype.val := funext hai
    rw [heq]
    exact U.isOpenEmbedding'
  letI : ContractibleSpace U :=
    (convex_ball (a x) r).contractibleSpace ⟨a x, Metric.mem_ball_self hr⟩
  refine ⟨U, i, hi, inferInstance, ?_, ?_⟩
  · let y : U := ⟨a x, Metric.mem_ball_self hr⟩
    exact ⟨y, Set.mem_univ y, ha.injective (hai y)⟩
  · rintro z ⟨y, _, rfl⟩
    obtain ⟨w, hw, heq⟩ := hsub y.property
    have he : i y = w := ha.injective ((hai y).trans heq.symm)
    exact he ▸ hw

/-- The ordinary restriction of the literal constant sheaf is constant. -/
def naiveConstantRestrictionIso {X Y : TopCat.{0}} (i : Y ⟶ X) (hi : IsOpenEmbedding i) :
    (hi.sheafPullback (ModuleCat.{0} ℝ)).obj (realConstant X) ≅ realConstant Y :=
  (hi.sheafPullback (ModuleCat.{0} ℝ)).mapIso
      (Submission.Obl.hs304_verdier_sphere_line.realConstantIsoLC X) ≪≫
    Submission.Obl.hs304_verdier_sphere_line.pullbackLC hi ≪≫
    (Submission.Obl.hs304_verdier_sphere_line.realConstantIsoLC Y).symm

/-- An isomorphism on the actual open subspace induces one on the exact
over-site used in the frozen target. -/
def restrictionOverIso {X : TopCat.{0}} (U : Opens X) {F G : RealSheaf X}
    (e : U.sheafRestrict.obj F ≅ U.sheafRestrict.obj G) :
    (Over.forget U).op ⋙ F.obj ≅ (Over.forget U).op ⋙ G.obj :=
  (sheafToPresheaf _ _).mapIso
    ((U.sheafRestrictSheafEquivOver.app F).symm ≪≫
      U.sheafEquivOver.inverse.mapIso e ≪≫ U.sheafRestrictSheafEquivOver.app G)

def onBallInteriorIsoOfRestriction (n : ℕ) (F : RealSheaf (TestSpace.closedBall n).top)
    (e : ((ballInteriorSiteInclusion_open n).sheafPullback (ModuleCat.{0} ℝ)).obj F ≅
      realConstant (ballInteriorTest n).top) :
    onBallInterior n F ≅ onBallInterior n (realConstant (TestSpace.closedBall n).top) :=
  restrictionOverIso (ballInteriorOpen n)
    (e ≪≫ (naiveConstantRestrictionIso (TopCat.ofHom (ballInteriorSiteInclusion n))
      (ballInteriorSiteInclusion_open n)).symm)

end

end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct
