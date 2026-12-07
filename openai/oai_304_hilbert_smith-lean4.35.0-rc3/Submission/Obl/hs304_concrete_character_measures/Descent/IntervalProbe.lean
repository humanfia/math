-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/IntervalProbe.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.PostPushNormalization
import Submission.Obl.hs304_ball_dual_constant_envelope.SingleTriangles
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.ClosedEmbeddingExact
import Submission.Obl.hs304_compact_cylinder_neutral.AcyclicScalarUnit

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304CharacterGeometry
open Submission.Obl.hs304_ball_dual_constant_envelope
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance intervalProbeDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance intervalProbeCore (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance intervalProbeT2 (X : TestSpace) : T2Space X.top := testT2 X
local instance intervalProbeBallCompact (n : ℕ) : CompactSpace (TestSpace.closedBall n).top := by
  change CompactSpace ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  infer_instance
local instance intervalProbePointSubsingleton : Subsingleton TestSpace.point.top := by
  change Subsingleton ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
  infer_instance
local instance intervalProbePointNonempty : Nonempty TestSpace.point.top := ⟨⟨0, rfl⟩⟩

/-- Every nonempty open Euclidean chart of positive dimension contains
an actual closed embedded one-ball. -/
theorem exists_closed_oneBall_in_chart {n : ℕ} (hn : 0 < n)
    (U : Opens (EuclideanSpace ℝ (Fin n)))
    (hU : (U : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    ∃ k : C((TestSpace.closedBall 1).top, (TestSpace.euclideanOpen n U).top),
      IsClosedEmbedding k := by
  obtain ⟨x, hx⟩ := hU
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp U.isOpen x hx
  let i : Fin n := ⟨0, hn⟩
  let v : (TestSpace.closedBall 1).top → EuclideanSpace ℝ (Fin n) :=
    fun t => x + EuclideanSpace.single i ((r / 2) * t.val 0)
  have hv (t : (TestSpace.closedBall 1).top) : v t ∈ U := by
    apply hball
    change dist (v t) x < r
    have ht : |t.val 0| ≤ 1 := (PiLp.norm_apply_le t.val 0).trans (by
      simpa only [Metric.mem_closedBall, dist_zero_right] using t.property)
    have hnorm : dist (v t) x = |(r / 2) * t.val 0| := by
      dsimp only [v]
      rw [dist_eq_norm, add_sub_cancel_left, PiLp.norm_single, Real.norm_eq_abs]
    rw [hnorm, abs_mul, abs_of_pos (half_pos hr)]
    nlinarith [abs_nonneg (t.val 0)]
  let k : C((TestSpace.closedBall 1).top, (TestSpace.euclideanOpen n U).top) :=
    ⟨fun t => ⟨v t, hv t⟩, by
      apply Continuous.subtype_mk
      dsimp only [v]
      have hfun : (fun t : (TestSpace.closedBall 1).top =>
          x + EuclideanSpace.single i ((r / 2) * t.val 0)) =
          (fun t => WithLp.toLp 2 (fun z : Fin n =>
            x z + if z = i then (r / 2) * t.val 0 else 0)) := by
        funext t
        ext z
        simp [PiLp.single_apply]
      rw [hfun]
      apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
      apply continuous_pi
      intro z
      split_ifs <;> fun_prop⟩
  refine ⟨k, k.continuous.isClosedEmbedding ?_⟩
  intro a b hab
  have h := congrArg (fun z : (TestSpace.euclideanOpen n U).top => z.val i) hab
  change (x + EuclideanSpace.single i ((r / 2) * a.val 0)) i =
    (x + EuclideanSpace.single i ((r / 2) * b.val 0)) i at h
  simp only [PiLp.add_apply, PiLp.single_apply, ite_true] at h
  have hab0 : a.val 0 = b.val 0 := by nlinarith [half_pos hr]
  apply Subtype.ext
  ext z
  have hz : z = 0 := Subsingleton.elim _ _
  simpa only [hz] using hab0

/-- The point push of the ball constant is the pinned point object. -/
def nativeBallPointConstantIso {j : ℕ} (T : Geometry j) (n : ℕ) :
    (T.push (TestSpace.closedBall n) TestSpace.point
      (ContinuousMap.const _ ⟨0, rfl⟩)).functor.obj (T.ballObject n) ≅ T.pointObject := by
  let f : C((TestSpace.closedBall n).top, TestSpace.point.top) := ContinuousMap.const _ ⟨0, rfl⟩
  letI := Submission.Obl.hs304_compact_cylinder_neutral.ball_canonicalConstantPush_isIso n
    (TopCat.ofHom f)
  exact (testInclusion TestSpace.point.top).preimageIso
    ((T.underlyingPush (TestSpace.closedBall n) TestSpace.point f).app (T.ballObject n) ≪≫
      (derivedPush (TopCat.ofHom f)).mapIso (T.ballObjectIso n) ≪≫
      (asIso (canonicalConstantPush (TopCat.ofHom f))).symm ≪≫ T.pointObjectIso.symm)

/-- The actual point image of the dual one-ball is a nonzero single in
degree d, although that one-ball object itself is pure in degree d-1. -/
def dualOneBallPointIso {j : ℕ} (T : Geometry j) :
    (derivedPush (TopCat.ofHom (ContinuousMap.const (TestSpace.closedBall 1).top
      (⟨0, rfl⟩ : TestSpace.point.top)))).obj
        ((T.duality (TestSpace.closedBall 1)).obj (T.ballObject 1)).obj ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf TestSpace.point.top) (2 * j + 3)).obj
        (realConstant TestSpace.point.top) := by
  let f : C((TestSpace.closedBall 1).top, TestSpace.point.top) := ContinuousMap.const _ ⟨0, rfl⟩
  let P := T.push (TestSpace.closedBall 1) TestSpace.point f
  let D := T.duality TestSpace.point
  let e := nativeBallPointConstantIso T 1
  exact ((T.underlyingPush (TestSpace.closedBall 1) TestSpace.point f).app
      ((T.duality (TestSpace.closedBall 1)).obj (T.ballObject 1))).symm ≪≫
    (testInclusion TestSpace.point.top).mapIso
      (P.compare (T.ballObject 1) ≪≫ D.functor.mapIso e.symm.op ≪≫ T.pointDual) ≪≫
    ((testInclusion TestSpace.point.top).commShiftIso (-(2 * j + 3 : ℤ))).app T.pointObject ≪≫
    (shiftFunctor _ (-(2 * j + 3 : ℤ))).mapIso T.pointObjectIso ≪≫
    Submission.Obl.hs304_local_dual_stalk_costalk_zero.shiftedConstantSingleIso _ (2 * j + 3)

/-- Closed embedding into a chart keeps the dual one-ball pure in its
pinned degree. -/
theorem pushedDualOneBall_iso_single {j : ℕ} (T : Geometry j) (X : TestSpace)
    (k : C((TestSpace.closedBall 1).top, X.top)) (hk : IsClosedEmbedding k) :
    ∃ V : RealSheaf X.top, Nonempty
      (((T.push (TestSpace.closedBall 1) X k).functor.obj
        ((T.duality (TestSpace.closedBall 1)).obj (T.ballObject 1))).obj ≅
          (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) ((2 * j + 3 : ℤ) - 1)).obj V) := by
  let B := (T.duality (TestSpace.closedBall 1)).obj (T.ballObject 1)
  let F := TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (TopCat.ofHom k)
  letI : F.Additive := ⟨by intros; rfl⟩
  letI : F.PreservesHomology :=
    Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.closedEmbeddingPushforward_exact
      (TopCat.ofHom k) hk
  obtain ⟨e⟩ := plus_iso_single_of_homology B.obj ((2 * j + 3 : ℤ) - 1)
    (T.ballOtherCohomology 1)
  refine ⟨F.obj ((DerivedCategory.Plus.homologyFunctor _ ((2 * j + 3 : ℤ) - 1)).obj B.obj), ⟨?_⟩⟩
  exact (T.underlyingPush (TestSpace.closedBall 1) X k).app B ≪≫
    F.rightDerivedFunctorPlus.mapIso e ≪≫
    exactDerivedSingleIso F ((2 * j + 3 : ℤ) - 1) _

end
end Submission.hs304_concrete_character_measures.Descent
