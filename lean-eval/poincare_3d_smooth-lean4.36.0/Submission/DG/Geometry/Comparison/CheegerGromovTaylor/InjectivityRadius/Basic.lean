-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/Path/Homotopy.lean, DifferentialGeometry/Geometry/Comparison/CheegerGromovTaylor/Paths/HomotopyLift.lean, DifferentialGeometry/Geometry/Exponential/NormalCoordinates/LoopTransport.lean, DifferentialGeometry/Geometry/Comparison/CheegerGromovTaylor/Fiber/Iteration.lean, DifferentialGeometry/Geometry/Comparison/CheegerGromovTaylor/InjectivityRadius/Basic.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Homotopy.Path
import Submission.DG.Geometry.Metric.Path.Length
import Mathlib.Topology.Homotopy.Lifting
import Submission.DG.Geometry.Exponential.PathLifting
import Submission.DG.Geometry.Comparison.CheegerGromovTaylor.Pullback.CompleteMetricExtension
import Submission.DG.Geometry.Exponential.RadialPath
import Submission.DG.Geometry.Metric.Pullback.Local
import Submission.DG.Bundle.FiberBundleHausdorff
import Submission.DG.Geometry.Comparison.CheegerGromovTaylor.Core.JensenConvexity
import Submission.DG.Geometry.Comparison.CheegerGromovTaylor.Fiber.Basic
import Submission.DG.Geometry.Comparison.InjectivityRadius.Intrinsic
import Submission.DG.Geometry.Comparison.Volume.Bishop.Ball
import Submission.DG.Geometry.Comparison.Volume.Ball.Basic
import Submission.DG.Geometry.Comparison.Volume.LocalRicci
import Submission.DG.Geometry.Comparison.Volume.Segment.Polar.FrameBound
import Submission.DG.Geometry.Comparison.Volume.Segment.Ball.Measure

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/Path/Homotopy.lean ======
section


noncomputable section

open Set
open scoped ENNReal Manifold

namespace Path

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [∀ x : M, ENorm (TangentSpace I x)]

structure LengthBoundedHomotopy (L : ENNReal) {x y : M} (p q : Path x y) where
  hom : p.Homotopy q
  isContMDiffWithSittingInstants :
    ∀ t : unitInterval, IsContMDiffWithSittingInstants (I := I) 1 (hom.eval t)
  length_le : ∀ t : unitInterval, riemannianELength (I := I) (hom.eval t) ≤ L

def lengthBoundedHomotopic (L : ENNReal) {x y : M} (p q : Path x y) : Prop :=
  Nonempty (LengthBoundedHomotopy (I := I) L p q)

namespace LengthBoundedHomotopy

variable {L : ENNReal} {x y : M} {p q r : Path x y}

noncomputable def mono {L' : ENNReal}
    (F : LengthBoundedHomotopy (I := I) L p q) (hLL' : L ≤ L') :
    LengthBoundedHomotopy (I := I) L' p q where
  hom := F.hom
  isContMDiffWithSittingInstants := F.isContMDiffWithSittingInstants
  length_le t := (F.length_le t).trans hLL'

noncomputable def refl
    (hpC1 : IsContMDiffWithSittingInstants (I := I) 1 p)
    (hp : riemannianELength (I := I) p ≤ L) :
    LengthBoundedHomotopy (I := I) L p p where
  hom := Path.Homotopy.refl p
  isContMDiffWithSittingInstants t := by
    have hpath : (Path.Homotopy.refl p).eval t = p := by
      ext s
      rfl
    rw [hpath]
    exact hpC1
  length_le t := by
    have hpath : (Path.Homotopy.refl p).eval t = p := by
      ext s
      rfl
    rw [hpath]
    exact hp

noncomputable def symm (F : LengthBoundedHomotopy (I := I) L p q) :
    LengthBoundedHomotopy (I := I) L q p where
  hom := F.hom.symm
  isContMDiffWithSittingInstants t := by
    have hpath : F.hom.symm.eval t = F.hom.eval (unitInterval.symm t) := by
      ext s
      rfl
    rw [hpath]
    exact F.isContMDiffWithSittingInstants (unitInterval.symm t)
  length_le t := by
    have hpath : F.hom.symm.eval t = F.hom.eval (unitInterval.symm t) := by
      ext s
      rfl
    rw [hpath]
    exact F.length_le (unitInterval.symm t)

noncomputable def trans
    (F : LengthBoundedHomotopy (I := I) L p q)
    (G : LengthBoundedHomotopy (I := I) L q r) :
    LengthBoundedHomotopy (I := I) L p r where
  hom := F.hom.trans G.hom
  isContMDiffWithSittingInstants t := by
    by_cases ht : (t : Real) ≤ 1 / 2
    · let t' : unitInterval :=
        ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩
      have h := F.isContMDiffWithSittingInstants t'
      convert h using 1
      ext s
      change (F.hom.trans G.hom) (t, s) = F.hom (t', s)
      rw [Path.Homotopy.trans_apply]
      simp only [ht, ↓reduceDIte, t']
    · let t' : unitInterval :=
        ⟨2 * t - 1,
          unitInterval.two_mul_sub_one_mem_iff.2
            ⟨(not_le.1 ht).le, t.2.2⟩⟩
      have h := G.isContMDiffWithSittingInstants t'
      convert h using 1
      ext s
      change (F.hom.trans G.hom) (t, s) = G.hom (t', s)
      rw [Path.Homotopy.trans_apply]
      simp only [ht, ↓reduceDIte, t']
  length_le t := by
    by_cases ht : (t : Real) ≤ 1 / 2
    · let t' : unitInterval :=
        ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩
      have h := F.length_le t'
      convert h using 1
      apply congrArg (riemannianELength (I := I))
      ext s
      change (F.hom.trans G.hom) (t, s) = F.hom (t', s)
      rw [Path.Homotopy.trans_apply]
      simp only [ht, ↓reduceDIte, t']
    · let t' : unitInterval :=
        ⟨2 * t - 1,
          unitInterval.two_mul_sub_one_mem_iff.2
            ⟨(not_le.1 ht).le, t.2.2⟩⟩
      have h := G.length_le t'
      convert h using 1
      apply congrArg (riemannianELength (I := I))
      ext s
      change (F.hom.trans G.hom) (t, s) = G.hom (t', s)
      rw [Path.Homotopy.trans_apply]
      simp only [ht, ↓reduceDIte, t']

private theorem hcomp_refl_eval {z : M} {c : Path y z}
    (F : LengthBoundedHomotopy (I := I) L p q) (t : unitInterval) :
    (F.hom.hcomp (Path.Homotopy.refl c)).eval t =
      (F.hom.eval t).trans c := by
  ext s
  change
    (F.hom.hcomp (Path.Homotopy.refl c)) (t, s) =
      ((F.hom.eval t).trans c) s
  rw [Path.Homotopy.hcomp_apply]
  by_cases hs : (s : Real) ≤ 1 / 2
  · simp only [hs, ↓reduceDIte, Path.trans_apply]
  · simp only [hs, ↓reduceDIte, Path.trans_apply]
    change (Path.Homotopy.refl c) (t, _) = _
    rw [Path.Homotopy.refl_apply]

variable [∀ z : M, ENormSMulClass Real (TangentSpace I z)]

noncomputable def appendRight {z : M} {c : Path y z}
    (F : LengthBoundedHomotopy (I := I) L p q)
    (hc : IsContMDiffWithSittingInstants (I := I) 1 c) :
    LengthBoundedHomotopy (I := I) (L + riemannianELength (I := I) c)
      (p.trans c) (q.trans c) where
  hom := F.hom.hcomp (Path.Homotopy.refl c)
  isContMDiffWithSittingInstants t := by
    rw [hcomp_refl_eval F t]
    exact (F.isContMDiffWithSittingInstants t).trans hc
  length_le t := by
    rw [hcomp_refl_eval F t,
      riemannianELength_trans
        ((F.isContMDiffWithSittingInstants t).contMDiff.contMDiffOn.mdifferentiableOn one_ne_zero)
        (hc.contMDiff.contMDiffOn.mdifferentiableOn one_ne_zero)]
    exact add_le_add (F.length_le t) le_rfl

end LengthBoundedHomotopy

end Path
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Path/Homotopy.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/CheegerGromovTaylor/Paths/HomotopyLift.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Function Manifold Set TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace CheegerGromovTaylor

open Exponential NormalCoordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

section

variable {g : SmoothRiemannianMetric I M}
  {hEnorm : ∀ (x : M) (v : TangentSpace I x),
    ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v))}
  {L : ENNReal} {R : Real} {x y : M} {p q : Path x y}

theorem _root_.Path.LengthBoundedHomotopy.exists_lift_family
    (F : Path.LengthBoundedHomotopy (I := I) L p q)
    (hLR : L < ENNReal.ofReal R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm x)
        (Metric.ball (0 : E) R)) :
    ∃ lift :
        (t : unitInterval) →
          IntrinsicFrameLift (I := I) g hEnorm x
            (F.hom.eval t).extend 0 1,
      ∀ t : unitInterval,
        (lift t).toFun 1 = (lift 0).toFun 1 := by
  classical
  have hRenn : 0 < ENNReal.ofReal R :=
    lt_of_le_of_lt bot_le hLR
  have hR : 0 < R := ENNReal.ofReal_pos.mp hRenn
  have hlen (t : unitInterval) :
      Manifold.pathELength I (F.hom.eval t).extend 0 1 <
        ENNReal.ofReal R := by
    calc
      Manifold.pathELength I (F.hom.eval t).extend 0 1
          = Path.riemannianELength (I := I) (F.hom.eval t) := rfl
      _ ≤ L := F.length_le t
      _ < ENNReal.ofReal R := hLR
  have hstart (t : unitInterval) :
      (F.hom.eval t).extend 0 = x := by
    simp
  have hcd (t : unitInterval) :
      ContMDiffOn 𝓘(Real, Real) I 1
        (F.hom.eval t).extend (Set.Icc 0 1) :=
    (F.isContMDiffWithSittingInstants t).contMDiff.contMDiffOn
  have hex (t : unitInterval) :
      Nonempty
        (IntrinsicFrameLift (I := I) g hEnorm x
          (F.hom.eval t).extend 0 1) :=
    exists_intr_lift (I := I) g hEnorm x zero_le_one
      (hcd t) (hstart t) (hlen t) hloc
  let lift :
      (t : unitInterval) →
        IntrinsicFrameLift (I := I) g hEnorm x
          (F.hom.eval t).extend 0 1 :=
    fun t => Classical.choice (hex t)
  let U : Opens E := ⟨Metric.ball (0 : E) R, Metric.isOpen_ball⟩
  let expU : U → M :=
    fun z => intrinsicFramedExp (I := I) g hEnorm x z
  have hlocU :
      IsLocalDiffeomorph 𝓘(Real, E) I ∞ expU :=
    isLocalDiffeomorph_restrict_open U hloc
  let expUC : C(U, M) :=
    ⟨expU, continuous_iff_continuousAt.mpr fun z =>
      (hlocU z).contMDiffAt.continuousAt⟩
  let liftPath (t : unitInterval) : C(unitInterval, U) :=
    { toFun := fun s =>
        ⟨(lift t).toFun s,
          (lift t).maps_ball hR (hlen t) s.property⟩
      continuous_toFun := by
        have hcont :
            Continuous (fun s : unitInterval => (lift t).toFun s) := by
          exact continuousOn_iff_continuous_domRestrict.mp
            (lift t).contDiff.continuousOn
        exact hcont.subtype_mk _ }
  have hlifts (t s : unitInterval) :
      expUC (liftPath t s) = F.hom (t, s) := by
    change
      intrinsicFramedExp (I := I) g hEnorm x ((lift t).toFun s) =
        F.hom (t, s)
    have hh := (lift t).lifts s.property
    change
      intrinsicFramedExp (I := I) g hEnorm x ((lift t).toFun s) =
        (F.hom.eval t).extend s at hh
    calc
      _ = (F.hom.eval t).extend s := hh
      _ = (F.hom.eval t) s := Path.extend_extends' _ _
      _ = F.hom (t, s) := rfl
  have hzero (t : unitInterval) :
      liftPath t 0 = liftPath 0 0 := by
    apply Subtype.ext
    change (lift t).toFun 0 = (lift 0).toFun 0
    rw [(lift t).start, (lift 0).start]
  have hsep : IsSeparatedMap expUC :=
    T2Space.isSeparatedMap expUC
  have hend (t : unitInterval) :
      liftPath t 1 = liftPath 0 1 :=
    hlocU.isLocalHomeomorph.monodromy_theorem
      hsep F.hom liftPath hlifts hzero t
  refine ⟨lift, fun t => ?_⟩
  exact congrArg Subtype.val (hend t)

theorem _root_.Path.LengthBoundedHomotopy.lift_end_eq
    (F : Path.LengthBoundedHomotopy (I := I) L p q)
    (hLR : L < ENNReal.ofReal R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm x)
        (Metric.ball (0 : E) R))
    (P :
      IntrinsicFrameLift (I := I) g hEnorm x
        (F.hom.eval 0).extend 0 1)
    (Q :
      IntrinsicFrameLift (I := I) g hEnorm x
        (F.hom.eval 1).extend 0 1) :
    P.toFun 1 = Q.toFun 1 := by
  obtain ⟨lift, hend⟩ := F.exists_lift_family hLR hloc
  have hR : 0 < R := by
    apply ENNReal.ofReal_pos.mp
    exact lt_of_le_of_lt bot_le hLR
  have hlen (t : unitInterval) :
      Manifold.pathELength I (F.hom.eval t).extend 0 1 <
        ENNReal.ofReal R := by
    calc
      Manifold.pathELength I (F.hom.eval t).extend 0 1
          = Path.riemannianELength (I := I) (F.hom.eval t) := rfl
      _ ≤ L := F.length_le t
      _ < ENNReal.ofReal R := hLR
  have hP :
      Set.EqOn P.toFun (lift 0).toFun (Set.Icc 0 1) :=
    P.eqOn (lift 0) zero_le_one hR (hlen 0) hloc
  have hQ :
      Set.EqOn Q.toFun (lift 1).toFun (Set.Icc 0 1) :=
    Q.eqOn (lift 1) zero_le_one hR (hlen 1) hloc
  calc
    P.toFun 1 = (lift 0).toFun 1 := hP ⟨zero_le_one, le_rfl⟩
    _ = (lift 1).toFun 1 := (hend 1).symm
    _ = Q.toFun 1 := (hQ ⟨zero_le_one, le_rfl⟩).symm

end

namespace IntrinsicFrameLift

variable {g : SmoothRiemannianMetric I M}
  {hEnorm : ∀ (x : M) (v : TangentSpace I x),
    ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v))}
  {R : Real} {x y z : M}
  {p q : Path x y} {c : Path y z}

theorem append_mid_eq
    (A :
      IntrinsicFrameLift (I := I) g hEnorm x p.extend 0 1)
    (P :
      IntrinsicFrameLift (I := I) g hEnorm x (p.trans c).extend 0 1)
    (hR : 0 < R)
    (hp : Path.riemannianELength (I := I) p < ENNReal.ofReal R)
    (hpc : Path.riemannianELength (I := I) (p.trans c) < ENNReal.ofReal R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm x)
        (Metric.ball (0 : E) R)) :
    P.toFun (1 / 2) = A.toFun 1 := by
  exact isLiftOn.append_mid_eq Metric.isOpen_ball hloc
    ⟨A.contDiff.continuousOn, A.start,
      fun t ht => ⟨A.maps_ball hR hp ht, A.lifts ht⟩⟩
    ⟨P.contDiff.continuousOn, P.start,
      fun t ht => ⟨P.maps_ball hR hpc ht, P.lifts ht⟩⟩

theorem cancel_right
    (P :
      IntrinsicFrameLift (I := I) g hEnorm x (p.trans c).extend 0 1)
    (Q :
      IntrinsicFrameLift (I := I) g hEnorm x (q.trans c).extend 0 1)
    (hR : 0 < R)
    (hpc : Path.riemannianELength (I := I) (p.trans c) < ENNReal.ofReal R)
    (hqc : Path.riemannianELength (I := I) (q.trans c) < ENNReal.ofReal R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm x)
        (Metric.ball (0 : E) R))
    (hend : P.toFun 1 = Q.toFun 1) :
    P.toFun (1 / 2) = Q.toFun (1 / 2) := by
  exact isLiftOn.cancel_right Metric.isOpen_ball hloc
    ⟨P.contDiff.continuousOn, P.start,
      fun t ht => ⟨P.maps_ball hR hpc ht, P.lifts ht⟩⟩
    ⟨Q.contDiff.continuousOn, Q.start,
      fun t ht => ⟨Q.maps_ball hR hqc ht, Q.lifts ht⟩⟩ hend

theorem end_eq_of_append
    (A :
      IntrinsicFrameLift (I := I) g hEnorm x p.extend 0 1)
    (B :
      IntrinsicFrameLift (I := I) g hEnorm x q.extend 0 1)
    (P :
      IntrinsicFrameLift (I := I) g hEnorm x (p.trans c).extend 0 1)
    (Q :
      IntrinsicFrameLift (I := I) g hEnorm x (q.trans c).extend 0 1)
    (hR : 0 < R)
    (hp : Path.riemannianELength (I := I) p < ENNReal.ofReal R)
    (hq : Path.riemannianELength (I := I) q < ENNReal.ofReal R)
    (hpc : Path.riemannianELength (I := I) (p.trans c) < ENNReal.ofReal R)
    (hqc : Path.riemannianELength (I := I) (q.trans c) < ENNReal.ofReal R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm x)
        (Metric.ball (0 : E) R))
    (hend : P.toFun 1 = Q.toFun 1) :
    A.toFun 1 = B.toFun 1 := by
  calc
    A.toFun 1 = P.toFun (1 / 2) :=
      (append_mid_eq A P hR hp hpc hloc).symm
    _ = Q.toFun (1 / 2) :=
      P.cancel_right Q hR hpc hqc hloc hend
    _ = B.toFun 1 :=
      append_mid_eq B Q hR hq hqc hloc

end IntrinsicFrameLift

section

variable {g : SmoothRiemannianMetric I M}
  {hEnorm : ∀ (x : M) (v : TangentSpace I x),
    ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v))}
  {L : ENNReal} {R : Real} {x y : M} {p q : Path x y}

theorem _root_.Path.LengthBoundedHomotopy.lift_end_cancel
    {z : M} {c : Path y z}
    (F : Path.LengthBoundedHomotopy (I := I) L (p.trans c) (q.trans c))
    (hLR : L < ENNReal.ofReal R)
    (hpR : Path.riemannianELength (I := I) p < ENNReal.ofReal R)
    (hqR : Path.riemannianELength (I := I) q < ENNReal.ofReal R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm x)
        (Metric.ball (0 : E) R))
    (P : IntrinsicFrameLift (I := I) g hEnorm x p.extend 0 1)
    (Q : IntrinsicFrameLift (I := I) g hEnorm x q.extend 0 1) :
    P.toFun 1 = Q.toFun 1 := by
  obtain ⟨lift, hend⟩ := F.exists_lift_family hLR hloc
  let T :
      IntrinsicFrameLift (I := I) g hEnorm x
        (p.trans c).extend 0 1 := {
    toFun := (lift (0 : unitInterval)).toFun
    contDiff := (lift (0 : unitInterval)).contDiff
    start := (lift (0 : unitInterval)).start
    lifts := by
      simpa using (lift (0 : unitInterval)).lifts }
  let U :
      IntrinsicFrameLift (I := I) g hEnorm x
        (q.trans c).extend 0 1 := {
    toFun := (lift (1 : unitInterval)).toFun
    contDiff := (lift (1 : unitInterval)).contDiff
    start := (lift (1 : unitInterval)).start
    lifts := by
      simpa using (lift (1 : unitInterval)).lifts }
  have hR : 0 < R := by
    exact ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hLR)
  have hpc :
      Path.riemannianELength (I := I) (p.trans c) < ENNReal.ofReal R := by
    have hle :
        Path.riemannianELength (I := I) (p.trans c) ≤ L := by
      simpa using F.length_le (0 : unitInterval)
    exact hle.trans_lt hLR
  have hqc :
      Path.riemannianELength (I := I) (q.trans c) < ENNReal.ofReal R := by
    have hle :
        Path.riemannianELength (I := I) (q.trans c) ≤ L := by
      simpa using F.length_le (1 : unitInterval)
    exact hle.trans_lt hLR
  have hTU : T.toFun 1 = U.toFun 1 := by
    exact (hend (1 : unitInterval)).symm
  exact
    IntrinsicFrameLift.end_eq_of_append P Q T U hR hpR hqR hpc hqc
      hloc hTU

end

end CheegerGromovTaylor
end Riemannian
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/CheegerGromovTaylor/Paths/HomotopyLift.lean ======

-- ====== begin DifferentialGeometry/Geometry/Exponential/NormalCoordinates/LoopTransport.lean ======
section


noncomputable section

open Bundle Function Manifold Set TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

private def loopRadialPath
    (g : SmoothRiemannianMetric I M) (p : M) {R : ℝ}
    (hdom : MapsTo (normalFrame g p) (Metric.ball (0 : E) R) (expDomain g p))
    (c : Path p p) (z : Metric.ball (0 : E) R) :
    Path p (framedExpMap g p (z : E)) :=
  c.trans (radialPath g p (normalFrame g p (z : E)) (hdom z.property)).withSittingInstants

private theorem exists_loopRadialPath_lift
    (g : SmoothRiemannianMetric I M) (p : M) {R : ℝ}
    (hdom : MapsTo (normalFrame g p) (Metric.ball (0 : E) R) (expDomain g p))
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g p) (Metric.ball (0 : E) R))
    (c : Path p p) (hc : c.IsContMDiffWithSittingInstants (I := I) 1)
    (z : Metric.ball (0 : E) R)
    (hbudget : let : RiemannianBundle (TangentSpace I : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      c.riemannianELength (I := I) + ENNReal.ofReal ‖(z : E)‖ < ENNReal.ofReal R) :
    ∃ η : ℝ → E, isLiftOn (framedExpMap g p)
      (loopRadialPath g p hdom c z).extend (Metric.ball (0 : E) R) 0 0 1 η := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hEnorm : IsMetricNorm g := by
    intro x v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  let ray := radialPath g p (normalFrame g p (z : E)) (hdom z.property)
  have hRay : Path.IsContMDiffWithSittingInstants (I := I) ∞ ray.withSittingInstants := by
    exact ray.isContMDiffWithSittingInstants_withSittingInstants
      (contMDiffOn_extend_radialPath g p _ _)
  have hregular : (loopRadialPath g p hdom c z).IsContMDiffWithSittingInstants (I := I) 1 :=
    hc.trans (hRay.of_le (by norm_num))
  have hlen : (loopRadialPath g p hdom c z).riemannianELength (I := I) <
      ENNReal.ofReal R := by
    change (c.trans ray.withSittingInstants).riemannianELength (I := I) < _
    rw [Path.riemannianELength_trans
      (hc.contMDiff.contMDiffOn.mdifferentiableOn one_ne_zero)
      (hRay.contMDiff.contMDiffOn.mdifferentiableOn (by decide)),
      Path.riemannianELength_withSittingInstants ray
        ((contMDiffOn_extend_radialPath g p _ _).mdifferentiableOn (by decide)),
      riemannianELength_radialPath g hEnorm, normalFrame_sqrt]
    exact hbudget
  exact exists_isLiftOn_framedExpMap g hEnorm p zero_le_one
    hregular.contMDiff.contMDiffOn (Path.extend_zero _) hlen hdom hloc

def loopTransport
    (g : SmoothRiemannianMetric I M) (p : M) {R : ℝ}
    (hdom : MapsTo (normalFrame g p) (Metric.ball (0 : E) R) (expDomain g p))
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g p) (Metric.ball (0 : E) R))
    (c : Path p p) (hc : c.IsContMDiffWithSittingInstants (I := I) 1)
    (z : Metric.ball (0 : E) R)
    (hbudget : let : RiemannianBundle (TangentSpace I : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      c.riemannianELength (I := I) + ENNReal.ofReal ‖(z : E)‖ < ENNReal.ofReal R) :
    Metric.ball (0 : E) R :=
  ⟨Classical.choose (exists_loopRadialPath_lift g p hdom hloc c hc z hbudget) 1,
    (Classical.choose_spec (exists_loopRadialPath_lift g p hdom hloc c hc z hbudget)).mapsTo
      ⟨zero_le_one, le_rfl⟩⟩

theorem framedExpMap_loopTransport
    (g : SmoothRiemannianMetric I M) (p : M) {R : ℝ}
    (hdom : MapsTo (normalFrame g p) (Metric.ball (0 : E) R) (expDomain g p))
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g p) (Metric.ball (0 : E) R))
    (c : Path p p) (hc : c.IsContMDiffWithSittingInstants (I := I) 1)
    (z : Metric.ball (0 : E) R)
    (hbudget : let : RiemannianBundle (TangentSpace I : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      c.riemannianELength (I := I) + ENNReal.ofReal ‖(z : E)‖ < ENNReal.ofReal R) :
    framedExpMap g p (loopTransport g p hdom hloc c hc z hbudget : E) =
      framedExpMap g p (z : E) := by
  have h := Classical.choose_spec (exists_loopRadialPath_lift g p hdom hloc c hc z hbudget)
  exact (h.2.2 1 ⟨zero_le_one, le_rfl⟩).2.trans (Path.extend_one _)

theorem continuous_loopTransport
    (g : SmoothRiemannianMetric I M) (p : M) {R : ℝ}
    (hdom : MapsTo (normalFrame g p) (Metric.ball (0 : E) R) (expDomain g p))
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g p) (Metric.ball (0 : E) R))
    (c : Path p p) (hc : c.IsContMDiffWithSittingInstants (I := I) 1)
    (S : Set (Metric.ball (0 : E) R))
    (hbudget : ∀ z ∈ S, let : RiemannianBundle (TangentSpace I : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      c.riemannianELength (I := I) + ENNReal.ofReal ‖(z : E)‖ < ENNReal.ofReal R) :
    Continuous (fun z : S => loopTransport g p hdom hloc c hc z.1 (hbudget z.1 z.2)) := by
  let U : Opens E := ⟨Metric.ball (0 : E) R, Metric.isOpen_ball⟩
  let fU : U → M := fun z => framedExpMap g p z
  let lift : unitInterval × S → U := fun tz =>
    ⟨Classical.choose (exists_loopRadialPath_lift g p hdom hloc c hc
        tz.2.1 (hbudget tz.2.1 tz.2.2)) tz.1,
      (Classical.choose_spec (exists_loopRadialPath_lift g p hdom hloc c hc
        tz.2.1 (hbudget tz.2.1 tz.2.2))).mapsTo tz.1.property⟩
  let base : unitInterval × S → M := fun tz =>
    loopRadialPath g p hdom c tz.2.1 tz.1
  have hrad : Continuous (fun zt : S × unitInterval =>
      (radialPath g p (normalFrame g p (zt.1.1 : E))
        (hdom zt.1.1.property)).withSittingInstants zt.2) := by
    have hformula (zt : S × unitInterval) :
        (radialPath g p (normalFrame g p (zt.1.1 : E))
          (hdom zt.1.1.property)).withSittingInstants zt.2 =
        framedExpMap g p (Real.smoothTransition (3 * (zt.2 : ℝ) - 1) • (zt.1.1 : E)) := by
      rw [← Path.extend_apply _ zt.2.property, extend_radialPath_withSittingInstants]
      simp only [framedExpMap_apply, map_smul]
    have ht : Continuous (fun zt : S × unitInterval =>
        Real.smoothTransition (3 * (zt.2 : ℝ) - 1)) :=
      Real.smoothTransition.continuous.comp
        ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const)
    have hz : Continuous (fun zt : S × unitInterval => (zt.1.1 : E)) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
    have harg : Continuous (fun zt : S × unitInterval =>
        Real.smoothTransition (3 * (zt.2 : ℝ) - 1) • (zt.1.1 : E)) :=
      (ht.smul hz).congr (fun _ => rfl)
    have hmem (zt : S × unitInterval) :
        Real.smoothTransition (3 * (zt.2 : ℝ) - 1) • (zt.1.1 : E) ∈
          Metric.ball (0 : E) R := by
      have hznorm : ‖(zt.1.1 : E)‖ < R := by
        simpa only [Metric.mem_ball, dist_zero_right] using zt.1.1.property
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans_lt hznorm
    exact (hloc.contMDiffOn.continuousOn.comp_continuous harg hmem).congr
      (fun zt => (hformula zt).symm)
  have hfamily : Continuous (fun zt : S × unitInterval =>
      loopRadialPath g p hdom c zt.1.1 zt.2) := by
    exact Path.trans_continuous_family (fun _ : S => c)
      (c.continuous.comp continuous_snd)
      (fun z : S => (radialPath g p (normalFrame g p (z.1 : E))
        (hdom z.1.property)).withSittingInstants) hrad
  have hbase : Continuous base := by
    exact (hfamily.comp (continuous_snd.prodMk continuous_fst)).congr (fun _ => rfl)
  let f : C(unitInterval × S, M) := ⟨base, hbase⟩
  have hlifts : fU ∘ lift = f := by
    funext tz
    have h := (Classical.choose_spec (exists_loopRadialPath_lift g p hdom hloc c hc
      tz.2.1 (hbudget tz.2.1 tz.2.2))).2.2 tz.1 tz.1.property
    rw [Path.extend_apply _ tz.1.property] at h
    exact h.2
  have hstart : Continuous (fun z : S => lift (0, z)) := by
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous (fun z : S => (lift (0, z) : E))
    apply (continuous_const : Continuous (fun _ : S => (0 : E))).congr
    intro z
    exact (Classical.choose_spec (exists_loopRadialPath_lift g p hdom hloc c hc
      z.1 (hbudget z.1 z.2))).2.1.symm
  have hpaths : ∀ z : S, Continuous (fun t : unitInterval => lift (t, z)) := by
    intro z
    have h := Classical.choose_spec (exists_loopRadialPath_lift g p hdom hloc c hc
      z.1 (hbudget z.1 z.2))
    exact (continuousOn_iff_continuous_domRestrict.mp h.continuousOn).codRestrict
      (fun t => h.mapsTo t.property)
  have hjoint : Continuous lift :=
    (isLocalDiffeomorph_restrict_open U hloc).isLocalHomeomorph.continuous_lift
      (T2Space.isSeparatedMap fU) f hlifts hstart hpaths
  exact (hjoint.comp
    ((continuous_const : Continuous (fun _ : S => (1 : unitInterval))).prodMk continuous_id)).congr
      (fun _ => rfl)

theorem contMDiffOn_loopTransport_comp
    (g : SmoothRiemannianMetric I M) (p : M) {R : ℝ}
    (hdom : MapsTo (normalFrame g p) (Metric.ball (0 : E) R) (expDomain g p))
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g p) (Metric.ball (0 : E) R))
    (c : Path p p) (hc : c.IsContMDiffWithSittingInstants (I := I) 1)
    {γ : ℝ → (⟨Metric.ball (0 : E) R, Metric.isOpen_ball⟩ : Opens E)} {s t : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc s t))
    (hbudget : ∀ u : ℝ, let : RiemannianBundle (TangentSpace I : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      c.riemannianELength (I := I) + ENNReal.ofReal ‖(γ u : E)‖ < ENNReal.ofReal R) :
    let U : Opens E := ⟨Metric.ball (0 : E) R, Metric.isOpen_ball⟩
    let η : ℝ → U := fun u => loopTransport g p hdom hloc c hc (γ u) (hbudget u)
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 η (Icc s t) := by
  let U : Opens E := ⟨Metric.ball (0 : E) R, Metric.isOpen_ball⟩
  let S : Set U := {z | let : RiemannianBundle (TangentSpace I : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    c.riemannianELength (I := I) + ENNReal.ofReal ‖(z : E)‖ < ENNReal.ofReal R}
  let η : ℝ → U := fun u => loopTransport g p hdom hloc c hc (γ u) (hbudget u)
  let ηE : ℝ → E := fun u => (η u : E)
  let γE : ℝ → E := fun u => (γ u : E)
  let F : E → M := framedExpMap g p
  let β : ℝ → M := F ∘ γE
  have hγS : ContinuousOn (fun u => (⟨γ u, hbudget u⟩ : S)) (Icc s t) :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr (by
      simpa only [Function.comp_def] using hγ.continuousOn)
  have hT : Continuous (fun z : S =>
      (loopTransport g p hdom hloc c hc z.1 z.2 : E)) :=
    continuous_subtype_val.comp (continuous_loopTransport g p hdom hloc c hc S (fun _ hz => hz))
  have hηcont : ContinuousOn ηE (Icc s t) := by
    exact (hT.comp_continuousOn' hγS).congr (fun _ _ => rfl)
  have hγE : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γE (Icc s t) :=
    (contMDiff_subtype_val (I := 𝓘(ℝ, E)) (U := U) (n := 1)).comp_contMDiffOn hγ
  have hβ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 β (Icc s t) :=
    (hloc.contMDiffOn.of_le (by norm_num)).comp hγE (fun u _ => (γ u).property)
  have hηLift : isLiftOn F β (Metric.ball (0 : E) R) (ηE s) s t ηE := by
    refine ⟨hηcont, rfl, ?_⟩
    intro u _
    exact ⟨(η u).property, framedExpMap_loopTransport g p hdom hloc c hc (γ u) (hbudget u)⟩
  have hηEm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 ηE (Icc s t) :=
    (hηLift.contDiffOn hloc hβ).contMDiffOn
  change ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 η (Icc s t)
  intro u hu
  have hamb := hηEm u hu
  rw [contMDiffWithinAt_iff] at hamb ⊢
  obtain ⟨hcont, hdiff⟩ := hamb
  refine ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.mpr ?_, ?_⟩
  · simpa only [ηE, η, Function.comp_def] using hcont
  · convert hdiff using 2
    rfl

theorem pathELength_loopTransport_comp
    (g : SmoothRiemannianMetric I M) (p : M) {R : ℝ}
    (hdom : MapsTo (normalFrame g p) (Metric.ball (0 : E) R) (expDomain g p))
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g p) (Metric.ball (0 : E) R))
    (c : Path p p) (hc : c.IsContMDiffWithSittingInstants (I := I) 1)
    {γ : ℝ → (⟨Metric.ball (0 : E) R, Metric.isOpen_ball⟩ : Opens E)} {s t : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc s t))
    (hbudget : ∀ u : ℝ, let : RiemannianBundle (TangentSpace I : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      c.riemannianELength (I := I) + ENNReal.ofReal ‖(γ u : E)‖ < ENNReal.ofReal R) :
    let U : Opens E := ⟨Metric.ball (0 : E) R, Metric.isOpen_ball⟩
    let gPull := localPullMetric g (fun z : U => framedExpMap g p z)
      (isLocalDiffeomorph_restrict_open U hloc)
    let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : U → Type _) :=
      ⟨gPull.toRiemannianMetric⟩
    let η : ℝ → U := fun u => loopTransport g p hdom hloc c hc (γ u) (hbudget u)
    Manifold.pathELength 𝓘(ℝ, E) η s t =
      Manifold.pathELength 𝓘(ℝ, E) γ s t := by
  let U : Opens E := ⟨Metric.ball (0 : E) R, Metric.isOpen_ball⟩
  let f : U → M := fun z => framedExpMap g p z
  let hf := isLocalDiffeomorph_restrict_open U hloc
  let gPull := localPullMetric g f hf
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : U → Type _) := ⟨gPull.toRiemannianMetric⟩
  have hEnorm : IsMetricNorm g := by
    intro x v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  let η : ℝ → U := fun u => loopTransport g p hdom hloc c hc (γ u) (hbudget u)
  have hη : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 η (Icc s t) :=
    contMDiffOn_loopTransport_comp g p hdom hloc c hc hγ hbudget
  have hproj : EqOn (f ∘ η) (f ∘ γ) (Icc s t) := by
    intro u _
    exact framedExpMap_loopTransport g p hdom hloc c hc (γ u) (hbudget u)
  calc
    Manifold.pathELength 𝓘(ℝ, E) η s t =
        Manifold.pathELength I (f ∘ η) s t := (localPull_pathLen g hEnorm f hf hη).symm
    _ = Manifold.pathELength I (f ∘ γ) s t := Manifold.pathELength_congr hproj
    _ = Manifold.pathELength 𝓘(ℝ, E) γ s t := localPull_pathLen g hEnorm f hf hγ

theorem riemannianEDistOf_loopTransport_le_of_path
    (g : SmoothRiemannianMetric I M) (p : M) {R : ℝ}
    (hdom : MapsTo (normalFrame g p) (Metric.ball (0 : E) R) (expDomain g p))
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g p) (Metric.ball (0 : E) R))
    (c : Path p p) (hc : c.IsContMDiffWithSittingInstants (I := I) 1)
    {x y : (⟨Metric.ball (0 : E) R, Metric.isOpen_ball⟩ : Opens E)}
    (j : Path x y) (hj : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 j.extend (Icc (0 : ℝ) 1))
    (hbudget : ∀ u : ℝ, let : RiemannianBundle (TangentSpace I : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      c.riemannianELength (I := I) + ENNReal.ofReal ‖(j.extend u : E)‖ < ENNReal.ofReal R)
    (hjlen : let U : Opens E := ⟨Metric.ball (0 : E) R, Metric.isOpen_ball⟩
      let gPull := localPullMetric g (fun z : U => framedExpMap g p z)
        (isLocalDiffeomorph_restrict_open U hloc)
      let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : U → Type _) := ⟨gPull.toRiemannianMetric⟩
      j.riemannianELength (I := 𝓘(ℝ, E)) = riemannianEDistOf gPull x y) :
    let U : Opens E := ⟨Metric.ball (0 : E) R, Metric.isOpen_ball⟩
    let gPull := localPullMetric g (fun z : U => framedExpMap g p z)
      (isLocalDiffeomorph_restrict_open U hloc)
    riemannianEDistOf gPull
      (loopTransport g p hdom hloc c hc x (by simpa only [Path.extend_zero] using hbudget 0))
      (loopTransport g p hdom hloc c hc y (by simpa only [Path.extend_one] using hbudget 1)) ≤
      riemannianEDistOf gPull x y := by
  let U : Opens E := ⟨Metric.ball (0 : E) R, Metric.isOpen_ball⟩
  let gPull := localPullMetric g (fun z : U => framedExpMap g p z)
    (isLocalDiffeomorph_restrict_open U hloc)
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : U → Type _) := ⟨gPull.toRiemannianMetric⟩
  let η : ℝ → U := fun u => loopTransport g p hdom hloc c hc (j.extend u) (hbudget u)
  have hη : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 η (Icc (0 : ℝ) 1) :=
    contMDiffOn_loopTransport_comp g p hdom hloc c hc hj hbudget
  have hlen : Manifold.pathELength 𝓘(ℝ, E) η 0 1 =
      Manifold.pathELength 𝓘(ℝ, E) j.extend 0 1 :=
    pathELength_loopTransport_comp g p hdom hloc c hc hj hbudget
  have hd : riemannianEDistOf gPull (η 0) (η 1) ≤ riemannianEDistOf gPull x y := by
    calc
      riemannianEDistOf gPull (η 0) (η 1) ≤ Manifold.pathELength 𝓘(ℝ, E) η 0 1 :=
        Manifold.riemannianEDist_le_pathELength hη rfl rfl zero_le_one
      _ = j.riemannianELength (I := 𝓘(ℝ, E)) := hlen
      _ = riemannianEDistOf gPull x y := hjlen
  simpa only [η, Path.extend_zero, Path.extend_one] using hd

theorem loopTransport_ne_of_lift_end_ne
    (g : SmoothRiemannianMetric I M) (p : M) {R : ℝ}
    (hdom : MapsTo (normalFrame g p) (Metric.ball (0 : E) R) (expDomain g p))
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g p) (Metric.ball (0 : E) R))
    (c : Path p p) (hc : c.IsContMDiffWithSittingInstants (I := I) 1)
    (z : Metric.ball (0 : E) R)
    (hbudget : let : RiemannianBundle (TangentSpace I : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      c.riemannianELength (I := I) + ENNReal.ofReal ‖(z : E)‖ < ENNReal.ofReal R)
    {A : ℝ → E} (hA : isLiftOn (framedExpMap g p) c.extend (Metric.ball (0 : E) R) 0 0 1 A)
    (hA1 : A 1 ≠ 0) : loopTransport g p hdom hloc c hc z hbudget ≠ z := by
  intro hfix
  let F : E → M := framedExpMap g p
  let r := (radialPath g p (normalFrame g p (z : E)) (hdom z.property)).withSittingInstants
  let P := Classical.choose (exists_loopRadialPath_lift g p hdom hloc c hc z hbudget)
  have hP : isLiftOn F (c.trans r).extend (Metric.ball (0 : E) R) 0 0 1 P :=
    Classical.choose_spec (exists_loopRadialPath_lift g p hdom hloc c hc z hbudget)
  have hzR : ‖(z : E)‖ < R := by
    simpa only [Metric.mem_ball, dist_zero_right] using z.property
  have hzero : F 0 = p := by
    simp only [F, framedExpMap_apply, map_zero, expMap_zero]
  have hB : isLiftOn F (Path.refl p).extend (Metric.ball (0 : E) R) 0 0 1
      (fun _ : ℝ => (0 : E)) := by
    refine ⟨continuousOn_const, rfl, ?_⟩
    intro t _
    exact ⟨Metric.mem_ball_self ((norm_nonneg _).trans_lt hzR), hzero⟩
  let Q : ℝ → E := fun t => Real.smoothTransition (3 * (2 * t - 1) - 1) • (z : E)
  have hQ : isLiftOn F ((Path.refl p).trans r).extend (Metric.ball (0 : E) R) 0 0 1 Q := by
    refine ⟨?_, ?_, ?_⟩
    · exact (Real.smoothTransition.continuous.comp
        ((continuous_const.mul
          ((continuous_const.mul continuous_id).sub continuous_const)).sub continuous_const)).smul
            continuous_const |>.continuousOn
    · dsimp only [Q]
      rw [Real.smoothTransition.zero_of_nonpos (by norm_num), zero_smul]
    · intro t _
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right]
        dsimp only [Q]
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans_lt hzR
      · by_cases ht : t ≤ 1 / 2
        · rw [Path.extend_trans_of_le_half _ _ ht]
          change F (Real.smoothTransition (3 * (2 * t - 1) - 1) • (z : E)) = p
          rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
          exact hzero
        · rw [Path.extend_trans_of_half_le _ _ (not_le.mp ht).le]
          dsimp only [Q, r, F]
          rw [extend_radialPath_withSittingInstants, framedExpMap_apply, map_smul]
  have hend : P 1 = Q 1 := by
    have hp : P 1 = (z : E) := congrArg Subtype.val hfix
    rw [hp]
    dsimp only [Q]
    rw [Real.smoothTransition.one_of_one_le (by norm_num), one_smul]
  exact hA1 (isLiftOn.end_eq_of_append Metric.isOpen_ball hloc hA hB hP hQ hend)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/NormalCoordinates/LoopTransport.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/CheegerGromovTaylor/Fiber/Iteration.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Function Manifold Metric Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace CheegerGromovTaylor

open Exponential NormalCoordinates Variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

noncomputable local instance {R : Real} :
    SigmaCompactSpace (intrinsicPullBall (E := E) R) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen
      𝓘(Real, E) (intrinsicPullBall (E := E) R).isOpen)

noncomputable def loopRadial
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) (c : Path p p) (z : E) :
    Path p (intrinsicFramedExp (I := I) g hEnorm p z) :=
  c.trans (radialFlat (I := I) g hEnorm p z)

theorem loopRadial_flat
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c) (z : E) :
    Path.IsContMDiffWithSittingInstants (I := I) 1 (loopRadial (I := I) g hEnorm p c z) :=
  hc.trans (radialFlat_flat (I := I) g hEnorm p z)

theorem loopRadial_len
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c) (z : E) :
    Path.riemannianELength (I := I) (loopRadial (I := I) g hEnorm p c z) =
      Path.riemannianELength (I := I) c + ENNReal.ofReal ‖z‖ := by
  rw [loopRadial, Path.riemannianELength_trans
    (hc.contMDiff.contMDiffOn.mdifferentiableOn one_ne_zero)
    ((radialFlat_flat (I := I) g hEnorm p z).contMDiff.contMDiffOn.mdifferentiableOn one_ne_zero),
    radialFlat_len (I := I) g hEnorm p z]

theorem loopRadial_len_lt
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {L a : Real} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    {z : E} (hz : ‖z‖ ≤ a) :
    Path.riemannianELength (I := I) (loopRadial (I := I) g hEnorm p c z) <
      ENNReal.ofReal (L + a) := by
  rw [loopRadial_len (I := I) g hEnorm p c hc z]
  calc
    Path.riemannianELength (I := I) c + ENNReal.ofReal ‖z‖ <
        ENNReal.ofReal L + ENNReal.ofReal a :=
      ENNReal.add_lt_add_of_lt_of_le ENNReal.ofReal_ne_top
        hcLen (ENNReal.ofReal_le_ofReal hz)
    _ = ENNReal.ofReal (L + a) := (ENNReal.ofReal_add hL ha).symm

theorem exists_loopLift
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (z : intrinsicPullBall (E := E) R)
    (hz : z ∈ intrinsicCore (E := E) R a) :
    Nonempty
      (IntrinsicFrameLift (I := I) g hEnorm p
        (loopRadial (I := I) g hEnorm p c (z : E)).extend 0 1) := by
  have hR : 0 < R := (add_nonneg hL ha).trans_lt hfit
  have hlenLa :=
    loopRadial_len_lt (I := I) g hEnorm p hL ha c hc hcLen hz
  have hlenR :
      Path.riemannianELength (I := I) (loopRadial (I := I) g hEnorm p c (z : E)) <
        ENNReal.ofReal R :=
    hlenLa.trans ((ENNReal.ofReal_lt_ofReal_iff hR).2 hfit)
  exact exists_intr_lift (I := I) g hEnorm p zero_le_one
    (loopRadial_flat (I := I) g hEnorm p c hc (z : E)).contMDiff.contMDiffOn
    (by simp only [Path.extend_zero, loopRadial])
    hlenR hloc

noncomputable def loopTransportLift
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (z : intrinsicPullBall (E := E) R)
    (hz : z ∈ intrinsicCore (E := E) R a) :
    IntrinsicFrameLift (I := I) g hEnorm p
      (loopRadial (I := I) g hEnorm p c (z : E)).extend 0 1 :=
  Classical.choice
    (exists_loopLift (I := I) g hEnorm p hL ha hfit hloc c hc hcLen z hz)

noncomputable def loopTransport
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (z : intrinsicPullBall (E := E) R)
    (hz : z ∈ intrinsicCore (E := E) R a) :
    intrinsicPullBall (E := E) R := by
  let P :=
    loopTransportLift (I := I) g hEnorm p hL ha hfit hloc c hc hcLen z hz
  refine ⟨P.toFun 1, ?_⟩
  change P.toFun 1 ∈ Metric.ball (0 : E) R
  have hR : 0 < R := (add_nonneg hL ha).trans_lt hfit
  have hlenLa :=
    loopRadial_len_lt (I := I) g hEnorm p hL ha c hc hcLen hz
  have hlenR :
      Path.riemannianELength (I := I) (loopRadial (I := I) g hEnorm p c (z : E)) <
        ENNReal.ofReal R :=
    hlenLa.trans ((ENNReal.ofReal_lt_ofReal_iff hR).2 hfit)
  simpa only [Metric.mem_ball, dist_zero_right] using
    P.norm_lt hR hlenR ⟨zero_le_one, le_rfl⟩

noncomputable def loopTransportExt
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (z : intrinsicPullBall (E := E) R) :
    intrinsicPullBall (E := E) R := by
  classical
  exact
    if hz : z ∈ intrinsicCore (E := E) R a then
      loopTransport (I := I) g hEnorm p hL ha hfit hloc
        c hc hcLen z hz
    else z

theorem loopTransportExt_eq
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (z : intrinsicPullBall (E := E) R)
    (hz : z ∈ intrinsicCore (E := E) R a) :
    loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
        c hc hcLen z =
      loopTransport (I := I) g hEnorm p hL ha hfit hloc
        c hc hcLen z hz := by
  simp only [loopTransportExt, dite_eq_left hz]

theorem loopTransport_exp
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (z : intrinsicPullBall (E := E) R)
    (hz : z ∈ intrinsicCore (E := E) R a) :
    intrinsicFramedExp (I := I) g hEnorm p
        (loopTransport (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen z hz : E) =
      intrinsicFramedExp (I := I) g hEnorm p (z : E) := by
  let P :=
    loopTransportLift (I := I) g hEnorm p hL ha hfit hloc c hc hcLen z hz
  have hP := P.lifts (show (1 : Real) ∈ Set.Icc 0 1 by exact ⟨zero_le_one, le_rfl⟩)
  simpa only [loopTransport, P, Function.comp_apply, Path.extend_one,
    loopRadial] using hP

theorem loopTransportExt_exp
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (z : intrinsicPullBall (E := E) R) :
    intrinsicFramedExp (I := I) g hEnorm p
        (loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen z : E) =
      intrinsicFramedExp (I := I) g hEnorm p (z : E) := by
  classical
  by_cases hz : z ∈ intrinsicCore (E := E) R a
  · rw [loopTransportExt_eq (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen z hz]
    exact loopTransport_exp (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen z hz
  · simp only [loopTransportExt, dite_eq_right hz]

theorem loopIter_exp
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (n : Nat) (z : intrinsicPullBall (E := E) R) :
    intrinsicFramedExp (I := I) g hEnorm p
        (((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen)^[n]) z : E) =
      intrinsicFramedExp (I := I) g hEnorm p (z : E) := by
  induction n with
  | zero =>
      rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact
        (loopTransportExt_exp (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen
          (((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
            c hc hcLen)^[n]) z)).trans ih

theorem intrinsicIter_exp
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hR : 0 < R)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (n : Nat) :
    intrinsicFramedExp (I := I) g hEnorm p
        (((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen)^[n]) (intrinsicZero (E := E) hR) : E) =
      p := by
  calc
    intrinsicFramedExp (I := I) g hEnorm p
        (((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen)^[n]) (intrinsicZero (E := E) hR) : E) =
        intrinsicFramedExp (I := I) g hEnorm p
          (intrinsicZero (E := E) hR : E) :=
      loopIter_exp (I := I) g hEnorm p hL ha hfit hloc
        c hc hcLen n (intrinsicZero (E := E) hR)
    _ = p := by
      rw [intrinsicFrame_apply, intrinsicZero, map_zero,
        expMapIntrinsic_zero (I := I) g hEnorm p]

theorem loopTransport_norm
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (z : intrinsicPullBall (E := E) R)
    (hz : z ∈ intrinsicCore (E := E) R a) :
    ‖(loopTransport (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen z hz : E)‖ < L + ‖(z : E)‖ := by
  let P :=
    loopTransportLift (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen z hz
  have hLpos : 0 < L := by
    exact ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hcLen)
  have hsumPos : 0 < L + ‖(z : E)‖ :=
    lt_of_lt_of_le hLpos (le_add_of_nonneg_right (norm_nonneg _))
  have hlen :
      Path.riemannianELength (I := I) (loopRadial (I := I) g hEnorm p c (z : E)) <
        ENNReal.ofReal (L + ‖(z : E)‖) := by
    rw [loopRadial_len (I := I) g hEnorm p c hc (z : E)]
    calc
      Path.riemannianELength (I := I) c + ENNReal.ofReal ‖(z : E)‖ <
          ENNReal.ofReal L + ENNReal.ofReal ‖(z : E)‖ :=
        ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hcLen
      _ = ENNReal.ofReal (L + ‖(z : E)‖) :=
        (ENNReal.ofReal_add hL (norm_nonneg _)).symm
  simpa only [loopTransport, P] using
    P.norm_lt hsumPos hlen
      (show (1 : Real) ∈ Set.Icc 0 1 by exact ⟨zero_le_one, le_rfl⟩)

theorem loopTransport_bound
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (z : intrinsicPullBall (E := E) R)
    (hz : z ∈ intrinsicCore (E := E) R a) :
    ‖(loopTransport (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen z hz : E)‖ < L + a := by
  let P :=
    loopTransportLift (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen z hz
  have hLpos : 0 < L := by
    exact ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hcLen)
  have hLa : 0 < L + a := lt_of_lt_of_le hLpos (le_add_of_nonneg_right ha)
  have hlen :=
    loopRadial_len_lt (I := I) g hEnorm p hL ha c hc hcLen hz
  simpa only [loopTransport, P] using
    P.norm_lt hLa hlen
      (show (1 : Real) ∈ Set.Icc 0 1 by exact ⟨zero_le_one, le_rfl⟩)

theorem intrinsicIter_norm
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hR : 0 < R)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (n : Nat) (hna : (n : Real) * L < a) :
    ‖(((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen)^[n]) (intrinsicZero (E := E) hR) : E)‖ ≤
      (n : Real) * L := by
  let T : intrinsicPullBall (E := E) R → intrinsicPullBall (E := E) R :=
    loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen
  let z₀ := intrinsicZero (E := E) hR
  change ‖((T^[n]) z₀ : E)‖ ≤ (n : Real) * L
  induction n with
  | zero =>
      simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_mul,
        z₀, intrinsicZero, norm_zero, le_rfl]
  | succ n ih =>
      have hnCast : (n : Real) ≤ (n.succ : Nat) := by
        exact_mod_cast Nat.le_succ n
      have hnMul : (n : Real) * L ≤ (n.succ : Real) * L :=
        mul_le_mul_of_nonneg_right hnCast hL
      have hna' : (n : Real) * L < a :=
        lt_of_le_of_lt hnMul hna
      have hnNorm : ‖((T^[n]) z₀ : E)‖ ≤ (n : Real) * L :=
        ih hna'
      let z := (T^[n]) z₀
      have hz : z ∈ intrinsicCore (E := E) R a := by
        rw [mem_intrCore]
        exact hnNorm.trans (le_of_lt hna')
      rw [Function.iterate_succ_apply']
      calc
        ‖(T z : E)‖ =
            ‖(loopTransport (I := I) g hEnorm p hL ha hfit hloc
              c hc hcLen z hz : E)‖ := by
          change
            ‖(loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
              c hc hcLen z : E)‖ =
              ‖(loopTransport (I := I) g hEnorm p hL ha hfit hloc
                c hc hcLen z hz : E)‖
          rw [loopTransportExt_eq (I := I) g hEnorm p hL ha hfit hloc
            c hc hcLen z hz]
        _ ≤ L + ‖(z : E)‖ :=
          (loopTransport_norm (I := I) g hEnorm p hL ha hfit hloc
            c hc hcLen z hz).le
        _ ≤ L + (n : Real) * L := by
          linarith
        _ = (n.succ : Real) * L := by
          push_cast
          ring

theorem loopTransport_maps
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L) :
    MapsTo
      (fun z : {z : intrinsicPullBall (E := E) R //
          z ∈ intrinsicCore (E := E) R a} =>
        loopTransport (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen z.1 z.2)
      Set.univ (intrinsicCore (E := E) R (L + a)) := by
  intro z _
  rw [mem_intrCore]
  exact (loopTransport_bound (I := I) g hEnorm p hL ha hfit hloc
    c hc hcLen z.1 z.2).le

private theorem framed_exp_eq
    (g : SmoothRiemannianMetric I M) (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v))) (p : M) :
    framedExpMap g p = intrinsicFramedExp g hEnorm p := by
  funext z
  rw [framedExpMap_apply, intrinsicFrame_apply, expMap_eq_expMapIntrinsic g hEnorm p]

omit [NeZero (Module.finrank Real E)] in
private theorem complete_domain
    (g : SmoothRiemannianMetric I M) (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v))) (p : M) (R : ℝ) :
    MapsTo (normalFrame g p) (Metric.ball (0 : E) R) (expDomain g p) := by
  rw [expDomain_eq_univ_of_completeSpace g hEnorm p]
  exact mapsTo_univ _ _

omit [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] [PseudoEMetricSpace M] [IsRiemannianManifold I M]
    [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem length_eq_metric
    (g : SmoothRiemannianMetric I M) (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v))) (p : M)
    (c : Path p p) (hc : c.IsContMDiffWithSittingInstants (I := I) 1) :
    c.riemannianELength (I := I) =
      (let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩;
        c.riemannianELength (I := I)) := by
  have hint := Geodesic.speedSqrt_integrableOn_Icc_of_C1 g zero_le_one hc.contMDiff.contMDiffOn
  have hOld := Geodesic.pathELength_eq_arcLength_of_enorm_eq g zero_le_one
    (hint.mono_set Ioo_subset_Icc_self) (fun t _ => hEnorm (c.extend t) _)
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hn : IsMetricNorm g := by
    intro x v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  have hNew := Geodesic.pathELength_eq_arcLength_of_enorm_eq g zero_le_one
    (hint.mono_set Ioo_subset_Icc_self) (fun t _ => hn (c.extend t) _)
  exact hOld.trans hNew.symm

omit [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] [PseudoEMetricSpace M] [IsRiemannianManifold I M]
    [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem transport_budget
    (g : SmoothRiemannianMetric I M) (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v))) (p : M)
    {R L a : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (c : Path p p) (hc : c.IsContMDiffWithSittingInstants (I := I) 1)
    (hcLen : c.riemannianELength (I := I) < ENNReal.ofReal L)
    (z : intrinsicPullBall (E := E) R) (hz : z ∈ intrinsicCore (E := E) R a) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    c.riemannianELength (I := I) + ENNReal.ofReal ‖(z : E)‖ < ENNReal.ofReal R := by
  change (let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩;
    c.riemannianELength (I := I)) + ENNReal.ofReal ‖(z : E)‖ < ENNReal.ofReal R
  rw [← length_eq_metric g hEnorm p c hc]
  calc
    c.riemannianELength (I := I) + ENNReal.ofReal ‖(z : E)‖ <
        ENNReal.ofReal L + ENNReal.ofReal a :=
      ENNReal.add_lt_add_of_lt_of_le ENNReal.ofReal_ne_top hcLen
        (ENNReal.ofReal_le_ofReal hz)
    _ = ENNReal.ofReal (L + a) := (ENNReal.ofReal_add hL ha).symm
    _ < ENNReal.ofReal R :=
      (ENNReal.ofReal_lt_ofReal_iff ((add_nonneg hL ha).trans_lt hfit)).mpr hfit

private theorem transport_eq
    (g : SmoothRiemannianMetric I M) (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    (c : Path p p) (hc : c.IsContMDiffWithSittingInstants (I := I) 1)
    (hcLen : c.riemannianELength (I := I) < ENNReal.ofReal L)
    (z : intrinsicPullBall (E := E) R) (hz : z ∈ intrinsicCore (E := E) R a) :
    CheegerGromovTaylor.loopTransport g hEnorm p hL ha hfit hloc c hc hcLen z hz =
      NormalCoordinates.loopTransport g p (complete_domain g hEnorm p R)
        (by rw [framed_exp_eq g hEnorm p]; exact hloc) c hc z
        (transport_budget g hEnorm p hL ha hfit c hc hcLen z hz) := by
  let P := loopTransportLift g hEnorm p hL ha hfit hloc c hc hcLen z hz
  have hR : 0 < R := (add_nonneg hL ha).trans_lt hfit
  have hlen : (loopRadial g hEnorm p c (z : E)).riemannianELength (I := I) <
      ENNReal.ofReal R :=
    (loopRadial_len_lt g hEnorm p hL ha c hc hcLen hz).trans
      ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hfit)
  apply Subtype.ext
  unfold NormalCoordinates.loopTransport
  dsimp only
  generalize_proofs _ _ hLift
  have hNew := Classical.choose_spec hLift
  have hOld : isLiftOn (framedExpMap g p)
      (loopRadial g hEnorm p c (z : E)).extend (Metric.ball (0 : E) R) 0 0 1 P.toFun := by
    rw [framed_exp_eq g hEnorm p]
    exact ⟨P.contDiff.continuousOn, P.start,
      fun t ht => ⟨P.maps_ball hR hlen ht, P.lifts ht⟩⟩
  have hpath : (loopRadial g hEnorm p c (z : E)).extend =
      (c.trans (radialPath g p (normalFrame g p (z : E))
        ((complete_domain g hEnorm p R) z.property)).withSittingInstants).extend := by
    ext t
    change (c.trans (radialFlat g hEnorm p (z : E))).extend t = _
    by_cases ht : t ≤ 1 / 2
    · rw [Path.extend_trans_of_le_half _ _ ht, Path.extend_trans_of_le_half _ _ ht]
    · rw [Path.extend_trans_of_half_le _ _ (not_le.mp ht).le,
        Path.extend_trans_of_half_le _ _ (not_le.mp ht).le, radialFlat_extend,
        extend_radialPath_withSittingInstants]
      simp only [intrinsicFrame_apply, map_smul, expMap_eq_expMapIntrinsic g hEnorm p]
      rfl
  have hOld' : isLiftOn (framedExpMap g p)
      (c.trans (radialPath g p (normalFrame g p (z : E))
        ((complete_domain g hEnorm p R) z.property)).withSittingInstants).extend
      (Metric.ball (0 : E) R) 0 0 1 P.toFun :=
    ⟨hOld.continuousOn, hOld.2.1, fun t ht =>
      ⟨hOld.mapsTo ht, (hOld.2.2 t ht).2.trans (DFunLike.congr_fun hpath t)⟩⟩
  exact hOld'.eqOn zero_le_one Metric.isOpen_ball
    (by rw [framed_exp_eq g hEnorm p]; exact hloc) hNew ⟨zero_le_one, le_rfl⟩


private theorem pull_metric_eq
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R : ℝ}
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R)) :
    intrinsicPullMetric g hEnorm p hloc =
      localPullMetric g (fun z : intrinsicPullBall (E := E) R => framedExpMap g p z)
        (isLocalDiffeomorph_restrict_open (intrinsicPullBall (E := E) R)
          (by rw [framed_exp_eq g hEnorm p]; exact hloc)) := by
  have hf : intrinsicExpOn g hEnorm p R =
      fun z : intrinsicPullBall (E := E) R => framedExpMap g p z := by
    funext z
    exact (congrFun (framed_exp_eq g hEnorm p) (z : E)).symm
  change localPullMetric g (intrinsicExpOn g hEnorm p R)
    (intrinsicExpOn_local g hEnorm p hloc) = _
  simp only [hf]

theorem loopTransport_cont
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L) :
    Continuous
      (fun z : {z : intrinsicPullBall (E := E) R //
          z ∈ intrinsicCore (E := E) R a} =>
        loopTransport (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen z.1 z.2) := by
  have hn := NormalCoordinates.continuous_loopTransport g p (complete_domain g hEnorm p R)
    (by rw [framed_exp_eq g hEnorm p]; exact hloc) c hc (intrinsicCore (E := E) R a)
    (fun z hz => transport_budget g hEnorm p hL ha hfit c hc hcLen z hz)
  apply hn.congr
  intro z
  exact (transport_eq g hEnorm p hL ha hfit hloc c hc hcLen z.1 z.2).symm

theorem loopTransport_curve
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    {γ : Real → intrinsicPullBall (E := E) R} {s t : Real}
    (hγ :
      ContMDiffOn 𝓘(Real, Real) 𝓘(Real, E) 1 γ (Set.Icc s t))
    (hγcore : ∀ u : Real, γ u ∈ intrinsicCore (E := E) R a) :
    letI : RiemannianBundle
        (fun z : intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨(intrinsicPullMetric (I := I) g hEnorm p hloc).toRiemannianMetric⟩
    let η : Real → intrinsicPullBall (E := E) R :=
      fun u =>
        loopTransport (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen (γ u) (hγcore u)
    ContMDiffOn 𝓘(Real, Real) 𝓘(Real, E) 1 η (Set.Icc s t) ∧
      Manifold.pathELength 𝓘(Real, E) η s t =
        Manifold.pathELength 𝓘(Real, E) γ s t := by
  have hcont := NormalCoordinates.contMDiffOn_loopTransport_comp g p
    (complete_domain g hEnorm p R) (by rw [framed_exp_eq g hEnorm p]; exact hloc) c hc hγ
    (fun u => transport_budget g hEnorm p hL ha hfit c hc hcLen (γ u) (hγcore u))
  have hlen := NormalCoordinates.pathELength_loopTransport_comp g p
    (complete_domain g hEnorm p R) (by rw [framed_exp_eq g hEnorm p]; exact hloc) c hc hγ
    (fun u => transport_budget g hEnorm p hL ha hfit c hc hcLen (γ u) (hγcore u))
  rw [pull_metric_eq g hEnorm p hloc]
  dsimp only at hcont hlen ⊢
  have heq : (fun u => CheegerGromovTaylor.loopTransport g hEnorm p hL ha hfit hloc
      c hc hcLen (γ u) (hγcore u)) =
      fun u => NormalCoordinates.loopTransport g p (complete_domain g hEnorm p R)
        (by rw [framed_exp_eq g hEnorm p]; exact hloc) c hc (γ u)
        (transport_budget g hEnorm p hL ha hfit c hc hcLen (γ u) (hγcore u)) := by
    funext u
    exact transport_eq g hEnorm p hL ha hfit hloc c hc hcLen (γ u) (hγcore u)
  rw [heq]
  exact ⟨hcont, hlen⟩

theorem loopTransport_len
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    {γ : Real → intrinsicPullBall (E := E) R} {s t : Real}
    (hγ :
      ContMDiffOn 𝓘(Real, Real) 𝓘(Real, E) 1 γ (Set.Icc s t))
    (hγcore : ∀ u : Real, γ u ∈ intrinsicCore (E := E) R a) :
    letI : RiemannianBundle
        (fun z : intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨(intrinsicPullMetric (I := I) g hEnorm p hloc).toRiemannianMetric⟩
    Manifold.pathELength 𝓘(Real, E)
        (fun u =>
          loopTransport (I := I) g hEnorm p hL ha hfit hloc
            c hc hcLen (γ u) (hγcore u)) s t =
      Manifold.pathELength 𝓘(Real, E) γ s t :=
  (loopTransport_curve (I := I) g hEnorm p hL ha hfit hloc
    c hc hcLen hγ hγcore).2

private theorem transport_edist_le
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    {x y : intrinsicPullBall (E := E) R}
    (hx : x ∈ intrinsicCore (E := E) R a)
    (hy : y ∈ intrinsicCore (E := E) R a) :
    riemannianEDistOf (intrinsicPullMetric g hEnorm p hloc)
      (loopTransport g hEnorm p hL ha hfit hloc c hc hcLen x hx)
      (loopTransport g hEnorm p hL ha hfit hloc c hc hcLen y hy) ≤
      riemannianEDistOf (intrinsicPullMetric g hEnorm p hloc) x y := by
  classical
  let gPull := intrinsicPullMetric (I := I) g hEnorm p hloc
  let : RiemannianBundle
      (fun z : intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.toRiemannianMetric⟩
  obtain ⟨join, hjoin, _⟩ :=
    intrinsicCore_jensen_min (I := I) g hEnorm p hR h4aR hloc
      hK hsmall hRm
  have hspec := hjoin x hx y hy
  let γp : Path x y := {
    toFun := fun t => join x y t
    continuous_toFun := hspec.1.continuous.comp continuous_subtype_val
    source' := hspec.2.2.1
    target' := hspec.2.2.2.1 }
  let γ : Real → intrinsicPullBall (E := E) R := γp.extend
  have hγC1 :
      ContMDiffOn 𝓘(Real, Real) 𝓘(Real, E) 1 γ
        (Set.Icc (0 : Real) 1) := by
    refine (hspec.1.of_le (by decide)).contMDiffOn.congr ?_
    intro t ht
    with_unfolding_all exact γp.extend_apply ht
  have hγcore :
      ∀ t : Real, γ t ∈ intrinsicCore (E := E) R a := by
    intro t
    have htRange : γp.extend t ∈ Set.range γp.extend := ⟨t, rfl⟩
    rw [γp.extend_range] at htRange
    obtain ⟨u, hu⟩ := htRange
    change γp.extend t ∈ intrinsicCore (E := E) R a
    rw [← hu]
    exact hspec.2.2.2.2.2.2 u u.property
  have hjlen : γp.riemannianELength (I := 𝓘(Real, E)) =
      riemannianEDistOf gPull x y := by
    calc
      γp.riemannianELength (I := 𝓘(Real, E)) =
          Manifold.pathELength 𝓘(Real, E) (join x y) 0 1 := by
        apply Manifold.pathELength_congr
        intro t ht
        exact γp.extend_apply ht
      _ = riemannianEDistOf gPull x y :=
        coreJoin_len g hEnorm p hR h4aR hloc hjoin hx hy
  change riemannianEDistOf (intrinsicPullMetric g hEnorm p hloc)
    (loopTransport g hEnorm p hL ha hfit hloc c hc hcLen x hx)
    (loopTransport g hEnorm p hL ha hfit hloc c hc hcLen y hy) ≤
    riemannianEDistOf (intrinsicPullMetric g hEnorm p hloc) x y
  rw [transport_eq g hEnorm p hL ha hfit hloc c hc hcLen x hx,
    transport_eq g hEnorm p hL ha hfit hloc c hc hcLen y hy,
    pull_metric_eq g hEnorm p hloc]
  refine NormalCoordinates.riemannianEDistOf_loopTransport_le_of_path g p
    (complete_domain g hEnorm p R) (by rw [framed_exp_eq g hEnorm p]; exact hloc) c hc
    γp ?_ (fun t => transport_budget g hEnorm p hL ha hfit c hc hcLen (γ t) (hγcore t)) ?_
  · exact hγC1
  · have h := congrArg (fun gm : SmoothRiemannianMetric 𝓘(Real, E)
        (intrinsicPullBall (E := E) R) =>
        let : RiemannianBundle (TangentSpace 𝓘(Real, E) :
            intrinsicPullBall (E := E) R → Type _) := ⟨gm.toRiemannianMetric⟩
        γp.riemannianELength (I := 𝓘(Real, E)) = riemannianEDistOf gm x y)
      (pull_metric_eq g hEnorm p hloc)
    exact h.mp hjlen

attribute [-instance] Subtype.metricSpace Subtype.pseudoMetricSpace in
theorem loopTransport_nonexp
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    {x y : intrinsicPullBall (E := E) R}
    (hx : x ∈ intrinsicCore (E := E) R a)
    (hy : y ∈ intrinsicCore (E := E) R a) :
    let gPull := intrinsicPullMetric (I := I) g hEnorm p hloc
    letI : RiemannianBundle
        (fun z : intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨gPull.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun z : intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨gPull.inner, gPull.contMDiff.continuous, by intro z v w; rfl⟩
    letI : ConnectedSpace (intrinsicPullBall (E := E) R) :=
      Subtype.connectedSpace (isConnected_ball hR)
    letI : MetricSpace (intrinsicPullBall (E := E) R) :=
      HopfRinow.riemMetricSpace
        (I := 𝓘(Real, E)) (M := intrinsicPullBall (E := E) R)
    dist
        (loopTransport (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen x hx)
        (loopTransport (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen y hy) ≤
      dist x y := by
  classical
  let gPull := intrinsicPullMetric (I := I) g hEnorm p hloc
  let : RiemannianBundle
      (fun z : intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E
      (fun z : intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.inner, gPull.contMDiff.continuous, by intro z v w; rfl⟩
  let : ConnectedSpace (intrinsicPullBall (E := E) R) :=
    Subtype.connectedSpace (isConnected_ball hR)
  let : MetricSpace (intrinsicPullBall (E := E) R) :=
    HopfRinow.riemMetricSpace
      (I := 𝓘(Real, E)) (M := intrinsicPullBall (E := E) R)
  have hed := transport_edist_le g hEnorm p hR h4aR hL ha hfit hloc
    hK hsmall hRm c hc hcLen hx hy
  have hedReal :
      (riemannianEDist 𝓘(Real, E)
        (loopTransport (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen x hx)
        (loopTransport (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen y hy)).toReal ≤
      (riemannianEDist 𝓘(Real, E) x y).toReal :=
    ENNReal.toReal_mono
      (riemannianEDist_ne_top (I := 𝓘(Real, E)) x y) hed
  calc
    dist
          (loopTransport (I := I) g hEnorm p hL ha hfit hloc
            c hc hcLen x hx)
          (loopTransport (I := I) g hEnorm p hL ha hfit hloc
            c hc hcLen y hy) =
        (riemannianEDist 𝓘(Real, E)
          (loopTransport (I := I) g hEnorm p hL ha hfit hloc
            c hc hcLen x hx)
          (loopTransport (I := I) g hEnorm p hL ha hfit hloc
            c hc hcLen y hy)).toReal :=
      HopfRinow.riemMetric_dist_eq
        (I := 𝓘(Real, E)) (M := intrinsicPullBall (E := E) R) _ _
    _ ≤ (riemannianEDist 𝓘(Real, E) x y).toReal := hedReal
    _ = dist x y :=
      (HopfRinow.riemMetric_dist_eq
        (I := 𝓘(Real, E)) (M := intrinsicPullBall (E := E) R) x y).symm

attribute [-instance] Subtype.metricSpace Subtype.pseudoMetricSpace in
theorem loopIter_nonexp
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (n : Nat) {x y : intrinsicPullBall (E := E) R}
    (hx :
      ∀ k < n,
        ((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen)^[k]) x ∈ intrinsicCore (E := E) R a)
    (hy :
      ∀ k < n,
        ((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen)^[k]) y ∈ intrinsicCore (E := E) R a) :
    let gPull := intrinsicPullMetric (I := I) g hEnorm p hloc
    letI : RiemannianBundle
        (fun z : intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨gPull.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun z : intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨gPull.inner, gPull.contMDiff.continuous, by intro z v w; rfl⟩
    letI : ConnectedSpace (intrinsicPullBall (E := E) R) :=
      Subtype.connectedSpace (isConnected_ball hR)
    letI : MetricSpace (intrinsicPullBall (E := E) R) :=
      HopfRinow.riemMetricSpace
        (I := 𝓘(Real, E)) (M := intrinsicPullBall (E := E) R)
    dist
        (((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen)^[n]) x)
        (((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen)^[n]) y) ≤
      dist x y := by
  let gPull := intrinsicPullMetric (I := I) g hEnorm p hloc
  let : RiemannianBundle
      (fun z : intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E
      (fun z : intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.inner, gPull.contMDiff.continuous, by intro z v w; rfl⟩
  let : ConnectedSpace (intrinsicPullBall (E := E) R) :=
    Subtype.connectedSpace (isConnected_ball hR)
  let : MetricSpace (intrinsicPullBall (E := E) R) :=
    HopfRinow.riemMetricSpace
      (I := 𝓘(Real, E)) (M := intrinsicPullBall (E := E) R)
  let T : intrinsicPullBall (E := E) R → intrinsicPullBall (E := E) R :=
    loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen
  change dist ((T^[n]) x) ((T^[n]) y) ≤ dist x y
  induction n with
  | zero =>
      simp
  | succ n ih =>
      have hxn : (T^[n]) x ∈ intrinsicCore (E := E) R a :=
        hx n (Nat.lt_succ_self n)
      have hyn : (T^[n]) y ∈ intrinsicCore (E := E) R a :=
        hy n (Nat.lt_succ_self n)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      calc
        dist (T ((T^[n]) x)) (T ((T^[n]) y)) =
            dist
              (loopTransport (I := I) g hEnorm p hL ha hfit hloc
                c hc hcLen ((T^[n]) x) hxn)
              (loopTransport (I := I) g hEnorm p hL ha hfit hloc
                c hc hcLen ((T^[n]) y) hyn) := by
                  exact congrArg₂ dist
                    (loopTransportExt_eq (I := I) g hEnorm p
                      hL ha hfit hloc c hc hcLen ((T^[n]) x) hxn)
                    (loopTransportExt_eq (I := I) g hEnorm p
                      hL ha hfit hloc c hc hcLen ((T^[n]) y) hyn)
        _ ≤ dist ((T^[n]) x) ((T^[n]) y) :=
          loopTransport_nonexp (I := I) g hEnorm p hR h4aR
            hL ha hfit hloc hK hsmall hRm c hc hcLen hxn hyn
        _ ≤ dist x y :=
          ih (fun k hk => hx k (hk.trans (Nat.lt_succ_self n)))
            (fun k hk => hy k (hk.trans (Nat.lt_succ_self n)))

theorem loopTransport_ne
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1)
    (hA : A.toFun 1 ≠ 0)
    (z : intrinsicPullBall (E := E) R)
    (hz : z ∈ intrinsicCore (E := E) R a) :
    loopTransport (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen z hz ≠ z := by
  rw [transport_eq g hEnorm p hL ha hfit hloc c hc hcLen z hz]
  have hR : 0 < R := (add_nonneg hL ha).trans_lt hfit
  have hcR : c.riemannianELength (I := I) < ENNReal.ofReal R :=
    hcLen.trans ((ENNReal.ofReal_lt_ofReal_iff hR).mpr (by linarith))
  apply NormalCoordinates.loopTransport_ne_of_lift_end_ne
  · rw [framed_exp_eq g hEnorm p]
    exact ⟨A.contDiff.continuousOn, A.start,
      fun t ht => ⟨A.maps_ball hR hcR ht, A.lifts ht⟩⟩
  · exact hA

attribute [-instance] Subtype.metricSpace Subtype.pseudoMetricSpace in
theorem intrinsicCore_center
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R a r K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (points : ι → intrinsicPullBall (E := E) R)
    (hr : 0 < r) (h2ra : 2 * r < a)
    (hpts : ∀ i : ι, ‖(points i : E)‖ < r) :
    let gPull := intrinsicPullMetric (I := I) g hEnorm p hloc
    letI : RiemannianBundle
        (fun z : intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨gPull.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun z : intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨gPull.inner, gPull.contMDiff.continuous, by intro z v w; rfl⟩
    letI : ConnectedSpace (intrinsicPullBall (E := E) R) :=
      Subtype.connectedSpace (isConnected_ball hR)
    letI : MetricSpace (intrinsicPullBall (E := E) R) :=
      HopfRinow.riemMetricSpace
        (I := 𝓘(Real, E)) (M := intrinsicPullBall (E := E) R)
    ∃ c ∈ intrinsicCore (E := E) R a,
      (∀ z : intrinsicPullBall (E := E) R,
        CenterOfMass.metricEnergy (fun _ : ι => (1 : Real)) points c ≤
          CenterOfMass.metricEnergy (fun _ : ι => (1 : Real)) points z) ∧
      ∀ y : intrinsicPullBall (E := E) R,
        (∀ z : intrinsicPullBall (E := E) R,
          CenterOfMass.metricEnergy (fun _ : ι => (1 : Real)) points y ≤
            CenterOfMass.metricEnergy (fun _ : ι => (1 : Real)) points z) →
        y = c := by
  classical
  let gPull := intrinsicPullMetric (I := I) g hEnorm p hloc
  let : RiemannianBundle
      (fun z : intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E
      (fun z : intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.inner, gPull.contMDiff.continuous, by intro z v w; rfl⟩
  let : ConnectedSpace (intrinsicPullBall (E := E) R) :=
    Subtype.connectedSpace (isConnected_ball hR)
  let : MetricSpace (intrinsicPullBall (E := E) R) :=
    HopfRinow.riemMetricSpace
      (I := 𝓘(Real, E)) (M := intrinsicPullBall (E := E) R)
  let z₀ := intrinsicZero (E := E) hR
  have ha : 0 < a := by linarith
  have haR : a < R := by linarith
  have hra : r < a := by linarith
  have hzeroDist :
      ∀ q : intrinsicPullBall (E := E) R, dist z₀ q = ‖(q : E)‖ := by
    intro q
    calc
      dist z₀ q =
          (riemannianEDist 𝓘(Real, E) z₀ q).toReal :=
        HopfRinow.riemMetric_dist_eq
          (I := 𝓘(Real, E))
          (M := intrinsicPullBall (E := E) R) z₀ q
      _ = (riemannianEDistOf
          (I := 𝓘(Real, E)) gPull z₀ q).toReal := rfl
      _ = (ENNReal.ofReal ‖(q : E)‖).toReal := by
        rw [intrinsicPull_dist_zero (I := I) g hEnorm p hR hloc q]
      _ = ‖(q : E)‖ := ENNReal.toReal_ofReal (norm_nonneg _)
  have hptsCore : ∀ i : ι, points i ∈ intrinsicCore (E := E) R a := by
    intro i
    exact (hpts i).le.trans hra.le
  obtain ⟨join, hjensen⟩ :=
    intrinsicCore_jensen (I := I) g hEnorm p hR h4aR hloc hK hsmall hRm
  have hfar :
      ∀ q : intrinsicPullBall (E := E) R,
        q ∉ intrinsicCore (E := E) R a → 2 * r ≤ dist z₀ q := by
    intro q hq
    have haq : a < ‖(q : E)‖ := by
      rw [mem_intrCore] at hq
      exact lt_of_not_ge hq
    rw [hzeroDist q]
    linarith
  let i₀ : ι := Classical.choice inferInstance
  exact CenterOfMass.exists_unique_global
    (fun _ : ι => (1 : Real)) points
    (intrinsicCore_compact (E := E) haR)
    (intrinsicZero_mem (E := E) hR ha.le) hr
    (fun i => by
      rw [hzeroDist (points i)]
      exact hpts i)
    hfar (fun _ => by norm_num) ⟨i₀, by norm_num⟩
    (fun i => hjensen (points i) (hptsCore i))

attribute [-instance] Subtype.metricSpace Subtype.pseudoMetricSpace in
theorem intrinsicCycle_center
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hL : 0 < L)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    {n : Nat} [NeZero n]
    (points : Fin n → intrinsicPullBall (E := E) R)
    (hptsCore : ∀ i, points i ∈ intrinsicCore (E := E) R a) :
    let gPull := intrinsicPullMetric (I := I) g hEnorm p hloc
    letI : RiemannianBundle
        (fun z : intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨gPull.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun z : intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨gPull.inner, gPull.contMDiff.continuous, by intro z v w; rfl⟩
    letI : ConnectedSpace (intrinsicPullBall (E := E) R) :=
      Subtype.connectedSpace (isConnected_ball hR)
    letI : MetricSpace (intrinsicPullBall (E := E) R) :=
      HopfRinow.riemMetricSpace
        (I := 𝓘(Real, E)) (M := intrinsicPullBall (E := E) R)
    ∀ (_ :
        ∀ i, dist (points 0) (points i) ≤ (i.val : Real) * L)
      (_ :
        ∀ q : intrinsicPullBall (E := E) R,
          q ∉ intrinsicCore (E := E) R a →
            (n : Real) * L < dist (points 0) q),
      ∃ c ∈ intrinsicCore (E := E) R a,
      (∀ z : intrinsicPullBall (E := E) R,
        CenterOfMass.metricEnergy (fun _ : Fin n => (1 : Real)) points c ≤
          CenterOfMass.metricEnergy (fun _ : Fin n => (1 : Real)) points z) ∧
      ∀ y : intrinsicPullBall (E := E) R,
        (∀ z : intrinsicPullBall (E := E) R,
          CenterOfMass.metricEnergy (fun _ : Fin n => (1 : Real)) points y ≤
            CenterOfMass.metricEnergy (fun _ : Fin n => (1 : Real)) points z) →
        y = c := by
  classical
  let gPull := intrinsicPullMetric (I := I) g hEnorm p hloc
  let : RiemannianBundle
      (fun z : intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E
      (fun z : intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.inner, gPull.contMDiff.continuous, by intro z v w; rfl⟩
  let : ConnectedSpace (intrinsicPullBall (E := E) R) :=
    Subtype.connectedSpace (isConnected_ball hR)
  let : MetricSpace (intrinsicPullBall (E := E) R) :=
    HopfRinow.riemMetricSpace
      (I := 𝓘(Real, E)) (M := intrinsicPullBall (E := E) R)
  dsimp only
  intro hgraded hfar
  have haR : a < R := by
    linarith
  obtain ⟨join, hjensen⟩ :=
    intrinsicCore_jensen (I := I) g hEnorm p hR h4aR hloc hK hsmall hRm
  have henergy :
      ∀ q : intrinsicPullBall (E := E) R,
        q ∉ intrinsicCore (E := E) R a →
          CenterOfMass.metricEnergy
              (fun _ : Fin n => (1 : Real)) points (points 0) <
            CenterOfMass.metricEnergy
              (fun _ : Fin n => (1 : Real)) points q := by
    intro q hq
    have hterm :
        ∀ i : Fin n,
          dist (points 0) (points i) ^ 2 <
            dist q (points i.rev) ^ 2 := by
      intro i
      have hval :
          i.val + i.rev.val + 1 = n := by
        simp only [Fin.rev, Fin.val_mk]
        omega
      have hpair :
          (i.val : Real) * L + (i.rev.val : Real) * L <
            (n : Real) * L := by
        have hvalReal :
            (i.val : Real) + (i.rev.val : Real) + 1 = (n : Real) := by
          exact_mod_cast hval
        nlinarith
      have htri :
          dist (points 0) q ≤
            dist (points 0) (points i.rev) + dist (points i.rev) q :=
        dist_triangle _ _ _
      have hdist :
          dist (points 0) (points i) < dist q (points i.rev) := by
        have hqfar := hfar q hq
        have hi := hgraded i
        have hirev := hgraded i.rev
        rw [dist_comm (points i.rev) q] at htri
        have hsum :
            (i.val : Real) * L + (i.rev.val : Real) * L <
              dist (points 0) (points i.rev) + dist q (points i.rev) :=
          (hpair.trans hqfar).trans_le htri
        have hiright :
            (i.val : Real) * L < dist q (points i.rev) := by
          linarith
        exact hi.trans_lt hiright
      exact (sq_lt_sq₀ dist_nonneg dist_nonneg).mpr hdist
    have hsum :
        (∑ i : Fin n, dist (points 0) (points i) ^ 2) <
          ∑ i : Fin n, dist q (points i.rev) ^ 2 := by
      apply Finset.sum_lt_sum
      · intro i _
        exact (hterm i).le
      · exact ⟨0, Finset.mem_univ _, hterm 0⟩
    have hrev :
        (∑ i : Fin n, dist q (points i.rev) ^ 2) =
          ∑ i : Fin n, dist q (points i) ^ 2 := by
      simpa only [Fin.revPerm_apply] using
        (Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin n))
          (fun i : Fin n => dist q (points i) ^ 2))
    unfold CenterOfMass.metricEnergy
    apply mul_lt_mul_of_pos_left _ (by norm_num)
    simpa only [one_mul] using hsum.trans_eq hrev
  exact CenterOfMass.exists_global_of_lt
    (fun _ : Fin n => (1 : Real)) points
    (intrinsicCore_compact (E := E) haR) (hptsCore 0)
    henergy (fun _ => by norm_num) ⟨0, by norm_num⟩
    (fun i => hjensen (points i) (hptsCore i))

attribute [-instance] Subtype.metricSpace Subtype.pseudoMetricSpace in
theorem intrinsicCycle_not_fin
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hL : 0 ≤ L) (hLpos : 0 < L) (ha : 0 ≤ a)
    (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1)
    (hA : A.toFun 1 ≠ 0)
    {n : Nat} [NeZero n]
    (points : Fin n → intrinsicPullBall (E := E) R)
    (hptsCore : ∀ i, points i ∈ intrinsicCore (E := E) R a) :
    let gPull := intrinsicPullMetric (I := I) g hEnorm p hloc
    letI : RiemannianBundle
        (fun z : intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨gPull.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun z : intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨gPull.inner, gPull.contMDiff.continuous, by intro z v w; rfl⟩
    letI : ConnectedSpace (intrinsicPullBall (E := E) R) :=
      Subtype.connectedSpace (isConnected_ball hR)
    letI : MetricSpace (intrinsicPullBall (E := E) R) :=
      HopfRinow.riemMetricSpace
        (I := 𝓘(Real, E)) (M := intrinsicPullBall (E := E) R)
    ∀ (_ :
        ∀ i, dist (points 0) (points i) ≤ (i.val : Real) * L)
      (_ :
        ∀ q : intrinsicPullBall (E := E) R,
          q ∉ intrinsicCore (E := E) R a →
            (n : Real) * L < dist (points 0) q)
      (e : Equiv.Perm (Fin n)),
      ¬ ∀ i : Fin n,
        loopTransport (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen (points i) (hptsCore i) = points (e i) := by
  classical
  let gPull := intrinsicPullMetric (I := I) g hEnorm p hloc
  let : RiemannianBundle
      (fun z : intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E
      (fun z : intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.inner, gPull.contMDiff.continuous, by intro z v w; rfl⟩
  let : ConnectedSpace (intrinsicPullBall (E := E) R) :=
    Subtype.connectedSpace (isConnected_ball hR)
  let : MetricSpace (intrinsicPullBall (E := E) R) :=
    HopfRinow.riemMetricSpace
      (I := 𝓘(Real, E)) (M := intrinsicPullBall (E := E) R)
  dsimp only
  intro hgraded hfar e hperm
  obtain ⟨z, hz, hzmin, hzuniq⟩ :=
    intrinsicCycle_center (I := I) g hEnorm p hR h4aR hLpos
      hloc hK hsmall hRm points hptsCore hgraded hfar
  let T : intrinsicPullBall (E := E) R → intrinsicPullBall (E := E) R :=
    fun q =>
      if hq : q ∈ intrinsicCore (E := E) R a then
        loopTransport (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen q hq
      else q
  have hTpts : ∀ i : Fin n, T (points i) = points (e i) := by
    intro i
    simp only [T, dite_eq_left (hptsCore i)]
    exact hperm i
  have hTdist :
      ∀ i : Fin n, dist (T z) (T (points i)) ≤ dist z (points i) := by
    intro i
    simp only [T, dite_eq_left hz, dite_eq_left (hptsCore i)]
    exact
      loopTransport_nonexp (I := I) g hEnorm p hR h4aR
        hL ha hfit hloc hK hsmall hRm c hc hcLen hz (hptsCore i)
  have hfixT : T z = z :=
    CenterOfMass.fixed_of_nonexp
      (fun _ : Fin n => (1 : Real)) points T e z hzmin hzuniq
      (fun _ => by norm_num) (fun _ => rfl) hTpts hTdist
  have hfix :
      loopTransport (I := I) g hEnorm p hL ha hfit hloc
        c hc hcLen z hz = z := by
    simpa only [T, dite_eq_left hz] using hfixT
  exact
    (loopTransport_ne (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen A hA z hz) hfix

attribute [-instance] Subtype.metricSpace Subtype.pseudoMetricSpace in
theorem intrinsicOrbit_not_finite
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a r K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1)
    (hA : A.toFun 1 ≠ 0)
    {ι : Type*} [Finite ι] [Nonempty ι]
    (points : ι → intrinsicPullBall (E := E) R)
    (hr : 0 < r) (h2ra : 2 * r < a)
    (hpts : ∀ i : ι, ‖(points i : E)‖ < r)
    (e : ι ≃ ι) :
    let gPull := intrinsicPullMetric (I := I) g hEnorm p hloc
    letI : RiemannianBundle
        (fun z : intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨gPull.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun z : intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨gPull.inner, gPull.contMDiff.continuous, by intro z v w; rfl⟩
    letI : ConnectedSpace (intrinsicPullBall (E := E) R) :=
      Subtype.connectedSpace (isConnected_ball hR)
    letI : MetricSpace (intrinsicPullBall (E := E) R) :=
      HopfRinow.riemMetricSpace
        (I := 𝓘(Real, E)) (M := intrinsicPullBall (E := E) R)
    ¬ ∀ i : ι, ∀ hi : points i ∈ intrinsicCore (E := E) R a,
      loopTransport (I := I) g hEnorm p hL ha hfit hloc
        c hc hcLen (points i) hi = points (e i) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let gPull := intrinsicPullMetric (I := I) g hEnorm p hloc
  let : RiemannianBundle
      (fun z : intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E
      (fun z : intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.inner, gPull.contMDiff.continuous, by intro z v w; rfl⟩
  let : ConnectedSpace (intrinsicPullBall (E := E) R) :=
    Subtype.connectedSpace (isConnected_ball hR)
  let : MetricSpace (intrinsicPullBall (E := E) R) :=
    HopfRinow.riemMetricSpace
      (I := 𝓘(Real, E)) (M := intrinsicPullBall (E := E) R)
  change
    ¬ ∀ i : ι, ∀ hi : points i ∈ intrinsicCore (E := E) R a,
      loopTransport (I := I) g hEnorm p hL ha hfit hloc
        c hc hcLen (points i) hi = points (e i)
  intro hperm
  have hra : r < a := by linarith
  have hptsCore :
      ∀ i : ι, points i ∈ intrinsicCore (E := E) R a := by
    intro i
    exact (hpts i).le.trans hra.le
  obtain ⟨z, hz, hzmin, hzuniq⟩ :=
    intrinsicCore_center (I := I) g hEnorm p hR h4aR hloc
      hK hsmall hRm points hr h2ra hpts
  let T : intrinsicPullBall (E := E) R → intrinsicPullBall (E := E) R :=
    fun q =>
      if hq : q ∈ intrinsicCore (E := E) R a then
        loopTransport (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen q hq
      else q
  have hTpts :
      ∀ i : ι, T (points i) = points (e i) := by
    intro i
    simp only [T, dite_eq_left (hptsCore i)]
    exact hperm i (hptsCore i)
  have hTdist :
      ∀ i : ι, dist (T z) (T (points i)) ≤ dist z (points i) := by
    intro i
    simp only [T, dite_eq_left hz, dite_eq_left (hptsCore i)]
    exact
      loopTransport_nonexp (I := I) g hEnorm p hR h4aR
        hL ha hfit hloc hK hsmall hRm c hc hcLen hz (hptsCore i)
  have hfixT : T z = z :=
    CenterOfMass.fixed_of_nonexp
      (fun _ : ι => (1 : Real)) points T e z hzmin hzuniq
      (fun _ => by norm_num) (fun _ => rfl) hTpts hTdist
  have hfix :
      loopTransport (I := I) g hEnorm p hL ha hfit hloc
        c hc hcLen z hz = z := by
    simpa only [T, dite_eq_left hz] using hfixT
  exact
    (loopTransport_ne (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen A hA z hz) hfix

theorem intrinsicIter_ne
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a r K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1)
    (hA : A.toFun 1 ≠ 0)
    {n : Nat} [NeZero n]
    (hr : 0 < r) (h2ra : 2 * r < a)
    (q : intrinsicPullBall (E := E) R)
    (hiter :
      ∀ j < n,
        ‖(((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen)^[j]) q : E)‖ < r) :
    ((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen)^[n]) q ≠ q := by
  classical
  let T : intrinsicPullBall (E := E) R → intrinsicPullBall (E := E) R :=
    loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen
  change (T^[n]) q ≠ q
  intro hperiod
  let points : ZMod n → intrinsicPullBall (E := E) R :=
    fun i => (T^[i.val]) q
  have hpts :
      ∀ i : ZMod n, ‖(points i : E)‖ < r := by
    intro i
    exact hiter i.val (ZMod.val_lt i)
  have hnot :
      ¬ ∀ i : ZMod n,
        ∀ hi : points i ∈ intrinsicCore (E := E) R a,
          loopTransport (I := I) g hEnorm p hL ha hfit hloc
            c hc hcLen (points i) hi =
              points ((Equiv.addRight (1 : ZMod n)) i) := by
    simpa only using
      (intrinsicOrbit_not_finite (I := I) g hEnorm p hR h4aR
        hL ha hfit hloc hK hsmall hRm c hc hcLen A hA
        points hr h2ra hpts (Equiv.addRight (1 : ZMod n)))
  apply hnot
  intro i hi
  rw [← loopTransportExt_eq (I := I) g hEnorm p hL ha hfit hloc
    c hc hcLen (points i) hi]
  change T ((T^[i.val]) q) =
    (T^[((Equiv.addRight (1 : ZMod n)) i).val]) q
  rw [← Function.iterate_succ_apply' T i.val q]
  have hval :
      ((Equiv.addRight (1 : ZMod n)) i).val =
        (i.val + 1) % n := by
    change (i + 1).val = (i.val + 1) % n
    rw [ZMod.val_add]
    have hone : ZMod.val (1 : ZMod n) = 1 % n := by
      simpa using ZMod.val_natCast n 1
    rw [hone]
    by_cases hn1 : n = 1
    · subst n
      norm_num
    · have h1n : 1 < n := by
        have hnPos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
        omega
      rw [Nat.mod_eq_of_lt h1n]
  rw [hval]
  by_cases hiNext : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hiNext]
  · have hiEq : i.val + 1 = n := by
      have hiLt := ZMod.val_lt i
      omega
    have hmod : (i.val + 1) % n = 0 := by
      rw [hiEq, Nat.mod_self]
    rw [hmod, Function.iterate_zero_apply]
    have hiSucc : i.val.succ = n := by
      omega
    rw [hiSucc, hperiod]

theorem intrinsicIter_ne_of_lt
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a r K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1)
    (hA : A.toFun 1 ≠ 0)
    {i j : Nat} (hij : i < j)
    (hr : 0 < r) (h2ra : 2 * r < a)
    (q : intrinsicPullBall (E := E) R)
    (hiter :
      ∀ k < j,
        ‖(((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen)^[k]) q : E)‖ < r) :
    ((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen)^[i]) q ≠
      ((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
        c hc hcLen)^[j]) q := by
  let T : intrinsicPullBall (E := E) R → intrinsicPullBall (E := E) R :=
    loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen
  change (T^[i]) q ≠ (T^[j]) q
  intro heq
  have hnPos : 0 < j - i := Nat.sub_pos_of_lt hij
  let : NeZero (j - i) := ⟨Nat.ne_of_gt hnPos⟩
  have hsub :
      ∀ m < j - i,
        ‖((T^[m]) ((T^[i]) q) : E)‖ < r := by
    intro m hm
    rw [← Function.iterate_add_apply]
    have hmj : m + i < j := by
      omega
    exact hiter (m + i) hmj
  have hcycle :
      (T^[j - i]) ((T^[i]) q) = (T^[i]) q := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
    exact heq.symm
  exact
    (intrinsicIter_ne (I := I) g hEnorm p hR h4aR hL ha hfit hloc
      hK hsmall hRm c hc hcLen A hA (n := j - i)
      hr h2ra ((T^[i]) q) hsub) hcycle

theorem intrinsicIter_injective
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a r K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1)
    (hA : A.toFun 1 ≠ 0)
    (N : Nat) (hr : 0 < r) (h2ra : 2 * r < a)
    (hNL : (N : Real) * L < r) :
    Function.Injective
      (fun i : Fin (N + 1) =>
        ((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen)^[i.val]) (intrinsicZero (E := E) hR)) := by
  have hra : r < a := by
    linarith
  have hbound :
      ∀ k ≤ N,
        ‖(((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen)^[k]) (intrinsicZero (E := E) hR) : E)‖ < r := by
    intro k hk
    have hkCast : (k : Real) ≤ (N : Real) := by
      exact_mod_cast hk
    have hkMul : (k : Real) * L ≤ (N : Real) * L :=
      mul_le_mul_of_nonneg_right hkCast hL
    have hka : (k : Real) * L < a :=
      (hkMul.trans_lt hNL).trans hra
    exact
      (intrinsicIter_norm (I := I) g hEnorm p hR hL ha hfit hloc
        c hc hcLen k hka).trans_lt (hkMul.trans_lt hNL)
  intro i j heq
  apply Fin.ext
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hij | hji
  · exact
      (intrinsicIter_ne_of_lt (I := I) g hEnorm p hR h4aR
        hL ha hfit hloc hK hsmall hRm c hc hcLen A hA
        hij hr h2ra (intrinsicZero (E := E) hR)
        (fun k hk =>
          hbound k
            (hk.le.trans (Nat.lt_succ_iff.mp j.isLt)))) heq
  · exact
      (intrinsicIter_ne_of_lt (I := I) g hEnorm p hR h4aR
        hL ha hfit hloc hK hsmall hRm c hc hcLen A hA
        hji hr h2ra (intrinsicZero (E := E) hR)
        (fun k hk =>
          hbound k
            (hk.le.trans (Nat.lt_succ_iff.mp i.isLt)))) heq.symm

attribute [-instance] Subtype.metricSpace Subtype.pseudoMetricSpace in
theorem intrinsicIter_injective_of_nonzero_frameLift
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1)
    (hA : A.toFun 1 ≠ 0)
    (N : Nat) (hNLa : (N : Real) * L < a) :
    Function.Injective
      (fun i : Fin (N + 1) =>
        ((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen)^[i.val]) (intrinsicZero (E := E) hR)) := by
  classical
  let gPull := intrinsicPullMetric (I := I) g hEnorm p hloc
  let : RiemannianBundle
      (fun z : intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E
      (fun z : intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.inner, gPull.contMDiff.continuous, by intro z v w; rfl⟩
  let : ConnectedSpace (intrinsicPullBall (E := E) R) :=
    Subtype.connectedSpace (isConnected_ball hR)
  let : MetricSpace (intrinsicPullBall (E := E) R) :=
    HopfRinow.riemMetricSpace
      (I := 𝓘(Real, E)) (M := intrinsicPullBall (E := E) R)
  let z₀ := intrinsicZero (E := E) hR
  let T : intrinsicPullBall (E := E) R → intrinsicPullBall (E := E) R :=
    loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen
  have hLpos : 0 < L := by
    exact ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hcLen)
  have hzeroDist :
      ∀ q : intrinsicPullBall (E := E) R, dist z₀ q = ‖(q : E)‖ := by
    intro q
    calc
      dist z₀ q =
          (riemannianEDist 𝓘(Real, E) z₀ q).toReal :=
        HopfRinow.riemMetric_dist_eq
          (I := 𝓘(Real, E))
          (M := intrinsicPullBall (E := E) R) z₀ q
      _ = (riemannianEDistOf
          (I := 𝓘(Real, E)) gPull z₀ q).toReal := rfl
      _ = (ENNReal.ofReal ‖(q : E)‖).toReal := by
        rw [intrinsicPull_dist_zero (I := I) g hEnorm p hR hloc q]
      _ = ‖(q : E)‖ := ENNReal.toReal_ofReal (norm_nonneg _)
  have hbound :
      ∀ k ≤ N, ‖((T^[k]) z₀ : E)‖ ≤ (k : Real) * L := by
    intro k hk
    have hkCast : (k : Real) ≤ (N : Real) := by
      exact_mod_cast hk
    have hkMul : (k : Real) * L ≤ (N : Real) * L :=
      mul_le_mul_of_nonneg_right hkCast hL
    exact
      intrinsicIter_norm (I := I) g hEnorm p hR hL ha hfit hloc
        c hc hcLen k (hkMul.trans_lt hNLa)
  have hcore :
      ∀ k ≤ N, (T^[k]) z₀ ∈ intrinsicCore (E := E) R a := by
    intro k hk
    rw [mem_intrCore]
    exact (hbound k hk).trans (by
      have hkCast : (k : Real) ≤ (N : Real) := by
        exact_mod_cast hk
      exact
        (mul_le_mul_of_nonneg_right hkCast hL).trans
          (hNLa.le))
  have hdistinct :
      ∀ {i j : Nat}, i < j → j ≤ N → (T^[i]) z₀ ≠ (T^[j]) z₀ := by
    intro i j hij hjN heq
    let n : Nat := j - i
    have hnPos : 0 < n := by
      dsimp only [n]
      exact Nat.sub_pos_of_lt hij
    let : NeZero n := ⟨Nat.ne_of_gt hnPos⟩
    let points : Fin n → intrinsicPullBall (E := E) R :=
      fun k => (T^[i + k.val]) z₀
    have hptsCore :
        ∀ k : Fin n, points k ∈ intrinsicCore (E := E) R a := by
      intro k
      have hikj : i + k.val < j := by
        dsimp only [n] at k
        omega
      exact hcore (i + k.val) (hikj.le.trans hjN)
    have hgraded :
        ∀ k : Fin n,
          dist (points 0) (points k) ≤ (k.val : Real) * L := by
      intro k
      have hiN : i ≤ N := hij.le.trans hjN
      have hkN : k.val ≤ N := by
        have hikj : i + k.val < j := by
          dsimp only [n] at k
          omega
        omega
      have hxCore :
          ∀ m < i, (T^[m]) z₀ ∈ intrinsicCore (E := E) R a := by
        intro m hm
        exact hcore m (hm.le.trans hiN)
      have hyCore :
          ∀ m < i,
            (T^[m]) ((T^[k.val]) z₀) ∈
              intrinsicCore (E := E) R a := by
        intro m hm
        rw [← Function.iterate_add_apply]
        have hmkj : m + k.val < j := by
          have hklt : k.val < n := k.isLt
          dsimp only [n] at hklt
          omega
        exact hcore (m + k.val) (hmkj.le.trans hjN)
      have hnonexp :
          dist ((T^[i]) z₀) ((T^[i]) ((T^[k.val]) z₀)) ≤
            dist z₀ ((T^[k.val]) z₀) := by
        simpa only [T] using
          (loopIter_nonexp (I := I) g hEnorm p hR h4aR
            hL ha hfit hloc hK hsmall hRm c hc hcLen i
            hxCore hyCore)
      change
        dist ((T^[i + 0]) z₀) ((T^[i + k.val]) z₀) ≤
          (k.val : Real) * L
      rw [Nat.add_zero, Function.iterate_add_apply]
      exact hnonexp.trans ((hzeroDist _).trans_le (hbound k.val hkN))
    have hfar :
        ∀ q : intrinsicPullBall (E := E) R,
          q ∉ intrinsicCore (E := E) R a →
            (n : Real) * L < dist (points 0) q := by
      intro q hq
      have haq : a < ‖(q : E)‖ := by
        rw [mem_intrCore] at hq
        exact lt_of_not_ge hq
      have hiN : i ≤ N := hij.le.trans hjN
      have hiDist :
          dist z₀ (points 0) ≤ (i : Real) * L := by
        change dist z₀ ((T^[i + 0]) z₀) ≤ (i : Real) * L
        rw [Nat.add_zero, hzeroDist]
        exact hbound i hiN
      have hjCast : (j : Real) ≤ (N : Real) := by
        exact_mod_cast hjN
      have hjMul : (j : Real) * L ≤ (N : Real) * L :=
        mul_le_mul_of_nonneg_right hjCast hL
      have hnAdd : n + i = j := by
        dsimp only [n]
        omega
      have hnAddReal : (n : Real) + (i : Real) = (j : Real) := by
        exact_mod_cast hnAdd
      have hnMul :
          (n : Real) * L + (i : Real) * L = (j : Real) * L := by
        nlinarith
      have htri :
          dist z₀ q ≤ dist z₀ (points 0) + dist (points 0) q :=
        dist_triangle _ _ _
      rw [hzeroDist q] at htri
      linarith
    let e : Equiv.Perm (Fin n) := Equiv.addRight (1 : Fin n)
    have hnot :
        ¬ ∀ k : Fin n,
          loopTransport (I := I) g hEnorm p hL ha hfit hloc
            c hc hcLen (points k) (hptsCore k) = points (e k) := by
      simpa only using
        (intrinsicCycle_not_fin (I := I) g hEnorm p hR h4aR
          hL hLpos ha hfit hloc hK hsmall hRm c hc hcLen A hA
          points hptsCore hgraded hfar e)
    apply hnot
    intro k
    rw [← loopTransportExt_eq (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen (points k) (hptsCore k)]
    change T ((T^[i + k.val]) z₀) =
      (T^[i + (e k).val]) z₀
    rw [← Function.iterate_succ_apply' T (i + k.val) z₀]
    have hval : (e k).val = (k.val + 1) % n := by
      change ((k + 1 : Fin n).val) = (k.val + 1) % n
      simp only [Fin.val_add, Fin.val_one']
      calc
        (k.val + 1 % n) % n =
            (k.val % n + 1 % n) % n := by
              rw [Nat.mod_eq_of_lt k.isLt]
        _ = (k.val + 1) % n := (Nat.add_mod k.val 1 n).symm
    rw [hval]
    by_cases hkNext : k.val + 1 < n
    · rw [Nat.mod_eq_of_lt hkNext]
      congr 1
    · have hkEq : k.val + 1 = n := by
        omega
      have hmod : (k.val + 1) % n = 0 := by
        rw [hkEq, Nat.mod_self]
      rw [hmod, Nat.add_zero]
      have hlast : (i + k.val).succ = j := by
        omega
      rw [hlast]
      exact heq.symm
  intro i j heq
  apply Fin.ext
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hij | hji
  · exact
      (hdistinct hij (Nat.lt_succ_iff.mp j.isLt)) heq
  · exact
      (hdistinct hji (Nat.lt_succ_iff.mp i.isLt)) heq.symm

theorem intrinsicIter_family
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a r K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1)
    (hA : A.toFun 1 ≠ 0)
    (N : Nat) (hr : 0 < r) (h2ra : 2 * r < a)
    (hNL : (N : Real) * L < r) :
    let points : Fin (N + 1) → intrinsicPullBall (E := E) R :=
      fun i =>
        ((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen)^[i.val]) (intrinsicZero (E := E) hR)
    Function.Injective points ∧
      (∀ i, intrinsicFramedExp (I := I) g hEnorm p (points i : E) = p) ∧
      ∀ i, ‖(points i : E)‖ ≤ (i.val : Real) * L := by
  dsimp only
  refine ⟨intrinsicIter_injective (I := I) g hEnorm p hR h4aR
    hL ha hfit hloc hK hsmall hRm c hc hcLen A hA N hr h2ra hNL,
    ?_, ?_⟩
  · intro i
    exact intrinsicIter_exp (I := I) g hEnorm p hR hL ha hfit hloc
      c hc hcLen i.val
  · intro i
    have hiN : i.val ≤ N := Nat.lt_succ_iff.mp i.isLt
    have hiCast : (i.val : Real) ≤ (N : Real) := by
      exact_mod_cast hiN
    have hiMul : (i.val : Real) * L ≤ (N : Real) * L :=
      mul_le_mul_of_nonneg_right hiCast hL
    have hra : r < a := by
      linarith
    have hia : (i.val : Real) * L < a :=
      (hiMul.trans_lt hNL).trans hra
    exact intrinsicIter_norm (I := I) g hEnorm p hR hL ha hfit hloc
      c hc hcLen i.val hia

theorem intrinsicIter_family_of_nonzero_frameLift
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1)
    (hA : A.toFun 1 ≠ 0)
    (N : Nat) (hNLa : (N : Real) * L < a) :
    let points : Fin (N + 1) → intrinsicPullBall (E := E) R :=
      fun i =>
        ((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen)^[i.val]) (intrinsicZero (E := E) hR)
    Function.Injective points ∧
      (∀ i, intrinsicFramedExp (I := I) g hEnorm p (points i : E) = p) ∧
      ∀ i, ‖(points i : E)‖ ≤ (i.val : Real) * L := by
  dsimp only
  refine ⟨intrinsicIter_injective_of_nonzero_frameLift (I := I) g hEnorm p hR h4aR
    hL ha hfit hloc hK hsmall hRm c hc hcLen A hA N hNLa,
    ?_, ?_⟩
  · intro i
    exact intrinsicIter_exp (I := I) g hEnorm p hR hL ha hfit hloc
      c hc hcLen i.val
  · intro i
    have hiN : i.val ≤ N := Nat.lt_succ_iff.mp i.isLt
    have hiCast : (i.val : Real) ≤ (N : Real) := by
      exact_mod_cast hiN
    have hiMul : (i.val : Real) * L ≤ (N : Real) * L :=
      mul_le_mul_of_nonneg_right hiCast hL
    exact intrinsicIter_norm (I := I) g hEnorm p hR hL ha hfit hloc
      c hc hcLen i.val (hiMul.trans_lt hNLa)

theorem intrinsicFiber_encard_ge_of_nonzero_frameLift
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1)
    (hA : A.toFun 1 ≠ 0)
    (N : Nat) (hNLa : (N : Real) * L < a) :
    (N + 1 : ENat) ≤
      (intrinsicFiber (I := I) g hEnorm p p a).encard := by
  let points : Fin (N + 1) → intrinsicPullBall (E := E) R :=
    fun i =>
      ((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
        c hc hcLen)^[i.val]) (intrinsicZero (E := E) hR)
  have hfamily :
      Function.Injective points ∧
        (∀ i, intrinsicFramedExp (I := I) g hEnorm p (points i : E) = p) ∧
        ∀ i, ‖(points i : E)‖ ≤ (i.val : Real) * L := by
    simpa only [points] using
      (intrinsicIter_family_of_nonzero_frameLift (I := I) g hEnorm p hR h4aR
        hL ha hfit hloc hK hsmall hRm c hc hcLen A hA
        N hNLa)
  let pointsE : Fin (N + 1) → E := fun i => (points i : E)
  have hinjE : Function.Injective pointsE := by
    intro i j hij
    apply hfamily.1
    apply Subtype.ext
    exact hij
  have hrange :
      Set.range pointsE ⊆ intrinsicFiber (I := I) g hEnorm p p a := by
    rintro z ⟨i, rfl⟩
    constructor
    · rw [Metric.mem_ball, dist_zero_right]
      have hiN : i.val ≤ N := Nat.lt_succ_iff.mp i.isLt
      have hiCast : (i.val : Real) ≤ (N : Real) := by
        exact_mod_cast hiN
      have hiMul : (i.val : Real) * L ≤ (N : Real) * L :=
        mul_le_mul_of_nonneg_right hiCast hL
      exact hfamily.2.2 i |>.trans_lt (hiMul.trans_lt hNLa)
    · exact hfamily.2.1 i
  calc
    (N + 1 : ENat) = ENat.card (Fin (N + 1)) := by
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      norm_num
    _ ≤ (Set.range pointsE).encard := le_of_eq hinjE.encard_range.symm
    _ ≤ (intrinsicFiber (I := I) g hEnorm p p a).encard :=
      Set.encard_le_encard hrange

theorem intrinsicFiber_encard_ge_of_riemannianEDist_lt
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1)
    (hA : A.toFun 1 ≠ 0)
    (N : Nat) (hNLa : (N : Real) * L < a)
    {q : M} {s : Real}
    (has : a + s < R)
    (hqs : riemannianEDist I p q < ENNReal.ofReal s) :
    (N + 1 : ENat) ≤
      (intrinsicFiber (I := I) g hEnorm p q (a + s)).encard := by
  exact
    (intrinsicFiber_encard_ge_of_nonzero_frameLift (I := I) g hEnorm p hR h4aR
      hL ha hfit hloc hK hsmall hRm c hc hcLen A hA
      N hNLa).trans
      (fiber_encard_le (I := I) g hEnorm hqs has hloc)

theorem intrinsicFiber_encard_ge
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a r K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1)
    (hA : A.toFun 1 ≠ 0)
    (N : Nat) (hr : 0 < r) (h2ra : 2 * r < a)
    (hNL : (N : Real) * L < r) :
    (N + 1 : ENat) ≤
      (intrinsicFiber (I := I) g hEnorm p p r).encard := by
  let points : Fin (N + 1) → intrinsicPullBall (E := E) R :=
    fun i =>
      ((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
        c hc hcLen)^[i.val]) (intrinsicZero (E := E) hR)
  have hfamily :
      Function.Injective points ∧
        (∀ i, intrinsicFramedExp (I := I) g hEnorm p (points i : E) = p) ∧
        ∀ i, ‖(points i : E)‖ ≤ (i.val : Real) * L := by
    simpa only [points] using
      (intrinsicIter_family (I := I) g hEnorm p hR h4aR
        hL ha hfit hloc hK hsmall hRm c hc hcLen A hA
        N hr h2ra hNL)
  let pointsE : Fin (N + 1) → E := fun i => (points i : E)
  have hinjE : Function.Injective pointsE := by
    intro i j hij
    apply hfamily.1
    apply Subtype.ext
    exact hij
  have hrange :
      Set.range pointsE ⊆ intrinsicFiber (I := I) g hEnorm p p r := by
    rintro z ⟨i, rfl⟩
    constructor
    · rw [Metric.mem_ball, dist_zero_right]
      have hiN : i.val ≤ N := Nat.lt_succ_iff.mp i.isLt
      have hiCast : (i.val : Real) ≤ (N : Real) := by
        exact_mod_cast hiN
      have hiMul : (i.val : Real) * L ≤ (N : Real) * L :=
        mul_le_mul_of_nonneg_right hiCast hL
      exact hfamily.2.2 i |>.trans_lt (hiMul.trans_lt hNL)
    · exact hfamily.2.1 i
  calc
    (N + 1 : ENat) = ENat.card (Fin (N + 1)) := by
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      norm_num
    _ ≤ (Set.range pointsE).encard := le_of_eq hinjE.encard_range.symm
    _ ≤ (intrinsicFiber (I := I) g hEnorm p p r).encard :=
      Set.encard_le_encard hrange

theorem intrinsicFiber_count_ge
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a r K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1)
    (hA : A.toFun 1 ≠ 0)
    (N : Nat) (hr : 0 < r) (h2ra : 2 * r < a)
    (hNL : (N : Real) * L < r)
    {q : M} {s : Real}
    (hrs : r + s < R)
    (hqs : riemannianEDist I p q < ENNReal.ofReal s) :
    (N + 1 : ENat) ≤
      (intrinsicFiber (I := I) g hEnorm p q (r + s)).encard :=
  (intrinsicFiber_encard_ge (I := I) g hEnorm p hR h4aR
    hL ha hfit hloc hK hsmall hRm c hc hcLen A hA
    N hr h2ra hNL).trans
    (fiber_encard_le (I := I) g hEnorm hqs hrs hloc)

attribute [-instance] Subtype.metricSpace Subtype.pseudoMetricSpace in
theorem intrinsicCore_center_fix
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R a K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (points : ι → intrinsicPullBall (E := E) R)
    (hptsS : ∀ i : ι, points i ∈ intrinsicCore (E := E) R a)
    (T : intrinsicPullBall (E := E) R → intrinsicPullBall (E := E) R)
    (e : ι ≃ ι)
    (hmap : MapsTo T (intrinsicCore (E := E) R a)
      (intrinsicCore (E := E) R a))
    (hperm : ∀ i : ι, T (points i) = points (e i)) :
    let gPull := intrinsicPullMetric (I := I) g hEnorm p hloc
    letI : RiemannianBundle
        (fun z : intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨gPull.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun z : intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨gPull.inner, gPull.contMDiff.continuous, by intro z v w; rfl⟩
    letI : ConnectedSpace (intrinsicPullBall (E := E) R) :=
      Subtype.connectedSpace (isConnected_ball hR)
    letI : MetricSpace (intrinsicPullBall (E := E) R) :=
      HopfRinow.riemMetricSpace
        (I := 𝓘(Real, E)) (M := intrinsicPullBall (E := E) R)
    (∀ x ∈ intrinsicCore (E := E) R a,
      ∀ y ∈ intrinsicCore (E := E) R a,
        dist (T x) (T y) = dist x y) →
      ∃! c : intrinsicPullBall (E := E) R,
        c ∈ intrinsicCore (E := E) R a ∧
          (∀ z ∈ intrinsicCore (E := E) R a,
            CenterOfMass.metricEnergy (fun _ : ι => (1 : Real)) points c ≤
              CenterOfMass.metricEnergy (fun _ : ι => (1 : Real)) points z) ∧
          T c = c := by
  classical
  let gPull := intrinsicPullMetric (I := I) g hEnorm p hloc
  let : RiemannianBundle
      (fun z : intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E
      (fun z : intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.inner, gPull.contMDiff.continuous, by intro z v w; rfl⟩
  let : ConnectedSpace (intrinsicPullBall (E := E) R) :=
    Subtype.connectedSpace (isConnected_ball hR)
  let i₀ : ι := Classical.choice inferInstance
  have ha : 0 ≤ a :=
    (norm_nonneg (points i₀ : E)).trans (hptsS i₀)
  have haR : a < R := by linarith
  obtain ⟨c, hcS, hcminCE⟩ :=
    CenterOfMass.exists_minOn_compact
      (I := 𝓘(Real, E)) gPull (fun _ : ι => (1 : Real)) points
      (intrinsicCore_compact (E := E) haR) ⟨points i₀, hptsS i₀⟩
  let : MetricSpace (intrinsicPullBall (E := E) R) :=
    HopfRinow.riemMetricSpace
      (I := 𝓘(Real, E)) (M := intrinsicPullBall (E := E) R)
  change
    (∀ x ∈ intrinsicCore (E := E) R a,
      ∀ y ∈ intrinsicCore (E := E) R a,
        dist (T x) (T y) = dist x y) →
      ∃! c : intrinsicPullBall (E := E) R,
        c ∈ intrinsicCore (E := E) R a ∧
          (∀ z ∈ intrinsicCore (E := E) R a,
            CenterOfMass.metricEnergy (fun _ : ι => (1 : Real)) points c ≤
              CenterOfMass.metricEnergy (fun _ : ι => (1 : Real)) points z) ∧
          T c = c
  intro hdist
  obtain ⟨join, hjensen⟩ :=
    intrinsicCore_jensen (I := I) g hEnorm p hR h4aR hloc hK hsmall hRm
  have hcmin :
      ∀ z ∈ intrinsicCore (E := E) R a,
        CenterOfMass.metricEnergy (fun _ : ι => (1 : Real)) points c ≤
          CenterOfMass.metricEnergy (fun _ : ι => (1 : Real)) points z := by
    intro z hz
    rw [← CenterOfMass.centerEnergy_eq_dist
      (I := 𝓘(Real, E)) gPull (fun _ : ι => (1 : Real)) points c,
      ← CenterOfMass.centerEnergy_eq_dist
        (I := 𝓘(Real, E)) gPull (fun _ : ι => (1 : Real)) points z]
    exact hcminCE z hz
  have hstrict :
      CenterOfMass.StrictMidConvexOn join (intrinsicCore (E := E) R a)
        (CenterOfMass.metricEnergy (fun _ : ι => (1 : Real)) points) :=
    CenterOfMass.metricEnergy_strict
      (fun _ : ι => (1 : Real)) points
      (fun _ => by norm_num) ⟨i₀, by norm_num⟩
      (fun i => hjensen (points i) (hptsS i))
  have hTcS : T c ∈ intrinsicCore (E := E) R a := hmap hcS
  have hTcmin :
      ∀ z ∈ intrinsicCore (E := E) R a,
        CenterOfMass.metricEnergy (fun _ : ι => (1 : Real)) points (T c) ≤
          CenterOfMass.metricEnergy (fun _ : ι => (1 : Real)) points z := by
    intro z hz
    rw [CenterOfMass.metricEnergy_perm
      (fun _ : ι => (1 : Real)) points T e
      (fun _ => rfl) hperm hptsS hdist hcS]
    exact hcmin z hz
  have hfix : T c = c :=
    CenterOfMass.min_unique_of_mid hstrict hTcS hcS hTcmin hcmin
  refine ⟨c, ⟨hcS, hcmin, hfix⟩, ?_⟩
  intro y hy
  exact CenterOfMass.min_unique_of_mid
    hstrict hy.1 hcS hy.2.1 hcmin

end CheegerGromovTaylor
end Riemannian
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/CheegerGromovTaylor/Fiber/Iteration.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/CheegerGromovTaylor/InjectivityRadius/Basic.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Function Manifold MeasureTheory Metric Set
open scoped ENNReal Manifold

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.CheegerGromovTaylor
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [CompleteSpace E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M]
  [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

noncomputable def intrinsicPullVol
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) (R : Real) : ENNReal :=
  ∫⁻ z in ball (0 : E) R,
    ENNReal.ofReal
      (curveDensity (I := I) g
        (intrinsicGeodesic (I := I) g hEnorm p
          (normalFrame (I := I) g p z))
        (fun i t =>
          intrinsicJacobi (I := I) g hEnorm p
            (normalFrame (I := I) g p z)
            ((normalBasis (I := I) g p) i) t)
        1)
    ∂(volume : Measure E)

omit [CompleteSpace E] [ConnectedSpace M] in
theorem intrinsicPullVol_le_hyperbolic
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) {q R : Real} (hq : 0 ≤ q) (hR : 0 < R)
    (hno : ∀ z, z ∈ ball (0 : E) R → z ≠ 0 →
      ∀ t, t ∈ Ioo (0 : Real) 1 →
        ¬ IsConjVec (I := I) g hEnorm p
          ((t • normalFrame (I := I) g p z :
            TangentSpace I p) : E))
    (hRic : RicciBoundedBelow (I := I) g
      (-(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2))) :
    intrinsicPullVol (I := I) g hEnorm p R ≤
      (volume : Measure E).toSphere Set.univ *
        ENNReal.ofReal
          (hyperbolicRadialVolume q (Module.finrank Real E - 1) R) := by
  classical
  let : Nontrivial E :=
    Module.nontrivial_of_finrank_pos
      (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank Real E)))
  let L : E ≃L[Real] E := normalFrame (I := I) (E := E) g p
  let Dn : E → Real := fun z =>
    curveDensity (I := I) g
      (intrinsicGeodesic (I := I) g hEnorm p (L z))
      (fun i t =>
        intrinsicJacobi (I := I) g hEnorm p (L z)
          ((normalBasis (I := I) g p) i) t)
      1
  let Dh : E → ENNReal := fun z =>
    ENNReal.ofReal
      (hyperbolicDensity (q * ‖z‖) (Module.finrank Real E - 1) 1)
  have hpoint :
      ∀ᵐ z ∂(volume : Measure E), z ∈ ball (0 : E) R →
        ENNReal.ofReal (Dn z) ≤ Dh z := by
    filter_upwards [Measure.ae_ne (volume : Measure E) (0 : E)] with z hz0 hz
    have hu0 : L z ≠ 0 := by
      intro hLz
      apply hz0
      exact L.injective (by simpa only [map_zero] using hLz)
    have hdens :=
      expDens_le_hyperbolic (I := I) g hEnorm p (L z)
        (normalBasis (I := I) g p)
        (normalBasis_inner (I := I) g p)
        q hq hu0 (hno z hz hz0) hRic
    have hsqrt :
        Real.sqrt (g.inner p (L z) (L z)) = ‖z‖ := by
      with_unfolding_all
        exact normalFrame_sqrt (I := I) g p z
    apply ENNReal.ofReal_le_ofReal
    simpa only [Dn, Dh, hsqrt] using hdens
  have hmono :
      (∫⁻ z in ball (0 : E) R,
          ENNReal.ofReal (Dn z) ∂(volume : Measure E)) ≤
        ∫⁻ z in ball (0 : E) R, Dh z ∂(volume : Measure E) :=
    setLIntegral_mono_ae' measurableSet_ball hpoint
  calc
    intrinsicPullVol (I := I) g hEnorm p R =
        ∫⁻ z in ball (0 : E) R,
          ENNReal.ofReal (Dn z) ∂(volume : Measure E) := rfl
    _ ≤ ∫⁻ z in ball (0 : E) R, Dh z ∂(volume : Measure E) := hmono
    _ = (volume : Measure E).toSphere Set.univ *
        ENNReal.ofReal
          (hyperbolicRadialVolume q (Module.finrank Real E - 1) R) := by
      simpa only [Dh] using hyperbolicBall_lintegral (E := E) q hq hR

open DifferentialGeometry.Geometry.Curvature in
omit [CompleteSpace E] [ConnectedSpace M] [T2Space (TangentBundle I M)] in
theorem intrinsicPullVol_le_hyperbolic_of_ricciBoundedBelowOn
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) {q R : Real} (hq : 0 ≤ q) (hR : 0 < R)
    (hno : ∀ z, z ∈ ball (0 : E) R → z ≠ 0 →
      ∀ t, t ∈ Ioo (0 : Real) 1 →
        ¬ IsConjVec (I := I) g hEnorm p
          ((t • normalFrame (I := I) g p z :
            TangentSpace I p) : E))
    (hRic : ricciBoundedBelowOn (I := I) g
      {y : M | riemannianEDist I p y < ENNReal.ofReal R}
      (-(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2))) :
    intrinsicPullVol (I := I) g hEnorm p R ≤
      (volume : Measure E).toSphere Set.univ *
        ENNReal.ofReal
          (hyperbolicRadialVolume q (Module.finrank Real E - 1) R) := by
  classical
  let : Nontrivial E :=
    Module.nontrivial_of_finrank_pos
      (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank Real E)))
  let L : E ≃L[Real] E := normalFrame (I := I) (E := E) g p
  let Dn : E → Real := fun z =>
    curveDensity (I := I) g
      (intrinsicGeodesic (I := I) g hEnorm p (L z))
      (fun i t =>
        intrinsicJacobi (I := I) g hEnorm p (L z)
          ((normalBasis (I := I) g p) i) t)
      1
  let Dh : E → ENNReal := fun z =>
    ENNReal.ofReal
      (hyperbolicDensity (q * ‖z‖) (Module.finrank Real E - 1) 1)
  have hpoint :
      ∀ᵐ z ∂(volume : Measure E), z ∈ ball (0 : E) R →
        ENNReal.ofReal (Dn z) ≤ Dh z := by
    filter_upwards [Measure.ae_ne (volume : Measure E) (0 : E)] with z hz0 hz
    have hu0 : L z ≠ 0 := by
      intro hLz
      apply hz0
      exact L.injective (by simpa only [map_zero] using hLz)
    have hLsqrt :
        Real.sqrt (g.inner p (L z) (L z)) = ‖z‖ := by
      with_unfolding_all
        exact normalFrame_sqrt (I := I) g p z
    have hnorm : ‖z‖ < R := by
      simpa only [mem_ball, dist_zero_right] using hz
    have hric : ∀ t ∈ Ioo (0 : Real) 1,
        -(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2) *
            g.inner (intrinsicGeodesic (I := I) g hEnorm p (L z) t)
              (curveVelocity (I := I)
                (intrinsicGeodesic (I := I) g hEnorm p (L z)) t)
              (curveVelocity (I := I)
                (intrinsicGeodesic (I := I) g hEnorm p (L z)) t) ≤
          ricciTensor (I := I) g
            (intrinsicGeodesic (I := I) g hEnorm p (L z) t)
            (curveVelocity (I := I)
              (intrinsicGeodesic (I := I) g hEnorm p (L z)) t)
            (curveVelocity (I := I)
              (intrinsicGeodesic (I := I) g hEnorm p (L z)) t) := by
      intro t ht
      have hdist :=
        intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm p (L z)
          (s := 0) (t := t) ht.1.le
      rw [intrinsicGeodesic_zero (I := I) g hEnorm p (L z)] at hdist
      have hlt : Real.sqrt (g.inner p (L z) (L z)) * (t - 0) < R := by
        rw [hLsqrt, tsub_zero]
        exact lt_of_le_of_lt
          (mul_le_of_le_one_right (norm_nonneg z) ht.2.le) hnorm
      exact ricciBoundedBelowOn_apply hRic
        (hdist.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).2 hlt)) _
    have hdens :=
      expDens_le_hyperbolic_on (I := I) g hEnorm p (L z)
        (normalBasis (I := I) g p)
        (normalBasis_inner (I := I) g p)
        q hq hu0 (hno z hz hz0) hric
    apply ENNReal.ofReal_le_ofReal
    simpa only [Dn, Dh, hLsqrt] using hdens
  have hmono :
      (∫⁻ z in ball (0 : E) R,
          ENNReal.ofReal (Dn z) ∂(volume : Measure E)) ≤
        ∫⁻ z in ball (0 : E) R, Dh z ∂(volume : Measure E) :=
    setLIntegral_mono_ae' measurableSet_ball hpoint
  calc
    intrinsicPullVol (I := I) g hEnorm p R =
        ∫⁻ z in ball (0 : E) R,
          ENNReal.ofReal (Dn z) ∂(volume : Measure E) := rfl
    _ ≤ ∫⁻ z in ball (0 : E) R, Dh z ∂(volume : Measure E) := hmono
    _ = (volume : Measure E).toSphere Set.univ *
        ENNReal.ofReal
          (hyperbolicRadialVolume q (Module.finrank Real E - 1) R) := by
      simpa only [Dh] using hyperbolicBall_lintegral (E := E) q hq hR

private theorem ratio_le_half
    {r L : Real} {V P : ENNReal}
    (hL : 0 < L)
    (harea :
      ((⌊r / L⌋₊ : Nat) : ENNReal) * V ≤ P) :
    ENNReal.ofReal (r / 2) * V / (V + P) ≤
      ENNReal.ofReal (L / 2) := by
  let N : Nat := ⌊r / L⌋₊
  have hupper : r / L < (N : Real) + 1 := by
    simpa only [N, Nat.cast_add, Nat.cast_one] using
      Nat.lt_floor_add_one (r / L)
  have hrN : r < ((N : Real) + 1) * L :=
    (div_lt_iff₀ hL).mp hupper
  have hrhalf : r / 2 ≤ ((N : Real) + 1) * (L / 2) := by
    nlinarith
  have hscale :
      ENNReal.ofReal (r / 2) ≤
        ((N : ENNReal) + 1) * ENNReal.ofReal (L / 2) := by
    have hscale' := ENNReal.ofReal_le_ofReal hrhalf
    simpa only [
      ENNReal.ofReal_mul (by positivity : 0 ≤ (N : Real) + 1),
      ENNReal.ofReal_add (Nat.cast_nonneg N) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one] using hscale'
  have hareaN : (N : ENNReal) * V ≤ P := by
    simpa only [N] using harea
  apply ENNReal.div_le_of_le_mul'
  calc
    ENNReal.ofReal (r / 2) * V ≤
        (((N : ENNReal) + 1) * ENNReal.ofReal (L / 2)) * V :=
      by gcongr
    _ = ENNReal.ofReal (L / 2) * ((N : ENNReal) * V + V) := by
      ring
    _ ≤ ENNReal.ofReal (L / 2) * (P + V) := by
      gcongr
    _ = (V + P) * ENNReal.ofReal (L / 2) := by
      rw [add_comm P V, mul_comm]

omit [T2Space (TangentBundle I M)] in
omit [ConnectedSpace M] in
private theorem flatLoop_ge_cheeger_gromov_taylor_on
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) {K R r₀ s ell : Real}
    (hK : 0 < K) (hR : 0 < R)
    (hRpi : R ≤ Real.pi / Real.sqrt K)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (hloc :
      IsLocalDiffeomorphOn (modelWithCornersSelf Real E) I
        (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (intrinsicFramedExp (I := I) g hEnorm p)
        (ball (0 : E) R))
    (hr₀ : 0 < r₀)
    (hfit : r₀ + 2 * s < R) (hquarter : r₀ < R / 4)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hell : 0 < ell)
    (hcLen : Path.riemannianELength (I := I) c = ENNReal.ofReal (2 * ell))
    (A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1)
    (hA : A.toFun 1 ≠ 0) :
    ENNReal.ofReal (r₀ / 2) *
          riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I p y < ENNReal.ofReal s} /
        (riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I p y < ENNReal.ofReal s} +
          intrinsicPullVol (I := I) g hEnorm p (r₀ + s))
      ≤ ENNReal.ofReal ell := by
  classical
  let V : ENNReal :=
    riemannianVolumeMeasure (I := I) (M := M) g
      {y : M | riemannianEDist I p y < ENNReal.ofReal s}
  let P : ENNReal := intrinsicPullVol (I := I) g hEnorm p (r₀ + s)
  let A₀ : ENNReal := ENNReal.ofReal (r₀ / 2) * V / (V + P)
  change A₀ ≤ ENNReal.ofReal ell
  have h4rR : 4 * r₀ < R := by
    linarith
  have h2rR : 2 * r₀ < R := by
    linarith
  have has : r₀ + s < R := by
    linarith
  have hsqrtK : 0 < Real.sqrt K := Real.sqrt_pos.2 hK
  have hRroot : R * Real.sqrt K ≤ Real.pi :=
    (le_div_iff₀ hsqrtK).mp hRpi
  have h4root :
      4 * r₀ * Real.sqrt K < R * Real.sqrt K :=
    mul_lt_mul_of_pos_right h4rR hsqrtK
  have h2root : 2 * r₀ * Real.sqrt K < Real.pi / 2 := by
    nlinarith
  have hsmall : K * (2 * r₀) ^ 2 < (Real.pi / 2) ^ 2 := by
    have hsq :
        (2 * r₀ * Real.sqrt K) ^ 2 < (Real.pi / 2) ^ 2 :=
      (sq_lt_sq₀ (by positivity) (by positivity)).2 h2root
    calc
      K * (2 * r₀) ^ 2 =
          (Real.sqrt K) ^ 2 * (2 * r₀) ^ 2 := by
        rw [Real.sq_sqrt hK.le]
      _ = (2 * r₀ * Real.sqrt K) ^ 2 := by
        ring
      _ < (Real.pi / 2) ^ 2 := hsq
  have harea_of_L :
      ∀ L : Real, 2 * ell < L → L < r₀ →
        ((⌊r₀ / L⌋₊ : Nat) : ENNReal) * V ≤ P := by
    intro L h2ellL hLr
    have hL : 0 < L := by
      linarith
    let N : Nat := ⌊r₀ / L⌋₊
    have hratio : 0 ≤ r₀ / L := div_nonneg hr₀.le hL.le
    have hNoneRatio : 1 ≤ r₀ / L := by
      apply (le_div_iff₀ hL).2
      simpa only [one_mul] using hLr.le
    have hNpos : 0 < N := by
      simpa only [N] using (Nat.floor_pos.mpr hNoneRatio)
    have hNge : 1 ≤ N := hNpos
    have hNfloor : (N : Real) ≤ r₀ / L := by
      simpa only [N] using Nat.floor_le hratio
    have hNmul : (N : Real) * L ≤ r₀ :=
      (le_div_iff₀ hL).mp hNfloor
    have hpredCast : ((N - 1 : Nat) : Real) < (N : Real) := by
      exact_mod_cast Nat.sub_one_lt (Nat.ne_of_gt hNpos)
    have hpredMul : ((N - 1 : Nat) : Real) * L < r₀ := by
      exact (mul_lt_mul_of_pos_right hpredCast hL).trans_le hNmul
    have hfitL : L + r₀ < R := by
      linarith
    have hcLenL : Path.riemannianELength (I := I) c < ENNReal.ofReal L := by
      rw [hcLen]
      exact
        (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 h2ellL
    let U : Set E := ball (0 : E) (r₀ + s)
    let S : Set M :=
      {y : M | riemannianEDist I p y < ENNReal.ofReal s}
    have hU : MeasurableSet U := measurableSet_ball
    have hS : MeasurableSet S := by
      have hcont :
          Continuous (fun y : M => riemannianEDist I p y) := by
        simpa only [riemannianEDist_comm] using
          (continuous_riemannianEDist_to (I := I) p)
      simpa only [S] using
        (isOpen_lt hcont
          (continuous_const :
            Continuous (fun _ : M => ENNReal.ofReal s))).measurableSet
    have hlocU :
        IsLocalHomeomorphOn
          (intrinsicFramedExp (I := I) g hEnorm p) U :=
      hloc.isLocalHomeomorphOn.mono
        (Metric.ball_subset_ball has.le)
    have hcount :
        ∀ y ∈ S, (N : ENat) ≤
          {w : E | w ∈ U ∧
            intrinsicFramedExp (I := I) g hEnorm p w = y}.encard := by
      intro y hy
      have hcount' :=
        CheegerGromovTaylor.intrinsicFiber_encard_ge_of_riemannianEDist_lt (I := I) g hEnorm p
          hR h4rR hL.le hr₀.le hfitL hloc hK.le hsmall hRm
          c hc hcLenL A hA (N - 1) hpredMul has
          (q := y) (by simpa only [S, Set.mem_ofPred_eq] using hy)
      have hENat :
          ((N - 1 : Nat) : ENat) + 1 = (N : ENat) := by
        exact_mod_cast Nat.sub_add_cancel hNge
      simpa only [U, CheegerGromovTaylor.intrinsicFiber, Set.mem_ofPred_eq,
        hENat] using hcount'
    have harea :=
      framed_mul_le_area (I := I) g hEnorm p hU hS
        (m := (N : ENat)) hlocU hcount
    simpa only [N, V, P, U, S, ENat.toENNReal_coe, intrinsicPullVol] using harea
  have hratio_bound :
      ∀ L : Real, 2 * ell < L → L < r₀ →
        A₀ ≤ ENNReal.ofReal (L / 2) := by
    intro L h2ellL hLr
    have hL : 0 < L := by
      linarith
    simpa only [A₀] using
      ratio_le_half hL (harea_of_L L h2ellL hLr)
  have hA₀r : A₀ ≤ ENNReal.ofReal (r₀ / 2) := by
    have hVD : V ≤ V + P := le_add_right le_rfl
    have hVratio : V / (V + P) ≤ 1 := by
      exact ENNReal.div_le_of_le_mul' (by simpa only [mul_one] using hVD)
    calc
      A₀ = ENNReal.ofReal (r₀ / 2) * (V / (V + P)) := by
        dsimp only [A₀]
        rw [mul_div_assoc]
      _ ≤ ENNReal.ofReal (r₀ / 2) * 1 :=
        by gcongr
      _ = ENNReal.ofReal (r₀ / 2) := mul_one _
  have hA₀top : A₀ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hA₀r
  by_contra hbound
  have hellA₀ : ENNReal.ofReal ell < A₀ :=
    lt_of_not_ge hbound
  have hellReal : ell < A₀.toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal hell.le hA₀top).mp hellA₀
  have hA₀real : A₀.toReal ≤ r₀ / 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hA₀r
  let L : Real := ell + A₀.toReal
  have h2ellL : 2 * ell < L := by
    dsimp only [L]
    linarith
  have hLr : L < r₀ := by
    dsimp only [L]
    linarith
  have hAL : A₀ ≤ ENNReal.ofReal (L / 2) :=
    hratio_bound L h2ellL hLr
  have hArealL : A₀.toReal ≤ L / 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hAL
  dsimp only [L] at hArealL
  linarith

omit [T2Space (TangentBundle I M)] in
omit [ConnectedSpace M] in
theorem flatLoop_ge_cheeger_gromov_taylor
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) {K R r₀ s ell : Real}
    (hK : 0 < K) (hR : 0 < R)
    (hRpi : R ≤ Real.pi / Real.sqrt K)
    (hRm : Rm04GlobalBound (I := I) (M := M) g K)
    (hloc :
      IsLocalDiffeomorphOn (modelWithCornersSelf Real E) I
        (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (intrinsicFramedExp (I := I) g hEnorm p)
        (ball (0 : E) R))
    (hr₀ : 0 < r₀)
    (hfit : r₀ + 2 * s < R) (hquarter : r₀ < R / 4)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hell : 0 < ell)
    (hcLen : Path.riemannianELength (I := I) c = ENNReal.ofReal (2 * ell))
    (A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1)
    (hA : A.toFun 1 ≠ 0) :
    ENNReal.ofReal (r₀ / 2) *
          riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I p y < ENNReal.ofReal s} /
        (riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I p y < ENNReal.ofReal s} +
          intrinsicPullVol (I := I) g hEnorm p (r₀ + s))
      ≤ ENNReal.ofReal ell := by
  exact
    flatLoop_ge_cheeger_gromov_taylor_on (I := I) g hEnorm p hK hR hRpi
      (fun z _ ↦ hRm (intrinsicFramedExp (I := I) g hEnorm p z))
      hloc hr₀ hfit hquarter c hc hell hcLen A hA

omit [T2Space (TangentBundle I M)] in
omit [ConnectedSpace M] in
private theorem collision_ge_cheeger_gromov_taylor_on
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) {K R r₀ s ell : Real}
    (hK : 0 < K) (hR : 0 < R)
    (hRpi : R ≤ Real.pi / Real.sqrt K)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (hloc :
      IsLocalDiffeomorphOn (modelWithCornersSelf Real E) I
        (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (intrinsicFramedExp (I := I) g hEnorm p)
        (ball (0 : E) R))
    (hr₀ : 0 < r₀)
    (hfit : r₀ + 2 * s < R) (hquarter : r₀ < R / 4)
    {u v : E} (huv : u ≠ v)
    (hcollision :
      intrinsicFramedExp (I := I) g hEnorm p u =
        intrinsicFramedExp (I := I) g hEnorm p v)
    (hell : 0 < ell) (hlen : ‖u‖ + ‖v‖ = 2 * ell)
    (hshort : ‖u‖ + ‖v‖ < R) :
    ENNReal.ofReal (r₀ / 2) *
          riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I p y < ENNReal.ofReal s} /
        (riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I p y < ENNReal.ofReal s} +
          intrinsicPullVol (I := I) g hEnorm p (r₀ + s))
      ≤ ENNReal.ofReal ell := by
  let pu :
      Path p (intrinsicFramedExp (I := I) g hEnorm p u) :=
    radialFlat (I := I) g hEnorm p u
  let pv :
      Path p (intrinsicFramedExp (I := I) g hEnorm p u) :=
    (radialFlat (I := I) g hEnorm p v).cast rfl hcollision
  let c : Path p p := pu.trans pv.symm
  have hpu : Path.IsContMDiffWithSittingInstants (I := I) 1 pu := by
    simpa only [pu] using radialFlat_flat (I := I) g hEnorm p u
  have hpv : Path.IsContMDiffWithSittingInstants (I := I) 1 pv := by
    have hflat := radialFlat_flat (I := I) g hEnorm p v
    refine {
      contMDiff := ?_
      eventuallyEq_zero := ?_
      eventuallyEq_one := ?_ }
    · simpa only [pv, Path.extend_cast] using hflat.contMDiff
    · simpa only [pv, Path.extend_cast] using hflat.eventuallyEq_zero
    · simpa only [pv, Path.extend_cast, hcollision] using hflat.eventuallyEq_one
  have hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c := by
    exact hpu.trans hpv.symm
  have hpuLen :
      Path.riemannianELength (I := I) pu = ENNReal.ofReal ‖u‖ := by
    simpa only [pu] using radialFlat_len (I := I) g hEnorm p u
  have hpvLen :
      Path.riemannianELength (I := I) pv = ENNReal.ofReal ‖v‖ := by
    simpa only [Path.riemannianELength, pv, Path.extend_cast] using
      radialFlat_len (I := I) g hEnorm p v
  have hcLen :
      Path.riemannianELength (I := I) c = ENNReal.ofReal (2 * ell) := by
    change Path.riemannianELength (I := I) (pu.trans pv.symm) = _
    rw [Path.riemannianELength_trans
      (hpu.contMDiff.contMDiffOn.mdifferentiableOn one_ne_zero)
      (hpv.symm.contMDiff.contMDiffOn.mdifferentiableOn one_ne_zero),
      Path.riemannianELength_symm (hpv.contMDiff.contMDiffOn.mdifferentiableOn one_ne_zero),
      hpuLen, hpvLen, ← ENNReal.ofReal_add (norm_nonneg u) (norm_nonneg v),
      hlen]
  have hcR :
      Path.riemannianELength (I := I) c < ENNReal.ofReal R := by
    rw [hcLen]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).2 (by linarith)
  have hex :
      Nonempty (IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1) :=
    exists_intr_lift (I := I) g hEnorm p zero_le_one
      hc.contMDiff.contMDiffOn (by simp only [c, Path.extend_zero])
      hcR hloc
  let A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1 :=
    Classical.choice hex
  have hpuR :
      Path.riemannianELength (I := I) pu < ENNReal.ofReal R := by
    rw [hpuLen]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).2
      (lt_of_le_of_lt (by linarith [norm_nonneg v]) hshort)
  have hpvR :
      Path.riemannianELength (I := I)
          (radialFlat (I := I) g hEnorm p v) <
        ENNReal.ofReal R := by
    rw [radialFlat_len]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).2
      (lt_of_le_of_lt (by linarith [norm_nonneg u]) hshort)
  have hmid :
      A.toFun (1 / 2) = u := by
    let Au :
        IntrinsicFrameLift (I := I) g hEnorm p pu.extend 0 1 :=
      radialFlatLift (I := I) g hEnorm p u
    have hAu :
        Au.toFun 1 = u := by
      simpa only [Au] using radialLift_one (I := I) g hEnorm p u
    have happ :
        A.toFun (1 / 2) = Au.toFun 1 := by
      exact Au.append_mid_eq A hR hpuR hcR hloc
    exact happ.trans hAu
  have hA : A.toFun 1 ≠ 0 := by
    intro hA0
    let B :
        IntrinsicFrameLift (I := I) g hEnorm p
          (radialFlat (I := I) g hEnorm p v).extend 0 1 := {
      toFun := fun t => A.toFun (1 - t / 2)
      contDiff := by
        apply A.contDiff.comp
        · fun_prop
        · intro t ht
          constructor <;> linarith [ht.1, ht.2]
      start := by
        simpa only [zero_div, sub_zero] using hA0
      lifts := by
        intro t ht
        have harg : 1 - t / 2 ∈ Set.Icc (0 : Real) 1 := by
          constructor <;> linarith [ht.1, ht.2]
        have hhalf : 1 / 2 ≤ 1 - t / 2 := by
          linarith [ht.2]
        calc
          intrinsicFramedExp (I := I) g hEnorm p
                (A.toFun (1 - t / 2)) =
              c.extend (1 - t / 2) := by
            simpa only [Function.comp_apply] using A.lifts harg
          _ = pv.symm.extend (2 * (1 - t / 2) - 1) := by
            exact Path.extend_trans_of_half_le pu pv.symm hhalf
          _ = pv.extend (1 - (2 * (1 - t / 2) - 1)) := by
            rw [Path.extend_symm]
          _ = pv.extend t := by congr 1; ring
          _ = (radialFlat (I := I) g hEnorm p v).extend t := by
            simp only [pv, Path.extend_cast] }
    have hB :=
      B.eqOn (radialFlatLift (I := I) g hEnorm p v)
        zero_le_one hR hpvR hloc
        (show (1 : Real) ∈ Set.Icc 0 1 by exact ⟨zero_le_one, le_rfl⟩)
    have hBv : B.toFun 1 = v := by
      exact hB.trans (radialLift_one (I := I) g hEnorm p v)
    apply huv
    calc
      u = A.toFun (1 / 2) := hmid.symm
      _ = B.toFun 1 := by
        change A.toFun (1 / 2) = A.toFun (1 - 1 / 2)
        norm_num
      _ = v := hBv
  exact
    flatLoop_ge_cheeger_gromov_taylor_on (I := I) g hEnorm p hK hR hRpi hRm hloc
      hr₀ hfit hquarter c hc hell hcLen A hA

omit [T2Space (TangentBundle I M)] in
omit [ConnectedSpace M] in
theorem collision_ge_cheeger_gromov_taylor
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) {K R r₀ s ell : Real}
    (hK : 0 < K) (hR : 0 < R)
    (hRpi : R ≤ Real.pi / Real.sqrt K)
    (hRm : Rm04GlobalBound (I := I) (M := M) g K)
    (hloc :
      IsLocalDiffeomorphOn (modelWithCornersSelf Real E) I
        (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (intrinsicFramedExp (I := I) g hEnorm p)
        (ball (0 : E) R))
    (hr₀ : 0 < r₀)
    (hfit : r₀ + 2 * s < R) (hquarter : r₀ < R / 4)
    {u v : E} (huv : u ≠ v)
    (hcollision :
      intrinsicFramedExp (I := I) g hEnorm p u =
        intrinsicFramedExp (I := I) g hEnorm p v)
    (hell : 0 < ell) (hlen : ‖u‖ + ‖v‖ = 2 * ell)
    (hshort : ‖u‖ + ‖v‖ < R) :
    ENNReal.ofReal (r₀ / 2) *
          riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I p y < ENNReal.ofReal s} /
        (riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I p y < ENNReal.ofReal s} +
          intrinsicPullVol (I := I) g hEnorm p (r₀ + s))
      ≤ ENNReal.ofReal ell := by
  exact
    collision_ge_cheeger_gromov_taylor_on (I := I) g hEnorm p hK hR hRpi
      (fun z _ ↦ hRm (intrinsicFramedExp (I := I) g hEnorm p z))
      hloc hr₀ hfit hquarter huv hcollision hell hlen hshort

omit [T2Space (TangentBundle I M)] in
omit [ConnectedSpace M] in
theorem intrinsicLoop_ge_cheeger_gromov_taylor
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) {K R r₀ s ell : Real}
    (hK : 0 < K) (hR : 0 < R)
    (hRpi : R ≤ Real.pi / Real.sqrt K)
    (hRm : Rm04GlobalBound (I := I) (M := M) g K)
    (hloc :
      IsLocalDiffeomorphOn (modelWithCornersSelf Real E) I
        (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (intrinsicFramedExp (I := I) g hEnorm p)
        (ball (0 : E) R))
    (hr₀ : 0 < r₀)
    (hfit : r₀ + 2 * s < R) (hquarter : r₀ < R / 4)
    {u : E} (hell : 0 < ell) (hlen : ‖u‖ = 2 * ell)
    (hloop : intrinsicFramedExp (I := I) g hEnorm p u = p) :
    ENNReal.ofReal (r₀ / 2) *
          riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I p y < ENNReal.ofReal s} /
        (riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I p y < ENNReal.ofReal s} +
          intrinsicPullVol (I := I) g hEnorm p (r₀ + s))
      ≤ ENNReal.ofReal ell := by
  let c : Path p p :=
    (radialFlat (I := I) g hEnorm p u).cast rfl hloop.symm
  have hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c := by
    have hflat := radialFlat_flat (I := I) g hEnorm p u
    refine {
      contMDiff := ?_
      eventuallyEq_zero := ?_
      eventuallyEq_one := ?_ }
    · simpa only [c, Path.extend_cast] using hflat.contMDiff
    · simpa only [c, Path.extend_cast] using hflat.eventuallyEq_zero
    · simpa only [c, Path.extend_cast, hloop] using hflat.eventuallyEq_one
  have hcLen :
      Path.riemannianELength (I := I) c = ENNReal.ofReal (2 * ell) := by
    simpa only [Path.riemannianELength, c, Path.extend_cast, hlen] using
      radialFlat_len (I := I) g hEnorm p u
  let A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1 := {
    toFun := (radialFlatLift (I := I) g hEnorm p u).toFun
    contDiff := (radialFlatLift (I := I) g hEnorm p u).contDiff
    start := (radialFlatLift (I := I) g hEnorm p u).start
    lifts := by
      simpa only [c, Path.extend_cast] using
        (radialFlatLift (I := I) g hEnorm p u).lifts }
  have hu0 : u ≠ 0 := by
    intro hu
    rw [hu, norm_zero] at hlen
    nlinarith
  have hA : A.toFun 1 ≠ 0 := by
    have hAone : A.toFun 1 = u := by
      simpa only [A] using radialLift_one (I := I) g hEnorm p u
    exact hAone.symm ▸ hu0
  exact
    flatLoop_ge_cheeger_gromov_taylor (I := I) g hEnorm p hK hR hRpi hRm hloc
      hr₀ hfit hquarter c hc hell hcLen A hA

omit [T2Space (TangentBundle I M)] in
omit [ConnectedSpace M] in
theorem intrinsicInjRadius_ge_cheeger_gromov_taylor_on
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) {K R r₀ s : Real}
    (hK : 0 < K) (hR : 0 < R)
    (hRpi : R ≤ Real.pi / Real.sqrt K)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (hloc :
      IsLocalDiffeomorphOn (modelWithCornersSelf Real E) I
        (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (intrinsicFramedExp (I := I) g hEnorm p)
        (ball (0 : E) R))
    (hr₀ : 0 < r₀)
    (hfit : r₀ + 2 * s < R) (hquarter : r₀ < R / 4) :
    ENNReal.ofReal (r₀ / 2) *
          riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I p y < ENNReal.ofReal s} /
        (riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I p y < ENNReal.ofReal s} +
          intrinsicPullVol (I := I) g hEnorm p (r₀ + s))
      ≤ intrinsicInjRadius (I := I) g hEnorm p := by
  classical
  let V : ENNReal :=
    riemannianVolumeMeasure (I := I) (M := M) g
      {y : M | riemannianEDist I p y < ENNReal.ofReal s}
  let P : ENNReal := intrinsicPullVol (I := I) g hEnorm p (r₀ + s)
  let A₀ : ENNReal := ENNReal.ofReal (r₀ / 2) * V / (V + P)
  change A₀ ≤ intrinsicInjRadius (I := I) g hEnorm p
  apply le_intrInjRadius (I := I) g hEnorm p
  change InjOn (intrinsicFramedExp (I := I) g hEnorm p)
    (Metric.eball (0 : E) A₀)
  have hA₀r : A₀ ≤ ENNReal.ofReal (r₀ / 2) := by
    have hVD : V ≤ V + P := le_add_right le_rfl
    have hVratio : V / (V + P) ≤ 1 := by
      exact ENNReal.div_le_of_le_mul' (by simpa only [mul_one] using hVD)
    calc
      A₀ = ENNReal.ofReal (r₀ / 2) * (V / (V + P)) := by
        dsimp only [A₀]
        rw [mul_div_assoc]
      _ ≤ ENNReal.ofReal (r₀ / 2) * 1 := by gcongr
      _ = ENNReal.ofReal (r₀ / 2) := mul_one _
  have hA₀top : A₀ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hA₀r
  have hA₀real : A₀.toReal ≤ r₀ / 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hA₀r
  intro u hu v hv hcollision
  by_contra huv
  have huE : ENNReal.ofReal ‖u‖ < A₀ := by
    simpa only [Metric.mem_eball, edist_dist, dist_zero_right] using hu
  have hvE : ENNReal.ofReal ‖v‖ < A₀ := by
    simpa only [Metric.mem_eball, edist_dist, dist_zero_right] using hv
  have huReal : ‖u‖ < A₀.toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal (norm_nonneg u) hA₀top).mp huE
  have hvReal : ‖v‖ < A₀.toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal (norm_nonneg v) hA₀top).mp hvE
  have hsumPos : 0 < ‖u‖ + ‖v‖ := by
    have hone : u ≠ 0 ∨ v ≠ 0 := by
      by_cases hu0 : u = 0
      · right
        intro hv0
        exact huv (hu0.trans hv0.symm)
      · exact Or.inl hu0
    rcases hone with hu0 | hv0
    · exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hu0) (norm_nonneg v)
    · exact add_pos_of_nonneg_of_pos (norm_nonneg u) (norm_pos_iff.mpr hv0)
  let ell : Real := (‖u‖ + ‖v‖) / 2
  have hell : 0 < ell := by
    dsimp only [ell]
    linarith
  have hlen : ‖u‖ + ‖v‖ = 2 * ell := by
    dsimp only [ell]
    ring
  have h4rR : 4 * r₀ < R := by
    linarith
  have hshort : ‖u‖ + ‖v‖ < R := by
    linarith
  have hcg :
      A₀ ≤ ENNReal.ofReal ell := by
    simpa only [A₀, V, P] using
      collision_ge_cheeger_gromov_taylor_on (I := I) g hEnorm p hK hR hRpi hRm hloc
        hr₀ hfit hquarter huv hcollision hell hlen hshort
  have hellReal : ell < A₀.toReal := by
    dsimp only [ell]
    linarith
  have hellA₀ : ENNReal.ofReal ell < A₀ :=
    (ENNReal.ofReal_lt_iff_lt_toReal hell.le hA₀top).2 hellReal
  exact (not_le_of_gt hellA₀) hcg

omit [T2Space (TangentBundle I M)] in
omit [ConnectedSpace M] in
theorem intrinsicInjRadius_ge_cheeger_gromov_taylor
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) {K R r₀ s : Real}
    (hK : 0 < K) (hR : 0 < R)
    (hRpi : R ≤ Real.pi / Real.sqrt K)
    (hRm : Rm04GlobalBound (I := I) (M := M) g K)
    (hloc :
      IsLocalDiffeomorphOn (modelWithCornersSelf Real E) I
        (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (intrinsicFramedExp (I := I) g hEnorm p)
        (ball (0 : E) R))
    (hr₀ : 0 < r₀)
    (hfit : r₀ + 2 * s < R) (hquarter : r₀ < R / 4) :
    ENNReal.ofReal (r₀ / 2) *
          riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I p y < ENNReal.ofReal s} /
        (riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I p y < ENNReal.ofReal s} +
          intrinsicPullVol (I := I) g hEnorm p (r₀ + s))
      ≤ intrinsicInjRadius (I := I) g hEnorm p := by
  exact
    intrinsicInjRadius_ge_cheeger_gromov_taylor_on (I := I) g hEnorm p hK hR hRpi
      (fun z _ ↦ hRm (intrinsicFramedExp (I := I) g hEnorm p z))
      hloc hr₀ hfit hquarter

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/CheegerGromovTaylor/InjectivityRadius/Basic.lean ======
