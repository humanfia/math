-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Exponential/Intrinsic/Restriction.lean, DifferentialGeometry/Geometry/Comparison/InjectivityRadius/Intrinsic.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Geodesic.Naturality.OpenSubtype
import Submission.DG.Geometry.Exponential.Intrinsic.Framed.Coordinates
import Mathlib.Basic.ENNReal.Real
import Submission.DG.Geometry.Exponential.Intrinsic.Agreement

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Exponential/Intrinsic/Restriction.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

namespace DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem intrinsicGeodesic_restrictOpen
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    [RiemannianBundle (fun x : U => TangentSpace I x)]
    [IsRiemannianManifold I U] [hcompleteU : CompleteSpace U]
    [IsContinuousRiemannianBundle E (fun x : U => TangentSpace I x)]
    (hUEnorm : IsMetricNorm (g.restrictOpen U))
    (x : U) (v : TangentSpace I x) (t : ℝ) :
    (intrinsicGeodesic (I := I) (M := U) (g.restrictOpen U) hUEnorm x v t : M) =
      intrinsicGeodesic g hEnorm (x : M) (mfderiv I I (Subtype.val : U → M) x v) t := by
  let γ := intrinsicGeodesic (I := I) (M := U) (g.restrictOpen U) hUEnorm x v
  have hγgeo : Geodesic.IsGeodesic g (fun t => (γ t : M)) :=
    (Geodesic.geodesic_open_iff g U γ).mp
      (intrinsicGeodesic_isGeodesic (g.restrictOpen U) hUEnorm x v)
  have hγcont : Continuous γ :=
    intrinsicGeodesic_continuous (g.restrictOpen U) hUEnorm x v
  have hγ0 : γ 0 = x := intrinsicGeodesic_zero (g.restrictOpen U) hUEnorm x v
  let w := mfderiv I I (Subtype.val : U → M) x v
  have heq := isGeodesic_eq_of_initial g hγgeo
    (intrinsicGeodesic_isGeodesic g hEnorm (x : M) w)
    (continuous_subtype_val.comp hγcont)
    (intrinsicGeodesic_continuous g hEnorm (x : M) w)
    ((congrArg Subtype.val hγ0).trans (intrinsicGeodesic_zero g hEnorm (x : M) w).symm)
    (show (mfderiv 𝓘(ℝ, ℝ) I (fun t => (γ t : M)) 0 1 : E) =
      (mfderiv 𝓘(ℝ, ℝ) I (intrinsicGeodesic g hEnorm (x : M) w) 0 1 : E) from by
      have hc' := congrArg (fun L : ℝ →L[ℝ] E => L 1)
        (DifferentialGeometry.mfderiv_subtypeVal_comp (I := 𝓘(ℝ, ℝ)) (J := I) γ 0)
      have hvU : (mfderiv 𝓘(ℝ, ℝ) I γ 0 1 : E) = (v : E) :=
        intrinsicGeodesic_mfderiv_zero (g.restrictOpen U) hUEnorm x v
      have hvM : (mfderiv 𝓘(ℝ, ℝ) I (intrinsicGeodesic g hEnorm (x : M) w) 0 1 : E) =
          (w : E) := intrinsicGeodesic_mfderiv_zero g hEnorm (x : M) w
      exact hc'.trans (hvU.trans ((mfderiv_subtype_val_apply U x v).symm.trans hvM.symm)))
  exact congrFun heq t

theorem expMapIntrinsic_restrictOpen
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    [RiemannianBundle (fun x : U => TangentSpace I x)]
    [IsRiemannianManifold I U] [hcompleteU : CompleteSpace U]
    [IsContinuousRiemannianBundle E (fun x : U => TangentSpace I x)]
    (hUEnorm : IsMetricNorm (g.restrictOpen U))
    (x : U) (v : TangentSpace I x) :
    (expMapIntrinsic (I := I) (M := U) (g.restrictOpen U) hUEnorm x v : M) =
      expMapIntrinsic g hEnorm (x : M) (mfderiv I I (Subtype.val : U → M) x v) := by
  exact intrinsicGeodesic_restrictOpen g hEnorm U hUEnorm x v 1

end DifferentialGeometry.Geometry.Riemannian.Exponential

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem intrinsicFramedExp_restrictOpen
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    [RiemannianBundle (fun x : U => TangentSpace I x)]
    [IsRiemannianManifold I U] [CompleteSpace U]
    [IsContinuousRiemannianBundle E (fun x : U => TangentSpace I x)]
    (hUEnorm : IsMetricNorm (g.restrictOpen U)) (x : U) (v : E) :
    (intrinsicFramedExp (I := I) (M := U) (g.restrictOpen U) hUEnorm x v : M) =
      intrinsicFramedExp g hEnorm (x : M) v := by
  have hfU := intrinsicFrame_apply (g.restrictOpen U) hUEnorm x v
  have hfM := intrinsicFrame_apply g hEnorm (x : M) v
  have hexp := expMapIntrinsic_restrictOpen g hEnorm U hUEnorm x
    (normalFrame (g.restrictOpen U) x v)
  have hv : mfderiv I I (Subtype.val : U → M) x (normalFrame (g.restrictOpen U) x v) =
      normalFrame g (x : M) v :=
    (mfderiv_subtype_val_apply U x _).trans (normalFrame_restrictOpen g U x v)
  exact (congrArg Subtype.val hfU).trans
    (hexp.trans ((congrArg (expMapIntrinsic g hEnorm (x : M)) hv).trans hfM.symm))

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/Intrinsic/Restriction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/InjectivityRadius/Intrinsic.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Topology Manifold ContDiff ENNReal NNReal Bundle

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace NormalCoordinates

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [CompleteSpace E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [PseudoEMetricSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

def intrinsicInjRadiusSet
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ x : M, ∀ v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) : Set ℝ≥0∞ :=
  {r | InjOn (intrinsicFramedExp (I := I) g hEnorm p)
    (Metric.eball (0 : E) r)}

def intrinsicInjRadius
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ x : M, ∀ v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) : ℝ≥0∞ :=
  sSup (intrinsicInjRadiusSet (I := I) g hEnorm p)

omit [CompleteSpace E] [T2Space (TangentBundle I M)] [ConnectedSpace M] in
lemma intrinsicInj_down
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ x : M, ∀ v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {r r' : ℝ≥0∞} (h : r' ≤ r)
    (hr : r ∈ intrinsicInjRadiusSet (I := I) g hEnorm p) :
    r' ∈ intrinsicInjRadiusSet (I := I) g hEnorm p :=
  hr.mono (Metric.eball_subset_eball h)

omit [CompleteSpace E] [T2Space (TangentBundle I M)] [ConnectedSpace M] in
lemma zero_mem_intrInj
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ x : M, ∀ v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) :
    (0 : ℝ≥0∞) ∈ intrinsicInjRadiusSet (I := I) g hEnorm p := by
  classical
  change InjOn _ (Metric.eball (0 : E) (0 : ℝ≥0∞))
  rw [Metric.eball_zero]
  exact Set.injOn_empty _

omit [CompleteSpace E] [T2Space (TangentBundle I M)] [ConnectedSpace M] in
lemma le_intrInjRadius
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ x : M, ∀ v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {r : ℝ≥0∞}
    (hr : r ∈ intrinsicInjRadiusSet (I := I) g hEnorm p) :
    r ≤ intrinsicInjRadius (I := I) g hEnorm p :=
  le_sSup hr

omit [ConnectedSpace M] in
omit [CompleteSpace E] [T2Space (TangentBundle I M)] in
theorem intrinsicInjOn_eball
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ x : M, ∀ v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {r : ℝ≥0∞}
    (hr : r < intrinsicInjRadius (I := I) g hEnorm p) :
    InjOn (intrinsicFramedExp (I := I) g hEnorm p)
      (Metric.eball (0 : E) r) := by
  classical
  rcases lt_sSup_iff.mp hr with ⟨r', hr'_mem, hr_lt_r'⟩
  exact hr'_mem.mono
    (Metric.eball_subset_eball (le_of_lt hr_lt_r'))

omit [ConnectedSpace M] in
omit [CompleteSpace E] [T2Space (TangentBundle I M)] in
theorem intrinsicInjOn_ball
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ x : M, ∀ v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {r : Real}
    (hr : ENNReal.ofReal r < intrinsicInjRadius (I := I) g hEnorm p) :
    InjOn (intrinsicFramedExp (I := I) g hEnorm p)
      (Metric.ball (0 : E) r) := by
  have h := intrinsicInjOn_eball (I := I) g hEnorm p hr
  rwa [Metric.eball_ofReal] at h

omit [CompleteSpace E] [T2Space (TangentBundle I M)] [ConnectedSpace M] in
theorem injOn_expMap_ball_of_intrinsicInjRadius
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ x : M, ∀ v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {r : Real}
    (hr : ENNReal.ofReal r < intrinsicInjRadius (I := I) g hEnorm p) :
    InjOn (fun v : TangentSpace I p =>
      DifferentialGeometry.Geometry.Riemannian.Exponential.expMap (I := I) g p v)
      {v : TangentSpace I p | Real.sqrt (g.inner p v v) < r} := by
  intro u hu w hw huw
  have hinj := intrinsicInjOn_ball (I := I) g hEnorm p hr
  have hmem : ∀ v : TangentSpace I p,
      Real.sqrt (g.inner p v v) < r →
        (normalFrame (I := I) g p).symm v ∈ Metric.ball (0 : E) r := by
    intro v hv
    rw [Metric.mem_ball, dist_zero_right,
      ← normalFrame_sqrt (I := I) g p ((normalFrame (I := I) g p).symm v),
      ContinuousLinearEquiv.apply_symm_apply]
    exact hv
  have hkey : intrinsicFramedExp (I := I) g hEnorm p ((normalFrame (I := I) g p).symm u) =
      intrinsicFramedExp (I := I) g hEnorm p ((normalFrame (I := I) g p).symm w) := by
    simp only [intrinsicFrame_apply, ContinuousLinearEquiv.apply_symm_apply,
      ← DifferentialGeometry.Geometry.Riemannian.Exponential.expMap_eq_expMapIntrinsic
        (I := I) g hEnorm p]
    exact huw
  exact (normalFrame (I := I) g p).symm.injective (hinj (hmem u hu) (hmem w hw) hkey)

omit [CompleteSpace E] [T2Space (TangentBundle I M)] [ConnectedSpace M] in
theorem intrinsicInjRadiusSet_restrictOpen
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    [RiemannianBundle (fun x : U => TangentSpace I x)]
    [IsRiemannianManifold I U] [CompleteSpace U]
    [IsContinuousRiemannianBundle E (fun x : U => TangentSpace I x)]
    (hUEnorm : IsMetricNorm (g.restrictOpen U)) (x : U) :
    intrinsicInjRadiusSet (g.restrictOpen U) hUEnorm x =
      intrinsicInjRadiusSet g hEnorm (x : M) := by
  ext r
  change Set.InjOn (intrinsicFramedExp (g.restrictOpen U) hUEnorm x) (Metric.eball 0 r) ↔
    Set.InjOn (intrinsicFramedExp g hEnorm (x : M)) (Metric.eball 0 r)
  have heq (v : E) := intrinsicFramedExp_restrictOpen g hEnorm U hUEnorm x v
  constructor
  · intro hu v hv w hw hval
    apply hu hv hw
    apply Subtype.val_injective
    exact (heq v).trans (hval.trans (heq w).symm)
  · intro hm v hv w hw hval
    apply hm hv hw
    exact (heq v).symm.trans ((congrArg Subtype.val hval).trans (heq w))

omit [CompleteSpace E] [T2Space (TangentBundle I M)] [ConnectedSpace M] in
theorem intrinsicInjRadius_restrictOpen
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    [RiemannianBundle (fun x : U => TangentSpace I x)]
    [IsRiemannianManifold I U] [CompleteSpace U]
    [IsContinuousRiemannianBundle E (fun x : U => TangentSpace I x)]
    (hUEnorm : IsMetricNorm (g.restrictOpen U)) (x : U) :
    intrinsicInjRadius (g.restrictOpen U) hUEnorm x = intrinsicInjRadius g hEnorm (x : M) := by
  unfold intrinsicInjRadius
  rw [intrinsicInjRadiusSet_restrictOpen g hEnorm U hUEnorm x]

end NormalCoordinates
end Riemannian
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/InjectivityRadius/Intrinsic.lean ======
