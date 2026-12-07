-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Jacobi/ForceBounds.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Jacobi/CurvatureJet.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Jacobi/JetBounds.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Metric/JetBounds.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Metric/LocalJetBounds.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Exponential.Intrinsic.Framed.JacobiJets
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Bounds.CurvatureOperator
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Metric.Instances
import Submission.DG.Geometry.Metric.Coordinates.InnerExpansion
import Submission.DG.Geometry.Comparison.Volume.Intrinsic.Gronwall
import Submission.DG.Geometry.Metric.PointwiseInner.Bounds
import Submission.DG.Geometry.Exponential.Intrinsic.Framed.MetricJets
import Submission.DG.Geometry.Metric.Comparison.DistanceScaling

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Jacobi/ForceBounds.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry
namespace CheegerGromovCompactness

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E] [CompleteSpace E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem sqrt_six_add_le
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (x : M)
    (a b c d e f : TangentSpace I x) :
    Real.sqrt (g.inner x (a + b + c + d + e + f)
      (a + b + c + d + e + f)) <=
      Real.sqrt (g.inner x a a) +
        Real.sqrt (g.inner x b b) +
        Real.sqrt (g.inner x c c) +
        Real.sqrt (g.inner x d d) +
        Real.sqrt (g.inner x e e) +
        Real.sqrt (g.inner x f f) := by
  have hab := Geometry.Riemannian.sqrt_inner_add_le (I := I) g x a b
  have habc :=
    Geometry.Riemannian.sqrt_inner_add_le (I := I) g x (a + b) c
  have habcd :=
    Geometry.Riemannian.sqrt_inner_add_le (I := I) g x (a + b + c) d
  have habcde :=
    Geometry.Riemannian.sqrt_inner_add_le (I := I) g x (a + b + c + d) e
  have habcdef :=
    Geometry.Riemannian.sqrt_inner_add_le (I := I) g x
      (a + b + c + d + e) f
  linarith

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
theorem jacobi_variation_force_le
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I))
    {C0 C1 : Real}
    (h0 : HasCurvDerivBound (I := I) P 0 C0)
    (h1 : HasCurvDerivBound (I := I) P 1 C1) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : T2Space P.M := P.t2
    ∀ (f : Real -> Real -> P.M)
      (V : ∀ s t : Real, TangentSpace I (f s t)) (t : Real),
      ContMDiff 𝓘(Real, Real) I ∞ (fun v : Real => f 0 v) ->
      ContMDiff 𝓘(Real, Real) I.tangent ∞
        (fun v : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M -> Type _))
            (f 0 v) (Geometry.Riemannian.Variation.varFst (I := I) f 0 v) :
              TangentBundle I P.M)) ->
      ContMDiff 𝓘(Real, Real) I.tangent ∞
        (fun v : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M -> Type _))
            (f 0 v) (Geometry.Riemannian.Variation.varSnd (I := I) f 0 v) :
              TangentBundle I P.M)) ->
      ContMDiff 𝓘(Real, Real) I.tangent ∞
        (fun v : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M -> Type _))
            (f 0 v) (V 0 v) : TangentBundle I P.M)) ->
      ContMDiff 𝓘(Real, Real) I ∞ (fun s : Real => f s t) ->
      ContMDiff 𝓘(Real, Real) I.tangent ∞
        (fun s : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M -> Type _))
            (f s t) (V s t) : TangentBundle I P.M)) ->
      ContMDiff 𝓘(Real, Real) I.tangent ∞
        (fun s : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M -> Type _))
            (f s t) (Geometry.Riemannian.Variation.varSnd (I := I) f s t) :
              TangentBundle I P.M)) ->
      let A := Geometry.Riemannian.Variation.varFst (I := I) f 0 t
      let T := Geometry.Riemannian.Variation.varSnd (I := I) f 0 t
      let J := V 0 t
      let K :=
        Geometry.Riemannian.Variation.covSnd (I := I) P.metric f
          (fun s v => Geometry.Riemannian.Variation.varFst (I := I) f s v)
          0 t
      let DJ :=
        Geometry.Riemannian.Variation.covSnd (I := I) P.metric f V 0 t
      let F :=
        Geometry.Riemannian.Variation.jacobianVarForce (I := I) P.metric f V t
      let L : TangentSpace I (f 0 t) -> Real :=
        fun z => Real.sqrt (P.metric.inner (f 0 t) z z)
      L F <=
        C1 * L T * L A * L T * L J +
          C0 * L K * L T * L J +
          2 * (C0 * L A * L T * L DJ) +
          C1 * L A * L J * L T * L T +
          C0 * L J * L K * L T +
          C0 * L J * L T * L K := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let : T2Space P.M := P.t2
  intro f V t hγt hAt hTt hJt hγs hJs hTs
  let A := Geometry.Riemannian.Variation.varFst (I := I) f 0 t
  let T := Geometry.Riemannian.Variation.varSnd (I := I) f 0 t
  let J := V 0 t
  let K :=
    Geometry.Riemannian.Variation.covSnd (I := I) P.metric f
      (fun s v => Geometry.Riemannian.Variation.varFst (I := I) f s v) 0 t
  let DJ :=
    Geometry.Riemannian.Variation.covSnd (I := I) P.metric f V 0 t
  let L : TangentSpace I (f 0 t) -> Real :=
    fun z => Real.sqrt (P.metric.inner (f 0 t) z z)
  let F1 :=
    Geometry.Riemannian.Variation.curvDerivAlong (I := I) P.metric
      (fun v : Real => f 0 v)
      (fun v : Real => Geometry.Riemannian.Variation.varFst (I := I) f 0 v)
      (fun v : Real => Geometry.Riemannian.Variation.varSnd (I := I) f 0 v)
      (fun v : Real => V 0 v) t
  let F2 :=
    Geometry.Riemannian.Variation.curvAlong (I := I) P.metric
      (fun v : Real => f 0 v)
      (fun v : Real =>
        Geometry.Riemannian.Variation.covSnd (I := I) P.metric f
          (fun s w => Geometry.Riemannian.Variation.varFst (I := I) f s w)
          0 v)
      (fun v : Real => Geometry.Riemannian.Variation.varSnd (I := I) f 0 v)
      (fun v : Real => V 0 v) t
  let F3 :=
    Geometry.Riemannian.Variation.varCurv (I := I) P.metric f
      (fun s v =>
        Geometry.Riemannian.Variation.covSnd (I := I) P.metric f V s v)
      0 t
  let F4 :=
    Geometry.Riemannian.Variation.curvDerivAlong (I := I) P.metric
      (fun s : Real => f s t) (fun s : Real => V s t)
      (fun s : Real => Geometry.Riemannian.Variation.varSnd (I := I) f s t)
      (fun s : Real => Geometry.Riemannian.Variation.varSnd (I := I) f s t)
      0
  let F5 :=
    Geometry.Riemannian.Variation.curvAlong (I := I) P.metric
      (fun v : Real => f 0 v) (fun v : Real => V 0 v)
      (fun v : Real =>
        Geometry.Riemannian.Variation.covSnd (I := I) P.metric f
          (fun s w => Geometry.Riemannian.Variation.varFst (I := I) f s w)
          0 v)
      (fun v : Real => Geometry.Riemannian.Variation.varSnd (I := I) f 0 v) t
  let F6 :=
    Geometry.Riemannian.Variation.curvAlong (I := I) P.metric
      (fun v : Real => f 0 v) (fun v : Real => V 0 v)
      (fun v : Real => Geometry.Riemannian.Variation.varSnd (I := I) f 0 v)
      (fun v : Real =>
        Geometry.Riemannian.Variation.covSnd (I := I) P.metric f
          (fun s w => Geometry.Riemannian.Variation.varFst (I := I) f s w)
          0 v) t
  have hF1 : L F1 <= C1 * L T * L A * L T * L J := by
    simpa only [F1, L, T, A, J,
      Geometry.Riemannian.Variation.varSnd] using
      (HasCurvDerivBound.curvature_derivative_along_le (I := I) P h1
        (fun v : Real => f 0 v)
        (fun v : Real => Geometry.Riemannian.Variation.varFst (I := I) f 0 v)
        (fun v : Real => Geometry.Riemannian.Variation.varSnd (I := I) f 0 v)
        (fun v : Real => V 0 v) t hγt hAt hTt hJt)
  have hF2 : L F2 <= C0 * L K * L T * L J := by
    simpa only [F2, L, K, T, J] using
      (HasCurvDerivBound.curvature_along_le (I := I) P h0 (fun v : Real => f 0 v)
        (fun v : Real =>
          Geometry.Riemannian.Variation.covSnd (I := I) P.metric f
            (fun s w => Geometry.Riemannian.Variation.varFst (I := I) f s w)
            0 v)
        (fun v : Real => Geometry.Riemannian.Variation.varSnd (I := I) f 0 v)
        (fun v : Real => V 0 v) t)
  have hF3 : L F3 <= C0 * L A * L T * L DJ := by
    simpa only [F3, L, A, T, DJ,
      Geometry.Riemannian.Variation.varCurv] using
      (HasCurvDerivBound.curvature_along_le (I := I) P h0 (fun v : Real => f 0 v)
        (fun v : Real => Geometry.Riemannian.Variation.varFst (I := I) f 0 v)
        (fun v : Real => Geometry.Riemannian.Variation.varSnd (I := I) f 0 v)
        (fun v : Real =>
          Geometry.Riemannian.Variation.covSnd (I := I) P.metric f V 0 v) t)
  have hF4 : L F4 <= C1 * L A * L J * L T * L T := by
    simpa only [F4, L, A, J, T,
      Geometry.Riemannian.Variation.varFst] using
      (HasCurvDerivBound.curvature_derivative_along_le (I := I) P h1
        (fun s : Real => f s t) (fun s : Real => V s t)
        (fun s : Real => Geometry.Riemannian.Variation.varSnd (I := I) f s t)
        (fun s : Real => Geometry.Riemannian.Variation.varSnd (I := I) f s t)
        0 hγs hJs hTs hTs)
  have hF5 : L F5 <= C0 * L J * L K * L T := by
    simpa only [F5, L, J, K, T] using
      (HasCurvDerivBound.curvature_along_le (I := I) P h0 (fun v : Real => f 0 v)
        (fun v : Real => V 0 v)
        (fun v : Real =>
          Geometry.Riemannian.Variation.covSnd (I := I) P.metric f
            (fun s w => Geometry.Riemannian.Variation.varFst (I := I) f s w)
            0 v)
        (fun v : Real => Geometry.Riemannian.Variation.varSnd (I := I) f 0 v)
        t)
  have hF6 : L F6 <= C0 * L J * L T * L K := by
    simpa only [F6, L, J, T, K] using
      (HasCurvDerivBound.curvature_along_le (I := I) P h0 (fun v : Real => f 0 v)
        (fun v : Real => V 0 v)
        (fun v : Real => Geometry.Riemannian.Variation.varSnd (I := I) f 0 v)
        (fun v : Real =>
          Geometry.Riemannian.Variation.covSnd (I := I) P.metric f
            (fun s w => Geometry.Riemannian.Variation.varFst (I := I) f s w)
            0 v) t)
  have hF3two : L ((2 : Real) • F3) <=
      2 * (C0 * L A * L T * L DJ) := by
    rw [show L ((2 : Real) • F3) = 2 * L F3 from by
      simpa only [L, abs_of_nonneg (by norm_num : (0 : Real) <= 2)] using
        (Geometry.Riemannian.sqrt_inner_smul
          (I := I) P.metric (f 0 t) (2 : Real) F3)]
    exact mul_le_mul_of_nonneg_left hF3 (by norm_num)
  have hsum :
      L (F1 + F2 + (2 : Real) • F3 + F4 + F5 + F6) <=
        L F1 + L F2 + L ((2 : Real) • F3) + L F4 + L F5 + L F6 := by
    exact sqrt_six_add_le (I := I) P.metric (f 0 t)
      F1 F2 ((2 : Real) • F3) F4 F5 F6
  have hneg :
      L (-(F1 + F2 + (2 : Real) • F3 + F4 + F5 + F6)) =
        L (F1 + F2 + (2 : Real) • F3 + F4 + F5 + F6) := by
    simpa only [L, neg_one_smul, abs_neg, abs_one, one_mul] using
      (Geometry.Riemannian.sqrt_inner_smul (I := I) P.metric (f 0 t)
        (-1 : Real) (F1 + F2 + (2 : Real) • F3 + F4 + F5 + F6))
  change
    L (Geometry.Riemannian.Variation.jacobianVarForce
      (I := I) P.metric f V t) <=
      C1 * L T * L A * L T * L J +
        C0 * L K * L T * L J +
        2 * (C0 * L A * L T * L DJ) +
        C1 * L A * L J * L T * L T +
        C0 * L J * L K * L T +
        C0 * L J * L T * L K
  rw [show Geometry.Riemannian.Variation.jacobianVarForce
      (I := I) P.metric f V t =
        -(F1 + F2 + (2 : Real) • F3 + F4 + F5 + F6) from rfl,
    hneg]
  linarith

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem intrinsic_jacobi_force_le
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) P)
    {C0 C1 : Real}
    (h0 : HasCurvDerivBound (I := I) P 0 C0)
    (h1 : HasCurvDerivBound (I := I) P 1 C1)
    (p : P.M) (u a b : E) (t : Real) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    letI : IsManifold I 1 P.M :=
      IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : T2Space P.M := P.t2
    letI : T2Space (TangentBundle I P.M) := P.t2TangentBundle
    letI : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
      P.riemBundle (I := I)
    letI : (x : P.M) → InnerProductSpace Real (TangentSpace I x) :=
      P.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun x : P.M => TangentSpace I x) :=
      P.riemBundle_cont (I := I)
    letI : EMetricSpace P.M := P.emetricSpace (I := I)
    letI : CompleteSpace P.M :=
      MetricComplete.complete (I := I) P hcomplete
    let hEnorm : ∀ (x : P.M) (v : TangentSpace I x),
        ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (P.metric.inner x v v)) := by
      intro x v
      exact Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
        (I := I) P.metric x v
    let f : Real → Real → P.M := fun s v =>
      Geometry.Riemannian.Exponential.intrinsicLaunch3
        (I := I) P.metric hEnorm p u a b ((s, 0), v)
    let V : ∀ s v : Real, TangentSpace I (f s v) := fun s v =>
      Geometry.Riemannian.Exponential.intrinsicLaunchJ
        (I := I) P.metric hEnorm p u a b (s, v)
    let A := Geometry.Riemannian.Variation.varFst (I := I) f 0 t
    let T := Geometry.Riemannian.Variation.varSnd (I := I) f 0 t
    let J := V 0 t
    let K :=
      Geometry.Riemannian.Variation.covSnd (I := I) P.metric f
        (fun s v => Geometry.Riemannian.Variation.varFst (I := I) f s v)
        0 t
    let DJ :=
      Geometry.Riemannian.Variation.covSnd (I := I) P.metric f V 0 t
    let F :=
      Geometry.Riemannian.Variation.jacobianVarForce (I := I) P.metric f V t
    let L : TangentSpace I (f 0 t) → Real :=
      fun z => Real.sqrt (P.metric.inner (f 0 t) z z)
    L F <=
      C1 * L T * L A * L T * L J +
        C0 * L K * L T * L J +
        2 * (C0 * L A * L T * L DJ) +
        C1 * L A * L J * L T * L T +
        C0 * L J * L K * L T +
        C0 * L J * L T * L K := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : IsManifold I ∞ P.M := P.smooth
  let : IsManifold I 1 P.M :=
    IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let : T2Space P.M := P.t2
  let : T2Space (TangentBundle I P.M) := P.t2TangentBundle
  let : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
    P.riemBundle (I := I)
  let : (x : P.M) → InnerProductSpace Real (TangentSpace I x) :=
    P.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun x : P.M => TangentSpace I x) :=
    P.riemBundle_cont (I := I)
  let : EMetricSpace P.M := P.emetricSpace (I := I)
  let : CompleteSpace P.M :=
    MetricComplete.complete (I := I) P hcomplete
  let hEnorm : ∀ (x : P.M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (P.metric.inner x v v)) := by
    intro x v
    exact Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
      (I := I) P.metric x v
  let f : Real → Real → P.M := fun s v =>
    Geometry.Riemannian.Exponential.intrinsicLaunch3
      (I := I) P.metric hEnorm p u a b ((s, 0), v)
  let V : ∀ s v : Real, TangentSpace I (f s v) := fun s v =>
    Geometry.Riemannian.Exponential.intrinsicLaunchJ
      (I := I) P.metric hEnorm p u a b (s, v)
  let Q := (modelWithCornersSelf Real Real).prod
    (modelWithCornersSelf Real Real)
  have hf :
      ContMDiff Q I ∞ (fun q : Real × Real => f q.1 q.2) := by
    have hincl :
        ContMDiff Q
          (((modelWithCornersSelf Real Real).prod
            (modelWithCornersSelf Real Real)).prod
              (modelWithCornersSelf Real Real))
          ∞ (fun q : Real × Real => ((q.1, (0 : Real)), q.2)) :=
      (contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd
    exact
      (Geometry.Riemannian.Exponential.intrinsicLaunch3_smooth
        (I := I) P.metric hEnorm p u a b).comp hincl
  have hV :
      ContMDiff Q I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M → Type _))
            (f q.1 q.2) (V q.1 q.2) : TangentBundle I P.M)) := by
    simpa only [f, V] using
      Geometry.Riemannian.Exponential.intrinsicLaunchJ_smooth
        (I := I) P.metric hEnorm p u a b
  have hA :
      ContMDiff Q I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M → Type _))
            (f q.1 q.2)
            (Geometry.Riemannian.Variation.varFst
              (I := I) f q.1 q.2) : TangentBundle I P.M)) := by
    change ContMDiff Q (I.prod 𝓘(Real, E)) ∞
      (fun q : Real × Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : P.M → Type _))
          (f q.1 q.2)
          (Geometry.Riemannian.Variation.varFst
            (I := I) f q.1 q.2) : TangentBundle I P.M))
    refine ContMDiff.congr
      (Geometry.Riemannian.Exponential.intrinsicLaunchDir_smooth
        (I := I) P.metric hEnorm p u a b ((1, 0), 0)) ?_
    intro q
    apply TotalSpace.ext
    · rfl
    · exact heq_of_eq
        (Geometry.Riemannian.Exponential.intrinsicLaunchA_eq
          (I := I) P.metric hEnorm p u a b q).symm
  have hT :
      ContMDiff Q I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M → Type _))
            (f q.1 q.2)
            (Geometry.Riemannian.Variation.varSnd
              (I := I) f q.1 q.2) : TangentBundle I P.M)) := by
    change ContMDiff Q (I.prod 𝓘(Real, E)) ∞
      (fun q : Real × Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : P.M → Type _))
          (f q.1 q.2)
          (Geometry.Riemannian.Variation.varSnd
            (I := I) f q.1 q.2) : TangentBundle I P.M))
    refine ContMDiff.congr
      (Geometry.Riemannian.Exponential.intrinsicLaunchDir_smooth
        (I := I) P.metric hEnorm p u a b ((0, 0), 1)) ?_
    intro q
    apply TotalSpace.ext
    · rfl
    · exact heq_of_eq
        (Geometry.Riemannian.Exponential.intrinsicLaunchT_eq
          (I := I) P.metric hEnorm p u a b q).symm
  have hzero :
      ContMDiff (modelWithCornersSelf Real Real) Q ∞
        (fun v : Real => ((0 : Real), v)) :=
    contMDiff_const.prodMk contMDiff_id
  have ht :
      ContMDiff (modelWithCornersSelf Real Real) Q ∞
        (fun s : Real => (s, t)) :=
    contMDiff_id.prodMk contMDiff_const
  have hγt :
      ContMDiff (modelWithCornersSelf Real Real) I ∞
        (fun v : Real => f 0 v) :=
    hf.comp hzero
  have hAt :
      ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
        (fun v : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M → Type _))
            (f 0 v)
            (Geometry.Riemannian.Variation.varFst
              (I := I) f 0 v) : TangentBundle I P.M)) :=
    hA.comp hzero
  have hTt :
      ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
        (fun v : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M → Type _))
            (f 0 v)
            (Geometry.Riemannian.Variation.varSnd
              (I := I) f 0 v) : TangentBundle I P.M)) :=
    hT.comp hzero
  have hJt :
      ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
        (fun v : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M → Type _))
            (f 0 v) (V 0 v) : TangentBundle I P.M)) :=
    hV.comp hzero
  have hγs :
      ContMDiff (modelWithCornersSelf Real Real) I ∞
        (fun s : Real => f s t) :=
    hf.comp ht
  have hJs :
      ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
        (fun s : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M → Type _))
            (f s t) (V s t) : TangentBundle I P.M)) :=
    hV.comp ht
  have hTs :
      ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
        (fun s : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M → Type _))
            (f s t)
            (Geometry.Riemannian.Variation.varSnd
              (I := I) f s t) : TangentBundle I P.M)) :=
    hT.comp ht
  exact jacobi_variation_force_le (I := I) P h0 h1 f V t
    hγt hAt hTt hJt hγs hJs hTs

end CheegerGromovCompactness
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Jacobi/ForceBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Jacobi/CurvatureJet.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation
open scoped Bundle Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry
namespace CheegerGromovCompactness

inductive IntrinsicJacobiJetAtom
  | pathT
  | pathDt
  | aJet (n : Nat)
  | aTime (n : Nat)
  | bJet (n : Nat)
  | bTime (n : Nat)

inductive CurvatureJetTerm
  | zero
  | atom (a : IntrinsicJacobiJetAtom)
  | add (x y : CurvatureJetTerm)
  | scale (c : Real) (x : CurvatureJetTerm)
  | curv (k : Nat) (slots : Fin (k + 3) -> CurvatureJetTerm)

instance : Zero CurvatureJetTerm := ⟨CurvatureJetTerm.zero⟩
instance : Add CurvatureJetTerm := ⟨CurvatureJetTerm.add⟩
instance : SMul Real CurvatureJetTerm := ⟨CurvatureJetTerm.scale⟩

private def slots3 (x y z : CurvatureJetTerm) : Fin 3 -> CurvatureJetTerm :=
  Fin.cons x (Fin.cons y (fun _ => z))

private def slots4 (w x y z : CurvatureJetTerm) : Fin 4 -> CurvatureJetTerm :=
  Fin.cons w (slots3 x y z)

def intrinsicJacobiCorrectionTerm (n : Nat) : CurvatureJetTerm :=
  let T := CurvatureJetTerm.atom IntrinsicJacobiJetAtom.pathT
  let dT := CurvatureJetTerm.atom IntrinsicJacobiJetAtom.pathDt
  let A := CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.aJet 0)
  let dA := CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.aTime 0)
  let B := CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.bJet n)
  let dB := CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.bTime n)
  CurvatureJetTerm.curv 1 (slots4 T A T B) +
    CurvatureJetTerm.curv 0 (slots3 dA T B) +
    CurvatureJetTerm.curv 0 (slots3 A dT B) +
    (2 : Real) • CurvatureJetTerm.curv 0 (slots3 A T dB) +
    CurvatureJetTerm.curv 1 (slots4 A B T T) +
    CurvatureJetTerm.curv 0 (slots3 B dA T) +
    CurvatureJetTerm.curv 0 (slots3 B T dA)

def CurvatureJetTerm.finSum : {n : Nat} -> (Fin n -> CurvatureJetTerm) -> CurvatureJetTerm
  | 0, _ => 0
  | _ + 1, terms =>
      terms 0 + CurvatureJetTerm.finSum (fun i => terms i.succ)

def CurvatureJetTerm.launchDeriv : CurvatureJetTerm -> CurvatureJetTerm
  | .zero => 0
  | .atom .pathT => .atom (.aTime 0)
  | .atom .pathDt => 0
  | .atom (.aJet n) => .atom (.aJet (n + 1))
  | .atom (.aTime n) =>
      .atom (.aTime (n + 1)) +
        .curv 0 (slots3 (.atom (.aJet 0)) (.atom .pathT)
          (.atom (.aJet n)))
  | .atom (.bJet n) => .atom (.bJet (n + 1))
  | .atom (.bTime n) =>
      .atom (.bTime (n + 1)) +
        .curv 0 (slots3 (.atom (.aJet 0)) (.atom .pathT)
          (.atom (.bJet n)))
  | .add x y => x.launchDeriv + y.launchDeriv
  | .scale c x => c • x.launchDeriv
  | .curv k slots =>
      .curv (k + 1) (Fin.cons (.atom (.aJet 0)) slots) +
        CurvatureJetTerm.finSum (fun i =>
          .curv k (Function.update slots i (slots i).launchDeriv))

def CurvatureJetTerm.launchIter : Nat -> CurvatureJetTerm -> CurvatureJetTerm
  | 0, term => term
  | n + 1, term => (term.launchIter n).launchDeriv

def intrinsicJacobiResidualTerm : Nat -> CurvatureJetTerm
  | 0 => 0
  | n + 1 =>
      (intrinsicJacobiResidualTerm n).launchDeriv +
        (-1 : Real) • intrinsicJacobiCorrectionTerm n

def CurvatureJetTerm.majorant
    (C : Nat -> Real) (B : IntrinsicJacobiJetAtom -> Real) : CurvatureJetTerm -> Real
  | .zero => 0
  | .atom leaf => B leaf
  | .add x y => x.majorant C B + y.majorant C B
  | .scale c x => |c| * x.majorant C B
  | .curv k slots => C k * ∏ i, (slots i).majorant C B

theorem CurvatureJetTerm.majorant_nonneg
    (C : Nat -> Real) (B : IntrinsicJacobiJetAtom -> Real)
    (hC : forall k, 0 <= C k) (hB : forall atom, 0 <= B atom) :
    forall term : CurvatureJetTerm, 0 <= term.majorant C B := by
  intro term
  induction term with
  | zero =>
      exact le_rfl
  | atom leaf =>
      exact hB leaf
  | add x y ihx ihy =>
      exact add_nonneg ihx ihy
  | scale c x ih =>
      exact mul_nonneg (abs_nonneg c) ih
  | curv k slots ih =>
      exact mul_nonneg (hC k) (Finset.prod_nonneg fun i _ => ih i)

def CurvatureJetTerm.allAtoms : CurvatureJetTerm -> (IntrinsicJacobiJetAtom -> Prop) -> Prop
  | CurvatureJetTerm.zero, _ => True
  | CurvatureJetTerm.atom leaf, P => P leaf
  | CurvatureJetTerm.add x y, P => x.allAtoms P ∧ y.allAtoms P
  | CurvatureJetTerm.scale _ x, P => x.allAtoms P
  | CurvatureJetTerm.curv _ slots, P => forall i, (slots i).allAtoms P

def IntrinsicJacobiJetAtom.atMost : IntrinsicJacobiJetAtom -> Nat -> Prop
  | .pathT, _ => True
  | .pathDt, _ => True
  | .aJet k, n => k <= n
  | .aTime k, n => k <= n
  | .bJet k, n => k <= n
  | .bTime k, n => k <= n

theorem IntrinsicJacobiJetAtom.at_most_mono
    {atom : IntrinsicJacobiJetAtom} {m n : Nat} (hmn : m <= n) :
    atom.atMost m -> atom.atMost n := by
  cases atom with
  | pathT =>
      intro h
      trivial
  | pathDt =>
      intro h
      trivial
  | aJet k =>
      intro hk
      exact hk.trans hmn
  | aTime k =>
      intro hk
      exact hk.trans hmn
  | bJet k =>
      intro hk
      exact hk.trans hmn
  | bTime k =>
      intro hk
      exact hk.trans hmn

theorem CurvatureJetTerm.all_atoms_mono
    {P Q : IntrinsicJacobiJetAtom -> Prop}
    (hPQ : forall atom, P atom -> Q atom) :
    forall term : CurvatureJetTerm, term.allAtoms P -> term.allAtoms Q := by
  intro term
  induction term with
  | zero =>
      intro hterm
      trivial
  | atom leaf =>
      intro hterm
      exact hPQ leaf hterm
  | add x y ihx ihy =>
      intro hterm
      exact ⟨ihx hterm.1, ihy hterm.2⟩
  | scale c x ih =>
      intro hterm
      exact ih hterm
  | curv k slots ih =>
      intro hterm i
      exact ih i (hterm i)

theorem CurvatureJetTerm.fin_sum_atoms
    {P : IntrinsicJacobiJetAtom -> Prop} :
    forall {n : Nat} (terms : Fin n -> CurvatureJetTerm),
      (forall i, (terms i).allAtoms P) ->
        (CurvatureJetTerm.finSum terms).allAtoms P := by
  intro n
  induction n with
  | zero =>
      intro terms hterms
      trivial
  | succ n ih =>
      intro terms hterms
      exact ⟨hterms 0, ih (fun i => terms i.succ) (fun i => hterms i.succ)⟩

theorem CurvatureJetTerm.launch_deriv_all_atoms :
    forall (term : CurvatureJetTerm) (n : Nat),
      term.allAtoms (fun atom => atom.atMost n) ->
        term.launchDeriv.allAtoms (fun atom => atom.atMost (n + 1)) := by
  intro term
  induction term with
  | zero =>
      intro n hterm
      trivial
  | atom leaf =>
      intro n hterm
      cases leaf with
      | pathT =>
          exact Nat.zero_le _
      | pathDt =>
          trivial
      | aJet k =>
          exact Nat.add_le_add_right hterm 1
      | aTime k =>
          constructor
          · exact Nat.add_le_add_right hterm 1
          · intro i
            fin_cases i
            · exact Nat.zero_le _
            · trivial
            · exact hterm.trans (Nat.le_succ n)
      | bJet k =>
          exact Nat.add_le_add_right hterm 1
      | bTime k =>
          constructor
          · exact Nat.add_le_add_right hterm 1
          · intro i
            fin_cases i
            · exact Nat.zero_le _
            · trivial
            · exact hterm.trans (Nat.le_succ n)
  | add x y ihx ihy =>
      intro n hterm
      exact ⟨ihx n hterm.1, ihy n hterm.2⟩
  | scale c x ih =>
      intro n hterm
      exact ih n hterm
  | curv k slots ih =>
      intro n hterm
      constructor
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact Nat.zero_le _
        · exact CurvatureJetTerm.all_atoms_mono
            (fun atom hatom =>
              IntrinsicJacobiJetAtom.at_most_mono (Nat.le_succ n) hatom)
            (slots j) (hterm j)
      · apply CurvatureJetTerm.fin_sum_atoms
        intro i j
        by_cases hji : j = i
        · subst j
          rw [Function.update_self]
          exact ih i n (hterm i)
        · rw [Function.update_of_ne hji]
          exact CurvatureJetTerm.all_atoms_mono
            (fun atom hatom =>
              IntrinsicJacobiJetAtom.at_most_mono (Nat.le_succ n) hatom)
            (slots j) (hterm j)

private theorem slots3_atoms
    {P : IntrinsicJacobiJetAtom -> Prop} {x y z : CurvatureJetTerm}
    (hx : x.allAtoms P) (hy : y.allAtoms P) (hz : z.allAtoms P) :
    forall i, (slots3 x y z i).allAtoms P := by
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

private theorem slots4_atoms
    {P : IntrinsicJacobiJetAtom -> Prop} {w x y z : CurvatureJetTerm}
    (hw : w.allAtoms P) (hx : x.allAtoms P)
    (hy : y.allAtoms P) (hz : z.allAtoms P) :
    forall i, (slots4 w x y z i).allAtoms P := by
  intro i
  fin_cases i
  · exact hw
  · exact hx
  · exact hy
  · exact hz

theorem intrinsic_jacobi_correction_term_all_atoms (n : Nat) :
    (intrinsicJacobiCorrectionTerm n).allAtoms (fun atom => atom.atMost n) := by
  let P : IntrinsicJacobiJetAtom -> Prop := fun atom => atom.atMost n
  let T := CurvatureJetTerm.atom IntrinsicJacobiJetAtom.pathT
  let dT := CurvatureJetTerm.atom IntrinsicJacobiJetAtom.pathDt
  let A := CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.aJet 0)
  let dA := CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.aTime 0)
  let B := CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.bJet n)
  let dB := CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.bTime n)
  have hT : T.allAtoms P := trivial
  have hdT : dT.allAtoms P := trivial
  have hA : A.allAtoms P := Nat.zero_le n
  have hdA : dA.allAtoms P := Nat.zero_le n
  have hB : B.allAtoms P := le_rfl
  have hdB : dB.allAtoms P := le_rfl
  have h1 := slots4_atoms hT hA hT hB
  have h2 := slots3_atoms hdA hT hB
  have h3 := slots3_atoms hA hdT hB
  have h4 := slots3_atoms hA hT hdB
  have h5 := slots4_atoms hA hB hT hT
  have h6 := slots3_atoms hB hdA hT
  have h7 := slots3_atoms hB hT hdA
  exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩

theorem intrinsic_jacobi_residual_term_all_atoms :
    forall n : Nat,
      (intrinsicJacobiResidualTerm (n + 1)).allAtoms
        (fun atom => atom.atMost n) := by
  intro n
  induction n with
  | zero =>
      change
        ((intrinsicJacobiResidualTerm 0).launchDeriv +
          (-1 : Real) • intrinsicJacobiCorrectionTerm 0).allAtoms
            (fun atom => atom.atMost 0)
      exact ⟨trivial, intrinsic_jacobi_correction_term_all_atoms 0⟩
  | succ n ih =>
      change
        ((intrinsicJacobiResidualTerm (n + 1)).launchDeriv +
          (-1 : Real) • intrinsicJacobiCorrectionTerm (n + 1)).allAtoms
            (fun atom => atom.atMost (n + 1))
      exact
        ⟨CurvatureJetTerm.launch_deriv_all_atoms (intrinsicJacobiResidualTerm (n + 1)) n ih,
          intrinsic_jacobi_correction_term_all_atoms (n + 1)⟩

theorem CurvatureJetTerm.all_atoms_true :
    forall term : CurvatureJetTerm, term.allAtoms (fun _ => True) := by
  intro term
  induction term with
  | zero => trivial
  | atom leaf => trivial
  | add x y ihx ihy => exact ⟨ihx, ihy⟩
  | scale c x ih => exact ih
  | curv k slots ih => exact ih

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E] [CompleteSpace E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable [RiemannianBundle (fun x : M => TangentSpace I x)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
noncomputable def IntrinsicJacobiJetAtom.eval
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (atom : IntrinsicJacobiJetAtom) (q : Real × Real) :
    TangentSpace I
      (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2)) :=
  let f : Real -> Real -> M := fun r t =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), t)
  let A : forall r t : Real, TangentSpace I (f r t) := fun r t =>
    varFst (I := I) f r t
  let B : forall r t : Real, TangentSpace I (f r t) := fun r t =>
    intrinsicLaunchJ (I := I) g hEnorm p u a b (r, t)
  match atom with
  | .pathT => varSnd (I := I) f q.1 q.2
  | .pathDt =>
      covSnd (I := I) g f (fun r t => varSnd (I := I) f r t) q.1 q.2
  | .aJet n => covFstIter (I := I) g f n A q.1 q.2
  | .aTime n =>
      covSnd (I := I) g f
        (fun r t => covFstIter (I := I) g f n A r t) q.1 q.2
  | .bJet n => covFstIter (I := I) g f n B q.1 q.2
  | .bTime n =>
      covSnd (I := I) g f
        (fun r t => covFstIter (I := I) g f n B r t) q.1 q.2

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem IntrinsicJacobiJetAtom.path_dt_zero
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (r t : Real) :
    IntrinsicJacobiJetAtom.pathDt.eval (I := I) g hEnorm p u a b (r, t) = 0 := by
  let f : Real -> Real -> M := fun s v =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), v)
  let gamma : Real -> M := fun v => f r v
  have hgamma :
      ContMDiff (modelWithCornersSelf Real Real) I ∞ gamma := by
    have hincl :
        ContMDiff
          (modelWithCornersSelf Real Real)
          (((modelWithCornersSelf Real Real).prod
            (modelWithCornersSelf Real Real)).prod
              (modelWithCornersSelf Real Real))
          ∞ (fun v : Real => ((r, (0 : Real)), v)) :=
      (contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id
    simpa only [gamma, f, Function.comp_def] using
      (intrinsicLaunch3_smooth (I := I) g hEnorm p u a b).comp hincl
  have hgeo :
      DifferentialGeometry.Geometry.Riemannian.Geodesic.IsGeodesic
        (I := I) g gamma := by
    simpa only [gamma, f, intrinsicLaunch3, zero_smul, add_zero] using
      intrinsicGeodesic_isGeodesic (I := I) g hEnorm p
        (show TangentSpace I p from u + r • a)
  have hz :=
    (covDerivAlong_velocity_eq_zero_iff_hasGeodesicEquationAt
      (I := I) g gamma t hgamma).2 (hgeo.hasGeodesicEquationAt t)
  simpa only [IntrinsicJacobiJetAtom.eval, f, gamma, covSnd, varSnd] using hz

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem IntrinsicJacobiJetAtom.a_jet_eq_self
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (n : Nat) (r t : Real) :
    (IntrinsicJacobiJetAtom.aJet n).eval (I := I) g hEnorm p u a b (r, t) =
      (IntrinsicJacobiJetAtom.bJet n).eval (I := I) g hEnorm p u a a (r, t) := by
  let fb : Real -> Real -> M := fun s v =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), v)
  let fa : Real -> Real -> M := fun s v =>
    intrinsicLaunch3 (I := I) g hEnorm p u a a ((s, 0), v)
  have hf : fb = fa := by
    funext s v
    simp only [fb, fa, intrinsicLaunch3, zero_smul, add_zero]
  change
    covFstIter (I := I) g fb n
        (fun s v => varFst (I := I) fb s v) r t =
      intrinsicLaunchJet (I := I) g hEnorm p u a a n (r, t)
  rw [hf]
  exact intrinsicAJet_self (I := I) g hEnorm p u a n (r, t)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem IntrinsicJacobiJetAtom.a_time_eq_self
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (n : Nat) (r t : Real) :
    (IntrinsicJacobiJetAtom.aTime n).eval (I := I) g hEnorm p u a b (r, t) =
      (IntrinsicJacobiJetAtom.bTime n).eval (I := I) g hEnorm p u a a (r, t) := by
  let fb : Real -> Real -> M := fun s v =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), v)
  let fa : Real -> Real -> M := fun s v =>
    intrinsicLaunch3 (I := I) g hEnorm p u a a ((s, 0), v)
  have hf : fb = fa := by
    funext s v
    simp only [fb, fa, intrinsicLaunch3, zero_smul, add_zero]
  change
    covSnd (I := I) g fb
        (fun s v =>
          covFstIter (I := I) g fb n
            (fun x y => varFst (I := I) fb x y) s v) r t =
      covSnd (I := I) g fa
        (fun s v =>
          intrinsicLaunchJet (I := I) g hEnorm p u a a n (s, v)) r t
  rw [hf]
  congr 1
  funext s v
  exact intrinsicAJet_self (I := I) g hEnorm p u a n (s, v)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem IntrinsicJacobiJetAtom.a_jet_time_zero
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (n : Nat) (r : Real) :
    (IntrinsicJacobiJetAtom.aJet n).eval (I := I) g hEnorm p u a b (r, 0) = 0 := by
  let f : Real -> Real -> M := fun s t =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), t)
  let A : forall s t : Real, TangentSpace I (f s t) := fun s t =>
    varFst (I := I) f s t
  change covFstIter (I := I) g f n A r 0 = 0
  have hzero : forall s, A s 0 = 0 := by
    intro s
    change varFst (I := I) f s 0 = 0
    unfold varFst
    have hconst : (fun x : Real => f x 0) = fun _ : Real => p := by
      funext x
      exact intrinsicGeodesic_zero (I := I) g hEnorm p _
    rw [hconst, mfderiv_const]
    rfl
  exact covFstIter_zero_of (I := I) g f A 0 hzero n r

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem IntrinsicJacobiJetAtom.b_jet_time_zero
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (n : Nat) (r : Real) :
    (IntrinsicJacobiJetAtom.bJet n).eval (I := I) g hEnorm p u a b (r, 0) = 0 := by
  change intrinsicLaunchJet (I := I) g hEnorm p u a b n (r, 0) = 0
  exact intrinsicLaunchJet_time0 (I := I) g hEnorm p u a b n r

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
noncomputable def CurvatureJetTerm.eval
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) :
    CurvatureJetTerm -> forall q : Real × Real,
      TangentSpace I
        (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2))
  | .zero, _ => 0
  | .atom x, q => x.eval (I := I) g hEnorm p u a b q
  | .add x y, q =>
      x.eval g hEnorm p u a b q +
        y.eval g hEnorm p u a b q
  | .scale c x, q => c • x.eval g hEnorm p u a b q
  | .curv k slots, q =>
      curvOpN (I := I) g k
        (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2))
        (fun i => (slots i).eval g hEnorm p u a b q)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem CurvatureJetTerm.eval_le_at
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E)
    (C : Nat -> Real) (hC : forall k, 0 <= C k)
    (B : IntrinsicJacobiJetAtom -> Real) (P : IntrinsicJacobiJetAtom -> Prop)
    (hcurv : forall (k : Nat) (x : M)
      (v : Fin (k + 3) -> TangentSpace I x),
      Real.sqrt
          (g.inner x (curvOpN (I := I) g k x v)
            (curvOpN (I := I) g k x v)) <=
        C k * ∏ i, Real.sqrt (g.inner x (v i) (v i)))
    (q : Real × Real)
    (hatom : forall (atom : IntrinsicJacobiJetAtom), P atom ->
        Real.sqrt
            (g.inner
              (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2))
              (atom.eval (I := I) g hEnorm p u a b q)
              (atom.eval (I := I) g hEnorm p u a b q)) <=
          B atom) :
    forall term : CurvatureJetTerm, term.allAtoms P ->
        Real.sqrt
            (g.inner
              (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2))
              (term.eval (I := I) g hEnorm p u a b q)
              (term.eval (I := I) g hEnorm p u a b q)) <=
          term.majorant C B := by
  intro term
  induction term with
  | zero =>
      intro hterm
      simp only [CurvatureJetTerm.eval, CurvatureJetTerm.majorant, map_zero,
        Real.sqrt_zero]
      exact le_rfl
  | atom atom =>
      intro hterm
      exact hatom atom hterm
  | add y z ihy ihz =>
      intro hterm
      let x :=
        intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2)
      calc
        Real.sqrt
            (g.inner x
              ((y + z).eval (I := I) g hEnorm p u a b q)
              ((y + z).eval (I := I) g hEnorm p u a b q)) <=
            Real.sqrt
                (g.inner x
                  (y.eval (I := I) g hEnorm p u a b q)
                  (y.eval (I := I) g hEnorm p u a b q)) +
              Real.sqrt
                (g.inner x
                  (z.eval (I := I) g hEnorm p u a b q)
                  (z.eval (I := I) g hEnorm p u a b q)) := by
          simpa only [CurvatureJetTerm.eval] using
            Geometry.Riemannian.sqrt_inner_add_le (I := I) g x
              (y.eval (I := I) g hEnorm p u a b q)
              (z.eval (I := I) g hEnorm p u a b q)
        _ <= y.majorant C B + z.majorant C B :=
          add_le_add (ihy hterm.1) (ihz hterm.2)
        _ = (y + z).majorant C B := rfl
  | scale c y ih =>
      intro hterm
      let x :=
        intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2)
      calc
        Real.sqrt
            (g.inner x
              ((c • y).eval (I := I) g hEnorm p u a b q)
              ((c • y).eval (I := I) g hEnorm p u a b q)) =
            |c| * Real.sqrt
              (g.inner x
                (y.eval (I := I) g hEnorm p u a b q)
                (y.eval (I := I) g hEnorm p u a b q)) := by
          rw [CurvatureJetTerm.eval.eq_def]
          exact Geometry.Riemannian.sqrt_inner_smul (I := I) g x c
            (y.eval (I := I) g hEnorm p u a b q)
        _ <= |c| * y.majorant C B :=
          mul_le_mul_of_nonneg_left (ih hterm) (abs_nonneg c)
        _ = (c • y).majorant C B := rfl
  | curv k slots ih =>
      intro hterm
      let x :=
        intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2)
      have hprod :
          (∏ i : Fin (k + 3),
              Real.sqrt
                (g.inner x
                  ((slots i).eval (I := I) g hEnorm p u a b q)
                  ((slots i).eval (I := I) g hEnorm p u a b q))) <=
            ∏ i : Fin (k + 3), (slots i).majorant C B := by
        apply Finset.prod_le_prod₀
        · intro i hi
          exact Real.sqrt_nonneg _
        · intro i hi
          exact ih i (hterm i)
      calc
        Real.sqrt
            (g.inner x
              ((CurvatureJetTerm.curv k slots).eval
                (I := I) g hEnorm p u a b q)
              ((CurvatureJetTerm.curv k slots).eval
                (I := I) g hEnorm p u a b q)) <=
            C k * ∏ i : Fin (k + 3),
              Real.sqrt
                (g.inner x
                  ((slots i).eval (I := I) g hEnorm p u a b q)
                  ((slots i).eval (I := I) g hEnorm p u a b q)) := by
          simpa only [CurvatureJetTerm.eval] using
            hcurv k x
              (fun i => (slots i).eval (I := I) g hEnorm p u a b q)
        _ <= C k * ∏ i : Fin (k + 3), (slots i).majorant C B :=
          mul_le_mul_of_nonneg_left hprod (hC k)
        _ = (CurvatureJetTerm.curv k slots).majorant C B := rfl

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem CurvatureJetTerm.eval_le_atoms
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E)
    (C : Nat -> Real) (hC : forall k, 0 <= C k)
    (B : IntrinsicJacobiJetAtom -> Real) (P : IntrinsicJacobiJetAtom -> Prop)
    (hcurv : forall (k : Nat) (x : M)
      (v : Fin (k + 3) -> TangentSpace I x),
      Real.sqrt
          (g.inner x (curvOpN (I := I) g k x v)
            (curvOpN (I := I) g k x v)) <=
        C k * ∏ i, Real.sqrt (g.inner x (v i) (v i)))
    (hatom : forall (atom : IntrinsicJacobiJetAtom), P atom ->
      forall q : Real × Real,
        Real.sqrt
            (g.inner
              (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2))
              (atom.eval (I := I) g hEnorm p u a b q)
              (atom.eval (I := I) g hEnorm p u a b q)) <=
          B atom) :
    forall term : CurvatureJetTerm, term.allAtoms P ->
      forall q : Real × Real,
        Real.sqrt
            (g.inner
              (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2))
              (term.eval (I := I) g hEnorm p u a b q)
              (term.eval (I := I) g hEnorm p u a b q)) <=
          term.majorant C B := by
  intro term hterm q
  exact CurvatureJetTerm.eval_le_at
    (I := I) g hEnorm p u a b C hC B P hcurv q
    (fun atom hatomP => hatom atom hatomP q) term hterm

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem CurvatureJetTerm.eval_le_of
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E)
    (C : Nat -> Real) (hC : forall k, 0 <= C k)
    (B : IntrinsicJacobiJetAtom -> Real)
    (hcurv : forall (k : Nat) (x : M)
      (v : Fin (k + 3) -> TangentSpace I x),
      Real.sqrt
          (g.inner x (curvOpN (I := I) g k x v)
            (curvOpN (I := I) g k x v)) <=
        C k * ∏ i, Real.sqrt (g.inner x (v i) (v i)))
    (hatom : forall (atom : IntrinsicJacobiJetAtom) (q : Real × Real),
      Real.sqrt
          (g.inner
            (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2))
            (atom.eval (I := I) g hEnorm p u a b q)
            (atom.eval (I := I) g hEnorm p u a b q)) <=
        B atom) :
    forall (term : CurvatureJetTerm) (q : Real × Real),
      Real.sqrt
          (g.inner
            (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2))
            (term.eval (I := I) g hEnorm p u a b q)
            (term.eval (I := I) g hEnorm p u a b q)) <=
        term.majorant C B := by
  intro term q
  exact CurvatureJetTerm.eval_le_atoms
    (I := I) g hEnorm p u a b C hC B (fun _ => True)
    hcurv (fun atom _ q => hatom atom q)
    term (CurvatureJetTerm.all_atoms_true term) q

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem CurvatureJetTerm.eval_le_geom
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) P)
    (hP : BoundedGeometry (I := I) P)
    (p : P.M) (u a b : E) (B : IntrinsicJacobiJetAtom -> Real) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : T2Space P.M := P.t2
    letI : T2Space (TangentBundle I P.M) := P.t2TangentBundle
    letI : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
      P.riemBundle (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun x : P.M => TangentSpace I x) :=
      P.riemBundle_cont (I := I)
    letI : EMetricSpace P.M := P.emetricSpace (I := I)
    letI : CompleteSpace P.M :=
      MetricComplete.complete (I := I) P hcomplete
    let hEnorm : IsMetricNorm (I := I) (M := P.M) P.metric := by
      intro x v
      with_unfolding_all
        exact
          Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := I) P.metric x v
    (forall (atom : IntrinsicJacobiJetAtom) (q : Real × Real),
      Real.sqrt
          (P.metric.inner
            (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b
              ((q.1, 0), q.2))
            (atom.eval (I := I) P.metric hEnorm p u a b q)
            (atom.eval (I := I) P.metric hEnorm p u a b q)) <=
        B atom) ->
      forall (term : CurvatureJetTerm) (q : Real × Real),
        Real.sqrt
            (P.metric.inner
              (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b
                ((q.1, 0), q.2))
              (term.eval (I := I) P.metric hEnorm p u a b q)
              (term.eval (I := I) P.metric hEnorm p u a b q)) <=
          term.majorant hP.C B := by
  let _ : TopologicalSpace P.M := P.topology
  let _ : ChartedSpace H P.M := P.charted
  let _ : IsManifold I ∞ P.M := P.smooth
  let _ : SigmaCompactSpace P.M := P.sigmaCompact
  let _ : T2Space P.M := P.t2
  let _ : T2Space (TangentBundle I P.M) := P.t2TangentBundle
  let _ : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
    P.riemBundle (I := I)
  let _ : IsContinuousRiemannianBundle E
      (fun x : P.M => TangentSpace I x) :=
    P.riemBundle_cont (I := I)
  let _ : EMetricSpace P.M := P.emetricSpace (I := I)
  let _ : CompleteSpace P.M :=
    MetricComplete.complete (I := I) P hcomplete
  let hEnorm : IsMetricNorm (I := I) (M := P.M) P.metric := by
    intro x v
    with_unfolding_all
      exact
        Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := I) P.metric x v
  dsimp only
  intro hatom term q
  apply CurvatureJetTerm.eval_le_of
    (I := I) P.metric hEnorm p u a b hP.C hP.nonneg B
  · intro k x v
    exact HasCurvDerivBound.curv_op_n_le (I := I) P (hP.bound k) x v
  · exact hatom

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
private theorem IntrinsicJacobiJetAtom.eval_smooth
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (atom : IntrinsicJacobiJetAtom) :
    ContMDiff
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      I.tangent ∞
      (fun q : Real × Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2))
          (atom.eval (I := I) g hEnorm p u a b q) :
            TangentBundle I M)) := by
  let f : Real -> Real -> M := fun r t =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), t)
  let A : forall r t : Real, TangentSpace I (f r t) := fun r t =>
    varFst (I := I) f r t
  let B : forall r t : Real, TangentSpace I (f r t) := fun r t =>
    intrinsicLaunchJ (I := I) g hEnorm p u a b (r, t)
  have hA :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
            (f q.1 q.2) (A q.1 q.2) : TangentBundle I M)) := by
    have hdir :=
      intrinsicLaunchDir_smooth (I := I) g hEnorm p u a b
        (((1 : Real), (0 : Real)), (0 : Real))
    simpa only [f, A, intrinsicLaunchA_eq] using hdir
  have hT :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
            (f q.1 q.2) (varSnd (I := I) f q.1 q.2) :
              TangentBundle I M)) := by
    have hdir :=
      intrinsicLaunchDir_smooth (I := I) g hEnorm p u a b
        (((0 : Real), (0 : Real)), (1 : Real))
    simpa only [f, intrinsicLaunchT_eq] using hdir
  have hB :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
            (f q.1 q.2) (B q.1 q.2) : TangentBundle I M)) := by
    simpa only [f, B] using
      intrinsicLaunchJ_smooth (I := I) g hEnorm p u a b
  cases atom with
  | pathT =>
      simpa only [IntrinsicJacobiJetAtom.eval, f] using hT
  | pathDt =>
      have hdt :=
        cov_snd_smooth (I := I) g f
          (fun r t => varSnd (I := I) f r t) hT
      simpa only [IntrinsicJacobiJetAtom.eval, f, covSnd] using hdt
  | aJet n =>
      have hn := covFstIter_smooth (I := I) g f A hA n
      simpa only [IntrinsicJacobiJetAtom.eval, f, A] using hn
  | aTime n =>
      have hn := covFstIter_smooth (I := I) g f A hA n
      have hdn :=
        cov_snd_smooth (I := I) g f
          (fun r t => covFstIter (I := I) g f n A r t) hn
      simpa only [IntrinsicJacobiJetAtom.eval, f, A, covSnd] using hdn
  | bJet n =>
      have hn := covFstIter_smooth (I := I) g f B hB n
      simpa only [IntrinsicJacobiJetAtom.eval, f, B] using hn
  | bTime n =>
      have hn := covFstIter_smooth (I := I) g f B hB n
      have hdn :=
        cov_snd_smooth (I := I) g f
          (fun r t => covFstIter (I := I) g f n B r t) hn
      simpa only [IntrinsicJacobiJetAtom.eval, f, B, covSnd] using hdn

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
private theorem CurvatureJetTerm.fin_sum_eval
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) {n : Nat}
    (terms : Fin n -> CurvatureJetTerm) (q : Real × Real) :
    (CurvatureJetTerm.finSum terms).eval (I := I) g hEnorm p u a b q =
      ∑ i, (terms i).eval g hEnorm p u a b q := by
  induction n with
  | zero =>
      rw [CurvatureJetTerm.finSum]
      change (0 : TangentSpace I
        (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2))) =
          ∑ i : Fin 0, (terms i).eval g hEnorm p u a b q
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
  | succ n ih =>
      rw [CurvatureJetTerm.finSum]
      change
        (terms 0).eval g hEnorm p u a b q +
            (CurvatureJetTerm.finSum (fun i => terms i.succ)).eval
              g hEnorm p u a b q =
          ∑ i, (terms i).eval g hEnorm p u a b q
      rw [Fin.sum_univ_succ, ih]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
private theorem CurvatureJetTerm.eval_launch_smooth
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (term : CurvatureJetTerm) (t : Real) :
    ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
      (fun r : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), t))
          (term.eval (I := I) g hEnorm p u a b (r, t)) :
            TangentBundle I M)) := by
  let gamma : Real -> M := fun r =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), t)
  have hgamma : ContMDiff (modelWithCornersSelf Real Real) I ∞ gamma := by
    have hincl :
        ContMDiff
          (modelWithCornersSelf Real Real)
          (((modelWithCornersSelf Real Real).prod
            (modelWithCornersSelf Real Real)).prod
              (modelWithCornersSelf Real Real))
          ∞ (fun r : Real => ((r, (0 : Real)), t)) :=
      (contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const
    exact (intrinsicLaunch3_smooth (I := I) g hEnorm p u a b).comp hincl
  induction term with
  | zero =>
      let Z : ContMDiffSection I E (∞ : WithTop ℕ∞)
          (TangentSpace I : M -> Type _) := 0
      have hzero := Z.contMDiff.comp hgamma
      simpa only [CurvatureJetTerm.eval, gamma, Z, Function.comp_def,
        ContMDiffSection.coe_zero, Pi.zero_apply] using hzero
  | atom atom =>
      have hincl :
          ContMDiff
            (modelWithCornersSelf Real Real)
            ((modelWithCornersSelf Real Real).prod
              (modelWithCornersSelf Real Real))
            ∞ (fun r : Real => (r, t)) :=
        contMDiff_id.prodMk contMDiff_const
      have hatom :=
        (IntrinsicJacobiJetAtom.eval_smooth (I := I) g hEnorm p u a b atom).comp hincl
      simpa only [CurvatureJetTerm.eval, Function.comp_def] using hatom
  | add x y ihx ihy =>
      let fields : Fin 2 -> forall r : Real, TangentSpace I (gamma r) :=
        Fin.cons
          (fun r => x.eval (I := I) g hEnorm p u a b (r, t))
          (fun _ r => y.eval (I := I) g hEnorm p u a b (r, t))
      have hfields : forall i, ContMDiff
          (modelWithCornersSelf Real Real) I.tangent ∞
          (fun r : Real =>
            (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
              (gamma r) (fields i r) : TangentBundle I M)) := by
        intro i
        fin_cases i
        · convert ihx using 1; rfl
        · convert ihy using 1; rfl
      have hsum :=
        contMDiff_sum_along (I := I)
          (Finset.univ : Finset (Fin 2)) gamma fields hgamma
          (fun i _ => hfields i)
      have hfun :
          (fun r : Real =>
            (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
              (intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), t))
              ((CurvatureJetTerm.add x y).eval
                (I := I) g hEnorm p u a b (r, t)) :
                TangentBundle I M)) =
            fun r : Real =>
              (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
                (gamma r) (∑ i, fields i r) : TangentBundle I M) := by
        funext r
        congr 1
        rw [CurvatureJetTerm.eval.eq_def]
        simp only [Fin.sum_univ_two, fields, Fin.cons_zero, Fin.cons_one]
      rw [hfun]
      exact hsum
  | scale c x ih =>
      have hc : ContMDiff (modelWithCornersSelf Real Real)
          (modelWithCornersSelf Real Real) ∞ (fun _ : Real => c) :=
        contMDiff_const
      convert
        contMDiff_smul_bundleField_perp (I := I) hgamma hc ih using 1; rfl
  | curv k slots ih =>
      simpa only [CurvatureJetTerm.eval, gamma] using
        curvOpN_smoothAlong (I := I) g k gamma
          (fun i r => (slots i).eval g hEnorm p u a b (r, t))
          hgamma ih

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem IntrinsicJacobiJetAtom.launch_deriv_eval
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (atom : IntrinsicJacobiJetAtom) (r t : Real) :
    covFst (I := I) g
        (fun s v : Real =>
          intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), v))
        (fun s v : Real =>
          atom.eval (I := I) g hEnorm p u a b (s, v)) r t =
      (CurvatureJetTerm.atom atom).launchDeriv.eval
        (I := I) g hEnorm p u a b (r, t) := by
  let f : Real -> Real -> M := fun s v =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), v)
  let A : forall s v : Real, TangentSpace I (f s v) := fun s v =>
    varFst (I := I) f s v
  let B : forall s v : Real, TangentSpace I (f s v) := fun s v =>
    intrinsicLaunchJ (I := I) g hEnorm p u a b (s, v)
  have hfSmooth :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I ∞ (fun q : Real × Real => f q.1 q.2) := by
    have hincl :
        ContMDiff
          ((modelWithCornersSelf Real Real).prod
            (modelWithCornersSelf Real Real))
          (((modelWithCornersSelf Real Real).prod
            (modelWithCornersSelf Real Real)).prod
              (modelWithCornersSelf Real Real))
          ∞ (fun q : Real × Real => ((q.1, (0 : Real)), q.2)) :=
      (contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd
    exact (intrinsicLaunch3_smooth (I := I) g hEnorm p u a b).comp hincl
  have hf : IsSmoothVariation (I := I) f :=
    hfSmooth.of_le ENat.LEInfty.out
  have hA :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
            (f q.1 q.2) (A q.1 q.2) : TangentBundle I M)) := by
    simpa only [f, A, IntrinsicJacobiJetAtom.eval, covFstIter_zero] using
      IntrinsicJacobiJetAtom.eval_smooth (I := I) g hEnorm p u a b (.aJet 0)
  have hB :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
            (f q.1 q.2) (B q.1 q.2) : TangentBundle I M)) := by
    simpa only [f, B, IntrinsicJacobiJetAtom.eval, covFstIter_zero] using
      IntrinsicJacobiJetAtom.eval_smooth (I := I) g hEnorm p u a b (.bJet 0)
  have hslots3 (x y z : CurvatureJetTerm) :
      (fun i =>
          (slots3 x y z i).eval (I := I) g hEnorm p u a b (r, t)) =
        DifferentialGeometry.Geometry.Curvature.vec3 (I := I)
          (x.eval g hEnorm p u a b (r, t))
          (y.eval g hEnorm p u a b (r, t))
          (z.eval g hEnorm p u a b (r, t)) := by
    funext i
    fin_cases i <;> rfl
  cases atom with
  | pathT =>
      have hcomm :=
        commute_ds_dt_intrinsic_shifted (I := I) g f hf t
      simpa only [CurvatureJetTerm.launchDeriv, CurvatureJetTerm.eval,
        IntrinsicJacobiJetAtom.eval, covFstIter_zero, f, A, covFst, covSnd,
        varFst, varSnd] using congrFun hcomm r
  | pathDt =>
      have hzero :
          (fun s : Real =>
            IntrinsicJacobiJetAtom.pathDt.eval (I := I) g hEnorm p u a b (s, t)) =
            fun s : Real => (0 : TangentSpace I (f s t)) := by
        funext s
        let gamma : Real -> M := fun v => f s v
        have hgamma :
            ContMDiff (modelWithCornersSelf Real Real) I ∞ gamma := by
          have hincl :
              ContMDiff
                (modelWithCornersSelf Real Real)
                ((modelWithCornersSelf Real Real).prod
                  (modelWithCornersSelf Real Real))
                ∞ (fun v : Real => (s, v)) :=
            contMDiff_const.prodMk contMDiff_id
          exact hfSmooth.comp hincl
        have hgeo :
            DifferentialGeometry.Geometry.Riemannian.Geodesic.IsGeodesic
              (I := I) g gamma := by
          simpa only [gamma, f, intrinsicLaunch3, zero_smul, add_zero] using
            intrinsicGeodesic_isGeodesic (I := I) g hEnorm p
              (show TangentSpace I p from u + s • a)
        have hz :=
          (covDerivAlong_velocity_eq_zero_iff_hasGeodesicEquationAt
            (I := I) g gamma t hgamma).2
            (hgeo.hasGeodesicEquationAt t)
        simpa only [IntrinsicJacobiJetAtom.eval, f, gamma, covSnd, varSnd] using hz
      change
        covDerivAlong (I := I) g (fun s : Real => f s t)
            (fun s : Real =>
              IntrinsicJacobiJetAtom.pathDt.eval (I := I) g hEnorm p u a b (s, t)) r =
          0
      rw [hzero]
      exact covDerivAlong_zero (I := I) g (fun s : Real => f s t) r
  | aJet n =>
      rfl
  | aTime n =>
      have hn := covFstIter_smooth (I := I) g f A hA n
      have hcomm :=
        cov_commute_global (I := I) g f hf
          (fun s v => covFstIter (I := I) g f n A s v) hn r t
      have hsum :
          covFst (I := I) g f
                (fun s v =>
                  covSnd (I := I) g f
                    (fun x y => covFstIter (I := I) g f n A x y) s v) r t =
            covSnd (I := I) g f
                (fun s v =>
                  covFst (I := I) g f
                    (fun x y => covFstIter (I := I) g f n A x y) s v) r t +
              varCurv (I := I) g f
                (fun s v => covFstIter (I := I) g f n A s v) r t := by
        calc
          _ = (covFst (I := I) g f
                  (fun s v =>
                    covSnd (I := I) g f
                      (fun x y => covFstIter (I := I) g f n A x y) s v) r t -
                covSnd (I := I) g f
                  (fun s v =>
                    covFst (I := I) g f
                      (fun x y => covFstIter (I := I) g f n A x y) s v) r t) +
              covSnd (I := I) g f
                (fun s v =>
                  covFst (I := I) g f
                    (fun x y => covFstIter (I := I) g f n A x y) s v) r t := by
                abel
          _ = _ := by
            rw [hcomm]
            abel
      refine hsum.trans ?_
      symm
      rw [CurvatureJetTerm.launchDeriv]
      change
        (CurvatureJetTerm.add
          (CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.aTime (n + 1)))
          (CurvatureJetTerm.curv 0
            (slots3 (CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.aJet 0))
              (CurvatureJetTerm.atom IntrinsicJacobiJetAtom.pathT)
              (CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.aJet n))))).eval
            (I := I) g hEnorm p u a b (r, t) = _
      rw [CurvatureJetTerm.eval.eq_def]
      simp only [CurvatureJetTerm.eval, IntrinsicJacobiJetAtom.eval, f, A,
        covFstIter_zero, covFstIter_succ, varCurv, curvAlong_eq_op0,
        hslots3]
  | bJet n =>
      rfl
  | bTime n =>
      have hn := covFstIter_smooth (I := I) g f B hB n
      have hcomm :=
        cov_commute_global (I := I) g f hf
          (fun s v => covFstIter (I := I) g f n B s v) hn r t
      have hsum :
          covFst (I := I) g f
                (fun s v =>
                  covSnd (I := I) g f
                    (fun x y => covFstIter (I := I) g f n B x y) s v) r t =
            covSnd (I := I) g f
                (fun s v =>
                  covFst (I := I) g f
                    (fun x y => covFstIter (I := I) g f n B x y) s v) r t +
              varCurv (I := I) g f
                (fun s v => covFstIter (I := I) g f n B s v) r t := by
        calc
          _ = (covFst (I := I) g f
                  (fun s v =>
                    covSnd (I := I) g f
                      (fun x y => covFstIter (I := I) g f n B x y) s v) r t -
                covSnd (I := I) g f
                  (fun s v =>
                    covFst (I := I) g f
                      (fun x y => covFstIter (I := I) g f n B x y) s v) r t) +
              covSnd (I := I) g f
                (fun s v =>
                  covFst (I := I) g f
                    (fun x y => covFstIter (I := I) g f n B x y) s v) r t := by
                abel
          _ = _ := by
            rw [hcomm]
            abel
      refine hsum.trans ?_
      symm
      rw [CurvatureJetTerm.launchDeriv]
      change
        (CurvatureJetTerm.add
          (CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.bTime (n + 1)))
          (CurvatureJetTerm.curv 0
            (slots3 (CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.aJet 0))
              (CurvatureJetTerm.atom IntrinsicJacobiJetAtom.pathT)
              (CurvatureJetTerm.atom (IntrinsicJacobiJetAtom.bJet n))))).eval
            (I := I) g hEnorm p u a b (r, t) = _
      rw [CurvatureJetTerm.eval.eq_def]
      simp only [CurvatureJetTerm.eval, IntrinsicJacobiJetAtom.eval, f, B,
        covFstIter_zero, covFstIter_succ, varCurv, curvAlong_eq_op0,
        hslots3]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
private theorem IntrinsicJacobiJetAtom.cov_fst_time_zero_of_const
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b c : E) (atom : IntrinsicJacobiJetAtom)
    (hconst : forall s,
      atom.eval (I := I) g hEnorm p u a b (s, 0) = c)
    (r : Real) :
    covFst (I := I) g
        (fun s t : Real =>
          intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), t))
        (fun s t : Real => atom.eval (I := I) g hEnorm p u a b (s, t))
        r 0 = 0 := by
  let f : Real -> Real -> M := fun s t =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), t)
  let V : forall s t : Real, TangentSpace I (f s t) := fun s t =>
    atom.eval (I := I) g hEnorm p u a b (s, t)
  have hcurve : (fun s : Real => f s 0) =ᶠ[𝓝 r] fun _ : Real => p := by
    filter_upwards with s
    exact intrinsicGeodesic_zero (I := I) g hEnorm p _
  have hfield : ∀ᶠ s in 𝓝 r, (V s 0 : E) = c := by
    filter_upwards with s
    exact congrArg (fun z => (z : E)) (hconst s)
  have hcongr :=
    covDerivAlong_congr_curve (I := I) g
      (fun s : Real => V s 0)
      (fun _ : Real => (show TangentSpace I p from c))
      hcurve hfield
  have hflat :=
    covDerivAlong_const (I := I) g p
      (fun _ : Real => (show TangentSpace I p from c)) r (by fun_prop)
  change (covDerivAlong (I := I) g (fun s : Real => f s 0)
    (fun s : Real => V s 0) r : E) = 0
  have hzero : deriv (fun _ : Real => (c : E)) r = 0 :=
    deriv_const _ _
  exact hcongr.trans (hflat.trans hzero)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem IntrinsicJacobiJetAtom.a_time_zero
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (r : Real) :
    (IntrinsicJacobiJetAtom.aTime 0).eval (I := I) g hEnorm p u a b (r, 0) = a := by
  let f : Real -> Real -> M := fun s t =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), t)
  let fA : Real -> Real -> M := fun s t =>
    intrinsicLaunch3 (I := I) g hEnorm p u a a ((s, 0), t)
  let A : forall s t : Real, TangentSpace I (f s t) := fun s t =>
    varFst (I := I) f s t
  let B : forall s t : Real, TangentSpace I (f s t) := fun s t =>
    intrinsicLaunchJ (I := I) g hEnorm p u a a (s, t)
  have hf : f = fA := by
    funext s t
    simp only [f, fA, intrinsicLaunch3, zero_smul, add_zero]
  change covSnd (I := I) g f A r 0 = a
  have hAB : A = B := by
    funext s t
    change varFst (I := I) f s t =
      intrinsicLaunchJ (I := I) g hEnorm p u a a (s, t)
    rw [hf]
    exact intrinsicLaunchA_self (I := I) g hEnorm p u a s t
  rw [hAB]
  rw [hf]
  exact intrinsicLaunchDJ_time0 (I := I) g hEnorm p u a a r

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem IntrinsicJacobiJetAtom.b_time_zero
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (r : Real) :
    (IntrinsicJacobiJetAtom.bTime 0).eval (I := I) g hEnorm p u a b (r, 0) = b := by
  simpa only [IntrinsicJacobiJetAtom.eval, covFstIter_zero] using
    intrinsicLaunchDJ_time0 (I := I) g hEnorm p u a b r

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
private theorem IntrinsicJacobiJetAtom.time_curvature_time_zero
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (jet : IntrinsicJacobiJetAtom) (r : Real) :
    (CurvatureJetTerm.curv 0
        (slots3 (CurvatureJetTerm.atom (.aJet 0))
          (CurvatureJetTerm.atom .pathT) (CurvatureJetTerm.atom jet))).eval
        (I := I) g hEnorm p u a b (r, 0) = 0 := by
  change curvOpN (I := I) g 0
      (intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), 0))
      (fun i =>
        (slots3 (CurvatureJetTerm.atom (.aJet 0))
          (CurvatureJetTerm.atom .pathT) (CurvatureJetTerm.atom jet) i).eval
            (I := I) g hEnorm p u a b (r, 0)) = 0
  apply curvOpN_zero_at (I := I) g 0 _ _ (0 : Fin 3)
  change (IntrinsicJacobiJetAtom.aJet 0).eval
    (I := I) g hEnorm p u a b (r, 0) = 0
  exact IntrinsicJacobiJetAtom.a_jet_time_zero (I := I) g hEnorm p u a b 0 r

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem IntrinsicJacobiJetAtom.time_succ_zero
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b c : E) (time jet next : IntrinsicJacobiJetAtom)
    (hlaunch :
      (CurvatureJetTerm.atom time).launchDeriv =
        CurvatureJetTerm.atom next +
          CurvatureJetTerm.curv 0
            (slots3 (CurvatureJetTerm.atom (.aJet 0))
              (CurvatureJetTerm.atom .pathT) (CurvatureJetTerm.atom jet)))
    (hconst : forall s,
      time.eval (I := I) g hEnorm p u a b (s, 0) = c)
    (r : Real) :
    next.eval (I := I) g hEnorm p u a b (r, 0) = 0 := by
  have hstep :=
    IntrinsicJacobiJetAtom.launch_deriv_eval
      (I := I) g hEnorm p u a b time r 0
  have hleft :=
    IntrinsicJacobiJetAtom.cov_fst_time_zero_of_const
      (I := I) g hEnorm p u a b c time hconst r
  rw [hleft, hlaunch] at hstep
  simp only [CurvatureJetTerm.eval] at hstep
  have hcurv :=
    IntrinsicJacobiJetAtom.time_curvature_time_zero
      (I := I) g hEnorm p u a b jet r
  simp only [CurvatureJetTerm.eval] at hcurv
  rw [hcurv, add_zero] at hstep
  exact hstep.symm

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem IntrinsicJacobiJetAtom.a_time_succ_time_zero
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) :
    forall n r,
      (IntrinsicJacobiJetAtom.aTime (n + 1)).eval
        (I := I) g hEnorm p u a b (r, 0) = 0 := by
  intro n
  induction n with
  | zero =>
      intro r
      exact IntrinsicJacobiJetAtom.time_succ_zero
        (I := I) g hEnorm p u a b a
        (.aTime 0) (.aJet 0) (.aTime 1) rfl
        (IntrinsicJacobiJetAtom.a_time_zero (I := I) g hEnorm p u a b) r
  | succ n ih =>
      intro r
      exact IntrinsicJacobiJetAtom.time_succ_zero
        (I := I) g hEnorm p u a b 0
        (.aTime (n + 1)) (.aJet (n + 1)) (.aTime (n + 1 + 1)) rfl ih r

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem IntrinsicJacobiJetAtom.b_time_succ_time_zero
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) :
    forall n r,
      (IntrinsicJacobiJetAtom.bTime (n + 1)).eval
        (I := I) g hEnorm p u a b (r, 0) = 0 := by
  intro n
  induction n with
  | zero =>
      intro r
      exact IntrinsicJacobiJetAtom.time_succ_zero
        (I := I) g hEnorm p u a b b
        (.bTime 0) (.bJet 0) (.bTime 1) rfl
        (IntrinsicJacobiJetAtom.b_time_zero (I := I) g hEnorm p u a b) r
  | succ n ih =>
      intro r
      exact IntrinsicJacobiJetAtom.time_succ_zero
        (I := I) g hEnorm p u a b 0
        (.bTime (n + 1)) (.bJet (n + 1)) (.bTime (n + 1 + 1)) rfl ih r

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem CurvatureJetTerm.launch_deriv_eval
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (term : CurvatureJetTerm) (r t : Real) :
    covFst (I := I) g
        (fun s v : Real =>
          intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), v))
        (fun s v : Real =>
          term.eval (I := I) g hEnorm p u a b (s, v)) r t =
      term.launchDeriv.eval (I := I) g hEnorm p u a b (r, t) := by
  classical
  let f : Real -> Real -> M := fun s v =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), v)
  induction term with
  | zero =>
      change
        covDerivAlong (I := I) g (fun s : Real => f s t)
            (fun s : Real => (0 : TangentSpace I (f s t))) r = 0
      exact covDerivAlong_zero (I := I) g (fun s : Real => f s t) r
  | atom atom =>
      exact IntrinsicJacobiJetAtom.launch_deriv_eval
        (I := I) g hEnorm p u a b atom r t
  | add x y ihx ihy =>
      let gamma : Real -> M := fun s => f s t
      let X : forall s : Real, TangentSpace I (gamma s) := fun s =>
        x.eval (I := I) g hEnorm p u a b (s, t)
      let Y : forall s : Real, TangentSpace I (gamma s) := fun s =>
        y.eval (I := I) g hEnorm p u a b (s, t)
      have hX := CurvatureJetTerm.eval_launch_smooth
        (I := I) g hEnorm p u a b x t
      have hY := CurvatureJetTerm.eval_launch_smooth
        (I := I) g hEnorm p u a b y t
      have hadd :=
        covDerivAlong_add (I := I) g gamma X Y r
          (chartRep_diff (I := I) gamma X hX r)
          (chartRep_diff (I := I) gamma Y hY r)
      calc
        covFst (I := I) g f
            (fun s v =>
              (x + y).eval (I := I) g hEnorm p u a b (s, v)) r t =
            covFst (I := I) g f
                (fun s v => x.eval (I := I) g hEnorm p u a b (s, v)) r t +
              covFst (I := I) g f
                (fun s v => y.eval (I := I) g hEnorm p u a b (s, v)) r t := by
          simpa only [CurvatureJetTerm.eval, covFst, f, gamma, X, Y] using hadd
        _ = (x.launchDeriv + y.launchDeriv).eval
              (I := I) g hEnorm p u a b (r, t) := by
          rw [ihx, ihy]
          rfl
  | scale c x ih =>
      have hsmul :=
        covDerivAlong_smul (I := I) g (fun s : Real => f s t) c
          (fun s : Real => x.eval (I := I) g hEnorm p u a b (s, t)) r
      calc
        covFst (I := I) g f
            (fun s v =>
              (c • x).eval (I := I) g hEnorm p u a b (s, v)) r t =
            c • covFst (I := I) g f
              (fun s v => x.eval (I := I) g hEnorm p u a b (s, v)) r t := by
          convert hsmul using 1 <;> rfl
        _ = (c • x.launchDeriv).eval
              (I := I) g hEnorm p u a b (r, t) := by
          rw [ih]
          rfl
  | curv k slots ih =>
      let gamma : Real -> M := fun s => f s t
      let Y : Fin (k + 3) -> forall s : Real, TangentSpace I (gamma s) :=
        fun i s => (slots i).eval (I := I) g hEnorm p u a b (s, t)
      have hgamma :
          ContMDiff (modelWithCornersSelf Real Real) I ∞ gamma := by
        have hincl :
            ContMDiff
              (modelWithCornersSelf Real Real)
              (((modelWithCornersSelf Real Real).prod
                (modelWithCornersSelf Real Real)).prod
                  (modelWithCornersSelf Real Real))
              ∞ (fun s : Real => ((s, (0 : Real)), t)) :=
          (contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const
        exact (intrinsicLaunch3_smooth (I := I) g hEnorm p u a b).comp hincl
      have hY : forall i, ContMDiff
          (modelWithCornersSelf Real Real) I.tangent ∞
          (fun s : Real =>
            (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
              (gamma s) (Y i s) : TangentBundle I M)) := by
        intro i
        simpa only [gamma, Y, f] using
          CurvatureJetTerm.eval_launch_smooth
            (I := I) g hEnorm p u a b (slots i) t
      have hcurv :=
        curvOpN_covAlong (I := I) g k gamma Y r hgamma hY
      have hvel :
          ((mfderiv (modelWithCornersSelf Real Real) I gamma r :
              Real →L[Real] TangentSpace I (gamma r)) (1 : Real)) =
            (CurvatureJetTerm.atom (.aJet 0)).eval
              (I := I) g hEnorm p u a b (r, t) := by
        rfl
      have hslot (i : Fin (k + 3)) :
          covDerivAlong (I := I) g gamma (Y i) r =
            (slots i).launchDeriv.eval
              (I := I) g hEnorm p u a b (r, t) := by
        simpa only [covFst, gamma, Y, f] using ih i
      have hlead :
          covDerivAlong (I := I) g gamma
              (fun s : Real =>
                curvOpN (I := I) g k (gamma s) (fun i => Y i s)) r =
            curvOpN (I := I) g (k + 1) (gamma r)
                (Fin.cons
                  ((mfderiv (modelWithCornersSelf Real Real) I gamma r :
                    Real →L[Real] TangentSpace I (gamma r)) (1 : Real))
                  (fun i => Y i r)) +
              ∑ i : Fin (k + 3),
                curvOpN (I := I) g k (gamma r)
                  (Function.update (fun j => Y j r) i
                    (covDerivAlong (I := I) g gamma (Y i) r)) := by
        calc
          _ = (covDerivAlong (I := I) g gamma
                  (fun s : Real =>
                    curvOpN (I := I) g k (gamma s) (fun i => Y i s)) r -
                ∑ i : Fin (k + 3),
                  curvOpN (I := I) g k (gamma r)
                    (Function.update (fun j => Y j r) i
                      (covDerivAlong (I := I) g gamma (Y i) r))) +
              ∑ i : Fin (k + 3),
                curvOpN (I := I) g k (gamma r)
                  (Function.update (fun j => Y j r) i
                    (covDerivAlong (I := I) g gamma (Y i) r)) := by
              abel
          _ = _ := by
            rw [show
              covDerivAlong (I := I) g gamma
                    (fun s : Real =>
                      curvOpN (I := I) g k (gamma s) (fun i => Y i s)) r -
                  ∑ i : Fin (k + 3),
                    curvOpN (I := I) g k (gamma r)
                      (Function.update (fun j => Y j r) i
                        (covDerivAlong (I := I) g gamma (Y i) r)) =
                curvOpN (I := I) g (k + 1) (gamma r)
                  (Fin.cons
                    ((mfderiv (modelWithCornersSelf Real Real) I gamma r :
                      Real →L[Real] TangentSpace I (gamma r)) (1 : Real))
                    (fun i => Y i r)) by
              simpa only [curvOpNDerivAlong] using hcurv]
      have hnext :
          curvOpN (I := I) g (k + 1) (gamma r)
              (Fin.cons
                ((mfderiv (modelWithCornersSelf Real Real) I gamma r :
                  Real →L[Real] TangentSpace I (gamma r)) (1 : Real))
                (fun i => Y i r)) =
            (CurvatureJetTerm.curv (k + 1)
              (Fin.cons (CurvatureJetTerm.atom (.aJet 0)) slots)).eval
                (I := I) g hEnorm p u a b (r, t) := by
        change curvOpN (I := I) g (k + 1) (gamma r) _ =
          curvOpN (I := I) g (k + 1) (gamma r) _
        congr 1
        funext j
        refine Fin.cases ?_ (fun i => ?_) j
        · exact hvel
        · rfl
      have hupdate (i : Fin (k + 3)) :
          curvOpN (I := I) g k (gamma r)
              (Function.update (fun j => Y j r) i
                (covDerivAlong (I := I) g gamma (Y i) r)) =
            (CurvatureJetTerm.curv k
              (Function.update slots i (slots i).launchDeriv)).eval
                (I := I) g hEnorm p u a b (r, t) := by
        change curvOpN (I := I) g k (gamma r) _ =
          curvOpN (I := I) g k (gamma r) _
        congr 1
        funext j
        by_cases hji : j = i
        · subst j
          rw [Function.update_self, Function.update_self, hslot]
        · rw [Function.update_of_ne hji, Function.update_of_ne hji]
      have hsum :
          (∑ i : Fin (k + 3),
              curvOpN (I := I) g k (gamma r)
                (Function.update (fun j => Y j r) i
                  (covDerivAlong (I := I) g gamma (Y i) r))) =
            (CurvatureJetTerm.finSum (fun i =>
              CurvatureJetTerm.curv k
                (Function.update slots i (slots i).launchDeriv))).eval
                  (I := I) g hEnorm p u a b (r, t) := by
        rw [CurvatureJetTerm.fin_sum_eval]
        apply Finset.sum_congr rfl
        intro i hi
        exact hupdate i
      change
        covDerivAlong (I := I) g gamma
            (fun s : Real =>
              curvOpN (I := I) g k (gamma s) (fun i => Y i s)) r =
          (CurvatureJetTerm.curv (k + 1)
                (Fin.cons (CurvatureJetTerm.atom (.aJet 0)) slots)).eval
              (I := I) g hEnorm p u a b (r, t) +
            (CurvatureJetTerm.finSum (fun i =>
              CurvatureJetTerm.curv k
                (Function.update slots i (slots i).launchDeriv))).eval
                  (I := I) g hEnorm p u a b (r, t)
      rw [hlead, hnext, hsum]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem CurvatureJetTerm.launch_iter_eval
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (m : Nat) (term : CurvatureJetTerm) :
    covFstIter (I := I) g
        (fun s v : Real =>
          intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), v))
        m (fun s v : Real =>
          term.eval (I := I) g hEnorm p u a b (s, v)) =
      fun s v : Real =>
        (term.launchIter m).eval (I := I) g hEnorm p u a b (s, v) := by
  induction m with
  | zero =>
      rfl
  | succ m ih =>
      funext r t
      rw [covFstIter_succ, ih]
      exact CurvatureJetTerm.launch_deriv_eval
        (I := I) g hEnorm p u a b (term.launchIter m) r t

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem intrinsic_jacobi_correction_term_eval
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (n : Nat) (r t : Real) :
    intrinsicJetCorrection (I := I) g hEnorm p u a b n (r, t) =
      (intrinsicJacobiCorrectionTerm n).eval (I := I) g hEnorm p u a b (r, t) := by
  let f : Real -> Real -> M := fun s v =>
    intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), v)
  let A : forall s v : Real, TangentSpace I (f s v) := fun s v =>
    varFst (I := I) f s v
  let B : forall s v : Real, TangentSpace I (f s v) := fun s v =>
    intrinsicLaunchJ (I := I) g hEnorm p u a b (s, v)
  let W : forall s v : Real, TangentSpace I (f s v) := fun s v =>
    covFstIter (I := I) g f n B s v
  have hf :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I ∞ (fun q : Real × Real => f q.1 q.2) := by
    have hincl :
        ContMDiff
          ((modelWithCornersSelf Real Real).prod
            (modelWithCornersSelf Real Real))
          (((modelWithCornersSelf Real Real).prod
            (modelWithCornersSelf Real Real)).prod
              (modelWithCornersSelf Real Real))
          ∞ (fun q : Real × Real => ((q.1, (0 : Real)), q.2)) :=
      (contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd
    exact (intrinsicLaunch3_smooth (I := I) g hEnorm p u a b).comp hincl
  have hA :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
            (f q.1 q.2) (A q.1 q.2) : TangentBundle I M)) := by
    have hdir :=
      intrinsicLaunchDir_smooth (I := I) g hEnorm p u a b
        (((1 : Real), (0 : Real)), (0 : Real))
    simpa only [f, A, intrinsicLaunchA_eq] using hdir
  have hT :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
            (f q.1 q.2) (varSnd (I := I) f q.1 q.2) :
              TangentBundle I M)) := by
    have hdir :=
      intrinsicLaunchDir_smooth (I := I) g hEnorm p u a b
        (((0 : Real), (0 : Real)), (1 : Real))
    simpa only [f, intrinsicLaunchT_eq] using hdir
  have hW :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
            (f q.1 q.2) (W q.1 q.2) : TangentBundle I M)) := by
    simpa only [f, B, W, intrinsicLaunchJet] using
      intrinsicLaunchJet_smooth (I := I) g hEnorm p u a b n
  have htime : ContMDiff
      (modelWithCornersSelf Real Real)
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      ∞ (fun v : Real => (r, v)) :=
    contMDiff_const.prodMk contMDiff_id
  have hlaunch : ContMDiff
      (modelWithCornersSelf Real Real)
      ((modelWithCornersSelf Real Real).prod
        (modelWithCornersSelf Real Real))
      ∞ (fun s : Real => (s, t)) :=
    contMDiff_id.prodMk contMDiff_const
  have hgammaT : ContMDiff (modelWithCornersSelf Real Real) I ∞
      (fun v : Real => f r v) := by
    simpa only [Function.comp_def] using hf.comp htime
  have hgammaA : ContMDiff (modelWithCornersSelf Real Real) I ∞
      (fun s : Real => f s t) := by
    simpa only [Function.comp_def] using hf.comp hlaunch
  have hAT : ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
      (fun v : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (f r v) (A r v) : TangentBundle I M)) := by
    simpa only [Function.comp_def] using hA.comp htime
  have hAA : ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (f s t) (A s t) : TangentBundle I M)) := by
    simpa only [Function.comp_def] using hA.comp hlaunch
  have hTT : ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
      (fun v : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (f r v) (varSnd (I := I) f r v) : TangentBundle I M)) := by
    simpa only [Function.comp_def] using hT.comp htime
  have hTA : ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (f s t) (varSnd (I := I) f s t) : TangentBundle I M)) := by
    simpa only [Function.comp_def] using hT.comp hlaunch
  have hWT : ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
      (fun v : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (f r v) (W r v) : TangentBundle I M)) := by
    simpa only [Function.comp_def] using hW.comp htime
  have hWA : ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M -> Type _))
          (f s t) (W s t) : TangentBundle I M)) := by
    simpa only [Function.comp_def] using hW.comp hlaunch
  have hderivT :
      curvDerivAlong (I := I) g (fun v : Real => f r v)
          (fun v => A r v)
          (fun v => varSnd (I := I) f r v)
          (fun v => W r v) t =
        curvOpN (I := I) g 1 (f r t)
          (DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
            (varSnd (I := I) f r t) (A r t)
            (varSnd (I := I) f r t) (W r t)) := by
    simpa only [varSnd] using
      curvDeriv_eq_op1 (I := I) g (fun v : Real => f r v)
        (fun v => A r v) (fun v => varSnd (I := I) f r v)
        (fun v => W r v) t hgammaT hAT hTT hWT
  have hderivA :
      curvDerivAlong (I := I) g (fun s : Real => f s t)
          (fun s => W s t)
          (fun s => varSnd (I := I) f s t)
          (fun s => varSnd (I := I) f s t) r =
        curvOpN (I := I) g 1 (f r t)
          (DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
            (A r t) (W r t)
            (varSnd (I := I) f r t)
            (varSnd (I := I) f r t)) := by
    simpa only [A, varFst] using
      curvDeriv_eq_op1 (I := I) g (fun s : Real => f s t)
        (fun s => W s t) (fun s => varSnd (I := I) f s t)
        (fun s => varSnd (I := I) f s t) r hgammaA hWA hTA hTA
  have hslots3 (x y z : CurvatureJetTerm) :
      (fun i =>
          (slots3 x y z i).eval (I := I) g hEnorm p u a b (r, t)) =
        DifferentialGeometry.Geometry.Curvature.vec3 (I := I)
          (x.eval g hEnorm p u a b (r, t))
          (y.eval g hEnorm p u a b (r, t))
          (z.eval g hEnorm p u a b (r, t)) := by
    funext i
    fin_cases i <;> rfl
  have hslots4 (w x y z : CurvatureJetTerm) :
      (fun i =>
          (slots4 w x y z i).eval (I := I) g hEnorm p u a b (r, t)) =
        DifferentialGeometry.Geometry.Curvature.vec4 (I := I)
          (w.eval g hEnorm p u a b (r, t))
          (x.eval g hEnorm p u a b (r, t))
          (y.eval g hEnorm p u a b (r, t))
          (z.eval g hEnorm p u a b (r, t)) := by
    funext i
    fin_cases i <;> rfl
  have hfvar : IsSmoothVariation (I := I) f :=
    hf.of_le ENat.LEInfty.out
  have hmix :
      covFst (I := I) g f
          (fun s v => varSnd (I := I) f s v) r t =
        covSnd (I := I) g f
          (fun s v => varFst (I := I) f s v) r t := by
    have hcomm :=
      commute_ds_dt_intrinsic_shifted (I := I) g f hfvar t
    simpa only [covFst, covSnd, varFst, varSnd] using
      congrFun hcomm r
  have hevalScale (c : Real) (term : CurvatureJetTerm) :
      (c • term).eval (I := I) g hEnorm p u a b (r, t) =
        c • term.eval (I := I) g hEnorm p u a b (r, t) := by
    change c • term.eval (I := I) g hEnorm p u a b (r, t) = _
    rfl
  change jacobianStepCorrection (I := I) g f W r t =
    (intrinsicJacobiCorrectionTerm n).eval (I := I) g hEnorm p u a b (r, t)
  unfold jacobianStepCorrection
  rw [hderivT, hderivA]
  simp only [curvAlong_eq_op0]
  rw [hmix]
  simp only [intrinsicJacobiCorrectionTerm, CurvatureJetTerm.eval, hevalScale, hslots3,
    hslots4, IntrinsicJacobiJetAtom.eval, covFstIter_zero, varCurv,
    curvAlong_eq_op0, f, A, B, W]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem intrinsic_jacobi_residual_term_eval
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (n : Nat) :
    (fun r t : Real =>
      intrinsicJetResidual (I := I) g hEnorm p u a b n (r, t)) =
        fun r t : Real =>
          (intrinsicJacobiResidualTerm n).eval
            (I := I) g hEnorm p u a b (r, t) := by
  have hevalScale (c : Real) (term : CurvatureJetTerm) (q : Real × Real) :
      (c • term).eval (I := I) g hEnorm p u a b q =
        c • term.eval (I := I) g hEnorm p u a b q := by
    change c • term.eval (I := I) g hEnorm p u a b q = _
    rfl
  induction n with
  | zero =>
      funext r t
      rw [intrinsicJetResidual_zero]
      rfl
  | succ n ih =>
      funext r t
      rw [intrinsicJetResidual_succ]
      rw [ih]
      rw [CurvatureJetTerm.launch_deriv_eval
        (I := I) g hEnorm p u a b (intrinsicJacobiResidualTerm n) r t]
      rw [intrinsic_jacobi_correction_term_eval (I := I) g hEnorm p u a b n r t]
      simp only [intrinsicJacobiResidualTerm, CurvatureJetTerm.eval, hevalScale,
        sub_eq_add_neg, neg_one_smul]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem intrinsic_jacobi_correction_iter_eval
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E) (m n : Nat) :
    covFstIter (I := I) g
        (fun s v : Real =>
          intrinsicLaunch3 (I := I) g hEnorm p u a b ((s, 0), v))
        m (fun s v : Real =>
          intrinsicJetCorrection (I := I) g hEnorm p u a b n (s, v)) =
      fun s v : Real =>
        ((intrinsicJacobiCorrectionTerm n).launchIter m).eval
          (I := I) g hEnorm p u a b (s, v) := by
  have hcorr :
      (fun s v : Real =>
        intrinsicJetCorrection (I := I) g hEnorm p u a b n (s, v)) =
        fun s v : Real =>
          (intrinsicJacobiCorrectionTerm n).eval (I := I) g hEnorm p u a b (s, v) := by
    funext s v
    exact intrinsic_jacobi_correction_term_eval (I := I) g hEnorm p u a b n s v
  rw [hcorr]
  exact CurvatureJetTerm.launch_iter_eval
    (I := I) g hEnorm p u a b m (intrinsicJacobiCorrectionTerm n)

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Jacobi/CurvatureJet.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Jacobi/JetBounds.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Geometry.Riemannian.CovariantDerivativeAlong
open Geometry.Riemannian.Exponential
open Geometry.Riemannian.Variation

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E] [CompleteSpace E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

def jacobiJetAtomBound (U B : Real) : IntrinsicJacobiJetAtom -> Real
  | .pathT => U
  | .pathDt => 0
  | .aJet _ => B
  | .aTime _ => B
  | .bJet _ => B
  | .bTime _ => B

def jacobiJetGrowthRate (C : Nat -> Real) (U : Real) : Real :=
  max (C 0 * U ^ 2) 1

def jacobiJetForcingBound (C : Nat -> Real) (U B : Real) (n : Nat) : Real :=
  (intrinsicJacobiResidualTerm (n + 1)).majorant C (jacobiJetAtomBound U B)

def jacobiJetBound (C : Nat -> Real) (U D : Real) : Nat -> Real
  | 0 => gronwallBound D (jacobiJetGrowthRate C U) 0 1
  | n + 1 =>
      max (jacobiJetBound C U D n)
        (gronwallBound 0 (jacobiJetGrowthRate C U)
          (jacobiJetForcingBound C U (jacobiJetBound C U D n) n) 1)

theorem jacobi_jet_atom_bound_nonneg
    {U B : Real} (hU : 0 <= U) (hB : 0 <= B) :
    forall atom, 0 <= jacobiJetAtomBound U B atom := by
  intro atom
  cases atom <;> simp only [jacobiJetAtomBound, hU, hB, le_refl]

theorem jacobi_jet_growth_rate_pos (C : Nat -> Real) (U : Real) :
    0 < jacobiJetGrowthRate C U := by
  exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)

theorem jacobi_jet_forcing_bound_nonneg
    (C : Nat -> Real) {U B : Real}
    (hC : forall k, 0 <= C k) (hU : 0 <= U) (hB : 0 <= B)
    (n : Nat) :
    0 <= jacobiJetForcingBound C U B n := by
  exact CurvatureJetTerm.majorant_nonneg C (jacobiJetAtomBound U B) hC
    (jacobi_jet_atom_bound_nonneg hU hB) (intrinsicJacobiResidualTerm (n + 1))

theorem jacobi_jet_bound_nonneg
    (C : Nat -> Real) {U D : Real} (hD : 0 <= D) :
    forall n, 0 <= jacobiJetBound C U D n := by
  intro n
  induction n with
  | zero =>
      rw [jacobiJetBound, gronwallBound_ε0]
      exact mul_nonneg hD (Real.exp_pos _).le
  | succ n ih =>
      rw [jacobiJetBound]
      exact ih.trans (le_max_left _ _)

theorem jacobi_jet_bound_le_succ
    (C : Nat -> Real) (U D : Real) (n : Nat) :
    jacobiJetBound C U D n <= jacobiJetBound C U D (n + 1) := by
  rw [jacobiJetBound]
  exact le_max_left _ _

theorem jacobi_jet_bound_step_le
    (C : Nat -> Real) (U D : Real) (n : Nat) :
    gronwallBound 0 (jacobiJetGrowthRate C U)
        (jacobiJetForcingBound C U (jacobiJetBound C U D n) n) 1 <=
      jacobiJetBound C U D (n + 1) := by
  rw [jacobiJetBound]
  exact le_max_right _ _

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem launch_speed_le
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (p : P.M) (u a : E) {r R U D : Real} :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    Real.sqrt (P.metric.inner p a a) <= D ->
    |r| <= R ->
    0 <= D ->
    Real.sqrt (P.metric.inner p u u) + R * D <= U ->
    Real.sqrt
        (P.metric.inner p (u + r • a) (u + r • a)) <= U := by
  let _ : TopologicalSpace P.M := P.topology
  let _ : ChartedSpace H P.M := P.charted
  let _ : IsManifold I ∞ P.M := P.smooth
  intro ha hr hD hu
  have hR : 0 <= R := (abs_nonneg r).trans hr
  calc
    Real.sqrt
        (P.metric.inner p (u + r • a) (u + r • a)) <=
      Real.sqrt (P.metric.inner p u u) +
        Real.sqrt (P.metric.inner p (r • a) (r • a)) :=
      Geometry.Riemannian.sqrt_inner_add_le (I := I) P.metric p u (r • a)
    _ = Real.sqrt (P.metric.inner p u u) +
        |r| * Real.sqrt (P.metric.inner p a a) := by
      congr 1
      exact Geometry.Riemannian.sqrt_inner_smul
        (I := I) P.metric p r (show TangentSpace I p from a)
    _ <= Real.sqrt (P.metric.inner p u u) + R * D := by
      gcongr
    _ <= U := hu

private theorem jacobi_force_bound
    {C0 C1 U BA BB LA LT LJ LK LDJ LF : Real}
    (hC0 : 0 <= C0) (hC1 : 0 <= C1) (hU : 0 <= U)
    (hBA : 0 <= BA) (hBB : 0 <= BB)
    (hLA0 : 0 <= LA) (hLT0 : 0 <= LT) (hLJ0 : 0 <= LJ)
    (hLK0 : 0 <= LK) (hLDJ0 : 0 <= LDJ)
    (hLA : LA <= BA) (hLT : LT <= U) (hLJ : LJ <= BB)
    (hLK : LK <= BA) (hLDJ : LDJ <= BB)
    (hLF :
      LF <=
        C1 * LT * LA * LT * LJ +
          C0 * LK * LT * LJ +
          2 * (C0 * LA * LT * LDJ) +
          C1 * LA * LJ * LT * LT +
          C0 * LJ * LK * LT +
          C0 * LJ * LT * LK) :
    LF <= (2 * C1 * U ^ 2 + 5 * C0 * U) * BA * BB := by
  calc
    LF <=
        C1 * LT * LA * LT * LJ +
          C0 * LK * LT * LJ +
          2 * (C0 * LA * LT * LDJ) +
          C1 * LA * LJ * LT * LT +
          C0 * LJ * LK * LT +
          C0 * LJ * LT * LK := hLF
    _ <=
        C1 * U * BA * U * BB +
          C0 * BA * U * BB +
          2 * (C0 * BA * U * BB) +
          C1 * BA * BB * U * U +
          C0 * BB * BA * U +
          C0 * BB * U * BA := by
      gcongr
    _ = (2 * C1 * U ^ 2 + 5 * C0 * U) * BA * BB := by
      ring

omit [CompleteSpace E] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem intrinsic_jacobi_pair_le
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) P)
    (hconn : letI : TopologicalSpace P.M := P.topology; ConnectedSpace P.M)
    {C0 : Real} (hC0 : 0 <= C0)
    (h0 : HasCurvDerivBound (I := I) P 0 C0)
    (p : P.M) (u w : E) {b : Real} (hb : 0 < b) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    letI : IsManifold I 1 P.M :=
      IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : T2Space P.M := P.t2
    letI : T2Space (TangentBundle I P.M) := P.t2TangentBundle
    letI : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
      P.riemBundle (I := I)
    letI : (x : P.M) -> InnerProductSpace Real (TangentSpace I x) :=
      P.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun x : P.M => TangentSpace I x) :=
      P.riemBundle_cont (I := I)
    letI : EMetricSpace P.M := P.emetricSpace (I := I)
    letI : CompleteSpace P.M :=
      MetricComplete.complete (I := I) P hcomplete
    letI : ConnectedSpace P.M := hconn
    let hEnorm : Geometry.Riemannian.IsMetricNorm
        (I := I) (M := P.M) P.metric := by
      intro x v
      with_unfolding_all
        exact
          Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := I) P.metric x v
    let γ : Real -> P.M :=
      intrinsicGeodesic (I := I) P.metric hEnorm p u
    let J : ∀ t : Real, TangentSpace I (γ t) :=
      intrinsicJacobi (I := I) P.metric hEnorm p u w
    let U := Real.sqrt (P.metric.inner p u u)
    let K := C0 * U ^ 2
    (∀ t ∈ Icc (0 : Real) b,
      Real.sqrt (P.metric.inner (γ t) (J t) (J t)) <=
        gronwallBound (Real.sqrt (P.metric.inner p w w))
          (max K 1) 0 t) ∧
    (∀ t ∈ Icc (0 : Real) b,
      Real.sqrt
          (P.metric.inner (γ t)
            (covDerivAlong (I := I) P.metric γ J t)
            (covDerivAlong (I := I) P.metric γ J t)) <=
        gronwallBound (Real.sqrt (P.metric.inner p w w))
          (max K 1) 0 t) := by
  let _ := hconn
  let _ : TopologicalSpace P.M := P.topology
  let _ : ChartedSpace H P.M := P.charted
  let _ : IsManifold I ∞ P.M := P.smooth
  let _ : IsManifold I 1 P.M :=
    IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
  let _ : SigmaCompactSpace P.M := P.sigmaCompact
  let _ : T2Space P.M := P.t2
  let _ : T2Space (TangentBundle I P.M) := P.t2TangentBundle
  let _ : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
    P.riemBundle (I := I)
  let _ : (x : P.M) -> InnerProductSpace Real (TangentSpace I x) :=
    P.riemInner (I := I)
  let _ : IsContinuousRiemannianBundle E
      (fun x : P.M => TangentSpace I x) :=
    P.riemBundle_cont (I := I)
  let _ : EMetricSpace P.M := P.emetricSpace (I := I)
  let _ : CompleteSpace P.M :=
    MetricComplete.complete (I := I) P hcomplete
  let _ : ConnectedSpace P.M := hconn
  let hEnorm : Geometry.Riemannian.IsMetricNorm
      (I := I) (M := P.M) P.metric := by
    intro x v
    with_unfolding_all
      exact
        Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := I) P.metric x v
  let γ : Real -> P.M :=
    intrinsicGeodesic (I := I) P.metric hEnorm p u
  let J : ∀ t : Real, TangentSpace I (γ t) :=
    intrinsicJacobi (I := I) P.metric hEnorm p u w
  let U := Real.sqrt (P.metric.inner p u u)
  let K := C0 * U ^ 2
  have hK : 0 <= K := by
    exact mul_nonneg hC0 (sq_nonneg U)
  have hJacobian : IsJacobiAlong (I := I) P.metric γ J := by
    change IsJacobiAlong (I := I) P.metric
      (intrinsicGeodesic (I := I) P.metric hEnorm p
        (show TangentSpace I p from u))
      (intrinsicJacobi (I := I) P.metric hEnorm p
        (show TangentSpace I p from u) (show TangentSpace I p from w))
    exact Geometry.Riemannian.intrinsic_jacobi
      (I := I) P.metric hEnorm p u w
  have hODE : ∀ t ∈ Ico (0 : Real) b,
      Real.sqrt
          (P.metric.inner (γ t)
            (covDerivAlong (I := I) P.metric γ
              (fun s => covDerivAlong (I := I) P.metric γ J s) t)
            (covDerivAlong (I := I) P.metric γ
              (fun s => covDerivAlong (I := I) P.metric γ J s) t)) <=
        K * Real.sqrt (P.metric.inner (γ t) (J t) (J t)) := by
    intro t _ht
    let T : ∀ s : Real, TangentSpace I (γ s) :=
      fun s => curveVelocity (I := I) γ s
    let R : TangentSpace I (γ t) :=
      Geometry.Riemannian.Variation.curvAlong
        (I := I) P.metric γ J T T t
    have hD2 := (isJacobiAlong_iff (I := I) P.metric γ J).mp hJacobian t
    have hR :=
      HasCurvDerivBound.curvature_along_le (I := I) P h0 γ J T T t
    have hspeedSq :
        P.metric.inner (γ t) (T t) (T t) =
          P.metric.inner p u u := by
      dsimp only [γ, T, curveVelocity]
      apply eq_of_heq
      exact heq_of_eq
        (intrinsicGeodesic_speedSq_eq
          (I := I) P.metric hEnorm p (show TangentSpace I p from u) t)
    have hspeed :
        Real.sqrt (P.metric.inner (γ t) (T t) (T t)) = U := by
      rw [hspeedSq]
    rw [hD2]
    change Real.sqrt (P.metric.inner (γ t) (-R) (-R)) <= _
    rw [show P.metric.inner (γ t) (-R) (-R) =
        P.metric.inner (γ t) R R by simp]
    calc
      Real.sqrt (P.metric.inner (γ t) R R) <=
          C0 * Real.sqrt (P.metric.inner (γ t) (J t) (J t)) *
            Real.sqrt (P.metric.inner (γ t) (T t) (T t)) *
            Real.sqrt (P.metric.inner (γ t) (T t) (T t)) := by
        simpa only [R, T] using hR
      _ = K * Real.sqrt (P.metric.inner (γ t) (J t) (J t)) := by
        rw [hspeed]
        dsimp only [K]
        ring
  simpa only [γ, J, U, K] using
    (Geometry.Riemannian.VolumeComparison.intrinsicJacobi_pair
      (I := I) P.metric hEnorm p u w hK hb hODE)

omit [CompleteSpace E] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem intrinsic_mixed_jacobi_force_le
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) P)
    (hconn : letI : TopologicalSpace P.M := P.topology; ConnectedSpace P.M)
    {C0 C1 : Real} (hC0 : 0 <= C0) (hC1 : 0 <= C1)
    (h0 : HasCurvDerivBound (I := I) P 0 C0)
    (h1 : HasCurvDerivBound (I := I) P 1 C1)
    (p : P.M) (u a b : E) {t : Real} (ht : t ∈ Icc (0 : Real) 1) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    letI : IsManifold I 1 P.M :=
      IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : T2Space P.M := P.t2
    letI : T2Space (TangentBundle I P.M) := P.t2TangentBundle
    letI : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
      P.riemBundle (I := I)
    letI : (x : P.M) -> InnerProductSpace Real (TangentSpace I x) :=
      P.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun x : P.M => TangentSpace I x) :=
      P.riemBundle_cont (I := I)
    letI : EMetricSpace P.M := P.emetricSpace (I := I)
    letI : CompleteSpace P.M :=
      MetricComplete.complete (I := I) P hcomplete
    letI : ConnectedSpace P.M := hconn
    let hEnorm : Geometry.Riemannian.IsMetricNorm
        (I := I) (M := P.M) P.metric := by
      intro x v
      with_unfolding_all
        exact
          Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := I) P.metric x v
    let f : Real -> Real -> P.M := fun r s =>
      intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), s)
    let V : ∀ r s : Real, TangentSpace I (f r s) := fun r s =>
      intrinsicLaunchJ (I := I) P.metric hEnorm p u a b (r, s)
    let F := Geometry.Riemannian.Variation.jacobianVarForce
      (I := I) P.metric f V t
    let U := Real.sqrt (P.metric.inner p u u)
    let K := C0 * U ^ 2
    let BA := gronwallBound (Real.sqrt (P.metric.inner p a a))
      (max K 1) 0 1
    let BB := gronwallBound (Real.sqrt (P.metric.inner p b b))
      (max K 1) 0 1
    Real.sqrt (P.metric.inner (f 0 t) F F) <=
      (2 * C1 * U ^ 2 + 5 * C0 * U) * BA * BB := by
  let _ : TopologicalSpace P.M := P.topology
  let _ : ChartedSpace H P.M := P.charted
  let _ : IsManifold I ∞ P.M := P.smooth
  let _ : IsManifold I 1 P.M :=
    IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
  let _ : SigmaCompactSpace P.M := P.sigmaCompact
  let _ : T2Space P.M := P.t2
  let _ : T2Space (TangentBundle I P.M) := P.t2TangentBundle
  let _ : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
    P.riemBundle (I := I)
  let _ : (x : P.M) -> InnerProductSpace Real (TangentSpace I x) :=
    P.riemInner (I := I)
  let _ : IsContinuousRiemannianBundle E
      (fun x : P.M => TangentSpace I x) :=
    P.riemBundle_cont (I := I)
  let _ : EMetricSpace P.M := P.emetricSpace (I := I)
  let _ : CompleteSpace P.M :=
    MetricComplete.complete (I := I) P hcomplete
  let _ : ConnectedSpace P.M := hconn
  let hEnorm : Geometry.Riemannian.IsMetricNorm
      (I := I) (M := P.M) P.metric := by
    intro x v
    with_unfolding_all
      exact
        Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := I) P.metric x v
  let f : Real -> Real -> P.M := fun r s =>
    intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), s)
  let V : ∀ r s : Real, TangentSpace I (f r s) := fun r s =>
    intrinsicLaunchJ (I := I) P.metric hEnorm p u a b (r, s)
  let A := Geometry.Riemannian.Variation.varFst (I := I) f 0 t
  let T := Geometry.Riemannian.Variation.varSnd (I := I) f 0 t
  let J := V 0 t
  let KA := Geometry.Riemannian.Variation.covSnd (I := I) P.metric f
    (fun r s => Geometry.Riemannian.Variation.varFst (I := I) f r s) 0 t
  let DJ := Geometry.Riemannian.Variation.covSnd (I := I) P.metric f V 0 t
  let F := Geometry.Riemannian.Variation.jacobianVarForce
    (I := I) P.metric f V t
  let L : TangentSpace I (f 0 t) -> Real := fun z =>
    Real.sqrt (P.metric.inner (f 0 t) z z)
  let U := Real.sqrt (P.metric.inner p u u)
  let K := C0 * U ^ 2
  let BA := gronwallBound (Real.sqrt (P.metric.inner p a a))
    (max K 1) 0 1
  let BB := gronwallBound (Real.sqrt (P.metric.inner p b b))
    (max K 1) 0 1
  have hK : 0 <= K := mul_nonneg hC0 (sq_nonneg U)
  have hmaxK : 0 <= max K 1 := by
    exact le_trans (by norm_num) (le_max_right K 1)
  have hBA : 0 <= BA := by
    dsimp only [BA]
    rw [gronwallBound_ε0]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have hBB : 0 <= BB := by
    dsimp only [BB]
    rw [gronwallBound_ε0]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have hpairA :=
    intrinsic_jacobi_pair_le (I := I) P hcomplete hconn hC0 h0 p u a
      (b := 1) (by norm_num)
  have hpairB :=
    intrinsic_jacobi_pair_le (I := I) P hcomplete hconn hC0 h0 p u b
      (b := 1) (by norm_num)
  have hmonoA :
      gronwallBound (Real.sqrt (P.metric.inner p a a))
          (max K 1) 0 t <= BA := by
    exact gronwallBound_mono (Real.sqrt_nonneg _) (by norm_num) hmaxK ht.2
  have hmonoB :
      gronwallBound (Real.sqrt (P.metric.inner p b b))
          (max K 1) 0 t <= BB := by
    exact gronwallBound_mono (Real.sqrt_nonneg _) (by norm_num) hmaxK ht.2
  have hf0 :
      f 0 t = intrinsicGeodesic (I := I) P.metric hEnorm p u t := by
    simp only [f, intrinsicLaunch3, zero_smul, add_zero]
  have hLA : L A <= BA := by
    have hbound := (hpairA.1 t ht).trans hmonoA
    rw [show A = intrinsicJacobi (I := I) P.metric hEnorm p u a t from
      intrinsicLaunchA_zero (I := I) P.metric hEnorm p u a b t]
    dsimp only [L]
    rw [hf0]
    simpa only [K] using hbound
  have hLKA : L KA <= BA := by
    have hbound := (hpairA.2 t ht).trans hmonoA
    rw [show KA =
        covDerivAlong (I := I) P.metric
          (intrinsicGeodesic (I := I) P.metric hEnorm p u)
          (intrinsicJacobi (I := I) P.metric hEnorm p u a) t from
      intrinsicLaunchDA_zero (I := I) P.metric hEnorm p u a b t]
    dsimp only [L]
    rw [hf0]
    simpa only [K] using hbound
  have hLJ : L J <= BB := by
    have hbound := (hpairB.1 t ht).trans hmonoB
    rw [show J = intrinsicJacobi (I := I) P.metric hEnorm p u b t from
      intrinsicLaunchJ_zero (I := I) P.metric hEnorm p u a b t]
    dsimp only [L]
    rw [hf0]
    simpa only [K] using hbound
  have hLDJ : L DJ <= BB := by
    have hbound := (hpairB.2 t ht).trans hmonoB
    rw [show DJ =
        covDerivAlong (I := I) P.metric
          (intrinsicGeodesic (I := I) P.metric hEnorm p u)
          (intrinsicJacobi (I := I) P.metric hEnorm p u b) t from
      intrinsicLaunchDJ_zero (I := I) P.metric hEnorm p u a b t]
    dsimp only [L]
    rw [hf0]
    simpa only [K] using hbound
  have hspeedSq :
      P.metric.inner (f 0 t) T T = P.metric.inner p u u := by
    let u0 : TangentSpace I p :=
      show TangentSpace I p from u + (0 : Real) • a + (0 : Real) • b
    have hspeed := intrinsicGeodesic_speedSq_eq
      (I := I) P.metric hEnorm p u0 t
    calc
      P.metric.inner (f 0 t) T T =
          P.metric.inner p u0 u0 := by
        dsimp only [T, f, u0, Geometry.Riemannian.Variation.varSnd,
          intrinsicLaunch3, curveVelocity]
        apply eq_of_heq
        exact heq_of_eq hspeed
      _ = P.metric.inner p u u := by simp [u0]
  have hLT : L T = U := by
    dsimp only [L, U]
    rw [hspeedSq]
  have hforce :
      L F <=
        C1 * L T * L A * L T * L J +
          C0 * L KA * L T * L J +
          2 * (C0 * L A * L T * L DJ) +
          C1 * L A * L J * L T * L T +
          C0 * L J * L KA * L T +
          C0 * L J * L T * L KA := by
    simpa only [f, V, F, L, A, T, J, KA, DJ] using
      intrinsic_jacobi_force_le (I := I) P hcomplete h0 h1 p u a b t
  exact jacobi_force_bound hC0 hC1 (Real.sqrt_nonneg _) hBA hBB
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    hLA hLT.le hLJ hLKA hLDJ hforce

omit [CompleteSpace E] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem intrinsic_mixed_jacobi_pair_le
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) P)
    (hconn : letI : TopologicalSpace P.M := P.topology; ConnectedSpace P.M)
    {C0 C1 : Real} (hC0 : 0 <= C0) (hC1 : 0 <= C1)
    (h0 : HasCurvDerivBound (I := I) P 0 C0)
    (h1 : HasCurvDerivBound (I := I) P 1 C1)
    (p : P.M) (u a b : E) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    letI : IsManifold I 1 P.M :=
      IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : T2Space P.M := P.t2
    letI : T2Space (TangentBundle I P.M) := P.t2TangentBundle
    letI : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
      P.riemBundle (I := I)
    letI : (x : P.M) -> InnerProductSpace Real (TangentSpace I x) :=
      P.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun x : P.M => TangentSpace I x) :=
      P.riemBundle_cont (I := I)
    letI : EMetricSpace P.M := P.emetricSpace (I := I)
    letI : CompleteSpace P.M :=
      MetricComplete.complete (I := I) P hcomplete
    letI : ConnectedSpace P.M := hconn
    let hEnorm : Geometry.Riemannian.IsMetricNorm
        (I := I) (M := P.M) P.metric := by
      intro x v
      with_unfolding_all
        exact
          Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := I) P.metric x v
    let f : Real -> Real -> P.M := fun r s =>
      intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), s)
    let V : ∀ r s : Real, TangentSpace I (f r s) := fun r s =>
      intrinsicLaunchJ (I := I) P.metric hEnorm p u a b (r, s)
    let W : ∀ r s : Real, TangentSpace I (f r s) := fun r s =>
      Geometry.Riemannian.Variation.covFst (I := I) P.metric f V r s
    let DW : ∀ s : Real, TangentSpace I (f 0 s) := fun s =>
      Geometry.Riemannian.Variation.covSnd (I := I) P.metric f W 0 s
    let U := Real.sqrt (P.metric.inner p u u)
    let K := C0 * U ^ 2
    let BA := gronwallBound (Real.sqrt (P.metric.inner p a a))
      (max K 1) 0 1
    let BB := gronwallBound (Real.sqrt (P.metric.inner p b b))
      (max K 1) 0 1
    let eps := (2 * C1 * U ^ 2 + 5 * C0 * U) * BA * BB
    (∀ t ∈ Icc (0 : Real) 1,
      Real.sqrt (P.metric.inner (f 0 t) (W 0 t) (W 0 t)) <=
        gronwallBound 0 (max K 1) eps t) ∧
    (∀ t ∈ Icc (0 : Real) 1,
      Real.sqrt (P.metric.inner (f 0 t) (DW t) (DW t)) <=
        gronwallBound 0 (max K 1) eps t) := by
  let _ : TopologicalSpace P.M := P.topology
  let _ : ChartedSpace H P.M := P.charted
  let _ : IsManifold I ∞ P.M := P.smooth
  let _ : IsManifold I 1 P.M :=
    IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
  let _ : SigmaCompactSpace P.M := P.sigmaCompact
  let _ : T2Space P.M := P.t2
  let _ : T2Space (TangentBundle I P.M) := P.t2TangentBundle
  let _ : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
    P.riemBundle (I := I)
  let _ : (x : P.M) -> InnerProductSpace Real (TangentSpace I x) :=
    P.riemInner (I := I)
  let _ : IsContinuousRiemannianBundle E
      (fun x : P.M => TangentSpace I x) :=
    P.riemBundle_cont (I := I)
  let _ : EMetricSpace P.M := P.emetricSpace (I := I)
  let _ : CompleteSpace P.M :=
    MetricComplete.complete (I := I) P hcomplete
  let _ : ConnectedSpace P.M := hconn
  let hEnorm : Geometry.Riemannian.IsMetricNorm
      (I := I) (M := P.M) P.metric := by
    intro x v
    with_unfolding_all
      exact
        Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := I) P.metric x v
  let f : Real -> Real -> P.M := fun r s =>
    intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), s)
  let V : ∀ r s : Real, TangentSpace I (f r s) := fun r s =>
    intrinsicLaunchJ (I := I) P.metric hEnorm p u a b (r, s)
  let W : ∀ r s : Real, TangentSpace I (f r s) := fun r s =>
    Geometry.Riemannian.Variation.covFst (I := I) P.metric f V r s
  let DW : ∀ s : Real, TangentSpace I (f 0 s) := fun s =>
    Geometry.Riemannian.Variation.covSnd (I := I) P.metric f W 0 s
  let U := Real.sqrt (P.metric.inner p u u)
  let K := C0 * U ^ 2
  let BA := gronwallBound (Real.sqrt (P.metric.inner p a a))
    (max K 1) 0 1
  let BB := gronwallBound (Real.sqrt (P.metric.inner p b b))
    (max K 1) 0 1
  let eps := (2 * C1 * U ^ 2 + 5 * C0 * U) * BA * BB
  have hK : 0 <= K := mul_nonneg hC0 (sq_nonneg U)
  have hmaxK : 0 <= max K 1 := by
    exact le_trans (by norm_num) (le_max_right K 1)
  have hBA : 0 <= BA := by
    dsimp only [BA]
    rw [gronwallBound_ε0]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have hBB : 0 <= BB := by
    dsimp only [BB]
    rw [gronwallBound_ε0]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have heps : 0 <= eps := by
    dsimp only [eps]
    positivity
  have hODE : ∀ t ∈ Ico (0 : Real) 1,
      Real.sqrt
          (P.metric.inner (f 0 t)
            (Geometry.Riemannian.Variation.covSnd2
              (I := I) P.metric f W 0 t)
            (Geometry.Riemannian.Variation.covSnd2
              (I := I) P.metric f W 0 t)) <=
        K * Real.sqrt (P.metric.inner (f 0 t) (W 0 t) (W 0 t)) +
          eps := by
    intro t ht
    have htc : t ∈ Icc (0 : Real) 1 := ⟨ht.1, ht.2.le⟩
    let F := Geometry.Riemannian.Variation.jacobianVarForce
      (I := I) P.metric f V t
    let R := Geometry.Riemannian.Variation.jacobianCurv
      (I := I) P.metric f W 0 t
    let T := Geometry.Riemannian.Variation.varSnd (I := I) f 0 t
    let L : TangentSpace I (f 0 t) -> Real := fun z =>
      Real.sqrt (P.metric.inner (f 0 t) z z)
    have hforce : L F <= eps := by
      simpa only [f, V, F, L, U, K, BA, BB, eps] using
        intrinsic_mixed_jacobi_force_le (I := I) P hcomplete hconn hC0 hC1 h0 h1
          p u a b htc
    have hspeedSq :
        P.metric.inner (f 0 t) T T = P.metric.inner p u u := by
      let u0 : TangentSpace I p :=
        show TangentSpace I p from u + (0 : Real) • a + (0 : Real) • b
      have hspeed := intrinsicGeodesic_speedSq_eq
        (I := I) P.metric hEnorm p u0 t
      calc
        P.metric.inner (f 0 t) T T =
          P.metric.inner p u0 u0 := by
          dsimp only [T, f, u0, Geometry.Riemannian.Variation.varSnd,
            intrinsicLaunch3, curveVelocity]
          apply eq_of_heq
          exact heq_of_eq hspeed
        _ = P.metric.inner p u u := by simp [u0]
    have hLT : L T = U := by
      dsimp only [L, U]
      rw [hspeedSq]
    have hRraw :=
      HasCurvDerivBound.curvature_along_le (I := I) P h0
        (fun r : Real => f r t) (fun r : Real => W r t)
        (fun r : Real =>
          Geometry.Riemannian.Variation.varSnd (I := I) f r t)
        (fun r : Real =>
          Geometry.Riemannian.Variation.varSnd (I := I) f r t) 0
    have hR : L R <= K * L (W 0 t) := by
      have hmain :
          L R <= C0 * L (W 0 t) * L T * L T := by
        simpa only [L, R, T, Geometry.Riemannian.Variation.jacobianCurv,
          Geometry.Riemannian.Variation.curvAlong] using hRraw
      calc
        L R <= C0 * L (W 0 t) * L T * L T := hmain
        _ = K * L (W 0 t) := by
          rw [hLT]
          dsimp only [K]
          ring
    have hvar :=
      intrinsicLaunch_var_eq (I := I) P.metric hEnorm p u a b t
    have hD2 :
        Geometry.Riemannian.Variation.covSnd2
            (I := I) P.metric f W 0 t = F - R := by
      exact eq_sub_of_add_eq (by
        simpa only [f, V, W, F, R] using hvar)
    change L
        (Geometry.Riemannian.Variation.covSnd2
          (I := I) P.metric f W 0 t) <=
      K * L (W 0 t) + eps
    rw [hD2, sub_eq_add_neg]
    calc
      L (F + -R) <= L F + L (-R) := by
        exact Geometry.Riemannian.sqrt_inner_add_le
          (I := I) P.metric (f 0 t) F (-R)
      _ = L F + L R := by
        congr 1
        simpa only [L, neg_one_smul, abs_neg, abs_one, one_mul] using
          (Geometry.Riemannian.sqrt_inner_smul
            (I := I) P.metric (f 0 t) (-1 : Real) R)
      _ <= eps + K * L (W 0 t) := add_le_add hforce hR
      _ = K * L (W 0 t) + eps := add_comm _ _
  have hWjoint :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M → Type _))
            (f q.1 q.2) (W q.1 q.2) : TangentBundle I P.M)) := by
    simpa only [f, V, W] using
      intrinsicLaunchMix_smooth (I := I) P.metric hEnorm p u a b
  have hDWjoint :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M → Type _))
            (f q.1 q.2)
            (Geometry.Riemannian.Variation.covSnd
              (I := I) P.metric f W q.1 q.2) : TangentBundle I P.M)) := by
    simpa only [f, V, W] using
      intrinsicMixDeriv_smooth (I := I) P.metric hEnorm p u a b
  let Q := (modelWithCornersSelf Real Real).prod
    (modelWithCornersSelf Real Real)
  have hzero :
      ContMDiff (modelWithCornersSelf Real Real) Q ∞
        (fun t : Real => ((0 : Real), t)) :=
    contMDiff_const.prodMk contMDiff_id
  have hWslice :
      ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
        (fun t : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M → Type _))
            (f 0 t) (W 0 t) : TangentBundle I P.M)) := by
    exact hWjoint.comp hzero
  have hDWslice :
      ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
        (fun t : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M → Type _))
            (f 0 t) (DW t) : TangentBundle I P.M)) := by
    dsimp only [DW]
    exact hDWjoint.comp hzero
  have hWzero : W 0 0 = 0 := by
    dsimp only [W, f, V, Geometry.Riemannian.Variation.covFst]
    have hfield :
        (fun r : Real => intrinsicLaunchJ (I := I) P.metric hEnorm p u a b (r, 0)) =
          fun r : Real => mfderiv 𝓘(Real, Real) I
            (fun s : Real => intrinsicLaunch3
              (I := I) P.metric hEnorm p u a b ((r, s), 0)) 0 (1 : Real) := by
      funext r
      exact intrinsicLaunchJ_eq (I := I) P.metric hEnorm p u a b (r, 0)
    rw [hfield]
    exact intrinsicLaunch_mix_zero (I := I) P.metric hEnorm p u a b
  have hDWzero : DW 0 = 0 := by
    simpa only [DW, W, f, V] using
      intrinsicLaunch_dmix0 (I := I) P.metric hEnorm p u a b
  let u0 : TangentSpace I p :=
    show TangentSpace I p from u + (0 : Real) • a + (0 : Real) • b
  have hW0 :
      Real.sqrt
          (P.metric.inner
            (intrinsicGeodesic (I := I) P.metric hEnorm p u0 0)
            (W 0 0) (W 0 0)) <= 0 := by
    rw [hWzero]
    have hz : P.metric.inner
        (intrinsicGeodesic (I := I) P.metric hEnorm p u0 0)
        (0 : TangentSpace I
          (intrinsicGeodesic (I := I) P.metric hEnorm p u0 0)) 0 = 0 := by
      rw [map_zero]
    calc
      Real.sqrt (P.metric.inner
          (intrinsicGeodesic (I := I) P.metric hEnorm p u0 0)
          (0 : TangentSpace I
            (intrinsicGeodesic (I := I) P.metric hEnorm p u0 0)) 0) =
          Real.sqrt 0 := congrArg Real.sqrt hz
      _ <= 0 := by rw [Real.sqrt_zero]
  have hDW0 :
      Real.sqrt
          (P.metric.inner
            (intrinsicGeodesic (I := I) P.metric hEnorm p u0 0)
            (DW 0) (DW 0)) <= 0 := by
    rw [hDWzero]
    have hz : P.metric.inner
        (intrinsicGeodesic (I := I) P.metric hEnorm p u0 0)
        (0 : TangentSpace I
          (intrinsicGeodesic (I := I) P.metric hEnorm p u0 0)) 0 = 0 := by
      rw [map_zero]
    calc
      Real.sqrt (P.metric.inner
          (intrinsicGeodesic (I := I) P.metric hEnorm p u0 0)
          (0 : TangentSpace I
            (intrinsicGeodesic (I := I) P.metric hEnorm p u0 0)) 0) =
          Real.sqrt 0 := congrArg Real.sqrt hz
      _ <= 0 := by rw [Real.sqrt_zero]
  have hf0 : f 0 = intrinsicGeodesic (I := I) P.metric hEnorm p u0 := by
    funext v
    simp only [f, u0, intrinsicLaunch3]
  have hbounds :=
    Geometry.Riemannian.VolumeComparison.intrinsicForce_pair
      (I := I) P.metric hEnorm p u0 (fun t => W 0 t)
      hK heps (by norm_num : (0 : Real) < 1)
      (by simpa only [u0, f, intrinsicLaunch3] using hWslice)
      (by simpa only [u0, f, DW, W, intrinsicLaunch3,
        Geometry.Riemannian.Variation.covSnd] using hDWslice)
      (by
        have h := hODE
        simp only [Geometry.Riemannian.Variation.covSnd,
          Geometry.Riemannian.Variation.covSnd2] at h ⊢
        rw [hf0] at h
        exact h)
      hW0 hDW0
  change
    (∀ t ∈ Icc (0 : Real) 1,
      Real.sqrt
          (P.metric.inner
            (intrinsicGeodesic (I := I) P.metric hEnorm p u0 t)
            (W 0 t) (W 0 t)) <=
        gronwallBound 0 (max K 1) eps t) ∧
      ∀ t ∈ Icc (0 : Real) 1,
        Real.sqrt
            (P.metric.inner
              (intrinsicGeodesic (I := I) P.metric hEnorm p u0 t)
              (covDerivAlong (I := I) P.metric
                (intrinsicGeodesic (I := I) P.metric hEnorm p u0)
                (fun s => W 0 s) t)
              (covDerivAlong (I := I) P.metric
                (intrinsicGeodesic (I := I) P.metric hEnorm p u0)
                (fun s => W 0 s) t)) <=
          gronwallBound 0 (max K 1) eps t
  exact hbounds

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem intrinsic_jacobi_jet_pair_le_of
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) P)
    (hconn : letI : TopologicalSpace P.M := P.topology; ConnectedSpace P.M)
    {C0 U eps delta : Real} (hC0 : 0 <= C0)
    (h0 : HasCurvDerivBound (I := I) P 0 C0)
    (p : P.M) (u a b : E) (n : Nat) (r : Real) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    letI : IsManifold I 1 P.M :=
      IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : T2Space P.M := P.t2
    letI : T2Space (TangentBundle I P.M) := P.t2TangentBundle
    letI : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
      P.riemBundle (I := I)
    letI : (x : P.M) -> InnerProductSpace Real (TangentSpace I x) :=
      P.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun x : P.M => TangentSpace I x) :=
      P.riemBundle_cont (I := I)
    letI : EMetricSpace P.M := P.emetricSpace (I := I)
    letI : CompleteSpace P.M :=
      MetricComplete.complete (I := I) P hcomplete
    letI : ConnectedSpace P.M := hconn
    let hEnorm : Geometry.Riemannian.IsMetricNorm
        (I := I) (M := P.M) P.metric := by
      intro x v
      with_unfolding_all
        exact
          Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := I) P.metric x v
    let f : Real -> Real -> P.M := fun s t =>
      intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((s, 0), t)
    let W : forall s t : Real, TangentSpace I (f s t) := fun s t =>
      intrinsicLaunchJet (I := I) P.metric hEnorm p u a b n (s, t)
    let DW : forall t : Real, TangentSpace I (f r t) := fun t =>
      Geometry.Riemannian.Variation.covSnd (I := I) P.metric f W r t
    0 <= U ->
    Real.sqrt
        (P.metric.inner p (u + r • a) (u + r • a)) <= U ->
    0 <= eps ->
    (forall t, t ∈ Ico (0 : Real) 1 ->
      Real.sqrt
          (P.metric.inner (f r t)
            (intrinsicJetResidual (I := I) P.metric hEnorm p u a b n (r, t))
            (intrinsicJetResidual (I := I) P.metric hEnorm p u a b n (r, t))) <=
        eps) ->
    Real.sqrt (P.metric.inner (f r 0) (W r 0) (W r 0)) <= delta ->
    Real.sqrt (P.metric.inner (f r 0) (DW 0) (DW 0)) <= delta ->
    (forall t, t ∈ Icc (0 : Real) 1 ->
      Real.sqrt (P.metric.inner (f r t) (W r t) (W r t)) <=
        gronwallBound delta (max (C0 * U ^ 2) 1) eps t) ∧
    (forall t, t ∈ Icc (0 : Real) 1 ->
      Real.sqrt (P.metric.inner (f r t) (DW t) (DW t)) <=
        gronwallBound delta (max (C0 * U ^ 2) 1) eps t) := by
  let _ := hconn
  let _ : TopologicalSpace P.M := P.topology
  let _ : ChartedSpace H P.M := P.charted
  let _ : IsManifold I ∞ P.M := P.smooth
  let _ : IsManifold I 1 P.M :=
    IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
  let _ : SigmaCompactSpace P.M := P.sigmaCompact
  let _ : T2Space P.M := P.t2
  let _ : T2Space (TangentBundle I P.M) := P.t2TangentBundle
  let _ : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
    P.riemBundle (I := I)
  let _ : (x : P.M) -> InnerProductSpace Real (TangentSpace I x) :=
    P.riemInner (I := I)
  let _ : IsContinuousRiemannianBundle E
      (fun x : P.M => TangentSpace I x) :=
    P.riemBundle_cont (I := I)
  let _ : EMetricSpace P.M := P.emetricSpace (I := I)
  let _ : CompleteSpace P.M :=
    MetricComplete.complete (I := I) P hcomplete
  let _ : ConnectedSpace P.M := hconn
  let hEnorm : Geometry.Riemannian.IsMetricNorm
      (I := I) (M := P.M) P.metric := by
    intro x v
    with_unfolding_all
      exact
        Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := I) P.metric x v
  let f : Real -> Real -> P.M := fun s t =>
    intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((s, 0), t)
  let W : forall s t : Real, TangentSpace I (f s t) := fun s t =>
    intrinsicLaunchJet (I := I) P.metric hEnorm p u a b n (s, t)
  let DW : forall t : Real, TangentSpace I (f r t) := fun t =>
    Geometry.Riemannian.Variation.covSnd (I := I) P.metric f W r t
  dsimp only
  intro hU hspeed heps hres hW0 hDW0
  change Real.sqrt (P.metric.inner (f r 0) (W r 0) (W r 0)) <= delta at hW0
  change Real.sqrt (P.metric.inner (f r 0) (DW 0) (DW 0)) <= delta at hDW0
  let u0 : TangentSpace I p :=
    show TangentSpace I p from u + r • a + (0 : Real) • b
  let K := C0 * U ^ 2
  have hK : 0 <= K := mul_nonneg hC0 (sq_nonneg U)
  have hWjoint :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M -> Type _))
            (f q.1 q.2) (W q.1 q.2) : TangentBundle I P.M)) := by
    simpa only [f, W] using
      intrinsicLaunchJet_smooth (I := I) P.metric hEnorm p u a b n
  have hDWjoint :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M -> Type _))
            (f q.1 q.2)
            (Geometry.Riemannian.Variation.covSnd
              (I := I) P.metric f W q.1 q.2) : TangentBundle I P.M)) := by
    exact Geometry.Riemannian.Variation.cov_snd_smooth
      (I := I) P.metric f W hWjoint
  let Q := (modelWithCornersSelf Real Real).prod
    (modelWithCornersSelf Real Real)
  have hr :
      ContMDiff (modelWithCornersSelf Real Real) Q ∞
        (fun t : Real => (r, t)) :=
    contMDiff_const.prodMk contMDiff_id
  have hWslice :
      ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
        (fun t : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M -> Type _))
            (f r t) (W r t) : TangentBundle I P.M)) := by
    exact hWjoint.comp hr
  have hDWslice :
      ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
        (fun t : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M -> Type _))
            (f r t) (DW t) : TangentBundle I P.M)) := by
    dsimp only [DW]
    exact hDWjoint.comp hr
  have hODE : forall t, t ∈ Ico (0 : Real) 1 ->
      Real.sqrt
          (P.metric.inner (f r t)
            (Geometry.Riemannian.Variation.covSnd2
              (I := I) P.metric f W r t)
            (Geometry.Riemannian.Variation.covSnd2
              (I := I) P.metric f W r t)) <=
        K * Real.sqrt (P.metric.inner (f r t) (W r t) (W r t)) +
          eps := by
    intro t ht
    let T := Geometry.Riemannian.Variation.varSnd (I := I) f r t
    let R := Geometry.Riemannian.Variation.jacobianCurv
      (I := I) P.metric f W r t
    let L : TangentSpace I (f r t) -> Real := fun z =>
      Real.sqrt (P.metric.inner (f r t) z z)
    have hspeedSq :
        P.metric.inner (f r t) T T = P.metric.inner p u0 u0 := by
      have hspeedEq :=
        intrinsicGeodesic_speedSq_eq
          (I := I) P.metric hEnorm p u0 t
      dsimp only [T, f, u0, intrinsicLaunch3,
        Geometry.Riemannian.Variation.varSnd, curveVelocity]
      apply eq_of_heq
      exact heq_of_eq hspeedEq
    have hLT : L T <= U := by
      dsimp only [L]
      rw [hspeedSq]
      simpa only [u0, zero_smul, add_zero] using hspeed
    have hRraw :=
      HasCurvDerivBound.curvature_along_le (I := I) P h0
        (fun v : Real => f r v) (fun v : Real => W r v)
        (fun v : Real =>
          Geometry.Riemannian.Variation.varSnd (I := I) f r v)
        (fun v : Real =>
          Geometry.Riemannian.Variation.varSnd (I := I) f r v) t
    have hR : L R <= K * L (W r t) := by
      have hmain :
          L R <= C0 * L (W r t) * L T * L T := by
        simpa only [L, R, T,
          Geometry.Riemannian.Variation.jacobianCurv,
          Geometry.Riemannian.Variation.curvAlong] using hRraw
      calc
        L R <= C0 * L (W r t) * L T * L T := hmain
        _ <= C0 * L (W r t) * U * U := by
          gcongr
        _ = K * L (W r t) := by
          dsimp only [K]
          ring
    have hresEq :
        Geometry.Riemannian.Variation.covSnd2
              (I := I) P.metric f W r t + R =
          intrinsicJetResidual (I := I) P.metric hEnorm p u a b n (r, t) := by
      rfl
    have hD2 :
        Geometry.Riemannian.Variation.covSnd2
            (I := I) P.metric f W r t =
          intrinsicJetResidual (I := I) P.metric hEnorm p u a b n (r, t) - R :=
      eq_sub_of_add_eq hresEq
    change L
        (Geometry.Riemannian.Variation.covSnd2
          (I := I) P.metric f W r t) <=
      K * L (W r t) + eps
    rw [hD2, sub_eq_add_neg]
    calc
      L
          (intrinsicJetResidual (I := I) P.metric hEnorm p u a b n (r, t) +
            -R) <=
          L (intrinsicJetResidual (I := I) P.metric hEnorm p u a b n (r, t)) +
            L (-R) := by
        exact Geometry.Riemannian.sqrt_inner_add_le
          (I := I) P.metric (f r t)
          (intrinsicJetResidual (I := I) P.metric hEnorm p u a b n (r, t)) (-R)
      _ = L (intrinsicJetResidual
            (I := I) P.metric hEnorm p u a b n (r, t)) + L R := by
        congr 1
        simpa only [L, neg_one_smul, abs_neg, abs_one, one_mul] using
          (Geometry.Riemannian.sqrt_inner_smul
            (I := I) P.metric (f r t) (-1 : Real) R)
      _ <= eps + K * L (W r t) := add_le_add (hres t ht) hR
      _ = K * L (W r t) + eps := add_comm _ _
  have hfr : f r = intrinsicGeodesic (I := I) P.metric hEnorm p u0 := by
    funext v
    simp only [f, u0, intrinsicLaunch3]
  rw [hfr] at hW0
  dsimp only [DW, Geometry.Riemannian.Variation.covSnd] at hDW0
  rw [hfr] at hDW0
  have hbounds :=
    Geometry.Riemannian.VolumeComparison.intrinsicForce_pair
      (I := I) P.metric hEnorm p u0 (fun t => W r t)
      hK heps (by norm_num : (0 : Real) < 1)
      (by simpa only [u0, f, intrinsicLaunch3] using hWslice)
      (by simpa only [u0, f, DW, W, intrinsicLaunch3,
        Geometry.Riemannian.Variation.covSnd] using hDWslice)
      (by
        have h := hODE
        simp only [Geometry.Riemannian.Variation.covSnd,
          Geometry.Riemannian.Variation.covSnd2] at h ⊢
        rw [hfr] at h
        exact h)
      hW0 hDW0
  change
    (∀ t ∈ Icc (0 : Real) 1,
      Real.sqrt
          (P.metric.inner
            (intrinsicGeodesic (I := I) P.metric hEnorm p u0 t)
            (W r t) (W r t)) <=
        gronwallBound delta (max K 1) eps t) ∧
      ∀ t ∈ Icc (0 : Real) 1,
        Real.sqrt
            (P.metric.inner
              (intrinsicGeodesic (I := I) P.metric hEnorm p u0 t)
              (covDerivAlong (I := I) P.metric
                (intrinsicGeodesic (I := I) P.metric hEnorm p u0)
                (fun s => W r s) t)
              (covDerivAlong (I := I) P.metric
                (intrinsicGeodesic (I := I) P.metric hEnorm p u0)
                (fun s => W r s) t)) <=
          gronwallBound delta (max K 1) eps t
  exact hbounds

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem intrinsic_jacobi_jets_le
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) P)
    (hconn : letI : TopologicalSpace P.M := P.topology; ConnectedSpace P.M)
    (hP : BoundedGeometry (I := I) P)
    (p : P.M) (u : E) {R U D : Real} (hD : 0 <= D) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    letI : IsManifold I 1 P.M :=
      IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : T2Space P.M := P.t2
    letI : T2Space (TangentBundle I P.M) := P.t2TangentBundle
    letI : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
      P.riemBundle (I := I)
    letI : (x : P.M) -> InnerProductSpace Real (TangentSpace I x) :=
      P.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun x : P.M => TangentSpace I x) :=
      P.riemBundle_cont (I := I)
    letI : EMetricSpace P.M := P.emetricSpace (I := I)
    letI : CompleteSpace P.M :=
      MetricComplete.complete (I := I) P hcomplete
    letI : ConnectedSpace P.M := hconn
    let hEnorm : Geometry.Riemannian.IsMetricNorm
        (I := I) (M := P.M) P.metric := by
      intro x v
      with_unfolding_all
        exact
          Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := I) P.metric x v
    let leafNorm : E -> E -> IntrinsicJacobiJetAtom -> Real -> Real -> Real :=
      fun a b atom r t =>
        Real.sqrt
          (P.metric.inner
            (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
            (atom.eval (I := I) P.metric hEnorm p u a b (r, t))
            (atom.eval (I := I) P.metric hEnorm p u a b (r, t)))
    Real.sqrt (P.metric.inner p u u) + R * D <= U ->
    forall n (a b : E),
      Real.sqrt (P.metric.inner p a a) <= D ->
      Real.sqrt (P.metric.inner p b b) <= D ->
      forall r, |r| <= R ->
        (forall k, k <= n ->
          forall t, t ∈ Icc (0 : Real) 1 ->
            leafNorm a b (.bJet k) r t <= jacobiJetBound hP.C U D n) ∧
        (forall k, k <= n ->
          forall t, t ∈ Icc (0 : Real) 1 ->
            leafNorm a b (.bTime k) r t <= jacobiJetBound hP.C U D n) := by
  let _ : TopologicalSpace P.M := P.topology
  let _ : ChartedSpace H P.M := P.charted
  let _ : IsManifold I ∞ P.M := P.smooth
  let _ : IsManifold I 1 P.M :=
    IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
  let _ : SigmaCompactSpace P.M := P.sigmaCompact
  let _ : T2Space P.M := P.t2
  let _ : T2Space (TangentBundle I P.M) := P.t2TangentBundle
  let _ : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
    P.riemBundle (I := I)
  let _ : (x : P.M) -> InnerProductSpace Real (TangentSpace I x) :=
    P.riemInner (I := I)
  let _ : IsContinuousRiemannianBundle E
      (fun x : P.M => TangentSpace I x) :=
    P.riemBundle_cont (I := I)
  let _ : EMetricSpace P.M := P.emetricSpace (I := I)
  let _ : CompleteSpace P.M :=
    MetricComplete.complete (I := I) P hcomplete
  let _ : ConnectedSpace P.M := hconn
  let hEnorm : Geometry.Riemannian.IsMetricNorm
      (I := I) (M := P.M) P.metric := by
    intro x v
    with_unfolding_all
      exact
        Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := I) P.metric x v
  dsimp only
  intro hu n
  induction n with
  | zero =>
      intro a b ha hb r hr
      have hU : 0 <= U := by
        have hR : 0 <= R := (abs_nonneg r).trans hr
        exact
          (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hR hD)).trans hu
      have hspeed :
          Real.sqrt
              (P.metric.inner p (u + r • a) (u + r • a)) <= U :=
        launch_speed_le (I := I) P p u a ha hr hD hu
      have hpair :=
        intrinsic_jacobi_jet_pair_le_of (I := I) P hcomplete hconn
          (C0 := hP.C 0) (U := U) (eps := 0) (delta := D)
          (hP.nonneg 0) (hP.bound 0) p u a b 0 r
          hU hspeed (by norm_num)
          (by
            intro t ht
            change Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                (intrinsicJetResidual
                  (I := I) P.metric hEnorm p u a b 0 (r, t))
                (intrinsicJetResidual
                  (I := I) P.metric hEnorm p u a b 0 (r, t))) <= 0
            rw [intrinsicJetResidual_zero (I := I) P.metric hEnorm p u a b r t]
            simpa only [map_zero, Real.sqrt_zero] using
              (le_refl (0 : Real)))
          (by
            change Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), 0))
                ((IntrinsicJacobiJetAtom.bJet 0).eval
                  (I := I) P.metric hEnorm p u a b (r, 0))
                ((IntrinsicJacobiJetAtom.bJet 0).eval
                  (I := I) P.metric hEnorm p u a b (r, 0))) <= D
            rw [IntrinsicJacobiJetAtom.b_jet_time_zero]
            simpa only [map_zero, Real.sqrt_zero] using hD)
          (by
            change Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), 0))
                ((IntrinsicJacobiJetAtom.bTime 0).eval
                  (I := I) P.metric hEnorm p u a b (r, 0))
                ((IntrinsicJacobiJetAtom.bTime 0).eval
                  (I := I) P.metric hEnorm p u a b (r, 0))) <= D
            rw [IntrinsicJacobiJetAtom.b_time_zero]
            let u0 : TangentSpace I p :=
              show TangentSpace I p from u + r • a + (0 : Real) • b
            change Real.sqrt
              (P.metric.inner
                (intrinsicGeodesic (I := I) P.metric hEnorm p u0 0) b b) <= D
            rw [intrinsicGeodesic_zero
              (I := I) P.metric hEnorm p u0]
            exact hb)
      have hrate : 0 <= jacobiJetGrowthRate hP.C U := (jacobi_jet_growth_rate_pos hP.C U).le
      constructor
      · intro k hk
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
        subst k
        intro t ht
        calc
          Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                ((IntrinsicJacobiJetAtom.bJet 0).eval
                  (I := I) P.metric hEnorm p u a b (r, t))
                ((IntrinsicJacobiJetAtom.bJet 0).eval
                  (I := I) P.metric hEnorm p u a b (r, t))) <=
              gronwallBound D (jacobiJetGrowthRate hP.C U) 0 t := by
            change Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                (intrinsicLaunchJet
                  (I := I) P.metric hEnorm p u a b 0 (r, t))
                (intrinsicLaunchJet
                  (I := I) P.metric hEnorm p u a b 0 (r, t))) <=
                gronwallBound D (jacobiJetGrowthRate hP.C U) 0 t
            simpa only [jacobiJetGrowthRate] using hpair.1 t ht
          _ <= gronwallBound D (jacobiJetGrowthRate hP.C U) 0 1 :=
            gronwallBound_mono hD (by norm_num) hrate ht.2
          _ = jacobiJetBound hP.C U D 0 := rfl
      · intro k hk
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
        subst k
        intro t ht
        calc
          Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                ((IntrinsicJacobiJetAtom.bTime 0).eval
                  (I := I) P.metric hEnorm p u a b (r, t))
                ((IntrinsicJacobiJetAtom.bTime 0).eval
                  (I := I) P.metric hEnorm p u a b (r, t))) <=
              gronwallBound D (jacobiJetGrowthRate hP.C U) 0 t := by
            change Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                (Geometry.Riemannian.Variation.covSnd
                  (I := I) P.metric
                  (fun s t => intrinsicLaunch3
                    (I := I) P.metric hEnorm p u a b ((s, 0), t))
                  (fun s t => intrinsicLaunchJet
                    (I := I) P.metric hEnorm p u a b 0 (s, t)) r t)
                (Geometry.Riemannian.Variation.covSnd
                  (I := I) P.metric
                  (fun s t => intrinsicLaunch3
                    (I := I) P.metric hEnorm p u a b ((s, 0), t))
                  (fun s t => intrinsicLaunchJet
                    (I := I) P.metric hEnorm p u a b 0 (s, t)) r t)) <=
                gronwallBound D (jacobiJetGrowthRate hP.C U) 0 t
            simpa only [jacobiJetGrowthRate] using hpair.2 t ht
          _ <= gronwallBound D (jacobiJetGrowthRate hP.C U) 0 1 :=
            gronwallBound_mono hD (by norm_num) hrate ht.2
          _ = jacobiJetBound hP.C U D 0 := rfl
  | succ n ih =>
      intro a b ha hb r hr
      have hU : 0 <= U := by
        have hR : 0 <= R := (abs_nonneg r).trans hr
        exact
          (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hR hD)).trans hu
      have hspeed :
          Real.sqrt
              (P.metric.inner p (u + r • a) (u + r • a)) <= U :=
        launch_speed_le (I := I) P p u a ha hr hD hu
      have hprev := ih a b ha hb r hr
      have hself := ih a a ha ha r hr
      have hcap : 0 <= jacobiJetBound hP.C U D n :=
        jacobi_jet_bound_nonneg hP.C hD n
      have heps : 0 <= jacobiJetForcingBound hP.C U (jacobiJetBound hP.C U D n) n :=
        jacobi_jet_forcing_bound_nonneg hP.C hP.nonneg hU hcap n
      have hres : forall t, t ∈ Ico (0 : Real) 1 ->
          Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                (intrinsicJetResidual
                  (I := I) P.metric hEnorm p u a b (n + 1) (r, t))
                (intrinsicJetResidual
                  (I := I) P.metric hEnorm p u a b (n + 1) (r, t))) <=
            jacobiJetForcingBound hP.C U (jacobiJetBound hP.C U D n) n := by
        intro t ht
        rw [show intrinsicJetResidual
              (I := I) P.metric hEnorm p u a b (n + 1) (r, t) =
            (intrinsicJacobiResidualTerm (n + 1)).eval
              (I := I) P.metric hEnorm p u a b (r, t) by
          exact congrFun
            (congrFun
              (intrinsic_jacobi_residual_term_eval
                (I := I) P.metric hEnorm p u a b (n + 1)) r) t]
        apply CurvatureJetTerm.eval_le_at
          (I := I) P.metric hEnorm p u a b hP.C hP.nonneg
          (jacobiJetAtomBound U (jacobiJetBound hP.C U D n))
          (fun atom => atom.atMost n)
          (fun k x v =>
            HasCurvDerivBound.curv_op_n_le
              (I := I) P (hP.bound k) x v)
          (r, t)
        · intro atom hatom
          have hbaseSelf :
              intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t) =
                intrinsicLaunch3 (I := I) P.metric hEnorm p u a a ((r, 0), t) := by
            simp only [intrinsicLaunch3, zero_smul, add_zero]
          cases atom with
          | pathT =>
              let u0 : TangentSpace I p :=
                show TangentSpace I p from
                  u + r • a + (0 : Real) • b
              have hspeedSq :=
                intrinsicGeodesic_speedSq_eq
                  (I := I) P.metric hEnorm p u0 t
              change Real.sqrt
                  (P.metric.inner
                    (intrinsicLaunch3
                      (I := I) P.metric hEnorm p u a b ((r, 0), t))
                    ((IntrinsicJacobiJetAtom.pathT).eval
                      (I := I) P.metric hEnorm p u a b (r, t))
                    ((IntrinsicJacobiJetAtom.pathT).eval
                      (I := I) P.metric hEnorm p u a b (r, t))) <= U
              rw [show P.metric.inner
                    (intrinsicLaunch3
                      (I := I) P.metric hEnorm p u a b ((r, 0), t))
                    ((IntrinsicJacobiJetAtom.pathT).eval
                      (I := I) P.metric hEnorm p u a b (r, t))
                    ((IntrinsicJacobiJetAtom.pathT).eval
                      (I := I) P.metric hEnorm p u a b (r, t)) =
                  P.metric.inner p (u + r • a) (u + r • a) by
                simp only [IntrinsicJacobiJetAtom.eval, intrinsicLaunch3, varSnd]
                change P.metric.inner
                    (intrinsicGeodesic (I := I) P.metric hEnorm p u0 t)
                    (mfderiv 𝓘(Real, Real) I
                      (fun v => intrinsicGeodesic
                        (I := I) P.metric hEnorm p u0 v) t 1)
                    (mfderiv 𝓘(Real, Real) I
                      (fun v => intrinsicGeodesic
                        (I := I) P.metric hEnorm p u0 v) t 1) =
                  P.metric.inner p (u + r • a) (u + r • a)
                have hfun :
                    (fun v => intrinsicGeodesic
                      (I := I) P.metric hEnorm p u0 v) =
                      intrinsicGeodesic (I := I) P.metric hEnorm p u0 := rfl
                rw [hfun, hspeedSq]
                simp only [u0, zero_smul, add_zero]]
              exact hspeed
          | pathDt =>
              rw [IntrinsicJacobiJetAtom.path_dt_zero]
              simpa only [jacobiJetAtomBound, map_zero, Real.sqrt_zero] using
                (le_refl (0 : Real))
          | aJet k =>
              rw [IntrinsicJacobiJetAtom.a_jet_eq_self]
              rw [hbaseSelf]
              simpa only [jacobiJetAtomBound] using hself.1 k hatom t ⟨ht.1, ht.2.le⟩
          | aTime k =>
              rw [IntrinsicJacobiJetAtom.a_time_eq_self]
              rw [hbaseSelf]
              simpa only [jacobiJetAtomBound] using hself.2 k hatom t ⟨ht.1, ht.2.le⟩
          | bJet k =>
              simpa only [jacobiJetAtomBound] using hprev.1 k hatom t ⟨ht.1, ht.2.le⟩
          | bTime k =>
              simpa only [jacobiJetAtomBound] using hprev.2 k hatom t ⟨ht.1, ht.2.le⟩
        · exact intrinsic_jacobi_residual_term_all_atoms n
      have hpair :=
        intrinsic_jacobi_jet_pair_le_of (I := I) P hcomplete hconn
          (C0 := hP.C 0) (U := U)
          (eps := jacobiJetForcingBound hP.C U (jacobiJetBound hP.C U D n) n) (delta := 0)
          (hP.nonneg 0) (hP.bound 0) p u a b (n + 1) r
          hU hspeed heps hres
          (by
            change Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), 0))
                ((IntrinsicJacobiJetAtom.bJet (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, 0))
                ((IntrinsicJacobiJetAtom.bJet (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, 0))) <= 0
            rw [IntrinsicJacobiJetAtom.b_jet_time_zero]
            simpa only [map_zero, Real.sqrt_zero] using
              (le_refl (0 : Real)))
          (by
            change Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), 0))
                ((IntrinsicJacobiJetAtom.bTime (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, 0))
                ((IntrinsicJacobiJetAtom.bTime (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, 0))) <= 0
            rw [IntrinsicJacobiJetAtom.b_time_succ_time_zero]
            simpa only [map_zero, Real.sqrt_zero] using
              (le_refl (0 : Real)))
      have hrate : 0 <= jacobiJetGrowthRate hP.C U := (jacobi_jet_growth_rate_pos hP.C U).le
      have hnewPos : forall t, t ∈ Icc (0 : Real) 1 ->
          Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                ((IntrinsicJacobiJetAtom.bJet (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, t))
                ((IntrinsicJacobiJetAtom.bJet (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, t))) <=
            jacobiJetBound hP.C U D (n + 1) := by
        intro t ht
        calc
          Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                ((IntrinsicJacobiJetAtom.bJet (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, t))
                ((IntrinsicJacobiJetAtom.bJet (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, t))) <=
              gronwallBound 0 (jacobiJetGrowthRate hP.C U)
                (jacobiJetForcingBound hP.C U (jacobiJetBound hP.C U D n) n) t := by
            change Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                (intrinsicLaunchJet
                  (I := I) P.metric hEnorm p u a b (n + 1) (r, t))
                (intrinsicLaunchJet
                  (I := I) P.metric hEnorm p u a b (n + 1) (r, t))) <=
                gronwallBound 0 (jacobiJetGrowthRate hP.C U)
                  (jacobiJetForcingBound hP.C U (jacobiJetBound hP.C U D n) n) t
            simpa only [jacobiJetGrowthRate] using hpair.1 t ht
          _ <= gronwallBound 0 (jacobiJetGrowthRate hP.C U)
              (jacobiJetForcingBound hP.C U (jacobiJetBound hP.C U D n) n) 1 :=
            gronwallBound_mono (by norm_num) heps hrate ht.2
          _ <= jacobiJetBound hP.C U D (n + 1) :=
            jacobi_jet_bound_step_le hP.C U D n
      have hnewTime : forall t, t ∈ Icc (0 : Real) 1 ->
          Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                ((IntrinsicJacobiJetAtom.bTime (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, t))
                ((IntrinsicJacobiJetAtom.bTime (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, t))) <=
            jacobiJetBound hP.C U D (n + 1) := by
        intro t ht
        calc
          Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                ((IntrinsicJacobiJetAtom.bTime (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, t))
                ((IntrinsicJacobiJetAtom.bTime (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, t))) <=
              gronwallBound 0 (jacobiJetGrowthRate hP.C U)
                (jacobiJetForcingBound hP.C U (jacobiJetBound hP.C U D n) n) t := by
            change Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                (Geometry.Riemannian.Variation.covSnd
                  (I := I) P.metric
                  (fun s t => intrinsicLaunch3
                    (I := I) P.metric hEnorm p u a b ((s, 0), t))
                  (fun s t => intrinsicLaunchJet
                    (I := I) P.metric hEnorm p u a b (n + 1) (s, t)) r t)
                (Geometry.Riemannian.Variation.covSnd
                  (I := I) P.metric
                  (fun s t => intrinsicLaunch3
                    (I := I) P.metric hEnorm p u a b ((s, 0), t))
                  (fun s t => intrinsicLaunchJet
                    (I := I) P.metric hEnorm p u a b (n + 1) (s, t)) r t)) <=
                gronwallBound 0 (jacobiJetGrowthRate hP.C U)
                  (jacobiJetForcingBound hP.C U (jacobiJetBound hP.C U D n) n) t
            simpa only [jacobiJetGrowthRate] using hpair.2 t ht
          _ <= gronwallBound 0 (jacobiJetGrowthRate hP.C U)
              (jacobiJetForcingBound hP.C U (jacobiJetBound hP.C U D n) n) 1 :=
            gronwallBound_mono (by norm_num) heps hrate ht.2
          _ <= jacobiJetBound hP.C U D (n + 1) :=
            jacobi_jet_bound_step_le hP.C U D n
      constructor
      · intro k hk t ht
        rcases Nat.lt_or_eq_of_le hk with hklt | rfl
        · exact (hprev.1 k (Nat.lt_succ_iff.mp hklt) t ht).trans
            (jacobi_jet_bound_le_succ hP.C U D n)
        · exact hnewPos t ht
      · intro k hk t ht
        rcases Nat.lt_or_eq_of_le hk with hklt | rfl
        · exact (hprev.2 k (Nat.lt_succ_iff.mp hklt) t ht).trans
            (jacobi_jet_bound_le_succ hP.C U D n)
        · exact hnewTime t ht

end CheegerGromovCompactness
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Jacobi/JetBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Metric/JetBounds.lean ======
section



set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Geometry.Riemannian.Exponential
open Geometry.Riemannian.NormalCoordinates

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E] [CompleteSpace E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] [ConnectedSpace M]

local instance formNormedAdd :
    NormedAddCommGroup (E →L[Real] E →L[Real] Real) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance formNormedSpace :
    NormedSpace Real (E →L[Real] E →L[Real] Real) :=
  ContinuousLinearMap.toNormedSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [ConnectedSpace M] [CompleteSpace E]
  [T2Space (TangentBundle I M)] in
theorem intrinsic_metric_jet_abs_le
    [PseudoEMetricSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : forall x : M, forall v : TangentSpace I x,
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) (u a b : E) (n : Nat) (r B : Real) (hB : 0 ≤ B)
    (hjet : forall k, k ≤ n ->
      Real.sqrt
        (g.inner
          (intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), 1))
          (intrinsicLaunchJet (I := I) g hEnorm p u a b k (r, 1))
          (intrinsicLaunchJet (I := I) g hEnorm p u a b k (r, 1))) ≤ B) :
    |intrinsicMetricJet (I := I) g hEnorm p u a b n r| ≤
      2 ^ n * B ^ 2 := by
  classical
  unfold intrinsicMetricJet
  calc
    |∑ i ∈ Finset.range (n + 1),
        (n.choose i : Real) *
          g.inner
            (intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), 1))
            (intrinsicLaunchJet (I := I) g hEnorm p u a b i (r, 1))
            (intrinsicLaunchJet (I := I) g hEnorm p u a b (n - i) (r, 1))| ≤
        ∑ i ∈ Finset.range (n + 1),
          |(n.choose i : Real) *
            g.inner
              (intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), 1))
              (intrinsicLaunchJet (I := I) g hEnorm p u a b i (r, 1))
              (intrinsicLaunchJet (I := I) g hEnorm p u a b (n - i) (r, 1))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : Real) * B ^ 2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hin : i ≤ n := by
        have hi_lt := Finset.mem_range.mp hi
        omega
      have hleft := hjet i hin
      have hright := hjet (n - i) (Nat.sub_le n i)
      have hinner :=
        DifferentialGeometry.SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic
          (I := I) (M := M) g
          (intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), 1))
          (intrinsicLaunchJet (I := I) g hEnorm p u a b i (r, 1))
          (intrinsicLaunchJet (I := I) g hEnorm p u a b (n - i) (r, 1))
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (n.choose i))]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg (n.choose i))
      have hprod :
          Real.sqrt
                (g.inner
                  (intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), 1))
                  (intrinsicLaunchJet (I := I) g hEnorm p u a b i (r, 1))
                  (intrinsicLaunchJet (I := I) g hEnorm p u a b i (r, 1))) *
              Real.sqrt
                (g.inner
                  (intrinsicLaunch3 (I := I) g hEnorm p u a b ((r, 0), 1))
                  (intrinsicLaunchJet (I := I) g hEnorm p u a b (n - i) (r, 1))
                  (intrinsicLaunchJet (I := I) g hEnorm p u a b (n - i) (r, 1))) ≤
            B * B :=
        mul_le_mul hleft hright (Real.sqrt_nonneg _) hB
      exact hinner.trans (by simpa only [pow_two] using hprod)
    _ = 2 ^ n * B ^ 2 := by
      rw [← Finset.sum_mul]
      have hsum :
          (∑ i ∈ Finset.range (n + 1), (n.choose i : Real)) =
            2 ^ n := by
        rw [← Nat.cast_sum, Nat.sum_range_choose]
        push_cast
        ring
      rw [hsum]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem intrinsic_metric_jet_le_of_bounded_geometry
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) P)
    (hconn : letI : TopologicalSpace P.M := P.topology; ConnectedSpace P.M)
    (hP : BoundedGeometry (I := I) P)
    (p : P.M) (u a b : E) (n : Nat) {U D : Real} (hD : 0 ≤ D) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    letI : IsManifold I 1 P.M :=
      IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : T2Space P.M := P.t2
    letI : T2Space (TangentBundle I P.M) := P.t2TangentBundle
    letI : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
      P.riemBundle (I := I)
    letI : (x : P.M) → InnerProductSpace Real (TangentSpace I x) :=
      P.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun x : P.M => TangentSpace I x) :=
      P.riemBundle_cont (I := I)
    letI : EMetricSpace P.M := P.emetricSpace (I := I)
    letI : CompleteSpace P.M :=
      MetricComplete.complete (I := I) P hcomplete
    letI : ConnectedSpace P.M := hconn
    let hEnorm : ∀ (x : P.M) (v : TangentSpace I x),
        ‖v‖ₑ = ENNReal.ofReal
          (Real.sqrt (P.metric.inner x v v)) := by
      intro x v
      with_unfolding_all
        exact
          Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := I) P.metric x v
    Real.sqrt (P.metric.inner p u u) ≤ U →
    Real.sqrt (P.metric.inner p a a) ≤ D →
    Real.sqrt (P.metric.inner p b b) ≤ D →
    |intrinsicMetricJet (I := I) P.metric hEnorm p u a b n 0| ≤
      2 ^ n * jacobiJetBound hP.C U D n ^ 2 := by
  let _ : TopologicalSpace P.M := P.topology
  let _ : ChartedSpace H P.M := P.charted
  let _ : IsManifold I ∞ P.M := P.smooth
  let _ : IsManifold I 1 P.M :=
    IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
  let _ : SigmaCompactSpace P.M := P.sigmaCompact
  let _ : T2Space P.M := P.t2
  let _ : T2Space (TangentBundle I P.M) := P.t2TangentBundle
  let _ : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
    P.riemBundle (I := I)
  let _ : (x : P.M) → InnerProductSpace Real (TangentSpace I x) :=
    P.riemInner (I := I)
  let _ : IsContinuousRiemannianBundle E
      (fun x : P.M => TangentSpace I x) :=
    P.riemBundle_cont (I := I)
  let _ : EMetricSpace P.M := P.emetricSpace (I := I)
  let _ : CompleteSpace P.M :=
    MetricComplete.complete (I := I) P hcomplete
  let _ : ConnectedSpace P.M := hconn
  let hEnorm : ∀ (x : P.M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal
        (Real.sqrt (P.metric.inner x v v)) := by
    intro x v
    with_unfolding_all
      exact
        Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := I) P.metric x v
  dsimp only
  intro hu ha hb
  have hjets :=
    intrinsic_jacobi_jets_le (I := I) P hcomplete hconn hP p u
      (R := 0) (U := U) (D := D) hD (by simpa using hu)
      n a b ha hb 0 (by simp)
  apply intrinsic_metric_jet_abs_le (I := I) P.metric hEnorm p u a b n 0
    (jacobiJetBound hP.C U D n) (jacobi_jet_bound_nonneg hP.C hD n)
  intro k hk
  simpa only [IntrinsicJacobiJetAtom.eval, intrinsicLaunchJet] using
    hjets.1 k hk 1 (by constructor <;> norm_num)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem intrinsic_frame_metric_iterated_fderiv_norm_le
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) P)
    (hconn : letI : TopologicalSpace P.M := P.topology; ConnectedSpace P.M)
    (hP : BoundedGeometry (I := I) P)
    (p : P.M) (z : E) (n : Nat) (U : Real)
    (hzU : ‖z‖ ≤ U) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    letI : IsManifold I 1 P.M :=
      IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : T2Space P.M := P.t2
    letI : T2Space (TangentBundle I P.M) := P.t2TangentBundle
    letI : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
      P.riemBundle (I := I)
    letI : (x : P.M) → InnerProductSpace Real (TangentSpace I x) :=
      P.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun x : P.M => TangentSpace I x) :=
      P.riemBundle_cont (I := I)
    letI : EMetricSpace P.M := P.emetricSpace (I := I)
    letI : CompleteSpace P.M :=
      MetricComplete.complete (I := I) P hcomplete
    letI : ConnectedSpace P.M := hconn
    let hEnorm : ∀ (x : P.M) (v : TangentSpace I x),
        ‖v‖ₑ = ENNReal.ofReal
          (Real.sqrt (P.metric.inner x v v)) := by
      intro x v
      with_unfolding_all
        exact
          Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := I) P.metric x v
    ContDiffAt Real ∞
        (intrinsicFrameMetric (I := I) P.metric hEnorm p) z →
      ‖iteratedFDeriv Real n
          (intrinsicFrameMetric (I := I) P.metric hEnorm p) z‖ ≤
        ContinuousMultilinearMap.polarConst n *
          (2 * (2 ^ n * jacobiJetBound hP.C U 1 n ^ 2)) := by
  let _ : TopologicalSpace P.M := P.topology
  let _ : ChartedSpace H P.M := P.charted
  let _ : IsManifold I ∞ P.M := P.smooth
  let _ : IsManifold I 1 P.M :=
    IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
  let _ : SigmaCompactSpace P.M := P.sigmaCompact
  let _ : T2Space P.M := P.t2
  let _ : T2Space (TangentBundle I P.M) := P.t2TangentBundle
  let _ : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
    P.riemBundle (I := I)
  let _ : (x : P.M) → InnerProductSpace Real (TangentSpace I x) :=
    P.riemInner (I := I)
  let _ : IsContinuousRiemannianBundle E
      (fun x : P.M => TangentSpace I x) :=
    P.riemBundle_cont (I := I)
  let _ : EMetricSpace P.M := P.emetricSpace (I := I)
  let _ : CompleteSpace P.M :=
    MetricComplete.complete (I := I) P hcomplete
  let _ : ConnectedSpace P.M := hconn
  let hEnorm : ∀ (x : P.M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal
        (Real.sqrt (P.metric.inner x v v)) := by
    intro x v
    with_unfolding_all
      exact
        Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := I) P.metric x v
  dsimp only
  intro hsmooth
  let A :=
    iteratedFDeriv Real n
      (intrinsicFrameMetric (I := I) P.metric hEnorm p) z
  let S : Real := 2 ^ n * jacobiJetBound hP.C U 1 n ^ 2
  have hS : 0 ≤ S := by
    exact mul_nonneg (by positivity) (sq_nonneg _)
  have htwoS : 0 ≤ 2 * S := mul_nonneg (by norm_num) hS
  have hAsymm : A.IsSymmetric := by
    intro σ
    exact iterFDeriv_perm hsmooth σ
  have hdiag :
      ∀ a : E, ‖a‖ ≤ 1 → ‖A (fun _ => a)‖ ≤ 2 * S := by
    intro a ha
    let B : E →L[Real] E →L[Real] Real := A (fun _ => a)
    have hBsymm : ∀ v w : E, B v w = B w v := by
      intro v w
      have hmetric :
          (fun y : E =>
              intrinsicFrameMetric (I := I) P.metric hEnorm p y v w) =
            fun y : E =>
              intrinsicFrameMetric (I := I) P.metric hEnorm p y w v := by
        funext y
        rw [intrinsicFrameMetric_apply, intrinsicFrameMetric_apply]
        exact P.metric.symm _ _ _
      calc
        B v w =
            iteratedFDeriv Real n
              (fun y : E =>
                intrinsicFrameMetric (I := I) P.metric hEnorm p y v w) z
              (fun _ => a) := by
          exact (iterFDeriv_apply₂ hsmooth n v w (fun _ => a)).symm
        _ = iteratedFDeriv Real n
              (fun y : E =>
                intrinsicFrameMetric (I := I) P.metric hEnorm p y w v) z
              (fun _ => a) := by rw [hmetric]
        _ = B w v :=
          iterFDeriv_apply₂ hsmooth n w v (fun _ => a)
    have hBdiag : ∀ b : E, ‖b‖ ≤ 1 → |B b b| ≤ S := by
      intro b hb
      have hzu :
          Real.sqrt
              (P.metric.inner p
                (normalFrame (I := I) P.metric p z)
                (normalFrame (I := I) P.metric p z)) ≤ U := by
        simpa only [normalFrame_sqrt] using hzU
      have hau :
          Real.sqrt
              (P.metric.inner p
                (normalFrame (I := I) P.metric p a)
                (normalFrame (I := I) P.metric p a)) ≤ 1 := by
        simpa only [normalFrame_sqrt] using ha
      have hbu :
          Real.sqrt
              (P.metric.inner p
                (normalFrame (I := I) P.metric p b)
                (normalFrame (I := I) P.metric p b)) ≤ 1 := by
        simpa only [normalFrame_sqrt] using hb
      have hjet :=
        intrinsic_metric_jet_le_of_bounded_geometry (I := I) P hcomplete hconn hP p
          (normalFrame (I := I) P.metric p z)
          (normalFrame (I := I) P.metric p a)
          (normalFrame (I := I) P.metric p b) n
          (U := U) (D := 1) (by norm_num) hzu hau hbu
      change
        |iteratedFDeriv Real n
            (intrinsicFrameMetric (I := I) P.metric hEnorm p) z
            (fun _ => a) b b| ≤ S
      rw [intrinsicMetric_diag_jet (I := I) P.metric hEnorm p z a b n
        hsmooth]
      exact hjet
    have hB :=
      ContinuousLinearMap.opNorm_le_diag2 B hBsymm hS hBdiag
    simpa only [B] using hB
  have hbound :=
    ContinuousMultilinearMap.opNorm_le_diag_unit
      hAsymm htwoS hdiag
  simpa only [A, S] using hbound

end CheegerGromovCompactness
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Metric/JetBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Metric/LocalJetBounds.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry
namespace CheegerGromovCompactness

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

open Geometry.Riemannian

open Geometry.Riemannian.CovariantDerivativeAlong
open Geometry.Riemannian.Exponential
open Geometry.Riemannian.NormalCoordinates
open Geometry.Riemannian.Variation

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E] [CompleteSpace E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

local instance ljbFormNormedAdd :
    NormedAddCommGroup (E →L[Real] E →L[Real] Real) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance ljbFormNormedSpace :
    NormedSpace Real (E →L[Real] E →L[Real] Real) :=
  ContinuousLinearMap.toNormedSpace

def HasLocalCurvDerivBound
    (X : PointedRiemannianManifold.{u, uE, uH} (I := I)) (p : X.M) (A : Real)
    (k : Nat) (C : Real) : Prop :=
  letI : TopologicalSpace X.M := X.topology
  letI : ChartedSpace H X.M := X.charted
  letI : IsManifold I ∞ X.M := X.smooth
  letI : SigmaCompactSpace X.M := X.sigmaCompact
  letI : T2Space X.M := X.t2
  ∀ x : X.M, riemannianEDistOf (I := I) X.metric p x ≤ ENNReal.ofReal A →
    curvDerivNorm (I := I) k X.metric x ≤ C

structure LocalBoundedGeometryOn
    (X : PointedRiemannianManifold.{u, uE, uH} (I := I)) (p : X.M) (A : Real) where
  C : Nat → Real
  nonneg : ∀ k : Nat, 0 ≤ C k
  bound : ∀ k : Nat, HasLocalCurvDerivBound (I := I) X p A k (C k)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
def LocalBoundedGeometryOn.ofBoundedGeometry
    (X : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hX : BoundedGeometry (I := I) X) (p : X.M) (A : Real) :
    LocalBoundedGeometryOn (I := I) X p A where
  C := hX.C
  nonneg := hX.nonneg
  bound k := by
    intro x _
    exact hX.bound k x

private theorem localSqrt_le_of_sq_le_mul {q A : Real}
    (hq : 0 <= q) (hA : 0 <= A) (h : q ^ 2 <= A * q) :
    q <= A := by
  rcases hq.eq_or_lt with hq0 | hqpos
  · rw [← hq0]
    exact hA
  · exact le_of_mul_le_mul_right (by simpa [pow_two] using h) hqpos

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] in
private theorem localInner_self_nonneg
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (g : SmoothRiemannianMetric I M)
    (x : M) (v : TangentSpace I x) :
    0 <= g.inner x v v := by
  rcases eq_or_ne v 0 with hv | hv
  · rw [hv]
    simp
  · exact le_of_lt (g.pos x v hv)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem HasCurvDerivBound.apply_le_local
    (X : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (p : X.M) {k : Nat} {C A : Real}
    (hX : HasLocalCurvDerivBound (I := I) X p A k C) :
    letI : TopologicalSpace X.M := X.topology
    letI : ChartedSpace H X.M := X.charted
    letI : IsManifold I ∞ X.M := X.smooth
    letI : SigmaCompactSpace X.M := X.sigmaCompact
    letI : T2Space X.M := X.t2
    ∀ (x : X.M)
      (_ : riemannianEDistOf (I := I) X.metric p x ≤ ENNReal.ofReal A)
      (v : Fin (k + 4) -> TangentSpace I x),
      |curvCovDeriv (I := I) (M := X.M) X.metric k x v| <=
        C * ∏ a : Fin (k + 4),
          Real.sqrt (X.metric.inner x (v a) (v a)) := by
  let : TopologicalSpace X.M := X.topology
  let : ChartedSpace H X.M := X.charted
  let : IsManifold I ∞ X.M := X.smooth
  let : SigmaCompactSpace X.M := X.sigmaCompact
  let : T2Space X.M := X.t2
  intro x hx v
  calc
    |curvCovDeriv (I := I) (M := X.M) X.metric k x v| <=
        curvDerivNorm (I := I) (M := X.M) k X.metric x *
          ∏ a : Fin (k + 4),
            Real.sqrt (X.metric.inner x (v a) (v a)) :=
      curv_apply_le (I := I) X.metric k x v
    _ <= C * ∏ a : Fin (k + 4),
          Real.sqrt (X.metric.inner x (v a) (v a)) :=
      mul_le_mul_of_nonneg_right (hX x hx)
        (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)

omit [NeZero (Module.finrank ℝ E)] in
theorem HasCurvDerivBound.riemann_op_le_local
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (p : P.M) {C A : Real}
    (hP : HasLocalCurvDerivBound (I := I) P p A 0 C) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : T2Space P.M := P.t2
    ∀ (x : P.M)
      (_ : riemannianEDistOf (I := I) P.metric p x ≤ ENNReal.ofReal A)
      (X Y Z : TangentSpace I x),
      let R :=
        DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita
            (I := I) P.metric) x X Y Z
      Real.sqrt (P.metric.inner x R R) <=
        C * Real.sqrt (P.metric.inner x X X) *
          Real.sqrt (P.metric.inner x Y Y) *
          Real.sqrt (P.metric.inner x Z Z) := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let : T2Space P.M := P.t2
  intro x hx X Y Z
  let R :=
    DifferentialGeometry.Geometry.Curvature.riemannOp
      (DifferentialGeometry.Geometry.Connection.LeviCivita
        (I := I) P.metric) x X Y Z
  let q := Real.sqrt (P.metric.inner x R R)
  let A' :=
    C * Real.sqrt (P.metric.inner x X X) *
      Real.sqrt (P.metric.inner x Y Y) *
      Real.sqrt (P.metric.inner x Z Z)
  have hC : 0 <= C := by
    exact (Real.sqrt_nonneg
      (curvDerivNormSq (I := I) (M := P.M) 0 P.metric x)).trans (hP x hx)
  have hA : 0 <= A' := by
    dsimp [A']
    positivity
  have hRR : 0 <= P.metric.inner x R R :=
    localInner_self_nonneg (I := I) P.metric x R
  have hbound := HasCurvDerivBound.apply_le_local (I := I) P p hP x hx
    (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) X Y Z R)
  rw [curvZero_apply] at hbound
  have hprod :
      (∏ a : Fin 4,
          Real.sqrt (P.metric.inner x
            (DifferentialGeometry.Geometry.Curvature.vec4
              (I := I) X Y Z R a)
            (DifferentialGeometry.Geometry.Curvature.vec4
              (I := I) X Y Z R a))) =
        Real.sqrt (P.metric.inner x X X) *
          Real.sqrt (P.metric.inner x Y Y) *
          Real.sqrt (P.metric.inner x Z Z) * q := by
    simp [DifferentialGeometry.Geometry.Curvature.vec4,
      Fin.prod_univ_succ, q, mul_assoc]
  rw [hprod, abs_of_nonneg hRR] at hbound
  have hquad : q ^ 2 <= A' * q := by
    rw [show q ^ 2 = P.metric.inner x R R from by
      exact Real.sq_sqrt hRR]
    simpa [A', mul_assoc] using hbound
  exact localSqrt_le_of_sq_le_mul (Real.sqrt_nonneg _) hA hquad

omit [CompleteSpace E] in
theorem intrinsicGeodesic_riemannianEDistOf_le
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) P)
    (hconn : letI : TopologicalSpace P.M := P.topology; ConnectedSpace P.M) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : T2Space P.M := P.t2
    letI : T2Space (TangentBundle I P.M) := P.t2TangentBundle
    letI : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
      P.riemBundle (I := I)
    letI : (x : P.M) -> InnerProductSpace Real (TangentSpace I x) :=
      P.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun x : P.M => TangentSpace I x) :=
      P.riemBundle_cont (I := I)
    letI : EMetricSpace P.M := P.emetricSpace (I := I)
    letI : CompleteSpace P.M :=
      MetricComplete.complete (I := I) P hcomplete
    letI : ConnectedSpace P.M := hconn
    ∀ (hEnorm : Geometry.Riemannian.IsMetricNorm (I := I) (M := P.M) P.metric)
      (p : P.M) (v : TangentSpace I p) {U t : Real},
      Real.sqrt (P.metric.inner p v v) <= U -> 0 <= t -> t <= 1 ->
      riemannianEDistOf (I := I) P.metric p
        (intrinsicGeodesic (I := I) P.metric hEnorm p v t) <= ENNReal.ofReal U := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let : T2Space P.M := P.t2
  let : T2Space (TangentBundle I P.M) := P.t2TangentBundle
  let : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
    P.riemBundle (I := I)
  let : (x : P.M) -> InnerProductSpace Real (TangentSpace I x) :=
    P.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun x : P.M => TangentSpace I x) :=
    P.riemBundle_cont (I := I)
  let : EMetricSpace P.M := P.emetricSpace (I := I)
  let : CompleteSpace P.M := MetricComplete.complete (I := I) P hcomplete
  let : ConnectedSpace P.M := hconn
  intro hEnorm p v U t hspeed ht0 ht1
  have hU0 : 0 <= U := (Real.sqrt_nonneg _).trans hspeed
  have hle : Real.sqrt (P.metric.inner p v v) * t <= U := by
    calc Real.sqrt (P.metric.inner p v v) * t <= U * 1 :=
          mul_le_mul hspeed ht1 ht0 hU0
      _ = U := by ring
  have hgeo : riemannianEDist I p
      (intrinsicGeodesic (I := I) P.metric hEnorm p v t) <= ENNReal.ofReal U := by
    have h := intrinsicGeodesic_riemannianEDist_le (I := I) P.metric hEnorm p v
      (s := 0) (t := t) ht0
    rw [intrinsicGeodesic_zero (I := I) P.metric hEnorm p v, sub_zero] at h
    exact h.trans (ENNReal.ofReal_le_ofReal hle)
  rw [riemannianEDistOf_eq_riemannianEDist (I := I) P.metric hEnorm]
  exact hgeo

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem HasCurvDerivBound.curv_op_n_le_local
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (p : P.M) {k : Nat} {C A : Real}
    (hP : HasLocalCurvDerivBound (I := I) P p A k C) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : T2Space P.M := P.t2
    ∀ (x : P.M)
      (_ : riemannianEDistOf (I := I) P.metric p x ≤ ENNReal.ofReal A)
      (v : Fin (k + 3) -> TangentSpace I x),
      let R := curvOpN (I := I) P.metric k x v
      Real.sqrt (P.metric.inner x R R) <=
        C * ∏ a : Fin (k + 3),
          Real.sqrt (P.metric.inner x (v a) (v a)) := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let : T2Space P.M := P.t2
  intro x hx v
  let R := curvOpN (I := I) P.metric k x v
  let q := Real.sqrt (P.metric.inner x R R)
  let A' :=
    C * ∏ a : Fin (k + 3),
      Real.sqrt (P.metric.inner x (v a) (v a))
  have hC : 0 <= C := by
    exact (Real.sqrt_nonneg
      (curvDerivNormSq (I := I) (M := P.M) k P.metric x)).trans (hP x hx)
  have hA : 0 <= A' := by
    dsimp only [A']
    exact mul_nonneg hC (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
  have hRR : 0 <= P.metric.inner x R R :=
    localInner_self_nonneg (I := I) P.metric x R
  have hbound := HasCurvDerivBound.apply_le_local (I := I) P p hP x hx
    (Fin.snoc v R)
  rw [← curvOpN_inner (I := I) P.metric k x v R] at hbound
  have hprod :
      (∏ a : Fin (k + 4),
          Real.sqrt (P.metric.inner x
            ((Fin.snoc v R : Fin (k + 4) -> TangentSpace I x) a)
            ((Fin.snoc v R : Fin (k + 4) -> TangentSpace I x) a))) =
        (∏ a : Fin (k + 3),
          Real.sqrt (P.metric.inner x (v a) (v a))) * q := by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, q]
  rw [hprod, abs_of_nonneg hRR] at hbound
  have hquad : q ^ 2 <= A' * q := by
    rw [show q ^ 2 = P.metric.inner x R R from Real.sq_sqrt hRR]
    simpa only [A', mul_assoc] using hbound
  exact localSqrt_le_of_sq_le_mul (Real.sqrt_nonneg _) hA hquad

omit [NeZero (Module.finrank ℝ E)] in
theorem HasCurvDerivBound.curvature_along_le_local
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (p : P.M) {C A : Real}
    (hP : HasLocalCurvDerivBound (I := I) P p A 0 C) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : T2Space P.M := P.t2
    ∀ (γ : Real -> P.M)
      (X Y Z : ∀ s, TangentSpace I (γ s)) (t : Real)
      (_ : riemannianEDistOf (I := I) P.metric p (γ t) ≤ ENNReal.ofReal A),
      let R :=
        Geometry.Riemannian.Variation.curvAlong (I := I)
          P.metric γ X Y Z t
      Real.sqrt (P.metric.inner (γ t) R R) <=
        C * Real.sqrt (P.metric.inner (γ t) (X t) (X t)) *
          Real.sqrt (P.metric.inner (γ t) (Y t) (Y t)) *
          Real.sqrt (P.metric.inner (γ t) (Z t) (Z t)) := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let : T2Space P.M := P.t2
  intro γ X Y Z t ht
  simpa only [Geometry.Riemannian.Variation.curvAlong] using
    (HasCurvDerivBound.riemann_op_le_local (I := I) P p hP
      (γ t) ht (X t) (Y t) (Z t))


omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem localLaunchSpeed_le
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (p : P.M) (u a : E) {r R U D : Real} :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    Real.sqrt (P.metric.inner p a a) <= D ->
    |r| <= R ->
    0 <= D ->
    Real.sqrt (P.metric.inner p u u) + R * D <= U ->
    Real.sqrt
        (P.metric.inner p (u + r • a) (u + r • a)) <= U := by
  let _ : TopologicalSpace P.M := P.topology
  let _ : ChartedSpace H P.M := P.charted
  let _ : IsManifold I ∞ P.M := P.smooth
  intro ha hr hD hu
  have hR : 0 <= R := (abs_nonneg r).trans hr
  calc
    Real.sqrt
        (P.metric.inner p (u + r • a) (u + r • a)) <=
      Real.sqrt (P.metric.inner p u u) +
        Real.sqrt (P.metric.inner p (r • a) (r • a)) :=
      Geometry.Riemannian.sqrt_inner_add_le (I := I) P.metric p u (r • a)
    _ = Real.sqrt (P.metric.inner p u u) +
        |r| * Real.sqrt (P.metric.inner p a a) := by
      congr 1
      exact Geometry.Riemannian.sqrt_inner_smul
        (I := I) P.metric p r (show TangentSpace I p from a)
    _ <= Real.sqrt (P.metric.inner p u u) + R * D := by
      gcongr
    _ <= U := hu

section

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable [RiemannianBundle fun x : M => TangentSpace I x]

omit [CompleteSpace E] in
theorem CurvatureJetTerm.eval_le_at_local
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E)
    (C : Nat -> Real) (hC : forall k, 0 <= C k)
    (B : IntrinsicJacobiJetAtom -> Real) (P : IntrinsicJacobiJetAtom -> Prop)
    {A : Real}
    (hcurv : forall (k : Nat) (x : M)
      (v : Fin (k + 3) -> TangentSpace I x),
      riemannianEDistOf (I := I) g p x <= ENNReal.ofReal A ->
      Real.sqrt
          (g.inner x (curvOpN (I := I) g k x v)
            (curvOpN (I := I) g k x v)) <=
        C k * ∏ i, Real.sqrt (g.inner x (v i) (v i)))
    (q : Real × Real)
    (hq : riemannianEDistOf (I := I) g p
        (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2)) <=
      ENNReal.ofReal A)
    (hatom : forall (atom : IntrinsicJacobiJetAtom), P atom ->
        Real.sqrt
            (g.inner
              (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2))
              (atom.eval (I := I) g hEnorm p u a b q)
              (atom.eval (I := I) g hEnorm p u a b q)) <=
          B atom) :
    forall term : CurvatureJetTerm, term.allAtoms P ->
        Real.sqrt
            (g.inner
              (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2))
              (term.eval (I := I) g hEnorm p u a b q)
              (term.eval (I := I) g hEnorm p u a b q)) <=
          term.majorant C B := by
  intro term
  induction term with
  | zero =>
      intro hterm
      simp only [CurvatureJetTerm.eval, CurvatureJetTerm.majorant, map_zero,
        Real.sqrt_zero]
      exact le_rfl
  | atom atom =>
      intro hterm
      exact hatom atom hterm
  | add y z ihy ihz =>
      intro hterm
      let x :=
        intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2)
      calc
        Real.sqrt
            (g.inner x
              ((y + z).eval (I := I) g hEnorm p u a b q)
              ((y + z).eval (I := I) g hEnorm p u a b q)) <=
            Real.sqrt
                (g.inner x
                  (y.eval (I := I) g hEnorm p u a b q)
                  (y.eval (I := I) g hEnorm p u a b q)) +
              Real.sqrt
                (g.inner x
                  (z.eval (I := I) g hEnorm p u a b q)
                  (z.eval (I := I) g hEnorm p u a b q)) := by
          simpa only [CurvatureJetTerm.eval] using
            Geometry.Riemannian.sqrt_inner_add_le (I := I) g x
              (y.eval (I := I) g hEnorm p u a b q)
              (z.eval (I := I) g hEnorm p u a b q)
        _ <= y.majorant C B + z.majorant C B :=
          add_le_add (ihy hterm.1) (ihz hterm.2)
        _ = (y + z).majorant C B := rfl
  | scale c y ih =>
      intro hterm
      let x :=
        intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2)
      calc
        Real.sqrt
            (g.inner x
              ((c • y).eval (I := I) g hEnorm p u a b q)
              ((c • y).eval (I := I) g hEnorm p u a b q)) =
            |c| * Real.sqrt
              (g.inner x
                (y.eval (I := I) g hEnorm p u a b q)
                (y.eval (I := I) g hEnorm p u a b q)) := by
          rw [CurvatureJetTerm.eval.eq_def]
          exact Geometry.Riemannian.sqrt_inner_smul (I := I) g x c
            (y.eval (I := I) g hEnorm p u a b q)
        _ <= |c| * y.majorant C B :=
          mul_le_mul_of_nonneg_left (ih hterm) (abs_nonneg c)
        _ = (c • y).majorant C B := rfl
  | curv k slots ih =>
      intro hterm
      let x :=
        intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2)
      have hprod :
          (∏ i : Fin (k + 3),
              Real.sqrt
                (g.inner x
                  ((slots i).eval (I := I) g hEnorm p u a b q)
                  ((slots i).eval (I := I) g hEnorm p u a b q))) <=
            ∏ i : Fin (k + 3), (slots i).majorant C B := by
        apply Finset.prod_le_prod₀
        · intro i hi
          exact Real.sqrt_nonneg _
        · intro i hi
          exact ih i (hterm i)
      calc
        Real.sqrt
            (g.inner x
              ((CurvatureJetTerm.curv k slots).eval
                (I := I) g hEnorm p u a b q)
              ((CurvatureJetTerm.curv k slots).eval
                (I := I) g hEnorm p u a b q)) <=
            C k * ∏ i : Fin (k + 3),
              Real.sqrt
                (g.inner x
                  ((slots i).eval (I := I) g hEnorm p u a b q)
                  ((slots i).eval (I := I) g hEnorm p u a b q)) := by
          simpa only [CurvatureJetTerm.eval] using
            hcurv k x
              (fun i => (slots i).eval (I := I) g hEnorm p u a b q) hq
        _ <= C k * ∏ i : Fin (k + 3), (slots i).majorant C B :=
          mul_le_mul_of_nonneg_left hprod (hC k)
        _ = (CurvatureJetTerm.curv k slots).majorant C B := rfl
end

theorem intrinsic_jacobi_jet_pair_le_of_local
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) P)
    (hconn : letI : TopologicalSpace P.M := P.topology; ConnectedSpace P.M)
    (p : P.M) {C0 U eps delta A : Real} (hC0 : 0 <= C0) (hAU : U <= A)
    (h0 : HasLocalCurvDerivBound (I := I) P p A 0 C0)
    (u a b : E) (n : Nat) (r : Real) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    letI : IsManifold I 1 P.M :=
      IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : T2Space P.M := P.t2
    letI : T2Space (TangentBundle I P.M) := P.t2TangentBundle
    letI : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
      P.riemBundle (I := I)
    letI : (x : P.M) -> InnerProductSpace Real (TangentSpace I x) :=
      P.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun x : P.M => TangentSpace I x) :=
      P.riemBundle_cont (I := I)
    letI : EMetricSpace P.M := P.emetricSpace (I := I)
    letI : CompleteSpace P.M :=
      MetricComplete.complete (I := I) P hcomplete
    letI : ConnectedSpace P.M := hconn
    let hEnorm : Geometry.Riemannian.IsMetricNorm
        (I := I) (M := P.M) P.metric := by
      intro x v
      with_unfolding_all
        exact
          Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := I) P.metric x v
    let f : Real -> Real -> P.M := fun s t =>
      intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((s, 0), t)
    let W : forall s t : Real, TangentSpace I (f s t) := fun s t =>
      intrinsicLaunchJet (I := I) P.metric hEnorm p u a b n (s, t)
    let DW : forall t : Real, TangentSpace I (f r t) := fun t =>
      Geometry.Riemannian.Variation.covSnd (I := I) P.metric f W r t
    0 <= U ->
    Real.sqrt
        (P.metric.inner p (u + r • a) (u + r • a)) <= U ->
    0 <= eps ->
    (forall t, t ∈ Ico (0 : Real) 1 ->
      Real.sqrt
          (P.metric.inner (f r t)
            (intrinsicJetResidual (I := I) P.metric hEnorm p u a b n (r, t))
            (intrinsicJetResidual (I := I) P.metric hEnorm p u a b n (r, t))) <=
        eps) ->
    Real.sqrt (P.metric.inner (f r 0) (W r 0) (W r 0)) <= delta ->
    Real.sqrt (P.metric.inner (f r 0) (DW 0) (DW 0)) <= delta ->
    (forall t, t ∈ Icc (0 : Real) 1 ->
      Real.sqrt (P.metric.inner (f r t) (W r t) (W r t)) <=
        gronwallBound delta (max (C0 * U ^ 2) 1) eps t) ∧
    (forall t, t ∈ Icc (0 : Real) 1 ->
      Real.sqrt (P.metric.inner (f r t) (DW t) (DW t)) <=
        gronwallBound delta (max (C0 * U ^ 2) 1) eps t) := by
  let _ := hconn
  let _ : TopologicalSpace P.M := P.topology
  let _ : ChartedSpace H P.M := P.charted
  let _ : IsManifold I ∞ P.M := P.smooth
  let _ : IsManifold I 1 P.M :=
    IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
  let _ : SigmaCompactSpace P.M := P.sigmaCompact
  let _ : T2Space P.M := P.t2
  let _ : T2Space (TangentBundle I P.M) := P.t2TangentBundle
  let _ : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
    P.riemBundle (I := I)
  let _ : (x : P.M) -> InnerProductSpace Real (TangentSpace I x) :=
    P.riemInner (I := I)
  let _ : IsContinuousRiemannianBundle E
      (fun x : P.M => TangentSpace I x) :=
    P.riemBundle_cont (I := I)
  let _ : EMetricSpace P.M := P.emetricSpace (I := I)
  let _ : CompleteSpace P.M :=
    MetricComplete.complete (I := I) P hcomplete
  let _ : ConnectedSpace P.M := hconn
  let hEnorm : Geometry.Riemannian.IsMetricNorm
      (I := I) (M := P.M) P.metric := by
    intro x v
    with_unfolding_all
      exact
        Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := I) P.metric x v
  let f : Real -> Real -> P.M := fun s t =>
    intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((s, 0), t)
  let W : forall s t : Real, TangentSpace I (f s t) := fun s t =>
    intrinsicLaunchJet (I := I) P.metric hEnorm p u a b n (s, t)
  let DW : forall t : Real, TangentSpace I (f r t) := fun t =>
    Geometry.Riemannian.Variation.covSnd (I := I) P.metric f W r t
  dsimp only
  intro hU hspeed heps hres hW0 hDW0
  change Real.sqrt (P.metric.inner (f r 0) (W r 0) (W r 0)) <= delta at hW0
  change Real.sqrt (P.metric.inner (f r 0) (DW 0) (DW 0)) <= delta at hDW0
  let u0 : TangentSpace I p :=
    show TangentSpace I p from u + r • a + (0 : Real) • b
  let K := C0 * U ^ 2
  have hK : 0 <= K := mul_nonneg hC0 (sq_nonneg U)
  have hWjoint :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M -> Type _))
            (f q.1 q.2) (W q.1 q.2) : TangentBundle I P.M)) := by
    simpa only [f, W] using
      intrinsicLaunchJet_smooth (I := I) P.metric hEnorm p u a b n
  have hDWjoint :
      ContMDiff
        ((modelWithCornersSelf Real Real).prod
          (modelWithCornersSelf Real Real))
        I.tangent ∞
        (fun q : Real × Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M -> Type _))
            (f q.1 q.2)
            (Geometry.Riemannian.Variation.covSnd
              (I := I) P.metric f W q.1 q.2) : TangentBundle I P.M)) := by
    exact Geometry.Riemannian.Variation.cov_snd_smooth
      (I := I) P.metric f W hWjoint
  let Q := (modelWithCornersSelf Real Real).prod
    (modelWithCornersSelf Real Real)
  have hr :
      ContMDiff (modelWithCornersSelf Real Real) Q ∞
        (fun t : Real => (r, t)) :=
    contMDiff_const.prodMk contMDiff_id
  have hWslice :
      ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
        (fun t : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M -> Type _))
            (f r t) (W r t) : TangentBundle I P.M)) := by
    exact hWjoint.comp hr
  have hDWslice :
      ContMDiff (modelWithCornersSelf Real Real) I.tangent ∞
        (fun t : Real =>
          (TotalSpace.mk' E (E := (TangentSpace I : P.M -> Type _))
            (f r t) (DW t) : TangentBundle I P.M)) := by
    dsimp only [DW]
    exact hDWjoint.comp hr
  have hODE : forall t, t ∈ Ico (0 : Real) 1 ->
      Real.sqrt
          (P.metric.inner (f r t)
            (Geometry.Riemannian.Variation.covSnd2
              (I := I) P.metric f W r t)
            (Geometry.Riemannian.Variation.covSnd2
              (I := I) P.metric f W r t)) <=
        K * Real.sqrt (P.metric.inner (f r t) (W r t) (W r t)) +
          eps := by
    intro t ht
    let T := Geometry.Riemannian.Variation.varSnd (I := I) f r t
    let R := Geometry.Riemannian.Variation.jacobianCurv
      (I := I) P.metric f W r t
    let L : TangentSpace I (f r t) -> Real := fun z =>
      Real.sqrt (P.metric.inner (f r t) z z)
    have hspeedSq :
        P.metric.inner (f r t) T T = P.metric.inner p u0 u0 := by
      have hspeedEq :=
        intrinsicGeodesic_speedSq_eq
          (I := I) P.metric hEnorm p u0 t
      dsimp only [T, f, u0, intrinsicLaunch3,
        Geometry.Riemannian.Variation.varSnd, curveVelocity]
      apply eq_of_heq
      exact heq_of_eq hspeedEq
    have hLT : L T <= U := by
      dsimp only [L]
      rw [hspeedSq]
      simpa only [u0, zero_smul, add_zero] using hspeed
    have hrt : (0 : Real) <= t := ht.1
    have ht1 : t <= 1 := ht.2.le
    have hspeed_u0 : Real.sqrt (P.metric.inner p u0 u0) <= U := by
      simpa only [u0, zero_smul, add_zero] using hspeed
    have hdist : riemannianEDist I p (f r t) <= ENNReal.ofReal A := by
      have hgeo := intrinsicGeodesic_riemannianEDist_le (I := I) P.metric hEnorm p u0
        (s := 0) (t := t) hrt
      have hzero : intrinsicGeodesic (I := I) P.metric hEnorm p u0 0 = p :=
        intrinsicGeodesic_zero (I := I) P.metric hEnorm p u0
      rw [hzero, sub_zero] at hgeo
      have hft : f r t = intrinsicGeodesic (I := I) P.metric hEnorm p u0 t := by
        simp only [f, u0, intrinsicLaunch3]
      rw [hft]
      refine hgeo.trans ?_
      apply ENNReal.ofReal_le_ofReal
      have hU0 : 0 <= U := (Real.sqrt_nonneg _).trans hspeed_u0
      calc Real.sqrt (P.metric.inner p u0 u0) * t
          <= U * 1 := mul_le_mul hspeed_u0 ht1 hrt hU0
        _ = U := by ring
        _ <= A := hAU
    have hfball : riemannianEDistOf (I := I) P.metric p (f r t) <= ENNReal.ofReal A := by
      rw [riemannianEDistOf_eq_riemannianEDist (I := I) P.metric hEnorm]
      exact hdist
    have hRraw :=
      HasCurvDerivBound.curvature_along_le_local (I := I) P p h0
        (fun v : Real => f r v) (fun v : Real => W r v)
        (fun v : Real =>
          Geometry.Riemannian.Variation.varSnd (I := I) f r v)
        (fun v : Real =>
          Geometry.Riemannian.Variation.varSnd (I := I) f r v) t hfball
    have hR : L R <= K * L (W r t) := by
      have hmain :
          L R <= C0 * L (W r t) * L T * L T := by
        simpa only [L, R, T,
          Geometry.Riemannian.Variation.jacobianCurv,
          Geometry.Riemannian.Variation.curvAlong] using hRraw
      calc
        L R <= C0 * L (W r t) * L T * L T := hmain
        _ <= C0 * L (W r t) * U * U := by
          gcongr
        _ = K * L (W r t) := by
          dsimp only [K]
          ring
    have hresEq :
        Geometry.Riemannian.Variation.covSnd2
              (I := I) P.metric f W r t + R =
          intrinsicJetResidual (I := I) P.metric hEnorm p u a b n (r, t) := by
      rfl
    have hD2 :
        Geometry.Riemannian.Variation.covSnd2
            (I := I) P.metric f W r t =
          intrinsicJetResidual (I := I) P.metric hEnorm p u a b n (r, t) - R :=
      eq_sub_of_add_eq hresEq
    change L
        (Geometry.Riemannian.Variation.covSnd2
          (I := I) P.metric f W r t) <=
      K * L (W r t) + eps
    rw [hD2, sub_eq_add_neg]
    calc
      L
          (intrinsicJetResidual (I := I) P.metric hEnorm p u a b n (r, t) +
            -R) <=
          L (intrinsicJetResidual (I := I) P.metric hEnorm p u a b n (r, t)) +
            L (-R) := by
        exact Geometry.Riemannian.sqrt_inner_add_le
          (I := I) P.metric (f r t)
          (intrinsicJetResidual (I := I) P.metric hEnorm p u a b n (r, t)) (-R)
      _ = L (intrinsicJetResidual
            (I := I) P.metric hEnorm p u a b n (r, t)) + L R := by
        congr 1
        simpa only [L, neg_one_smul, abs_neg, abs_one, one_mul] using
          (Geometry.Riemannian.sqrt_inner_smul
            (I := I) P.metric (f r t) (-1 : Real) R)
      _ <= eps + K * L (W r t) := add_le_add (hres t ht) hR
      _ = K * L (W r t) + eps := add_comm _ _
  have hfr : f r = intrinsicGeodesic (I := I) P.metric hEnorm p u0 := by
    funext v
    simp only [f, u0, intrinsicLaunch3]
  rw [hfr] at hW0
  dsimp only [DW, Geometry.Riemannian.Variation.covSnd] at hDW0
  rw [hfr] at hDW0
  have hbounds :=
    Geometry.Riemannian.VolumeComparison.intrinsicForce_pair
      (I := I) P.metric hEnorm p u0 (fun t => W r t)
      hK heps (by norm_num : (0 : Real) < 1)
      (by simpa only [u0, f, intrinsicLaunch3] using hWslice)
      (by simpa only [u0, f, DW, W, intrinsicLaunch3,
        Geometry.Riemannian.Variation.covSnd] using hDWslice)
      (by
        have h := hODE
        simp only [Geometry.Riemannian.Variation.covSnd,
          Geometry.Riemannian.Variation.covSnd2] at h ⊢
        rw [hfr] at h
        exact h)
      hW0 hDW0
  change
    (∀ t ∈ Icc (0 : Real) 1,
      Real.sqrt
          (P.metric.inner
            (intrinsicGeodesic (I := I) P.metric hEnorm p u0 t)
            (W r t) (W r t)) <=
        gronwallBound delta (max K 1) eps t) ∧
      ∀ t ∈ Icc (0 : Real) 1,
        Real.sqrt
            (P.metric.inner
              (intrinsicGeodesic (I := I) P.metric hEnorm p u0 t)
              (covDerivAlong (I := I) P.metric
                (intrinsicGeodesic (I := I) P.metric hEnorm p u0)
                (fun s => W r s) t)
              (covDerivAlong (I := I) P.metric
                (intrinsicGeodesic (I := I) P.metric hEnorm p u0)
                (fun s => W r s) t)) <=
          gronwallBound delta (max K 1) eps t
  exact hbounds
theorem intrinsic_jacobi_jets_le_local
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) P)
    (hconn : letI : TopologicalSpace P.M := P.topology; ConnectedSpace P.M)
    (p : P.M) {R U D A : Real} (hD : 0 <= D) (hAU : U <= A)
    (hbnd : LocalBoundedGeometryOn (I := I) P p A)
    (u : E) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    letI : IsManifold I 1 P.M :=
      IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : T2Space P.M := P.t2
    letI : T2Space (TangentBundle I P.M) := P.t2TangentBundle
    letI : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
      P.riemBundle (I := I)
    letI : (x : P.M) -> InnerProductSpace Real (TangentSpace I x) :=
      P.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun x : P.M => TangentSpace I x) :=
      P.riemBundle_cont (I := I)
    letI : EMetricSpace P.M := P.emetricSpace (I := I)
    letI : CompleteSpace P.M :=
      MetricComplete.complete (I := I) P hcomplete
    letI : ConnectedSpace P.M := hconn
    let hEnorm : Geometry.Riemannian.IsMetricNorm
        (I := I) (M := P.M) P.metric := by
      intro x v
      with_unfolding_all
        exact
          Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := I) P.metric x v
    let leafNorm : E -> E -> IntrinsicJacobiJetAtom -> Real -> Real -> Real :=
      fun a b atom r t =>
        Real.sqrt
          (P.metric.inner
            (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
            (atom.eval (I := I) P.metric hEnorm p u a b (r, t))
            (atom.eval (I := I) P.metric hEnorm p u a b (r, t)))
    Real.sqrt (P.metric.inner p u u) + R * D <= U ->
    forall n (a b : E),
      Real.sqrt (P.metric.inner p a a) <= D ->
      Real.sqrt (P.metric.inner p b b) <= D ->
      forall r, |r| <= R ->
        (forall k, k <= n ->
          forall t, t ∈ Icc (0 : Real) 1 ->
            leafNorm a b (.bJet k) r t <= jacobiJetBound hbnd.C U D n) ∧
        (forall k, k <= n ->
          forall t, t ∈ Icc (0 : Real) 1 ->
            leafNorm a b (.bTime k) r t <= jacobiJetBound hbnd.C U D n) := by
  let _ : TopologicalSpace P.M := P.topology
  let _ : ChartedSpace H P.M := P.charted
  let _ : IsManifold I ∞ P.M := P.smooth
  let _ : IsManifold I 1 P.M :=
    IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
  let _ : SigmaCompactSpace P.M := P.sigmaCompact
  let _ : T2Space P.M := P.t2
  let _ : T2Space (TangentBundle I P.M) := P.t2TangentBundle
  let _ : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
    P.riemBundle (I := I)
  let _ : (x : P.M) -> InnerProductSpace Real (TangentSpace I x) :=
    P.riemInner (I := I)
  let _ : IsContinuousRiemannianBundle E
      (fun x : P.M => TangentSpace I x) :=
    P.riemBundle_cont (I := I)
  let _ : EMetricSpace P.M := P.emetricSpace (I := I)
  let _ : CompleteSpace P.M :=
    MetricComplete.complete (I := I) P hcomplete
  let _ : ConnectedSpace P.M := hconn
  let hEnorm : Geometry.Riemannian.IsMetricNorm
      (I := I) (M := P.M) P.metric := by
    intro x v
    with_unfolding_all
      exact
        Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := I) P.metric x v
  dsimp only
  intro hu n
  induction n with
  | zero =>
      intro a b ha hb r hr
      have hU : 0 <= U := by
        have hR : 0 <= R := (abs_nonneg r).trans hr
        exact
          (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hR hD)).trans hu
      have hspeed :
          Real.sqrt
              (P.metric.inner p (u + r • a) (u + r • a)) <= U :=
        localLaunchSpeed_le (I := I) P p u a ha hr hD hu
      have hpair :=
        intrinsic_jacobi_jet_pair_le_of_local (I := I) P hcomplete hconn p
          (C0 := hbnd.C 0) (U := U) (eps := 0) (delta := D) (A := A)
          (hbnd.nonneg 0) hAU (hbnd.bound 0) u a b 0 r
          hU hspeed (by norm_num)
          (by
            intro t ht
            change Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                (intrinsicJetResidual
                  (I := I) P.metric hEnorm p u a b 0 (r, t))
                (intrinsicJetResidual
                  (I := I) P.metric hEnorm p u a b 0 (r, t))) <= 0
            rw [intrinsicJetResidual_zero (I := I) P.metric hEnorm p u a b r t]
            simpa only [map_zero, Real.sqrt_zero] using
              (le_refl (0 : Real)))
          (by
            change Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), 0))
                ((IntrinsicJacobiJetAtom.bJet 0).eval
                  (I := I) P.metric hEnorm p u a b (r, 0))
                ((IntrinsicJacobiJetAtom.bJet 0).eval
                  (I := I) P.metric hEnorm p u a b (r, 0))) <= D
            rw [IntrinsicJacobiJetAtom.b_jet_time_zero]
            simpa only [map_zero, Real.sqrt_zero] using hD)
          (by
            change Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), 0))
                ((IntrinsicJacobiJetAtom.bTime 0).eval
                  (I := I) P.metric hEnorm p u a b (r, 0))
                ((IntrinsicJacobiJetAtom.bTime 0).eval
                  (I := I) P.metric hEnorm p u a b (r, 0))) <= D
            rw [IntrinsicJacobiJetAtom.b_time_zero]
            let u0 : TangentSpace I p :=
              show TangentSpace I p from u + r • a + (0 : Real) • b
            change Real.sqrt
              (P.metric.inner
                (intrinsicGeodesic (I := I) P.metric hEnorm p u0 0) b b) <= D
            rw [intrinsicGeodesic_zero
              (I := I) P.metric hEnorm p u0]
            exact hb)
      have hrate : 0 <= jacobiJetGrowthRate hbnd.C U := (jacobi_jet_growth_rate_pos hbnd.C U).le
      constructor
      · intro k hk
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
        subst k
        intro t ht
        calc
          Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                ((IntrinsicJacobiJetAtom.bJet 0).eval
                  (I := I) P.metric hEnorm p u a b (r, t))
                ((IntrinsicJacobiJetAtom.bJet 0).eval
                  (I := I) P.metric hEnorm p u a b (r, t))) <=
              gronwallBound D (jacobiJetGrowthRate hbnd.C U) 0 t := by
            change Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                (intrinsicLaunchJet
                  (I := I) P.metric hEnorm p u a b 0 (r, t))
                (intrinsicLaunchJet
                  (I := I) P.metric hEnorm p u a b 0 (r, t))) <=
                gronwallBound D (jacobiJetGrowthRate hbnd.C U) 0 t
            simpa only [jacobiJetGrowthRate] using hpair.1 t ht
          _ <= gronwallBound D (jacobiJetGrowthRate hbnd.C U) 0 1 :=
            gronwallBound_mono hD (by norm_num) hrate ht.2
          _ = jacobiJetBound hbnd.C U D 0 := rfl
      · intro k hk
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
        subst k
        intro t ht
        calc
          Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                ((IntrinsicJacobiJetAtom.bTime 0).eval
                  (I := I) P.metric hEnorm p u a b (r, t))
                ((IntrinsicJacobiJetAtom.bTime 0).eval
                  (I := I) P.metric hEnorm p u a b (r, t))) <=
              gronwallBound D (jacobiJetGrowthRate hbnd.C U) 0 t := by
            change Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                (Geometry.Riemannian.Variation.covSnd
                  (I := I) P.metric
                  (fun s t => intrinsicLaunch3
                    (I := I) P.metric hEnorm p u a b ((s, 0), t))
                  (fun s t => intrinsicLaunchJet
                    (I := I) P.metric hEnorm p u a b 0 (s, t)) r t)
                (Geometry.Riemannian.Variation.covSnd
                  (I := I) P.metric
                  (fun s t => intrinsicLaunch3
                    (I := I) P.metric hEnorm p u a b ((s, 0), t))
                  (fun s t => intrinsicLaunchJet
                    (I := I) P.metric hEnorm p u a b 0 (s, t)) r t)) <=
                gronwallBound D (jacobiJetGrowthRate hbnd.C U) 0 t
            simpa only [jacobiJetGrowthRate] using hpair.2 t ht
          _ <= gronwallBound D (jacobiJetGrowthRate hbnd.C U) 0 1 :=
            gronwallBound_mono hD (by norm_num) hrate ht.2
          _ = jacobiJetBound hbnd.C U D 0 := rfl
  | succ n ih =>
      intro a b ha hb r hr
      have hU : 0 <= U := by
        have hR : 0 <= R := (abs_nonneg r).trans hr
        exact
          (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hR hD)).trans hu
      have hspeed :
          Real.sqrt
              (P.metric.inner p (u + r • a) (u + r • a)) <= U :=
        localLaunchSpeed_le (I := I) P p u a ha hr hD hu
      have hprev := ih a b ha hb r hr
      have hself := ih a a ha ha r hr
      have hcap : 0 <= jacobiJetBound hbnd.C U D n :=
        jacobi_jet_bound_nonneg hbnd.C hD n
      have heps : 0 <= jacobiJetForcingBound hbnd.C U (jacobiJetBound hbnd.C U D n) n :=
        jacobi_jet_forcing_bound_nonneg hbnd.C hbnd.nonneg hU hcap n
      have hres : forall t, t ∈ Ico (0 : Real) 1 ->
          Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                (intrinsicJetResidual
                  (I := I) P.metric hEnorm p u a b (n + 1) (r, t))
                (intrinsicJetResidual
                  (I := I) P.metric hEnorm p u a b (n + 1) (r, t))) <=
            jacobiJetForcingBound hbnd.C U (jacobiJetBound hbnd.C U D n) n := by
        intro t ht
        rw [show intrinsicJetResidual
              (I := I) P.metric hEnorm p u a b (n + 1) (r, t) =
            (intrinsicJacobiResidualTerm (n + 1)).eval
              (I := I) P.metric hEnorm p u a b (r, t) by
          exact congrFun
            (congrFun
              (intrinsic_jacobi_residual_term_eval
                (I := I) P.metric hEnorm p u a b (n + 1)) r) t]
        have hqt : riemannianEDistOf (I := I) P.metric p
            (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t)) <=
              ENNReal.ofReal A := by
          have ht0 : (0 : Real) <= t := ht.1
          have ht1 : t <= 1 := ht.2.le
          have hlaunch :
              intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t) =
                intrinsicGeodesic (I := I) P.metric hEnorm p (u + r • a) t := by
            simp only [intrinsicLaunch3, zero_smul, add_zero]
          rw [hlaunch]
          exact (intrinsicGeodesic_riemannianEDistOf_le (I := I) P hcomplete hconn
            hEnorm p (u + r • a) hspeed ht0 ht1).trans
            (ENNReal.ofReal_le_ofReal hAU)
        apply CurvatureJetTerm.eval_le_at_local
          (I := I) P.metric hEnorm p u a b hbnd.C hbnd.nonneg
          (jacobiJetAtomBound U (jacobiJetBound hbnd.C U D n))
          (fun atom => atom.atMost n) (A := A)
          (fun k x v hx =>
            HasCurvDerivBound.curv_op_n_le_local
              (I := I) P p (hbnd.bound k) x hx v)
          (r, t) hqt
        · intro atom hatom
          have hbaseSelf :
              intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t) =
                intrinsicLaunch3 (I := I) P.metric hEnorm p u a a ((r, 0), t) := by
            simp only [intrinsicLaunch3, zero_smul, add_zero]
          cases atom with
          | pathT =>
              let u0 : TangentSpace I p :=
                show TangentSpace I p from
                  u + r • a + (0 : Real) • b
              have hspeedSq :=
                intrinsicGeodesic_speedSq_eq
                  (I := I) P.metric hEnorm p u0 t
              change Real.sqrt
                  (P.metric.inner
                    (intrinsicLaunch3
                      (I := I) P.metric hEnorm p u a b ((r, 0), t))
                    ((IntrinsicJacobiJetAtom.pathT).eval
                      (I := I) P.metric hEnorm p u a b (r, t))
                    ((IntrinsicJacobiJetAtom.pathT).eval
                      (I := I) P.metric hEnorm p u a b (r, t))) <= U
              rw [show P.metric.inner
                    (intrinsicLaunch3
                      (I := I) P.metric hEnorm p u a b ((r, 0), t))
                    ((IntrinsicJacobiJetAtom.pathT).eval
                      (I := I) P.metric hEnorm p u a b (r, t))
                    ((IntrinsicJacobiJetAtom.pathT).eval
                      (I := I) P.metric hEnorm p u a b (r, t)) =
                  P.metric.inner p (u + r • a) (u + r • a) by
                simp only [IntrinsicJacobiJetAtom.eval, intrinsicLaunch3, varSnd]
                change P.metric.inner
                    (intrinsicGeodesic (I := I) P.metric hEnorm p u0 t)
                    (mfderiv 𝓘(Real, Real) I
                      (fun v => intrinsicGeodesic
                        (I := I) P.metric hEnorm p u0 v) t 1)
                    (mfderiv 𝓘(Real, Real) I
                      (fun v => intrinsicGeodesic
                        (I := I) P.metric hEnorm p u0 v) t 1) =
                  P.metric.inner p (u + r • a) (u + r • a)
                have hfun :
                    (fun v => intrinsicGeodesic
                      (I := I) P.metric hEnorm p u0 v) =
                      intrinsicGeodesic (I := I) P.metric hEnorm p u0 := rfl
                rw [hfun, hspeedSq]
                simp only [u0, zero_smul, add_zero]]
              exact hspeed
          | pathDt =>
              rw [IntrinsicJacobiJetAtom.path_dt_zero]
              simpa only [jacobiJetAtomBound, map_zero, Real.sqrt_zero] using
                (le_refl (0 : Real))
          | aJet k =>
              rw [IntrinsicJacobiJetAtom.a_jet_eq_self]
              rw [hbaseSelf]
              simpa only [jacobiJetAtomBound] using hself.1 k hatom t ⟨ht.1, ht.2.le⟩
          | aTime k =>
              rw [IntrinsicJacobiJetAtom.a_time_eq_self]
              rw [hbaseSelf]
              simpa only [jacobiJetAtomBound] using hself.2 k hatom t ⟨ht.1, ht.2.le⟩
          | bJet k =>
              simpa only [jacobiJetAtomBound] using hprev.1 k hatom t ⟨ht.1, ht.2.le⟩
          | bTime k =>
              simpa only [jacobiJetAtomBound] using hprev.2 k hatom t ⟨ht.1, ht.2.le⟩
        · exact intrinsic_jacobi_residual_term_all_atoms n
      have hpair :=
        intrinsic_jacobi_jet_pair_le_of_local (I := I) P hcomplete hconn p
          (C0 := hbnd.C 0) (U := U) (A := A)
          (eps := jacobiJetForcingBound hbnd.C U (jacobiJetBound hbnd.C U D n) n) (delta := 0)
          (hbnd.nonneg 0) hAU (hbnd.bound 0) u a b (n + 1) r
          hU hspeed heps hres
          (by
            change Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), 0))
                ((IntrinsicJacobiJetAtom.bJet (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, 0))
                ((IntrinsicJacobiJetAtom.bJet (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, 0))) <= 0
            rw [IntrinsicJacobiJetAtom.b_jet_time_zero]
            simpa only [map_zero, Real.sqrt_zero] using
              (le_refl (0 : Real)))
          (by
            change Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), 0))
                ((IntrinsicJacobiJetAtom.bTime (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, 0))
                ((IntrinsicJacobiJetAtom.bTime (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, 0))) <= 0
            rw [IntrinsicJacobiJetAtom.b_time_succ_time_zero]
            simpa only [map_zero, Real.sqrt_zero] using
              (le_refl (0 : Real)))
      have hrate : 0 <= jacobiJetGrowthRate hbnd.C U := (jacobi_jet_growth_rate_pos hbnd.C U).le
      have hnewPos : forall t, t ∈ Icc (0 : Real) 1 ->
          Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                ((IntrinsicJacobiJetAtom.bJet (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, t))
                ((IntrinsicJacobiJetAtom.bJet (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, t))) <=
            jacobiJetBound hbnd.C U D (n + 1) := by
        intro t ht
        calc
          Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                ((IntrinsicJacobiJetAtom.bJet (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, t))
                ((IntrinsicJacobiJetAtom.bJet (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, t))) <=
              gronwallBound 0 (jacobiJetGrowthRate hbnd.C U)
                (jacobiJetForcingBound hbnd.C U (jacobiJetBound hbnd.C U D n) n) t := by
            change Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                (intrinsicLaunchJet
                  (I := I) P.metric hEnorm p u a b (n + 1) (r, t))
                (intrinsicLaunchJet
                  (I := I) P.metric hEnorm p u a b (n + 1) (r, t))) <=
                gronwallBound 0 (jacobiJetGrowthRate hbnd.C U)
                  (jacobiJetForcingBound hbnd.C U (jacobiJetBound hbnd.C U D n) n) t
            simpa only [jacobiJetGrowthRate] using hpair.1 t ht
          _ <= gronwallBound 0 (jacobiJetGrowthRate hbnd.C U)
              (jacobiJetForcingBound hbnd.C U (jacobiJetBound hbnd.C U D n) n) 1 :=
            gronwallBound_mono (by norm_num) heps hrate ht.2
          _ <= jacobiJetBound hbnd.C U D (n + 1) :=
            jacobi_jet_bound_step_le hbnd.C U D n
      have hnewTime : forall t, t ∈ Icc (0 : Real) 1 ->
          Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                ((IntrinsicJacobiJetAtom.bTime (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, t))
                ((IntrinsicJacobiJetAtom.bTime (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, t))) <=
            jacobiJetBound hbnd.C U D (n + 1) := by
        intro t ht
        calc
          Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                ((IntrinsicJacobiJetAtom.bTime (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, t))
                ((IntrinsicJacobiJetAtom.bTime (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, t))) <=
              gronwallBound 0 (jacobiJetGrowthRate hbnd.C U)
                (jacobiJetForcingBound hbnd.C U (jacobiJetBound hbnd.C U D n) n) t := by
            change Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                (Geometry.Riemannian.Variation.covSnd
                  (I := I) P.metric
                  (fun s t => intrinsicLaunch3
                    (I := I) P.metric hEnorm p u a b ((s, 0), t))
                  (fun s t => intrinsicLaunchJet
                    (I := I) P.metric hEnorm p u a b (n + 1) (s, t)) r t)
                (Geometry.Riemannian.Variation.covSnd
                  (I := I) P.metric
                  (fun s t => intrinsicLaunch3
                    (I := I) P.metric hEnorm p u a b ((s, 0), t))
                  (fun s t => intrinsicLaunchJet
                    (I := I) P.metric hEnorm p u a b (n + 1) (s, t)) r t)) <=
                gronwallBound 0 (jacobiJetGrowthRate hbnd.C U)
                  (jacobiJetForcingBound hbnd.C U (jacobiJetBound hbnd.C U D n) n) t
            simpa only [jacobiJetGrowthRate] using hpair.2 t ht
          _ <= gronwallBound 0 (jacobiJetGrowthRate hbnd.C U)
              (jacobiJetForcingBound hbnd.C U (jacobiJetBound hbnd.C U D n) n) 1 :=
            gronwallBound_mono (by norm_num) heps hrate ht.2
          _ <= jacobiJetBound hbnd.C U D (n + 1) :=
            jacobi_jet_bound_step_le hbnd.C U D n
      constructor
      · intro k hk t ht
        rcases Nat.lt_or_eq_of_le hk with hklt | rfl
        · exact (hprev.1 k (Nat.lt_succ_iff.mp hklt) t ht).trans
            (jacobi_jet_bound_le_succ hbnd.C U D n)
        · exact hnewPos t ht
      · intro k hk t ht
        rcases Nat.lt_or_eq_of_le hk with hklt | rfl
        · exact (hprev.2 k (Nat.lt_succ_iff.mp hklt) t ht).trans
            (jacobi_jet_bound_le_succ hbnd.C U D n)
        · exact hnewTime t ht

def CurvatureJetTerm.curvOrderAtMost (N : Nat) : CurvatureJetTerm → Prop
  | .zero => True
  | .atom _ => True
  | .add x y => x.curvOrderAtMost N ∧ y.curvOrderAtMost N
  | .scale _ x => x.curvOrderAtMost N
  | .curv k slots => k ≤ N ∧ ∀ i, (slots i).curvOrderAtMost N

theorem CurvatureJetTerm.curvOrderAtMost.mono {N N' : Nat} (hNN : N ≤ N') :
    ∀ {t : CurvatureJetTerm}, t.curvOrderAtMost N → t.curvOrderAtMost N' := by
  intro t
  induction t with
  | zero => intro _; trivial
  | atom a => intro _; trivial
  | add x y ihx ihy => intro h; exact ⟨ihx h.1, ihy h.2⟩
  | scale c x ih => intro h; exact ih h
  | curv k slots ih => intro h; exact ⟨h.1.trans hNN, fun i => ih i (h.2 i)⟩

theorem CurvatureJetTerm.curvOrderAtMost_finSum {N : Nat} :
    ∀ {n : Nat} (terms : Fin n → CurvatureJetTerm),
      (∀ i, (terms i).curvOrderAtMost N) →
        (CurvatureJetTerm.finSum terms).curvOrderAtMost N := by
  intro n
  induction n with
  | zero => intro terms _; trivial
  | succ n ih =>
      intro terms h
      simp only [CurvatureJetTerm.finSum]
      exact ⟨h 0, ih (fun i => terms i.succ) (fun i => h i.succ)⟩

theorem CurvatureJetTerm.curvOrderAtMost_launchDeriv {N : Nat} :
    ∀ {t : CurvatureJetTerm}, t.curvOrderAtMost N →
      t.launchDeriv.curvOrderAtMost (N + 1) := by
  intro t
  induction t with
  | zero => intro _; trivial
  | atom a =>
      intro _
      cases a with
      | pathT => trivial
      | pathDt => trivial
      | aJet n => trivial
      | bJet n => trivial
      | aTime n =>
          simp only [CurvatureJetTerm.launchDeriv, CurvatureJetTerm.curvOrderAtMost]
          constructor
          · trivial
          · constructor
            · omega
            · intro i
              fin_cases i <;> trivial
      | bTime n =>
          simp only [CurvatureJetTerm.launchDeriv, CurvatureJetTerm.curvOrderAtMost]
          constructor
          · trivial
          · constructor
            · omega
            · intro i
              fin_cases i <;> trivial
  | add x y ihx ihy => intro h; exact ⟨ihx h.1, ihy h.2⟩
  | scale c x ih => intro h; exact ih h
  | curv k slots ih =>
      intro h
      have hk : k ≤ N := h.1
      have hslots : ∀ i, (slots i).curvOrderAtMost N := h.2
      have hupd : ∀ (i : Fin (k + 3)), ∀ j : Fin (k + 3),
          CurvatureJetTerm.curvOrderAtMost (N + 1)
            (Function.update slots i ((slots i).launchDeriv) j) := by
        intro i j
        by_cases hji : j = i
        · rw [hji, Function.update_self]
          exact ih i (hslots i)
        · rw [Function.update_of_ne hji]
          exact (hslots j).mono (Nat.le_succ N)
      simp only [CurvatureJetTerm.launchDeriv, CurvatureJetTerm.curvOrderAtMost]
      constructor
      · constructor
        · omega
        · intro i
          exact Fin.cases trivial (fun j => (hslots j).mono (Nat.le_succ N)) i
      · apply CurvatureJetTerm.curvOrderAtMost_finSum
        intro i
        exact ⟨by omega, hupd i⟩

theorem intrinsicJacobiCorrectionTerm.curvOrderAtMost (m : Nat) :
    (intrinsicJacobiCorrectionTerm m).curvOrderAtMost 1 := by
  simp only [intrinsicJacobiCorrectionTerm, CurvatureJetTerm.curvOrderAtMost]
  repeat' first | exact le_rfl | constructor | (intro i; fin_cases i <;> trivial)

theorem intrinsicJacobiResidualTerm.curvOrderAtMost (n : Nat) :
    (intrinsicJacobiResidualTerm n).curvOrderAtMost n := by
  induction n with
  | zero => trivial
  | succ n ih =>
      simp only [intrinsicJacobiResidualTerm, CurvatureJetTerm.curvOrderAtMost]
      constructor
      · exact CurvatureJetTerm.curvOrderAtMost_launchDeriv ih
      · exact (intrinsicJacobiCorrectionTerm.curvOrderAtMost n).mono (by omega)

theorem intrinsic_metric_jet_le_of_local
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) P)
    (hconn : letI : TopologicalSpace P.M := P.topology; ConnectedSpace P.M)
    (p : P.M) {A : Real} (hbnd : LocalBoundedGeometryOn (I := I) P p A)
    (u a b : E) (n : Nat) {U D : Real} (hD : 0 ≤ D) (hAU : U ≤ A) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    letI : IsManifold I 1 P.M :=
      IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : T2Space P.M := P.t2
    letI : T2Space (TangentBundle I P.M) := P.t2TangentBundle
    letI : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
      P.riemBundle (I := I)
    letI : (x : P.M) → InnerProductSpace Real (TangentSpace I x) :=
      P.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun x : P.M => TangentSpace I x) :=
      P.riemBundle_cont (I := I)
    letI : EMetricSpace P.M := P.emetricSpace (I := I)
    letI : CompleteSpace P.M :=
      MetricComplete.complete (I := I) P hcomplete
    letI : ConnectedSpace P.M := hconn
    let hEnorm : ∀ (x : P.M) (v : TangentSpace I x),
        ‖v‖ₑ = ENNReal.ofReal
          (Real.sqrt (P.metric.inner x v v)) := by
      intro x v
      with_unfolding_all
        exact
          Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := I) P.metric x v
    Real.sqrt (P.metric.inner p u u) ≤ U →
    Real.sqrt (P.metric.inner p a a) ≤ D →
    Real.sqrt (P.metric.inner p b b) ≤ D →
    |intrinsicMetricJet (I := I) P.metric hEnorm p u a b n 0| ≤
      2 ^ n * jacobiJetBound hbnd.C U D n ^ 2 := by
  let _ : TopologicalSpace P.M := P.topology
  let _ : ChartedSpace H P.M := P.charted
  let _ : IsManifold I ∞ P.M := P.smooth
  let _ : IsManifold I 1 P.M :=
    IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
  let _ : SigmaCompactSpace P.M := P.sigmaCompact
  let _ : T2Space P.M := P.t2
  let _ : T2Space (TangentBundle I P.M) := P.t2TangentBundle
  let _ : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
    P.riemBundle (I := I)
  let _ : (x : P.M) → InnerProductSpace Real (TangentSpace I x) :=
    P.riemInner (I := I)
  let _ : IsContinuousRiemannianBundle E
      (fun x : P.M => TangentSpace I x) :=
    P.riemBundle_cont (I := I)
  let _ : EMetricSpace P.M := P.emetricSpace (I := I)
  let _ : CompleteSpace P.M :=
    MetricComplete.complete (I := I) P hcomplete
  let _ : ConnectedSpace P.M := hconn
  let hEnorm : ∀ (x : P.M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal
        (Real.sqrt (P.metric.inner x v v)) := by
    intro x v
    with_unfolding_all
      exact
        Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := I) P.metric x v
  dsimp only
  intro hu ha hb
  have hjets :=
    intrinsic_jacobi_jets_le_local (I := I) P hcomplete hconn p
      (R := 0) (U := U) (D := D) (A := A) hD hAU hbnd u
      (by simpa using hu)
      n a b ha hb 0 (by simp)
  apply intrinsic_metric_jet_abs_le (I := I) P.metric hEnorm p u a b n 0
    (jacobiJetBound hbnd.C U D n) (jacobi_jet_bound_nonneg hbnd.C hD n)
  intro k hk
  simpa only [IntrinsicJacobiJetAtom.eval, intrinsicLaunchJet] using
    hjets.1 k hk 1 (by constructor <;> norm_num)

theorem intrinsic_frame_metric_iterated_fderiv_norm_le_local
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) P)
    (hconn : letI : TopologicalSpace P.M := P.topology; ConnectedSpace P.M)
    (p : P.M) {A : Real} (hbnd : LocalBoundedGeometryOn (I := I) P p A)
    (z : E) (n : Nat) (U : Real) (hAU : U ≤ A)
    (hzU : ‖z‖ ≤ U) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    letI : IsManifold I 1 P.M :=
      IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : T2Space P.M := P.t2
    letI : T2Space (TangentBundle I P.M) := P.t2TangentBundle
    letI : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
      P.riemBundle (I := I)
    letI : (x : P.M) → InnerProductSpace Real (TangentSpace I x) :=
      P.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun x : P.M => TangentSpace I x) :=
      P.riemBundle_cont (I := I)
    letI : EMetricSpace P.M := P.emetricSpace (I := I)
    letI : CompleteSpace P.M :=
      MetricComplete.complete (I := I) P hcomplete
    letI : ConnectedSpace P.M := hconn
    let hEnorm : ∀ (x : P.M) (v : TangentSpace I x),
        ‖v‖ₑ = ENNReal.ofReal
          (Real.sqrt (P.metric.inner x v v)) := by
      intro x v
      with_unfolding_all
        exact
          Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := I) P.metric x v
    ContDiffAt Real ∞
        (intrinsicFrameMetric (I := I) P.metric hEnorm p) z →
      ‖iteratedFDeriv Real n
          (intrinsicFrameMetric (I := I) P.metric hEnorm p) z‖ ≤
        ContinuousMultilinearMap.polarConst n *
          (2 * (2 ^ n * jacobiJetBound hbnd.C U 1 n ^ 2)) := by
  let _ : TopologicalSpace P.M := P.topology
  let _ : ChartedSpace H P.M := P.charted
  let _ : IsManifold I ∞ P.M := P.smooth
  let _ : IsManifold I 1 P.M :=
    IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
  let _ : SigmaCompactSpace P.M := P.sigmaCompact
  let _ : T2Space P.M := P.t2
  let _ : T2Space (TangentBundle I P.M) := P.t2TangentBundle
  let _ : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
    P.riemBundle (I := I)
  let _ : (x : P.M) → InnerProductSpace Real (TangentSpace I x) :=
    P.riemInner (I := I)
  let _ : IsContinuousRiemannianBundle E
      (fun x : P.M => TangentSpace I x) :=
    P.riemBundle_cont (I := I)
  let _ : EMetricSpace P.M := P.emetricSpace (I := I)
  let _ : CompleteSpace P.M :=
    MetricComplete.complete (I := I) P hcomplete
  let _ : ConnectedSpace P.M := hconn
  let hEnorm : ∀ (x : P.M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal
        (Real.sqrt (P.metric.inner x v v)) := by
    intro x v
    with_unfolding_all
      exact
        Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := I) P.metric x v
  dsimp only
  intro hsmooth
  let A :=
    iteratedFDeriv Real n
      (intrinsicFrameMetric (I := I) P.metric hEnorm p) z
  let S : Real := 2 ^ n * jacobiJetBound hbnd.C U 1 n ^ 2
  have hS : 0 ≤ S := by
    exact mul_nonneg (by positivity) (sq_nonneg _)
  have htwoS : 0 ≤ 2 * S := mul_nonneg (by norm_num) hS
  have hAsymm : A.IsSymmetric := by
    intro σ
    exact iterFDeriv_perm hsmooth σ
  have hdiag :
      ∀ a : E, ‖a‖ ≤ 1 → ‖A (fun _ => a)‖ ≤ 2 * S := by
    intro a ha
    let B : E →L[Real] E →L[Real] Real := A (fun _ => a)
    have hBsymm : ∀ v w : E, B v w = B w v := by
      intro v w
      have hmetric :
          (fun y : E =>
              intrinsicFrameMetric (I := I) P.metric hEnorm p y v w) =
            fun y : E =>
              intrinsicFrameMetric (I := I) P.metric hEnorm p y w v := by
        funext y
        rw [intrinsicFrameMetric_apply, intrinsicFrameMetric_apply]
        exact P.metric.symm _ _ _
      calc
        B v w =
            iteratedFDeriv Real n
              (fun y : E =>
                intrinsicFrameMetric (I := I) P.metric hEnorm p y v w) z
              (fun _ => a) := by
          exact (iterFDeriv_apply₂ hsmooth n v w (fun _ => a)).symm
        _ = iteratedFDeriv Real n
              (fun y : E =>
                intrinsicFrameMetric (I := I) P.metric hEnorm p y w v) z
              (fun _ => a) := by rw [hmetric]
        _ = B w v :=
          iterFDeriv_apply₂ hsmooth n w v (fun _ => a)
    have hBdiag : ∀ b : E, ‖b‖ ≤ 1 → |B b b| ≤ S := by
      intro b hb
      have hzu :
          Real.sqrt
              (P.metric.inner p
                (normalFrame (I := I) P.metric p z)
                (normalFrame (I := I) P.metric p z)) ≤ U := by
        simpa only [normalFrame_sqrt] using hzU
      have hau :
          Real.sqrt
              (P.metric.inner p
                (normalFrame (I := I) P.metric p a)
                (normalFrame (I := I) P.metric p a)) ≤ 1 := by
        simpa only [normalFrame_sqrt] using ha
      have hbu :
          Real.sqrt
              (P.metric.inner p
                (normalFrame (I := I) P.metric p b)
                (normalFrame (I := I) P.metric p b)) ≤ 1 := by
        simpa only [normalFrame_sqrt] using hb
      have hjet :=
        intrinsic_metric_jet_le_of_local (I := I) P hcomplete hconn p hbnd
          (normalFrame (I := I) P.metric p z)
          (normalFrame (I := I) P.metric p a)
          (normalFrame (I := I) P.metric p b) n
          (U := U) (D := 1) (by norm_num) hAU hzu hau hbu
      change
        |iteratedFDeriv Real n
            (intrinsicFrameMetric (I := I) P.metric hEnorm p) z
            (fun _ => a) b b| ≤ S
      rw [intrinsicMetric_diag_jet (I := I) P.metric hEnorm p z a b n
        hsmooth]
      exact hjet
    have hB :=
      ContinuousLinearMap.opNorm_le_diag2 B hBsymm hS hBdiag
    simpa only [B] using hB
  have hbound :=
    ContinuousMultilinearMap.opNorm_le_diag_unit
      hAsymm htwoS hdiag
  simpa only [A, S] using hbound
section

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable [RiemannianBundle fun x : M => TangentSpace I x]

omit [CompleteSpace E] in
theorem CurvatureJetTerm.eval_le_at_local_order
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u a b : E)
    (N : Nat) (C : Nat -> Real) (hC : forall k, 0 <= C k)
    (B : IntrinsicJacobiJetAtom -> Real) (P : IntrinsicJacobiJetAtom -> Prop)
    {A : Real}
    (hcurv : forall (k : Nat) (x : M)
      (v : Fin (k + 3) -> TangentSpace I x),
      k <= N ->
      riemannianEDistOf (I := I) g p x <= ENNReal.ofReal A ->
      Real.sqrt
          (g.inner x (curvOpN (I := I) g k x v)
            (curvOpN (I := I) g k x v)) <=
        C k * ∏ i, Real.sqrt (g.inner x (v i) (v i)))
    (q : Real × Real)
    (hq : riemannianEDistOf (I := I) g p
        (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2)) <=
      ENNReal.ofReal A)
    (hatom : forall (atom : IntrinsicJacobiJetAtom), P atom ->
        Real.sqrt
            (g.inner
              (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2))
              (atom.eval (I := I) g hEnorm p u a b q)
              (atom.eval (I := I) g hEnorm p u a b q)) <=
          B atom) :
    forall term : CurvatureJetTerm, term.curvOrderAtMost N ->
        term.allAtoms P ->
        Real.sqrt
            (g.inner
              (intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2))
              (term.eval (I := I) g hEnorm p u a b q)
              (term.eval (I := I) g hEnorm p u a b q)) <=
          term.majorant C B := by
  intro term
  induction term with
  | zero =>
      intro _ hterm
      simp only [CurvatureJetTerm.eval, CurvatureJetTerm.majorant, map_zero,
        Real.sqrt_zero]
      exact le_rfl
  | atom atom =>
      intro _ hterm
      exact hatom atom hterm
  | add y z ihy ihz =>
      intro htN hterm
      let x :=
        intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2)
      calc
        Real.sqrt
            (g.inner x
              ((y + z).eval (I := I) g hEnorm p u a b q)
              ((y + z).eval (I := I) g hEnorm p u a b q)) <=
            Real.sqrt
                (g.inner x
                  (y.eval (I := I) g hEnorm p u a b q)
                  (y.eval (I := I) g hEnorm p u a b q)) +
              Real.sqrt
                (g.inner x
                  (z.eval (I := I) g hEnorm p u a b q)
                  (z.eval (I := I) g hEnorm p u a b q)) := by
          simpa only [CurvatureJetTerm.eval] using
            Geometry.Riemannian.sqrt_inner_add_le (I := I) g x
              (y.eval (I := I) g hEnorm p u a b q)
              (z.eval (I := I) g hEnorm p u a b q)
        _ <= y.majorant C B + z.majorant C B :=
          add_le_add (ihy htN.1 hterm.1) (ihz htN.2 hterm.2)
        _ = (y + z).majorant C B := rfl
  | scale c y ih =>
      intro htN hterm
      let x :=
        intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2)
      calc
        Real.sqrt
            (g.inner x
              ((c • y).eval (I := I) g hEnorm p u a b q)
              ((c • y).eval (I := I) g hEnorm p u a b q)) =
            |c| * Real.sqrt
              (g.inner x
                (y.eval (I := I) g hEnorm p u a b q)
                (y.eval (I := I) g hEnorm p u a b q)) := by
          rw [CurvatureJetTerm.eval.eq_def]
          exact Geometry.Riemannian.sqrt_inner_smul (I := I) g x c
            (y.eval (I := I) g hEnorm p u a b q)
        _ <= |c| * y.majorant C B :=
          mul_le_mul_of_nonneg_left (ih htN hterm) (abs_nonneg c)
        _ = (c • y).majorant C B := rfl
  | curv k slots ih =>
      intro htN hterm
      simp only [CurvatureJetTerm.curvOrderAtMost] at htN
      let x :=
        intrinsicLaunch3 (I := I) g hEnorm p u a b ((q.1, 0), q.2)
      have hprod :
          (∏ i : Fin (k + 3),
              Real.sqrt
                (g.inner x
                  ((slots i).eval (I := I) g hEnorm p u a b q)
                  ((slots i).eval (I := I) g hEnorm p u a b q))) <=
            ∏ i : Fin (k + 3), (slots i).majorant C B := by
        apply Finset.prod_le_prod₀
        · intro i hi
          exact Real.sqrt_nonneg _
        · intro i hi
          exact ih i (htN.2 i) (hterm i)
      calc
        Real.sqrt
            (g.inner x
              ((CurvatureJetTerm.curv k slots).eval
                (I := I) g hEnorm p u a b q)
              ((CurvatureJetTerm.curv k slots).eval
                (I := I) g hEnorm p u a b q)) <=
            C k * ∏ i : Fin (k + 3),
              Real.sqrt
                (g.inner x
                  ((slots i).eval (I := I) g hEnorm p u a b q)
                  ((slots i).eval (I := I) g hEnorm p u a b q)) := by
          simpa only [CurvatureJetTerm.eval] using
            hcurv k x
              (fun i => (slots i).eval (I := I) g hEnorm p u a b q) htN.1 hq
        _ <= C k * ∏ i : Fin (k + 3), (slots i).majorant C B :=
          mul_le_mul_of_nonneg_left hprod (hC k)
        _ = (CurvatureJetTerm.curv k slots).majorant C B := rfl

end
theorem intrinsic_jacobi_jets_le_local_order
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) P)
    (hconn : letI : TopologicalSpace P.M := P.topology; ConnectedSpace P.M)
    (p : P.M) {R U D A : Real} (hD : 0 <= D) (hAU : U <= A)
    (N : Nat) (C : Nat -> Real) (hC : forall k : Nat, 0 <= C k)
    (hN : forall k : Nat, k <= N ->
      HasLocalCurvDerivBound (I := I) P p A k (C k))
    (u : E) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    letI : IsManifold I 1 P.M :=
      IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : T2Space P.M := P.t2
    letI : T2Space (TangentBundle I P.M) := P.t2TangentBundle
    letI : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
      P.riemBundle (I := I)
    letI : (x : P.M) -> InnerProductSpace Real (TangentSpace I x) :=
      P.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun x : P.M => TangentSpace I x) :=
      P.riemBundle_cont (I := I)
    letI : EMetricSpace P.M := P.emetricSpace (I := I)
    letI : CompleteSpace P.M :=
      MetricComplete.complete (I := I) P hcomplete
    letI : ConnectedSpace P.M := hconn
    let hEnorm : Geometry.Riemannian.IsMetricNorm
        (I := I) (M := P.M) P.metric := by
      intro x v
      with_unfolding_all
        exact
          Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := I) P.metric x v
    let leafNorm : E -> E -> IntrinsicJacobiJetAtom -> Real -> Real -> Real :=
      fun a b atom r t =>
        Real.sqrt
          (P.metric.inner
            (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
            (atom.eval (I := I) P.metric hEnorm p u a b (r, t))
            (atom.eval (I := I) P.metric hEnorm p u a b (r, t)))
    Real.sqrt (P.metric.inner p u u) + R * D <= U ->
    forall n, n + 1 <= N -> forall (a b : E),
      Real.sqrt (P.metric.inner p a a) <= D ->
      Real.sqrt (P.metric.inner p b b) <= D ->
      forall r, |r| <= R ->
        (forall k, k <= n ->
          forall t, t ∈ Icc (0 : Real) 1 ->
            leafNorm a b (.bJet k) r t <= jacobiJetBound C U D n) ∧
        (forall k, k <= n ->
          forall t, t ∈ Icc (0 : Real) 1 ->
            leafNorm a b (.bTime k) r t <= jacobiJetBound C U D n) := by
  let _ : TopologicalSpace P.M := P.topology
  let _ : ChartedSpace H P.M := P.charted
  let _ : IsManifold I ∞ P.M := P.smooth
  let _ : IsManifold I 1 P.M :=
    IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
  let _ : SigmaCompactSpace P.M := P.sigmaCompact
  let _ : T2Space P.M := P.t2
  let _ : T2Space (TangentBundle I P.M) := P.t2TangentBundle
  let _ : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
    P.riemBundle (I := I)
  let _ : (x : P.M) -> InnerProductSpace Real (TangentSpace I x) :=
    P.riemInner (I := I)
  let _ : IsContinuousRiemannianBundle E
      (fun x : P.M => TangentSpace I x) :=
    P.riemBundle_cont (I := I)
  let _ : EMetricSpace P.M := P.emetricSpace (I := I)
  let _ : CompleteSpace P.M :=
    MetricComplete.complete (I := I) P hcomplete
  let _ : ConnectedSpace P.M := hconn
  let hEnorm : Geometry.Riemannian.IsMetricNorm
      (I := I) (M := P.M) P.metric := by
    intro x v
    with_unfolding_all
      exact
        Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := I) P.metric x v
  dsimp only
  intro hu n hnN
  induction n with
  | zero =>
      intro a b ha hb r hr
      have hU : 0 <= U := by
        have hR : 0 <= R := (abs_nonneg r).trans hr
        exact
          (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hR hD)).trans hu
      have hspeed :
          Real.sqrt
              (P.metric.inner p (u + r • a) (u + r • a)) <= U :=
        localLaunchSpeed_le (I := I) P p u a ha hr hD hu
      have hpair :=
        intrinsic_jacobi_jet_pair_le_of_local (I := I) P hcomplete hconn p
          (C0 := C 0) (U := U) (eps := 0) (delta := D) (A := A)
          (hC 0) hAU (hN 0 (by omega)) u a b 0 r
          hU hspeed (by norm_num)
          (by
            intro t ht
            change Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                (intrinsicJetResidual
                  (I := I) P.metric hEnorm p u a b 0 (r, t))
                (intrinsicJetResidual
                  (I := I) P.metric hEnorm p u a b 0 (r, t))) <= 0
            rw [intrinsicJetResidual_zero (I := I) P.metric hEnorm p u a b r t]
            simpa only [map_zero, Real.sqrt_zero] using
              (le_refl (0 : Real)))
          (by
            change Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), 0))
                ((IntrinsicJacobiJetAtom.bJet 0).eval
                  (I := I) P.metric hEnorm p u a b (r, 0))
                ((IntrinsicJacobiJetAtom.bJet 0).eval
                  (I := I) P.metric hEnorm p u a b (r, 0))) <= D
            rw [IntrinsicJacobiJetAtom.b_jet_time_zero]
            simpa only [map_zero, Real.sqrt_zero] using hD)
          (by
            change Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), 0))
                ((IntrinsicJacobiJetAtom.bTime 0).eval
                  (I := I) P.metric hEnorm p u a b (r, 0))
                ((IntrinsicJacobiJetAtom.bTime 0).eval
                  (I := I) P.metric hEnorm p u a b (r, 0))) <= D
            rw [IntrinsicJacobiJetAtom.b_time_zero]
            let u0 : TangentSpace I p :=
              show TangentSpace I p from u + r • a + (0 : Real) • b
            change Real.sqrt
              (P.metric.inner
                (intrinsicGeodesic (I := I) P.metric hEnorm p u0 0) b b) <= D
            rw [intrinsicGeodesic_zero
              (I := I) P.metric hEnorm p u0]
            exact hb)
      have hrate : 0 <= jacobiJetGrowthRate C U := (jacobi_jet_growth_rate_pos C U).le
      constructor
      · intro k hk
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
        subst k
        intro t ht
        calc
          Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                ((IntrinsicJacobiJetAtom.bJet 0).eval
                  (I := I) P.metric hEnorm p u a b (r, t))
                ((IntrinsicJacobiJetAtom.bJet 0).eval
                  (I := I) P.metric hEnorm p u a b (r, t))) <=
              gronwallBound D (jacobiJetGrowthRate C U) 0 t := by
            change Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                (intrinsicLaunchJet
                  (I := I) P.metric hEnorm p u a b 0 (r, t))
                (intrinsicLaunchJet
                  (I := I) P.metric hEnorm p u a b 0 (r, t))) <=
                gronwallBound D (jacobiJetGrowthRate C U) 0 t
            simpa only [jacobiJetGrowthRate] using hpair.1 t ht
          _ <= gronwallBound D (jacobiJetGrowthRate C U) 0 1 :=
            gronwallBound_mono hD (by norm_num) hrate ht.2
          _ = jacobiJetBound C U D 0 := rfl
      · intro k hk
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
        subst k
        intro t ht
        calc
          Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                ((IntrinsicJacobiJetAtom.bTime 0).eval
                  (I := I) P.metric hEnorm p u a b (r, t))
                ((IntrinsicJacobiJetAtom.bTime 0).eval
                  (I := I) P.metric hEnorm p u a b (r, t))) <=
              gronwallBound D (jacobiJetGrowthRate C U) 0 t := by
            change Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                (Geometry.Riemannian.Variation.covSnd
                  (I := I) P.metric
                  (fun s t => intrinsicLaunch3
                    (I := I) P.metric hEnorm p u a b ((s, 0), t))
                  (fun s t => intrinsicLaunchJet
                    (I := I) P.metric hEnorm p u a b 0 (s, t)) r t)
                (Geometry.Riemannian.Variation.covSnd
                  (I := I) P.metric
                  (fun s t => intrinsicLaunch3
                    (I := I) P.metric hEnorm p u a b ((s, 0), t))
                  (fun s t => intrinsicLaunchJet
                    (I := I) P.metric hEnorm p u a b 0 (s, t)) r t)) <=
                gronwallBound D (jacobiJetGrowthRate C U) 0 t
            simpa only [jacobiJetGrowthRate] using hpair.2 t ht
          _ <= gronwallBound D (jacobiJetGrowthRate C U) 0 1 :=
            gronwallBound_mono hD (by norm_num) hrate ht.2
          _ = jacobiJetBound C U D 0 := rfl
  | succ n ih =>
      intro a b ha hb r hr
      have hU : 0 <= U := by
        have hR : 0 <= R := (abs_nonneg r).trans hr
        exact
          (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hR hD)).trans hu
      have hspeed :
          Real.sqrt
              (P.metric.inner p (u + r • a) (u + r • a)) <= U :=
        localLaunchSpeed_le (I := I) P p u a ha hr hD hu
      have hprev := ih (by omega) a b ha hb r hr
      have hself := ih (by omega) a a ha ha r hr
      have hcap : 0 <= jacobiJetBound C U D n :=
        jacobi_jet_bound_nonneg C hD n
      have heps : 0 <= jacobiJetForcingBound C U (jacobiJetBound C U D n) n :=
        jacobi_jet_forcing_bound_nonneg C hC hU hcap n
      have hres : forall t, t ∈ Ico (0 : Real) 1 ->
          Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                (intrinsicJetResidual
                  (I := I) P.metric hEnorm p u a b (n + 1) (r, t))
                (intrinsicJetResidual
                  (I := I) P.metric hEnorm p u a b (n + 1) (r, t))) <=
            jacobiJetForcingBound C U (jacobiJetBound C U D n) n := by
        intro t ht
        rw [show intrinsicJetResidual
              (I := I) P.metric hEnorm p u a b (n + 1) (r, t) =
            (intrinsicJacobiResidualTerm (n + 1)).eval
              (I := I) P.metric hEnorm p u a b (r, t) by
          exact congrFun
            (congrFun
              (intrinsic_jacobi_residual_term_eval
                (I := I) P.metric hEnorm p u a b (n + 1)) r) t]
        have hqt : riemannianEDistOf (I := I) P.metric p
            (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t)) <=
              ENNReal.ofReal A := by
          have ht0 : (0 : Real) <= t := ht.1
          have ht1 : t <= 1 := ht.2.le
          have hlaunch :
              intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t) =
                intrinsicGeodesic (I := I) P.metric hEnorm p (u + r • a) t := by
            simp only [intrinsicLaunch3, zero_smul, add_zero]
          rw [hlaunch]
          exact (intrinsicGeodesic_riemannianEDistOf_le (I := I) P hcomplete hconn
            hEnorm p (u + r • a) hspeed ht0 ht1).trans
            (ENNReal.ofReal_le_ofReal hAU)
        apply CurvatureJetTerm.eval_le_at_local_order
          (I := I) P.metric hEnorm p u a b N C hC
          (jacobiJetAtomBound U (jacobiJetBound C U D n))
          (fun atom => atom.atMost n) (A := A)
          (fun k x v hk hx =>
            HasCurvDerivBound.curv_op_n_le_local
              (I := I) P p (hN k hk) x hx v)
          (r, t) hqt
        · intro atom hatom
          have hbaseSelf :
              intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t) =
                intrinsicLaunch3 (I := I) P.metric hEnorm p u a a ((r, 0), t) := by
            simp only [intrinsicLaunch3, zero_smul, add_zero]
          cases atom with
          | pathT =>
              let u0 : TangentSpace I p :=
                show TangentSpace I p from
                  u + r • a + (0 : Real) • b
              have hspeedSq :=
                intrinsicGeodesic_speedSq_eq
                  (I := I) P.metric hEnorm p u0 t
              change Real.sqrt
                  (P.metric.inner
                    (intrinsicLaunch3
                      (I := I) P.metric hEnorm p u a b ((r, 0), t))
                    ((IntrinsicJacobiJetAtom.pathT).eval
                      (I := I) P.metric hEnorm p u a b (r, t))
                    ((IntrinsicJacobiJetAtom.pathT).eval
                      (I := I) P.metric hEnorm p u a b (r, t))) <= U
              rw [show P.metric.inner
                    (intrinsicLaunch3
                      (I := I) P.metric hEnorm p u a b ((r, 0), t))
                    ((IntrinsicJacobiJetAtom.pathT).eval
                      (I := I) P.metric hEnorm p u a b (r, t))
                    ((IntrinsicJacobiJetAtom.pathT).eval
                      (I := I) P.metric hEnorm p u a b (r, t)) =
                  P.metric.inner p (u + r • a) (u + r • a) by
                simp only [IntrinsicJacobiJetAtom.eval, intrinsicLaunch3, varSnd]
                change P.metric.inner
                    (intrinsicGeodesic (I := I) P.metric hEnorm p u0 t)
                    (mfderiv 𝓘(Real, Real) I
                      (fun v => intrinsicGeodesic
                        (I := I) P.metric hEnorm p u0 v) t 1)
                    (mfderiv 𝓘(Real, Real) I
                      (fun v => intrinsicGeodesic
                        (I := I) P.metric hEnorm p u0 v) t 1) =
                  P.metric.inner p (u + r • a) (u + r • a)
                have hfun :
                    (fun v => intrinsicGeodesic
                      (I := I) P.metric hEnorm p u0 v) =
                      intrinsicGeodesic (I := I) P.metric hEnorm p u0 := rfl
                rw [hfun, hspeedSq]
                simp only [u0, zero_smul, add_zero]]
              exact hspeed
          | pathDt =>
              rw [IntrinsicJacobiJetAtom.path_dt_zero]
              simpa only [jacobiJetAtomBound, map_zero, Real.sqrt_zero] using
                (le_refl (0 : Real))
          | aJet k =>
              rw [IntrinsicJacobiJetAtom.a_jet_eq_self]
              rw [hbaseSelf]
              simpa only [jacobiJetAtomBound] using hself.1 k hatom t ⟨ht.1, ht.2.le⟩
          | aTime k =>
              rw [IntrinsicJacobiJetAtom.a_time_eq_self]
              rw [hbaseSelf]
              simpa only [jacobiJetAtomBound] using hself.2 k hatom t ⟨ht.1, ht.2.le⟩
          | bJet k =>
              simpa only [jacobiJetAtomBound] using hprev.1 k hatom t ⟨ht.1, ht.2.le⟩
          | bTime k =>
              simpa only [jacobiJetAtomBound] using hprev.2 k hatom t ⟨ht.1, ht.2.le⟩
        · exact (intrinsicJacobiResidualTerm.curvOrderAtMost (n + 1)).mono (by omega)
        · exact intrinsic_jacobi_residual_term_all_atoms n
      have hpair :=
        intrinsic_jacobi_jet_pair_le_of_local (I := I) P hcomplete hconn p
          (C0 := C 0) (U := U) (A := A)
          (eps := jacobiJetForcingBound C U (jacobiJetBound C U D n) n) (delta := 0)
          (hC 0) hAU (hN 0 (by omega)) u a b (n + 1) r
          hU hspeed heps hres
          (by
            change Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), 0))
                ((IntrinsicJacobiJetAtom.bJet (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, 0))
                ((IntrinsicJacobiJetAtom.bJet (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, 0))) <= 0
            rw [IntrinsicJacobiJetAtom.b_jet_time_zero]
            simpa only [map_zero, Real.sqrt_zero] using
              (le_refl (0 : Real)))
          (by
            change Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), 0))
                ((IntrinsicJacobiJetAtom.bTime (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, 0))
                ((IntrinsicJacobiJetAtom.bTime (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, 0))) <= 0
            rw [IntrinsicJacobiJetAtom.b_time_succ_time_zero]
            simpa only [map_zero, Real.sqrt_zero] using
              (le_refl (0 : Real)))
      have hrate : 0 <= jacobiJetGrowthRate C U := (jacobi_jet_growth_rate_pos C U).le
      have hnewPos : forall t, t ∈ Icc (0 : Real) 1 ->
          Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                ((IntrinsicJacobiJetAtom.bJet (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, t))
                ((IntrinsicJacobiJetAtom.bJet (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, t))) <=
            jacobiJetBound C U D (n + 1) := by
        intro t ht
        calc
          Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                ((IntrinsicJacobiJetAtom.bJet (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, t))
                ((IntrinsicJacobiJetAtom.bJet (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, t))) <=
              gronwallBound 0 (jacobiJetGrowthRate C U)
                (jacobiJetForcingBound C U (jacobiJetBound C U D n) n) t := by
            change Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                (intrinsicLaunchJet
                  (I := I) P.metric hEnorm p u a b (n + 1) (r, t))
                (intrinsicLaunchJet
                  (I := I) P.metric hEnorm p u a b (n + 1) (r, t))) <=
                gronwallBound 0 (jacobiJetGrowthRate C U)
                  (jacobiJetForcingBound C U (jacobiJetBound C U D n) n) t
            simpa only [jacobiJetGrowthRate] using hpair.1 t ht
          _ <= gronwallBound 0 (jacobiJetGrowthRate C U)
              (jacobiJetForcingBound C U (jacobiJetBound C U D n) n) 1 :=
            gronwallBound_mono (by norm_num) heps hrate ht.2
          _ <= jacobiJetBound C U D (n + 1) :=
            jacobi_jet_bound_step_le C U D n
      have hnewTime : forall t, t ∈ Icc (0 : Real) 1 ->
          Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                ((IntrinsicJacobiJetAtom.bTime (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, t))
                ((IntrinsicJacobiJetAtom.bTime (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, t))) <=
            jacobiJetBound C U D (n + 1) := by
        intro t ht
        calc
          Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                ((IntrinsicJacobiJetAtom.bTime (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, t))
                ((IntrinsicJacobiJetAtom.bTime (n + 1)).eval
                  (I := I) P.metric hEnorm p u a b (r, t))) <=
              gronwallBound 0 (jacobiJetGrowthRate C U)
                (jacobiJetForcingBound C U (jacobiJetBound C U D n) n) t := by
            change Real.sqrt
              (P.metric.inner
                (intrinsicLaunch3 (I := I) P.metric hEnorm p u a b ((r, 0), t))
                (Geometry.Riemannian.Variation.covSnd
                  (I := I) P.metric
                  (fun s t => intrinsicLaunch3
                    (I := I) P.metric hEnorm p u a b ((s, 0), t))
                  (fun s t => intrinsicLaunchJet
                    (I := I) P.metric hEnorm p u a b (n + 1) (s, t)) r t)
                (Geometry.Riemannian.Variation.covSnd
                  (I := I) P.metric
                  (fun s t => intrinsicLaunch3
                    (I := I) P.metric hEnorm p u a b ((s, 0), t))
                  (fun s t => intrinsicLaunchJet
                    (I := I) P.metric hEnorm p u a b (n + 1) (s, t)) r t)) <=
                gronwallBound 0 (jacobiJetGrowthRate C U)
                  (jacobiJetForcingBound C U (jacobiJetBound C U D n) n) t
            simpa only [jacobiJetGrowthRate] using hpair.2 t ht
          _ <= gronwallBound 0 (jacobiJetGrowthRate C U)
              (jacobiJetForcingBound C U (jacobiJetBound C U D n) n) 1 :=
            gronwallBound_mono (by norm_num) heps hrate ht.2
          _ <= jacobiJetBound C U D (n + 1) :=
            jacobi_jet_bound_step_le C U D n
      constructor
      · intro k hk t ht
        rcases Nat.lt_or_eq_of_le hk with hklt | rfl
        · exact (hprev.1 k (Nat.lt_succ_iff.mp hklt) t ht).trans
            (jacobi_jet_bound_le_succ C U D n)
        · exact hnewPos t ht
      · intro k hk t ht
        rcases Nat.lt_or_eq_of_le hk with hklt | rfl
        · exact (hprev.2 k (Nat.lt_succ_iff.mp hklt) t ht).trans
            (jacobi_jet_bound_le_succ C U D n)
        · exact hnewTime t ht
theorem intrinsic_metric_jet_le_of_local_order
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) P)
    (hconn : letI : TopologicalSpace P.M := P.topology; ConnectedSpace P.M)
    (p : P.M) {A : Real}
    (N : Nat) (C : Nat -> Real) (hC : forall k : Nat, 0 <= C k)
    (hN : forall k : Nat, k <= N ->
      HasLocalCurvDerivBound (I := I) P p A k (C k))
    (u a b : E) (n : Nat) {U D : Real} (hD : 0 ≤ D) (hAU : U ≤ A) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    letI : IsManifold I 1 P.M :=
      IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : T2Space P.M := P.t2
    letI : T2Space (TangentBundle I P.M) := P.t2TangentBundle
    letI : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
      P.riemBundle (I := I)
    letI : (x : P.M) → InnerProductSpace Real (TangentSpace I x) :=
      P.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun x : P.M => TangentSpace I x) :=
      P.riemBundle_cont (I := I)
    letI : EMetricSpace P.M := P.emetricSpace (I := I)
    letI : CompleteSpace P.M :=
      MetricComplete.complete (I := I) P hcomplete
    letI : ConnectedSpace P.M := hconn
    let hEnorm : ∀ (x : P.M) (v : TangentSpace I x),
        ‖v‖ₑ = ENNReal.ofReal
          (Real.sqrt (P.metric.inner x v v)) := by
      intro x v
      with_unfolding_all
        exact
          Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := I) P.metric x v
    n + 1 ≤ N →
    Real.sqrt (P.metric.inner p u u) ≤ U →
    Real.sqrt (P.metric.inner p a a) ≤ D →
    Real.sqrt (P.metric.inner p b b) ≤ D →
    |intrinsicMetricJet (I := I) P.metric hEnorm p u a b n 0| ≤
      2 ^ n * jacobiJetBound C U D n ^ 2 := by
  let _ : TopologicalSpace P.M := P.topology
  let _ : ChartedSpace H P.M := P.charted
  let _ : IsManifold I ∞ P.M := P.smooth
  let _ : IsManifold I 1 P.M :=
    IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
  let _ : SigmaCompactSpace P.M := P.sigmaCompact
  let _ : T2Space P.M := P.t2
  let _ : T2Space (TangentBundle I P.M) := P.t2TangentBundle
  let _ : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
    P.riemBundle (I := I)
  let _ : (x : P.M) → InnerProductSpace Real (TangentSpace I x) :=
    P.riemInner (I := I)
  let _ : IsContinuousRiemannianBundle E
      (fun x : P.M => TangentSpace I x) :=
    P.riemBundle_cont (I := I)
  let _ : EMetricSpace P.M := P.emetricSpace (I := I)
  let _ : CompleteSpace P.M :=
    MetricComplete.complete (I := I) P hcomplete
  let _ : ConnectedSpace P.M := hconn
  let hEnorm : ∀ (x : P.M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal
        (Real.sqrt (P.metric.inner x v v)) := by
    intro x v
    with_unfolding_all
      exact
        Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := I) P.metric x v
  dsimp only
  intro hnN hu ha hb
  have hjets :=
    intrinsic_jacobi_jets_le_local_order (I := I) P hcomplete hconn p
      (R := 0) (U := U) (D := D) (A := A) hD hAU N C hC hN u
      (by simpa using hu)
      n hnN a b ha hb 0 (by simp)
  apply intrinsic_metric_jet_abs_le (I := I) P.metric hEnorm p u a b n 0
    (jacobiJetBound C U D n) (jacobi_jet_bound_nonneg C hD n)
  intro k hk
  simpa only [IntrinsicJacobiJetAtom.eval, intrinsicLaunchJet] using
    hjets.1 k hk 1 (by constructor <;> norm_num)

theorem intrinsic_frame_metric_iterated_fderiv_norm_le_local_order
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) P)
    (hconn : letI : TopologicalSpace P.M := P.topology; ConnectedSpace P.M)
    (p : P.M) {A : Real}
    (N : Nat) (C : Nat -> Real) (hC : forall k : Nat, 0 <= C k)
    (hN : forall k : Nat, k <= N ->
      HasLocalCurvDerivBound (I := I) P p A k (C k))
    (z : E) (n : Nat) (U : Real) (hAU : U ≤ A)
    (hzU : ‖z‖ ≤ U) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    letI : IsManifold I 1 P.M :=
      IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    letI : T2Space P.M := P.t2
    letI : T2Space (TangentBundle I P.M) := P.t2TangentBundle
    letI : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
      P.riemBundle (I := I)
    letI : (x : P.M) → InnerProductSpace Real (TangentSpace I x) :=
      P.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun x : P.M => TangentSpace I x) :=
      P.riemBundle_cont (I := I)
    letI : EMetricSpace P.M := P.emetricSpace (I := I)
    letI : CompleteSpace P.M :=
      MetricComplete.complete (I := I) P hcomplete
    letI : ConnectedSpace P.M := hconn
    let hEnorm : ∀ (x : P.M) (v : TangentSpace I x),
        ‖v‖ₑ = ENNReal.ofReal
          (Real.sqrt (P.metric.inner x v v)) := by
      intro x v
      with_unfolding_all
        exact
          Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := I) P.metric x v
    n + 1 ≤ N →
      ContDiffAt Real ∞
        (intrinsicFrameMetric (I := I) P.metric hEnorm p) z →
      ‖iteratedFDeriv Real n
          (intrinsicFrameMetric (I := I) P.metric hEnorm p) z‖ ≤
        ContinuousMultilinearMap.polarConst n *
          (2 * (2 ^ n * jacobiJetBound C U 1 n ^ 2)) := by
  let _ : TopologicalSpace P.M := P.topology
  let _ : ChartedSpace H P.M := P.charted
  let _ : IsManifold I ∞ P.M := P.smooth
  let _ : IsManifold I 1 P.M :=
    IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide)
  let _ : SigmaCompactSpace P.M := P.sigmaCompact
  let _ : T2Space P.M := P.t2
  let _ : T2Space (TangentBundle I P.M) := P.t2TangentBundle
  let _ : RiemannianBundle (fun x : P.M => TangentSpace I x) :=
    P.riemBundle (I := I)
  let _ : (x : P.M) → InnerProductSpace Real (TangentSpace I x) :=
    P.riemInner (I := I)
  let _ : IsContinuousRiemannianBundle E
      (fun x : P.M => TangentSpace I x) :=
    P.riemBundle_cont (I := I)
  let _ : EMetricSpace P.M := P.emetricSpace (I := I)
  let _ : CompleteSpace P.M :=
    MetricComplete.complete (I := I) P hcomplete
  let _ : ConnectedSpace P.M := hconn
  let hEnorm : ∀ (x : P.M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal
        (Real.sqrt (P.metric.inner x v v)) := by
    intro x v
    with_unfolding_all
      exact
        Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := I) P.metric x v
  dsimp only
  intro hnN hsmooth
  let A :=
    iteratedFDeriv Real n
      (intrinsicFrameMetric (I := I) P.metric hEnorm p) z
  let S : Real := 2 ^ n * jacobiJetBound C U 1 n ^ 2
  have hS : 0 ≤ S := by
    exact mul_nonneg (by positivity) (sq_nonneg _)
  have htwoS : 0 ≤ 2 * S := mul_nonneg (by norm_num) hS
  have hAsymm : A.IsSymmetric := by
    intro σ
    exact iterFDeriv_perm hsmooth σ
  have hdiag :
      ∀ a : E, ‖a‖ ≤ 1 → ‖A (fun _ => a)‖ ≤ 2 * S := by
    intro a ha
    let B : E →L[Real] E →L[Real] Real := A (fun _ => a)
    have hBsymm : ∀ v w : E, B v w = B w v := by
      intro v w
      have hmetric :
          (fun y : E =>
              intrinsicFrameMetric (I := I) P.metric hEnorm p y v w) =
            fun y : E =>
              intrinsicFrameMetric (I := I) P.metric hEnorm p y w v := by
        funext y
        rw [intrinsicFrameMetric_apply, intrinsicFrameMetric_apply]
        exact P.metric.symm _ _ _
      calc
        B v w =
            iteratedFDeriv Real n
              (fun y : E =>
                intrinsicFrameMetric (I := I) P.metric hEnorm p y v w) z
              (fun _ => a) := by
          exact (iterFDeriv_apply₂ hsmooth n v w (fun _ => a)).symm
        _ = iteratedFDeriv Real n
              (fun y : E =>
                intrinsicFrameMetric (I := I) P.metric hEnorm p y w v) z
              (fun _ => a) := by rw [hmetric]
        _ = B w v :=
          iterFDeriv_apply₂ hsmooth n w v (fun _ => a)
    have hBdiag : ∀ b : E, ‖b‖ ≤ 1 → |B b b| ≤ S := by
      intro b hb
      have hzu :
          Real.sqrt
              (P.metric.inner p
                (normalFrame (I := I) P.metric p z)
                (normalFrame (I := I) P.metric p z)) ≤ U := by
        simpa only [normalFrame_sqrt] using hzU
      have hau :
          Real.sqrt
              (P.metric.inner p
                (normalFrame (I := I) P.metric p a)
                (normalFrame (I := I) P.metric p a)) ≤ 1 := by
        simpa only [normalFrame_sqrt] using ha
      have hbu :
          Real.sqrt
              (P.metric.inner p
                (normalFrame (I := I) P.metric p b)
                (normalFrame (I := I) P.metric p b)) ≤ 1 := by
        simpa only [normalFrame_sqrt] using hb
      have hjet :=
        intrinsic_metric_jet_le_of_local_order (I := I) P hcomplete hconn p N C hC hN
          (normalFrame (I := I) P.metric p z)
          (normalFrame (I := I) P.metric p a)
          (normalFrame (I := I) P.metric p b) n
          (U := U) (D := 1) (by norm_num) hAU hnN hzu hau hbu
      change
        |iteratedFDeriv Real n
            (intrinsicFrameMetric (I := I) P.metric hEnorm p) z
            (fun _ => a) b b| ≤ S
      rw [intrinsicMetric_diag_jet (I := I) P.metric hEnorm p z a b n
        hsmooth]
      exact hjet
    have hB :=
      ContinuousLinearMap.opNorm_le_diag2 B hBsymm hS hBdiag
    simpa only [B] using hB
  have hbound :=
    ContinuousMultilinearMap.opNorm_le_diag_unit
      hAsymm htwoS hdiag
  simpa only [A, S] using hbound
omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem exists_forall_le_hasLocalCurvDerivBound_of_curvDerivNorm_eventually
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hjets : ∀ A : Real, 0 < A → ∀ p : Nat, ∃ C : Real, 0 ≤ C ∧
      ∀ᶠ i in Filter.atTop,
        let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
        let _ : ChartedSpace H (X.obj i).M := (X.obj i).charted
        let _ : IsManifold I ∞ (X.obj i).M := (X.obj i).smooth
        let _ : T2Space (X.obj i).M := (X.obj i).t2
        let _ : SigmaCompactSpace (X.obj i).M := (X.obj i).sigmaCompact
        ∀ x : (X.obj i).M,
          riemannianEDistOf (I := I) (X.obj i).metric (X.obj i).basepoint x ≤
            ENNReal.ofReal A → curvDerivNorm (I := I) p (X.obj i).metric x ≤ C)
    (A : Real) (hA : 0 < A) (N : Nat) :
    ∃ C : Nat → Real, (∀ k : Nat, 0 ≤ C k) ∧
      ∀ᶠ i in Filter.atTop,
        ∀ k : Nat, k ≤ N →
          HasLocalCurvDerivBound (I := I) (X.obj i) (X.obj i).basepoint A k (C k) := by
  classical
  choose C hC hCbound using fun k : Nat => hjets A hA k
  refine ⟨C, hC, ?_⟩
  have hsta : ∀ᶠ i in Filter.atTop,
      ∀ k ∈ Finset.range (N + 1),
        HasLocalCurvDerivBound (I := I) (X.obj i) (X.obj i).basepoint A k (C k) := by
    rw [Filter.eventually_all_finset]
    intro k _
    exact hCbound k
  refine hsta.mono fun i hi k hk => hi k ?_
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
theorem exists_eventually_intrinsicFrameMetric_iteratedFDeriv_norm_le_of_curvDerivNorm_eventually
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ i : Nat,
      letI : TopologicalSpace (X.obj i).M := (X.obj i).topology
      ConnectedSpace (X.obj i).M)
    (hjets : ∀ A : Real, 0 < A → ∀ p : Nat, ∃ C : Real, 0 ≤ C ∧
      ∀ᶠ i in Filter.atTop,
        let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
        let _ : ChartedSpace H (X.obj i).M := (X.obj i).charted
        let _ : IsManifold I ∞ (X.obj i).M := (X.obj i).smooth
        let _ : T2Space (X.obj i).M := (X.obj i).t2
        let _ : SigmaCompactSpace (X.obj i).M := (X.obj i).sigmaCompact
        ∀ x : (X.obj i).M,
          riemannianEDistOf (I := I) (X.obj i).metric (X.obj i).basepoint x ≤
            ENNReal.ofReal A → curvDerivNorm (I := I) p (X.obj i).metric x ≤ C)
    (A : Real) (hA : 0 < A) (n : Nat) {U : Real} (hUA : U ≤ A) :
    ∃ Cb : Real, 0 ≤ Cb ∧
      ∀ᶠ i in Filter.atTop,
        letI : TopologicalSpace (X.obj i).M := (X.obj i).topology
        letI : ChartedSpace H (X.obj i).M := (X.obj i).charted
        letI : IsManifold I ∞ (X.obj i).M := (X.obj i).smooth
        letI : IsManifold I 1 (X.obj i).M :=
          IsManifold.of_le (I := I) (M := (X.obj i).M) (n := ∞) (by decide)
        letI : SigmaCompactSpace (X.obj i).M := (X.obj i).sigmaCompact
        letI : T2Space (X.obj i).M := (X.obj i).t2
        letI : T2Space (TangentBundle I (X.obj i).M) := (X.obj i).t2TangentBundle
        letI : RiemannianBundle (fun x : (X.obj i).M => TangentSpace I x) :=
          (X.obj i).riemBundle (I := I)
        letI : (x : (X.obj i).M) → InnerProductSpace Real (TangentSpace I x) :=
          (X.obj i).riemInner (I := I)
        letI : IsContinuousRiemannianBundle E
            (fun x : (X.obj i).M => TangentSpace I x) :=
          (X.obj i).riemBundle_cont (I := I)
        letI : EMetricSpace (X.obj i).M := (X.obj i).emetricSpace (I := I)
        letI : CompleteSpace (X.obj i).M :=
          MetricComplete.complete (I := I) (X.obj i) (hcomplete.complete i)
        letI : ConnectedSpace (X.obj i).M := hconn i
        let hEnorm : ∀ (x : (X.obj i).M) (v : TangentSpace I x),
            ‖v‖ₑ = ENNReal.ofReal
              (Real.sqrt ((X.obj i).metric.inner x v v)) := by
          intro x v
          with_unfolding_all
            exact
              Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
                (I := I) (X.obj i).metric x v
        ∀ z : E, ‖z‖ ≤ U →
          ContDiffAt Real ∞
            (intrinsicFrameMetric (I := I) (X.obj i).metric hEnorm
              (X.obj i).basepoint) z →
          ‖iteratedFDeriv Real n
            (intrinsicFrameMetric (I := I) (X.obj i).metric hEnorm
              (X.obj i).basepoint) z‖ ≤ Cb := by
  classical
  obtain ⟨C, hC, hsta⟩ :=
    exists_forall_le_hasLocalCurvDerivBound_of_curvDerivNorm_eventually
      (I := I) X hjets A hA (n + 1)
  refine ⟨ContinuousMultilinearMap.polarConst n *
      (2 * (2 ^ n * jacobiJetBound C U 1 n ^ 2)), ?_, ?_⟩
  · exact mul_nonneg (ContinuousMultilinearMap.polarConst_nonneg n)
      (mul_nonneg (by norm_num)
        (mul_nonneg (pow_nonneg (by norm_num) n) (sq_nonneg _)))
  · refine hsta.mono fun i hi => ?_
    let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
    let _ : ChartedSpace H (X.obj i).M := (X.obj i).charted
    let _ : IsManifold I ∞ (X.obj i).M := (X.obj i).smooth
    let _ : IsManifold I 1 (X.obj i).M :=
      IsManifold.of_le (I := I) (M := (X.obj i).M) (n := ∞) (by decide)
    let _ : SigmaCompactSpace (X.obj i).M := (X.obj i).sigmaCompact
    let _ : T2Space (X.obj i).M := (X.obj i).t2
    let _ : T2Space (TangentBundle I (X.obj i).M) := (X.obj i).t2TangentBundle
    let _ : RiemannianBundle (fun x : (X.obj i).M => TangentSpace I x) :=
      (X.obj i).riemBundle (I := I)
    let _ : (x : (X.obj i).M) → InnerProductSpace Real (TangentSpace I x) :=
      (X.obj i).riemInner (I := I)
    let _ : IsContinuousRiemannianBundle E
        (fun x : (X.obj i).M => TangentSpace I x) :=
      (X.obj i).riemBundle_cont (I := I)
    let _ : EMetricSpace (X.obj i).M := (X.obj i).emetricSpace (I := I)
    let _ : CompleteSpace (X.obj i).M :=
      MetricComplete.complete (I := I) (X.obj i) (hcomplete.complete i)
    let _ : ConnectedSpace (X.obj i).M := hconn i
    intro hEnorm z hz hcd
    exact intrinsic_frame_metric_iterated_fderiv_norm_le_local_order (I := I)
      (X.obj i) (hcomplete.complete i) (hconn i) (X.obj i).basepoint
      (n + 1) C hC (fun k hk => hi k hk) z n U hUA hz
      (le_refl (n + 1)) hcd
end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Metric/LocalJetBounds.lean ======
