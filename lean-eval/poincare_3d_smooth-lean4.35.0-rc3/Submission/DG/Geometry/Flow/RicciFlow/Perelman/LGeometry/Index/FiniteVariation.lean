-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/ParallelTransport/Naturality/PullbackLocalIsoDifferentiable.lean, DifferentialGeometry/Geometry/Comparison/Variation/EndpointAccelerationSum.lean, DifferentialGeometry/Geometry/Comparison/Variation/Field/PrescribedEndpoints.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Regularized/LagrangianRegularity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/AdaptedField/ExistenceIcc.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Hamilton/TraceIntegralGeodesic.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Index/MinimizerNonnegativitySum.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Index/FiniteVariation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Connection.ParallelTransport.Naturality.PullbackLocalIso
import Submission.DG.Topology.Manifold.LocalDiffeomorph.Open
import Submission.DG.Geometry.Connection.ParallelTransport.Naturality.Pullback
import Submission.DG.Geometry.Connection.OpenTarget
import Submission.DG.Geometry.Metric.Pullback.Local
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Opens
import Submission.DG.Topology.Manifold.OpenTarget
import Mathlib.Algebra.BigOperators.Fin
import Submission.DG.Geometry.Comparison.Variation.EndpointAccelerationGerm
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.PiecewiseNonnegativity
import Submission.DG.Geometry.Connection.ParallelTransport.Derivative.MFDerivAlongCurve
import Submission.DG.Topology.Manifold.CurveExtension
import Submission.DG.Topology.Manifold.SmoothInterval
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.FirstVariation
import Submission.DG.Analysis.Integration.Measure.Parametric.FiniteIntegral
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Defs
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.Regularized
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.AdaptedField.Existence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Hamilton.TraceIntegral
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Hamilton.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.MinimizerNonnegativity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Defs
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.MovingEndpointSecondVariation
import Submission.DG.Geometry.Comparison.Variation.SecondVariation.Minimizer
import Submission.DG.Geometry.Curvature.Bounds.ScalarNorm
import Submission.DG.Geometry.Curvature.Naturality.Pullback.LocalCross
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.Trace
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.Congruence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.AdaptedCutoffTrace
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.Algebra
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.Integrability

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/ParallelTransport/Naturality/PullbackLocalIsoDifferentiable.lean ======
section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

open Bundle Filter _root_.Manifold Set TopologicalSpace
open scoped _root_.Topology _root_.Manifold ContDiff
open DifferentialGeometry.Geometry.Riemannian.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [CompleteSpace F] [NeZero (Module.finrank ℝ F)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  [FiniteDimensional ℝ F] [CompleteSpace F] [NeZero (Module.finrank ℝ F)] in
private theorem tangent_trivialization_open
    (U : Opens M) (a x : U)
    (hx : (x : M) ∈ (chartAt H (a : M)).source) :
    (trivializationAt E (TangentSpace I (M := U)) a).continuousLinearMapAt ℝ x =
      (trivializationAt E (TangentSpace I (M := M)) (a : M)).continuousLinearMapAt
        ℝ (x : M) := by
  have hxU : x ∈ (chartAt H a).source := by
    rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
    exact hx
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hxU,
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx,
    tangentCoordChange_opens x a x (mem_chart_source H (x : M))]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  [CompleteSpace F] [NeZero (Module.finrank ℝ F)] in
theorem covDerivAlong_map_localIso_of_mdifferentiableAt
    [I.Boundaryless] [J.Boundaryless] [T2Space M] [T2Space N]
    (g : SmoothRiemannianMetric I M) (g' : SmoothRiemannianMetric J N)
    {f : M → N} (hld : IsLocalDiffeomorph I J ∞ f)
    (hpres : ∀ (x : M) (v w : TangentSpace I x),
      g.inner x v w = g'.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w))
    (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t)) (t : ℝ)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hV : DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t) :
    mfderiv I J f (γ t) (covDerivAlong (I := I) g γ V t) =
      covDerivAlong (I := J) g' (fun s => f (γ s))
        (fun s => mfderiv I J f (γ s) (V s)) t := by
  classical
  obtain ⟨Φ, htΦ, hfΦ⟩ := hld (γ t)
  let U : Opens M :=
    ⟨Φ.source ∩ (chartAt H (γ t)).source,
      Φ.open_source.inter (chartAt H (γ t)).open_source⟩
  have hUΦ : (U : Set M) ⊆ Φ.source := fun _ hx => hx.1
  let Un : Opens N :=
    ⟨(Φ : M → N) '' (U : Set M), image_opens_isOpen Φ hUΦ⟩
  let Ψ : Diffeomorph I J U Un ∞ :=
    PartialDiffeomorph.toOpensDiffeo Φ hUΦ
  let γtU : U := ⟨γ t, htΦ, mem_chart_source H (γ t)⟩
  let γU : ℝ → U := fun s =>
    if hs : γ s ∈ (U : Set M) then ⟨γ s, hs⟩ else γtU
  let VU : ∀ s, TangentSpace I (γU s) := fun s => V s
  have hmem : ∀ᶠ s in 𝓝 t, γ s ∈ (U : Set M) :=
    hγ.continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds γtU.property)
  have hγU_val : (fun s => ((γU s : U) : M)) =ᶠ[𝓝 t] γ := by
    filter_upwards [hmem] with s hs
    simp only [γU, dite_eq_left hs]
  have hγU_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I γU t := by
    apply (DifferentialGeometry.Topology.mdifferentiableAt_subtypeVal_comp_iff U γU t).mp
    exact hγU_val.mdifferentiableAt_iff.mpr hγ
  have hΦmfd : ∀ x : U,
      mfderiv I J (Φ : M → N) (x : M) = mfderiv I J f (x : M) := by
    intro x
    have heq : f =ᶠ[𝓝 (x : M)] (Φ : M → N) :=
      Filter.eventuallyEq_of_mem
        (Φ.open_source.mem_nhds x.property.1) hfΦ
    exact heq.mfderiv_eq.symm
  have hmetric :
      g.restrictOpen (I := I) U =
        Diffeomorph.pullbackMetricCross (I := I) (J := J)
          (g'.restrictOpen (I := J) Un) Ψ := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    dsimp only [Ψ]
    rw [SmoothRiemannianMetric.restrictOpen_inner,
      Diffeomorph.pullbackMetricCross_inner,
      SmoothRiemannianMetric.restrictOpen_inner,
      PartialDiffeomorph.mfderiv_toOpensDiffeo,
      PartialDiffeomorph.mfderiv_toOpensDiffeo,
      hΦmfd x]
    change g.inner (x : M) v w =
      g'.inner ((Ψ x : Un) : N)
        (mfderiv I J f (x : M) v) (mfderiv I J f (x : M) w)
    have hval : ((Ψ x : Un) : N) = f (x : M) := by
      change (Φ : M → N) (x : M) = f (x : M)
      exact (hfΦ x.property.1).symm
    rw [hval]
    exact hpres (x : M) v w
  have hVU : DifferentiableAt ℝ (chartRepAt (I := I) γU VU t) t := by
    have h1 : chartRepAt (I := I) γU VU t =ᶠ[𝓝 t]
        chartRepAt (I := I) (fun s => ((γU s : U) : M)) VU t := by
      have hn : ∀ᶠ s in 𝓝 t,
          ((γU s : U) : M) ∈ (chartAt H ((γU t : U) : M)).source :=
        (((continuous_subtype_val.continuousAt.comp hγU_diff.continuousAt).tendsto).eventually
          ((chartAt H ((γU t : U) : M)).open_source.mem_nhds
            (mem_chart_source H ((γU t : U) : M))))
      filter_upwards [hn] with s hs
      change (trivializationAt E (TangentSpace I (M := U)) (γU t)).continuousLinearMapAt
          ℝ (γU s) (VU s) =
        (trivializationAt E (TangentSpace I (M := M)) ((γU t : U) : M)).continuousLinearMapAt
          ℝ ((γU s : U) : M) (VU s)
      exact congrArg (fun L => L (VU s))
        (tangent_trivialization_open (I := I) U (γU t) (γU s) hs)
    have h2 : chartRepAt (I := I) (fun s => ((γU s : U) : M)) VU t =ᶠ[𝓝 t]
        chartRepAt (I := I) γ V t :=
      chartRep_congr_curve (I := I)
        (γ := fun s => ((γU s : U) : M)) (γ' := γ) VU V hγU_val
        (Filter.Eventually.of_forall fun _ => rfl)
    exact ((h1.trans h2).differentiableAt_iff).mpr hV
  have hnat := covDerivAlong_pullback (I := I) (J := J)
    (g'.restrictOpen (I := J) Un) Ψ γU VU t hγU_diff hVU
  have hleft : (covDerivAlong (I := I) g γ V t : E) =
      (covDerivAlong (I := I)
        (Diffeomorph.pullbackMetricCross (I := I) (J := J)
          (g'.restrictOpen (I := J) Un) Ψ) γU VU t : E) := by
    rw [← hmetric]
    rw [DifferentialGeometry.Geometry.covDerivAlong_restrictOpen g U γU VU t
      hγU_diff.continuousAt]
    exact covDerivAlong_congr_curve (I := I) (γ := γ) (γ' := Subtype.val ∘ γU) g V
      (fun s => VU s) hγU_val.symm
      (Filter.Eventually.of_forall fun _ => rfl)
  have hΨmf : mfderiv I J f (γ t) = mfderiv I J (Ψ : U → Un) (γU t) := by
    ext v
    change mfderiv I J f (γ t) v =
      mfderiv I J (PartialDiffeomorph.toOpensDiffeo Φ hUΦ : U → Un) (γU t) v
    rw [PartialDiffeomorph.mfderiv_toOpensDiffeo Φ hUΦ (γU t) v]
    rw [show ((γU t : U) : M) = γ t from hγU_val.eq_of_nhds, hΦmfd γtU]
    rfl
  have hfield : ∀ᶠ s in 𝓝 t,
      ((mfderiv I J (Ψ : U → Un) (γU s) (VU s)) : F) =
        ((mfderiv I J f (γ s) (V s)) : F) := by
    filter_upwards [hmem] with s hs
    rw [PartialDiffeomorph.mfderiv_toOpensDiffeo Φ hUΦ (γU s) (VU s)]
    rw [show ((γU s : U) : M) = γ s from by simp only [γU, dite_eq_left hs],
      hΦmfd ⟨γ s, hs⟩]
    rfl
  have hcont : ContinuousAt (fun s : ℝ => Ψ (γU s)) t :=
    Ψ.contMDiff_toFun.continuous.continuousAt.comp hγU_diff.continuousAt
  have hmap : (fun s => ((Ψ (γU s) : Un) : N)) =ᶠ[𝓝 t] (fun s => f (γ s)) := by
    filter_upwards [hmem] with s hs
    dsimp only [Ψ]
    have hγUs : ((γU s : U) : M) = γ s := by simp only [γU, dite_eq_left hs]
    change (Φ : M → N) ((γU s : U) : M) = f (γ s)
    rw [hγUs]
    exact (hfΦ hs.1).symm
  let A : TangentSpace I (γU t) := covDerivAlong (I := I)
    (Diffeomorph.pullbackMetricCross (I := I) (J := J)
      (g'.restrictOpen (I := J) Un) Ψ) γU VU t
  let Wt : ∀ s, TangentSpace J (Ψ (γU s)) :=
    fun s => mfderiv I J (Ψ : U → Un) (γU s) (VU s)
  have hstep1 : mfderiv I J f (γ t) (covDerivAlong (I := I) g γ V t) =
      mfderiv I J (Ψ : U → Un) (γU t) A := by
    rw [hleft, hΨmf]
    rfl
  have hstep2 : mfderiv I J (Ψ : U → Un) (γU t) A =
      covDerivAlong (I := J) (g'.restrictOpen (I := J) Un)
        (fun s => Ψ (γU s)) Wt t := hnat
  have hstep3 : covDerivAlong (I := J) (g'.restrictOpen (I := J) Un)
        (fun s => Ψ (γU s)) Wt t =
      covDerivAlong (I := J) g' (fun s => ((Ψ (γU s) : Un) : N)) Wt t :=
    DifferentialGeometry.Geometry.covDerivAlong_restrictOpen g' Un
      (fun s => Ψ (γU s)) Wt t hcont
  have hstep4 : covDerivAlong (I := J) g' (fun s => ((Ψ (γU s) : Un) : N)) Wt t =
      covDerivAlong (I := J) g' (fun s => f (γ s))
        (fun s => mfderiv I J f (γ s) (V s)) t :=
    covDerivAlong_congr_curve (I := J) g'
      (γ := fun s => ((Ψ (γU s) : Un) : N))
      (γ' := fun s => f (γ s)) Wt
      (fun s => mfderiv I J f (γ s) (V s)) hmap hfield
  exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))

end DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

end

noncomputable section

namespace DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

open Bundle Filter Set TopologicalSpace
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

theorem covDerivAlong_map_of_local_isometry_on_of_mdifferentiableAt
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : IsLocalDiffeomorphOn I J ∞ f U)
    (hmetric : ∀ (x : M), x ∈ U → ∀ v w : TangentSpace I x,
      g.inner x v w = h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w))
    (gamma : ℝ → M) (V : ∀ s, TangentSpace I (gamma s)) {t : ℝ}
    (ht : gamma t ∈ U) (hgamma : MDifferentiableAt 𝓘(ℝ, ℝ) I gamma t)
    (hV : DifferentiableAt ℝ (chartRepAt (I := I) gamma V t) t) :
    mfderiv I J f (gamma t) (covDerivAlong g gamma V t) =
      covDerivAlong h (fun s ↦ f (gamma s))
        (fun s ↦ mfderiv I J f (gamma s) (V s)) t := by
  classical
  let O : Opens M := ⟨U, hU⟩
  let gammaO : ℝ → O := fun s ↦
    if hs : gamma s ∈ U then ⟨gamma s, hs⟩ else ⟨gamma t, ht⟩
  let VO : ∀ s, TangentSpace I (gammaO s) := fun s ↦ V s
  have hmem : ∀ᶠ s in 𝓝 t, gamma s ∈ U :=
    hgamma.continuousAt.preimage_mem_nhds (hU.mem_nhds ht)
  have heq : (fun s ↦ (gammaO s : M)) =ᶠ[𝓝 t] gamma := by
    filter_upwards [hmem] with s hs
    simp only [gammaO, dite_eq_left hs]
  have hgammaO : MDifferentiableAt 𝓘(ℝ, ℝ) I gammaO t := by
    apply (DifferentialGeometry.Topology.mdifferentiableAt_subtypeVal_comp_iff O gammaO t).mp
    exact heq.mdifferentiableAt_iff.mpr hgamma
  have hfO : IsLocalDiffeomorph I J ∞ (fun x : O ↦ f (x : M)) :=
    DifferentialGeometry.isLocalDiffeomorph_restrict_open O hf
  have hmetricO (x : O) (v w : TangentSpace I x) :
      (g.restrictOpen O).inner x v w =
        h.inner (f x) (mfderiv I J (fun y : O ↦ f (y : M)) x v)
          (mfderiv I J (fun y : O ↦ f (y : M)) x w) := by
    change g.inner (x : M) v w = _
    rw [DifferentialGeometry.mfderiv_restrict_open (I := I) (J := J) f O x]
    exact hmetric x x.2 v w
  have hVO : DifferentiableAt ℝ (chartRepAt (I := I) gammaO VO t) t := by
    have hchart : chartRepAt (I := I) gammaO VO t =ᶠ[𝓝 t]
        chartRepAt (I := I) (fun s ↦ (gammaO s : M)) VO t := by
      have hn : ∀ᶠ s in 𝓝 t,
          (gammaO s : M) ∈ (chartAt H (gammaO t : M)).source :=
        (continuous_subtype_val.continuousAt.comp hgammaO.continuousAt).eventually
          ((chartAt H (gammaO t : M)).open_source.mem_nhds
            (mem_chart_source H (gammaO t : M)))
      filter_upwards [hn] with s hs
      change (trivializationAt E (TangentSpace I (M := O)) (gammaO t)).continuousLinearMapAt
          ℝ (gammaO s) (VO s) =
        (trivializationAt E (TangentSpace I (M := M)) (gammaO t : M)).continuousLinearMapAt
          ℝ (gammaO s : M) (VO s)
      exact congrArg (fun L => L (VO s))
        (tangent_trivialization_open O (gammaO t) (gammaO s) hs)
    have hrep := chartRep_congr_curve (I := I)
      (γ := fun s ↦ (gammaO s : M)) (γ' := gamma) VO V heq
      (Eventually.of_forall fun _ ↦ rfl)
    exact ((hchart.trans hrep).differentiableAt_iff).mpr hV
  have hnat := covDerivAlong_map_localIso_of_mdifferentiableAt (g.restrictOpen O) h hfO hmetricO
    gammaO VO t hgammaO hVO
  have hleft : (covDerivAlong (g.restrictOpen O) gammaO VO t : E) =
      covDerivAlong g gamma V t :=
    (DifferentialGeometry.Geometry.covDerivAlong_restrictOpen g O gammaO VO t
      hgammaO.continuousAt).trans
        (covDerivAlong_congr_curve g VO V heq (Eventually.of_forall fun _ ↦ rfl))
  have hmf : (mfderiv I J (fun x : O ↦ f (x : M)) (gammaO t) : E →L[ℝ] F) =
      (mfderiv I J f (gamma t) : E →L[ℝ] F) := by
    have hrestrict : (mfderiv I J (fun x : O ↦ f (x : M)) (gammaO t) : E →L[ℝ] F) =
        (mfderiv I J f (gammaO t : M) : E →L[ℝ] F) :=
      DifferentialGeometry.mfderiv_restrict_open (I := I) (J := J) f O (gammaO t)
    have hpoint : (mfderiv I J f (gammaO t : M) : E →L[ℝ] F) =
        (mfderiv I J f (gamma t) : E →L[ℝ] F) := by
      congr 1
      exact heq.eq_of_nhds
    exact hrestrict.trans hpoint
  have hmap : (fun s ↦ f (gammaO s : M)) =ᶠ[𝓝 t] (fun s ↦ f (gamma s)) := by
    filter_upwards [heq] with s hs
    exact congrArg f hs
  have hfield : ∀ᶠ s in 𝓝 t,
      (mfderiv I J (fun x : O ↦ f (x : M)) (gammaO s) (VO s) : F) =
        mfderiv I J f (gamma s) (V s) := by
    filter_upwards [heq] with s hs
    rw [DifferentialGeometry.mfderiv_restrict_open]
    exact congrArg (fun x : M ↦ mfderiv I J f x (V s)) hs
  have hright := covDerivAlong_congr_curve h
    (fun s ↦ mfderiv I J (fun x : O ↦ f (x : M)) (gammaO s) (VO s))
    (fun s ↦ mfderiv I J f (gamma s) (V s)) hmap hfield
  have hstart : (mfderiv I J f (gamma t) (covDerivAlong g gamma V t) : F) =
      mfderiv I J (fun x : O ↦ f (x : M)) (gammaO t)
        (covDerivAlong (g.restrictOpen O) gammaO VO t) := by
    exact (congrArg (fun z : E ↦ (mfderiv I J f (gamma t) z : F)) hleft.symm).trans
      (congrArg (fun L : E →L[ℝ] F ↦ L (covDerivAlong (g.restrictOpen O) gammaO VO t))
        hmf.symm)
  exact hstart.trans (hnat.trans hright)

end DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

end
end
-- ====== end DifferentialGeometry/Geometry/Connection/ParallelTransport/Naturality/PullbackLocalIsoDifferentiable.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Variation/EndpointAccelerationSum.lean ======
section

open Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.Variation

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open scoped BigOperators

universe uM uE uH

theorem sum_variation_acceleration_boundary_eq_zero
    {n : ℕ} {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Fin (n + 1) → Type uM} [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    (g : (i : Fin (n + 1)) → ℝ → SmoothRiemannianMetric I (M i))
    (a b : Fin (n + 1) → ℝ)
    (f : (i : Fin (n + 1)) → ℝ → ℝ → M i)
    (hf : ∀ i : Fin n, ContMDiffAt 𝓘(ℝ, ℝ) I 2
      (fun e => f i.castSucc e (b i.castSucc)) 0)
    (F : (i : Fin n) → PartialDiffeomorph I I (M i.castSucc) (M i.succ) ∞)
    (hmetric : ∀ (i : Fin n) (x : M i.castSucc), x ∈ (F i).source →
      ∀ V W : TangentSpace I x,
      (g i.castSucc (b i.castSucc)).inner x V W =
        (g i.succ (a i.succ)).inner (F i x)
          (mfderiv I I (F i : M i.castSucc → M i.succ) x V)
          (mfderiv I I (F i : M i.castSucc → M i.succ) x W))
    (hjoin : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ i : Fin n,
      f i.castSucc e (b i.castSucc) ∈ (F i).source ∧
      F i (f i.castSucc e (b i.castSucc)) = f i.succ e (a i.succ))
    (hvelocity : ∀ i : Fin n,
      (mfderiv I I (F i : M i.castSucc → M i.succ) (f i.castSucc 0 (b i.castSucc))
        (mfderiv 𝓘(ℝ, ℝ) I (f i.castSucc 0) (b i.castSucc) 1) : E) =
          mfderiv 𝓘(ℝ, ℝ) I (f i.succ 0) (a i.succ) 1)
    (p : M 0) (hfirst : (fun e => f 0 e (a 0)) =ᶠ[𝓝 (0 : ℝ)] fun _ => p)
    (hlast : mfderiv 𝓘(ℝ, ℝ) I (f (Fin.last n) 0) (b (Fin.last n)) 1 = 0) :
    (∑ i : Fin (n + 1),
      ((g i (b i)).inner (f i 0 (b i))
        (covDerivAlong (I := I) (g i (b i)) (fun e => f i e (b i))
          (fun e => mfderiv 𝓘(ℝ, ℝ) I (fun z => f i z (b i)) e 1) 0)
        (mfderiv 𝓘(ℝ, ℝ) I (f i 0) (b i) 1) -
      (g i (a i)).inner (f i 0 (a i))
        (covDerivAlong (I := I) (g i (a i)) (fun e => f i e (a i))
          (fun e => mfderiv 𝓘(ℝ, ℝ) I (fun z => f i z (a i)) e 1) 0)
        (mfderiv 𝓘(ℝ, ℝ) I (f i 0) (a i) 1))) = 0 := by
  let A (i : Fin (n + 1)) (r : ℝ) := (g i r).inner (f i 0 r)
    (centralVariationAcceleration (g i r) (f i) r)
    (mfderiv 𝓘(ℝ, ℝ) I (f i 0) r 1)
  have hpair (i : Fin n) : A i.castSucc (b i.castSucc) = A i.succ (a i.succ) := by
    let gamma := fun e => f i.castSucc e (b i.castSucc)
    let delta := fun e => f i.succ e (a i.succ)
    let gl := g i.castSucc (b i.castSucc)
    let gr := g i.succ (a i.succ)
    have hmet (x : M i.castSucc) (hx : x ∈ (F i).source) (V W : TangentSpace I x) :
        gl.inner x V W = gr.inner (F i x)
          (mfderiv I I (F i : M i.castSucc → M i.succ) x V)
          (mfderiv I I (F i : M i.castSucc → M i.succ) x W) := by
      exact hmetric i x hx V W
    have hj : ∀ᶠ e in 𝓝 (0 : ℝ), gamma e ∈ (F i).source ∧ F i (gamma e) = delta e :=
      hjoin.mono (fun e he => he i)
    have hpoint : F i (gamma 0) = delta 0 := hj.self_of_nhds.2
    have hgamma : ContMDiffAt 𝓘(ℝ, ℝ) I 2 gamma 0 := hf i
    have hnat := covDerivAlong_map_of_local_isometry_on_of_mdifferentiableAt gl gr
      (F i).open_source (fun x => ⟨F i, x.property, fun _ _ => rfl⟩) hmet
      gamma (fun e => mfderiv 𝓘(ℝ, ℝ) I gamma e 1) hj.self_of_nhds.1
      (hgamma.mdifferentiableAt (by decide)) (differentiableAt_chartRepAt_curveVelocity hgamma)
    have hdiff : ∀ᶠ e in 𝓝 (0 : ℝ), MDifferentiableAt 𝓘(ℝ, ℝ) I gamma e := by
      filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by decide)).mp hgamma] with e he
      exact he.mdifferentiableAt (by decide)
    have hmapVelocity : ∀ᶠ e in 𝓝 (0 : ℝ),
        (mfderiv I I (F i : M i.castSucc → M i.succ) (gamma e)
          (mfderiv 𝓘(ℝ, ℝ) I gamma e 1) : E) =
            mfderiv 𝓘(ℝ, ℝ) I (fun z => F i (gamma z)) e 1 := by
      filter_upwards [hj, hdiff] with e he hde
      exact (mfderiv_comp_apply e ((F i).mdifferentiableAt (by simp) he.1) hde (1 : ℝ)).symm
    have hnatVelocity := hnat.trans (covDerivAlong_congr_curve gr
      (fun e => mfderiv I I (F i : M i.castSucc → M i.succ) (gamma e)
        (mfderiv 𝓘(ℝ, ℝ) I gamma e 1))
      (fun e => mfderiv 𝓘(ℝ, ℝ) I (fun z => F i (gamma z)) e 1)
      (EventuallyEq.refl _ _) hmapVelocity)
    have hendpoint :
        (centralVariationAcceleration gr (f i.succ) (a i.succ) : E) =
          covDerivAlong (I := I) gr (fun e => F i (gamma e))
            (fun e => mfderiv 𝓘(ℝ, ℝ) I (fun z => F i (gamma z)) e 1) 0 :=
      centralVariationAcceleration_eq_of_endpoint_germ gr (f i.succ) (a i.succ)
        (hj.mono (fun _ he => he.2.symm))
    have hacc : (mfderiv I I (F i : M i.castSucc → M i.succ) (gamma 0)
        (centralVariationAcceleration gl (f i.castSucc) (b i.castSucc)) : E) =
          centralVariationAcceleration gr (f i.succ) (a i.succ) :=
      hnatVelocity.trans hendpoint.symm
    change gl.inner (gamma 0)
      (centralVariationAcceleration gl (f i.castSucc) (b i.castSucc))
      (mfderiv 𝓘(ℝ, ℝ) I (f i.castSucc 0) (b i.castSucc) 1) =
      gr.inner (delta 0) (centralVariationAcceleration gr (f i.succ) (a i.succ))
        (mfderiv 𝓘(ℝ, ℝ) I (f i.succ 0) (a i.succ) 1)
    rw [hmet (gamma 0) hj.self_of_nhds.1, hacc, hvelocity i, hpoint]
  have hfirstA : A 0 (a 0) = 0 := by
    have hh := centralVariationAcceleration_eq_zero_of_eventually_constant
      (g 0 (a 0)) (f 0) (a 0) p hfirst
    simp only [A, hh, map_zero, zero_apply]
  have hlastA : A (Fin.last n) (b (Fin.last n)) = 0 := by
    simp only [A, hlast, map_zero]
  change (∑ i, (A i (b i) - A i (a i))) = 0
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp_rw [hpair]
  rw [hfirstA, hlastA]
  ring

end DifferentialGeometry.Geometry.Riemannian.Variation
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Variation/EndpointAccelerationSum.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Variation/Field/PrescribedEndpoints.lean ======
section

noncomputable section

open Bundle Filter Function Manifold Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Riemannian.Variation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem correct_variation_endpoint
    (f : ℝ × ℝ → M) {P : Set ℝ} (hP : IsOpen P) (h0 : (0 : ℝ) ∈ P)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (8 : ℕ) f (P ×ˢ univ))
    (beta : ℝ → M) (hb : ContMDiffOn 𝓘(ℝ, ℝ) I (8 : ℕ) beta P)
    (c k : ℝ) (hck : c ≠ k) (hb0 : beta 0 = f (0, c))
    (hbv : (mfderiv 𝓘(ℝ, ℝ) I beta 0 1 : E) =
      mfderiv 𝓘(ℝ, ℝ) I (fun e => f (e, c)) 0 1) :
    ∃ delta : ℝ, 0 < delta ∧ Ioo (-delta) delta ⊆ P ∧
      ∃ F : ℝ × ℝ → M,
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (8 : ℕ) F (Ioo (-delta) delta ×ˢ univ) ∧
        (∀ t, F (0, t) = f (0, t)) ∧
        (∀ t, (mfderiv 𝓘(ℝ, ℝ) I (fun e => F (e, t)) 0 1 : E) =
          mfderiv 𝓘(ℝ, ℝ) I (fun e => f (e, t)) 0 1) ∧
        (∀ e ∈ Ioo (-delta) delta, F (e, c) = beta e) ∧
        (∀ e ∈ Ioo (-delta) delta, F (e, k) = f (e, k)) := by
  classical
  let p := f (0, c)
  let q := extChartAt I p p
  have hfAt (z : ℝ × ℝ) (hz : z.1 ∈ P) :
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I (8 : ℕ) f z :=
    (hf z ⟨hz, mem_univ _⟩).contMDiffAt ((hP.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩)
  have hbAt : ContMDiffAt 𝓘(ℝ, ℝ) I (8 : ℕ) beta 0 :=
    (hb 0 h0).contMDiffAt (hP.mem_nhds h0)
  obtain ⟨eps, heps, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_extChartAt_target (I := I) p) q (mem_extChartAt_target p)
  let r := eps / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hcoord : ContinuousAt (fun z : ℝ × ℝ => extChartAt I p (f z)) (0, c) :=
    (continuousAt_extChartAt (I := I) p).comp (hfAt (0, c) h0).continuousAt
  have hgood : {z : ℝ × ℝ | z.1 ∈ P ∧ f z ∈ (extChartAt I p).source ∧
      extChartAt I p (f z) ∈ Metric.ball q r} ∈ 𝓝 (0, c) := by
    filter_upwards [continuous_fst.continuousAt.eventually (hP.mem_nhds h0),
      (hfAt (0, c) h0).continuousAt.eventually
        ((isOpen_extChartAt_source (I := I) p).mem_nhds (mem_extChartAt_source p)),
      hcoord.eventually (Metric.ball_mem_nhds q hr)] with z hz hsrc hq
    exact ⟨hz, hsrc, hq⟩
  obtain ⟨d, hd, hdgood⟩ := Metric.mem_nhds_iff.mp hgood
  have hbgood : {e : ℝ | beta e ∈ (extChartAt I p).source ∧
      extChartAt I p (beta e) ∈ Metric.ball q r} ∈ 𝓝 0 := by
    have hbsource : beta 0 ∈ (extChartAt I p).source := by
      rw [hb0]; exact mem_extChartAt_source p
    have hbcoord : ContinuousAt (fun e => extChartAt I p (beta e)) 0 :=
      (continuousAt_extChartAt' hbsource).comp hbAt.continuousAt
    filter_upwards [hbAt.continuousAt.eventually
      ((isOpen_extChartAt_source (I := I) p).mem_nhds hbsource),
      hbcoord.eventually (by
        change Metric.ball q r ∈ 𝓝 (extChartAt I p (beta 0))
        rw [hb0]
        exact Metric.ball_mem_nhds q hr)] with e hsrc hq
    exact ⟨hsrc, hq⟩
  obtain ⟨db, hdb, hdbgood⟩ := Metric.mem_nhds_iff.mp hbgood
  let delta := min d db / 2
  have hdelta : 0 < delta := by dsimp [delta]; positivity
  have hdeltaD : delta < d := (half_lt_self (lt_min hd hdb)).trans_le (min_le_left _ _)
  have hdeltaB : delta < db := (half_lt_self (lt_min hd hdb)).trans_le (min_le_right _ _)
  have heD (e : ℝ) (he : e ∈ Ioo (-delta) delta) : dist e 0 < d := by
    rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [he.1, he.2]
  have heB (e : ℝ) (he : e ∈ Ioo (-delta) delta) : dist e 0 < db := by
    rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [he.1, he.2]
  have h0d : (0 : ℝ) ∈ Ioo (-delta) delta := by constructor <;> linarith
  let W := Metric.ball c d
  have hmem (e t : ℝ) (he : e ∈ Ioo (-delta) delta) (ht : t ∈ W) :
      e ∈ P ∧ f (e, t) ∈ (extChartAt I p).source ∧
        extChartAt I p (f (e, t)) ∈ Metric.ball q r := by
    apply hdgood (a := (e, t))
    change dist (e, t) (0, c) < d
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨heD e he, ht⟩
  have hcW : c ∈ W := Metric.mem_ball_self hd
  have hsub : Ioo (-delta) delta ⊆ P := fun e he => (hmem e c he hcW).1
  let radius := min d (dist k c)
  have hrad : 0 < radius := lt_min hd (dist_pos.mpr (Ne.symm hck))
  let cut : ContDiffBump c :=
    { rIn := radius / 4, rOut := radius / 2,
      rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  have hcutk : cut k = 0 := cut.zero_of_le_dist (by
    change radius / 2 ≤ dist k c
    have := min_le_right d (dist k c)
    change radius ≤ dist k c at this
    linarith)
  let B : ℝ → E := fun e => extChartAt I p (beta e) - extChartAt I p (f (e, c))
  let coord : ℝ × ℝ → E := fun z => extChartAt I p (f z) + cut z.2 • B z.1
  let F : ℝ × ℝ → M := fun z =>
    if z.2 ∈ W then (extChartAt I p).symm (coord z) else f z
  have htarget (e t : ℝ) (he : e ∈ Ioo (-delta) delta) (ht : t ∈ W) :
      coord (e, t) ∈ (extChartAt I p).target := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hft := (hmem e t he ht).2.2
    have hfc := (hmem e c he hcW).2.2
    have hbe := (hdbgood (heB e he)).2
    rw [Metric.mem_ball, dist_eq_norm] at hft hfc hbe
    have hBd : ‖B e‖ < 2 * r := by
      calc
        ‖B e‖ = ‖(extChartAt I p (beta e) - q) - (extChartAt I p (f (e, c)) - q)‖ := by
          congr 1; dsimp only [B]; abel
        _ ≤ ‖extChartAt I p (beta e) - q‖ + ‖extChartAt I p (f (e, c)) - q‖ := norm_sub_le _ _
        _ < 2 * r := by linarith
    have hcutBd : ‖cut t • B e‖ ≤ ‖B e‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg cut.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) cut.le_one
    calc
      ‖coord (e, t) - q‖ = ‖(extChartAt I p (f (e, t)) - q) + cut t • B e‖ := by
        congr 1; dsimp only [coord]; abel
      _ ≤ ‖extChartAt I p (f (e, t)) - q‖ + ‖cut t • B e‖ := norm_add_le _ _
      _ < eps := by dsimp only [r] at *; linarith
  have hzero (e t : ℝ) (he : e ∈ Ioo (-delta) delta) (hz : cut t = 0) :
      F (e, t) = f (e, t) := by
    dsimp only [F]
    split_ifs with ht
    · dsimp only [coord]; rw [hz, zero_smul, add_zero]
      exact (extChartAt I p).left_inv (hmem e t he ht).2.1
    · rfl
  have hchart {x : M} (hx : x ∈ (extChartAt I p).source) :
      ContMDiffAt I 𝓘(ℝ, E) (8 : ℕ) (extChartAt I p) x :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hx)
  have hcoordAt (z : ℝ × ℝ) (he : z.1 ∈ Ioo (-delta) delta) (ht : z.2 ∈ W) :
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (8 : ℕ) coord z := by
    have hfc : ContMDiffAt 𝓘(ℝ, ℝ) I (8 : ℕ) (fun e => f (e, c)) z.1 :=
      (hfAt (z.1, c) (hsub he)).comp z.1 ((contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt)
    have hbeta := (hb z.1 (hsub he)).contMDiffAt (hP.mem_nhds (hsub he))
    have hbcoord := (hchart
      (hdbgood (heB z.1 he)).1).comp z.1 hbeta
    have hfcoord := (hchart
      (hmem z.1 c he hcW).2.1).comp z.1 hfc
    have hB : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (8 : ℕ) B z.1 := hbcoord.sub hfcoord
    exact ((hchart
      (hmem z.1 z.2 he ht).2.1).comp z (hfAt z (hsub he))).add
      (((cut.contDiff.comp contDiff_snd).of_le (by exact WithTop.coe_le_coe.mpr le_top : (8 : WithTop ℕ∞) ≤ ∞)).contMDiff.contMDiffAt.smul
        (hB.comp z contDiff_fst.contMDiff.contMDiffAt))
  have hFAt (z : ℝ × ℝ) (he : z.1 ∈ Ioo (-delta) delta) :
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I (8 : ℕ) F z := by
    by_cases ht : z.2 ∈ W
    · have hi := (contMDiffOn_extChartAt_symm (I := I) (n := (8 : ℕ)) p _
        (htarget z.1 z.2 he ht)).contMDiffAt
        ((isOpen_extChartAt_target (I := I) p).mem_nhds (htarget z.1 z.2 he ht))
      apply (hi.comp z (hcoordAt z he ht)).congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt.eventually (Metric.isOpen_ball.mem_nhds ht)] with y hy
      exact ite_eq_left (show y.2 ∈ W from hy)
    · have hout : radius / 2 < dist z.2 c := by
        have hn : d ≤ dist z.2 c := le_of_not_gt ht
        have hrD : radius ≤ d := min_le_left _ _
        linarith
      have hcutzero : ∀ᶠ t in 𝓝 z.2, cut t = 0 := by
        filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually (Ioi_mem_nhds hout)] with t ht
        exact cut.zero_of_le_dist ht.le
      apply (hfAt z (hsub he)).congr_of_eventuallyEq
      filter_upwards [continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds he),
        continuous_snd.continuousAt.tendsto.eventually hcutzero] with y hy hc
      exact hzero y.1 y.2 hy hc
  have hcenter (t : ℝ) : F (0, t) = f (0, t) := by
    dsimp only [F]
    split_ifs with ht
    · have hB0 : B 0 = 0 := by simp only [B, hb0, sub_self]
      dsimp only [coord]; rw [hB0, smul_zero, add_zero]
      exact (extChartAt I p).left_inv (hmem 0 t h0d ht).2.1
    · rfl
  have hfcAt : ContMDiffAt 𝓘(ℝ, ℝ) I (8 : ℕ) (fun e => f (e, c)) 0 :=
    (hfAt (0, c) h0).comp 0 ((contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt)
  have hBd : HasDerivAt B 0 0 := by
    have hbcoord := (hchart
      (hdbgood (heB 0 h0d)).1).comp 0 hbAt
    have hfcoord := (hchart
      (hmem 0 c h0d hcW).2.1).comp 0 hfcAt
    have hderiv : deriv (fun e => extChartAt I p (beta e)) 0 =
        deriv (fun e => extChartAt I p (f (e, c))) 0 := by
      rw [← fderiv_apply_one_eq_deriv, ← fderiv_apply_one_eq_deriv]
      change fderiv ℝ ((extChartAt I p) ∘ beta) 0 1 =
        fderiv ℝ ((extChartAt I p) ∘ (fun e => f (e, c))) 0 1
      rw [← MFDerivAlongCurve.chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
        (hbAt.mdifferentiableAt (by norm_num)) p (by
          simpa only [extChartAt_source] using (hdbgood (heB 0 h0d)).1),
        ← MFDerivAlongCurve.chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
        (hfcAt.mdifferentiableAt (by norm_num)) p (by
          simpa only [extChartAt_source] using (hmem 0 c h0d hcW).2.1)]
      erw [hb0, hbv]
      rfl
    have hbD := (contMDiffAt_iff_contDiffAt.mp hbcoord).differentiableAt (by norm_num)
    have hfD := (contMDiffAt_iff_contDiffAt.mp hfcoord).differentiableAt (by norm_num)
    have hraw := hbD.hasDerivAt.sub hfD.hasDerivAt
    change HasDerivAt B
      (deriv (fun e => extChartAt I p (beta e)) 0 -
        deriv (fun e => extChartAt I p (f (e, c))) 0) 0 at hraw
    rwa [hderiv, sub_self] at hraw
  have hfield (t : ℝ) : (mfderiv 𝓘(ℝ, ℝ) I (fun e => F (e, t)) 0 1 : E) =
      mfderiv 𝓘(ℝ, ℝ) I (fun e => f (e, t)) 0 1 := by
    by_cases ht : t ∈ W
    · have hfat : ContMDiffAt 𝓘(ℝ, ℝ) I (8 : ℕ) (fun e => f (e, t)) 0 := (hfAt (0, t) h0).comp 0 ((contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt)
      have hFat : ContMDiffAt 𝓘(ℝ, ℝ) I (8 : ℕ) (fun e => F (e, t)) 0 := (hFAt (0, t) h0d).comp 0 ((contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt)
      have hsrc := (hmem 0 t h0d ht).2.1
      erw [MFDerivAlongCurve.raw_mfderiv_eq_symmL_apply_fderiv_of_mdifferentiableAt
        (hFat.mdifferentiableAt (by norm_num)) p (by
          simpa only [hcenter, extChartAt_source] using hsrc),
        MFDerivAlongCurve.raw_mfderiv_eq_symmL_apply_fderiv_of_mdifferentiableAt
        (hfat.mdifferentiableAt (by norm_num)) p (by
          simpa only [extChartAt_source] using hsrc), hcenter]
      congr 1
      have heq : (fun e => extChartAt I p (F (e, t))) =ᶠ[𝓝 0]
          fun e => coord (e, t) := by
        filter_upwards [isOpen_Ioo.mem_nhds h0d] with e he
        dsimp only [F]; rw [ite_eq_left ht]
        exact (extChartAt I p).right_inv (htarget e t he ht)
      dsimp only [Function.comp_def, id_eq]
      rw [heq.fderiv_eq, fderiv_apply_one_eq_deriv, fderiv_apply_one_eq_deriv]
      have hfd := (contMDiffAt_iff_contDiffAt.mp
        ((hchart hsrc).comp 0 hfat)).differentiableAt
          (by norm_num)
      have hraw := hfd.hasDerivAt.add (hBd.const_smul (cut t))
      change HasDerivAt (fun e => coord (e, t))
        (deriv (fun e => extChartAt I p (f (e, t))) 0 + cut t • (0 : E)) 0 at hraw
      simpa only [smul_zero, add_zero] using hraw.deriv
    · have heq : (fun e => F (e, t)) = fun e => f (e, t) := by
        funext e; exact ite_eq_right ht
      exact congrArg (fun z : ℝ → M => (mfderiv 𝓘(ℝ, ℝ) I z 0 1 : E)) heq
  refine ⟨delta, hdelta, hsub, F, fun z hz => (hFAt z hz.1).contMDiffWithinAt,
    hcenter, hfield, ?_, ?_⟩
  · intro e he
    have hone : cut c = 1 := cut.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    dsimp only [F]; rw [ite_eq_left hcW]
    dsimp only [coord, B]; rw [hone, one_smul, add_sub_cancel]
    exact (extChartAt I p).left_inv (hdbgood (heB e he)).1
  · intro e he
    exact hzero e k he hcutk

theorem exists_var_with_endpoint_paths
    (g : SmoothRiemannianMetric I M) (gamma : ℝ → M) (Y : ℝ → E)
    {a b : ℝ} (hab : a < b) {J : Set ℝ} (hJ : IsOpen J) (habJ : Icc a b ⊆ J)
    (hY : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => (⟨gamma t, Y t⟩ : TangentBundle I M)) J)
    (betaA betaB : ℝ → M) {P : Set ℝ} (hP : IsOpen P) (h0 : (0 : ℝ) ∈ P)
    (hbetaA : ContMDiffOn 𝓘(ℝ, ℝ) I (8 : ℕ) betaA P)
    (hbetaB : ContMDiffOn 𝓘(ℝ, ℝ) I (8 : ℕ) betaB P)
    (hA0 : betaA 0 = gamma a) (hB0 : betaB 0 = gamma b)
    (hAv : (mfderiv 𝓘(ℝ, ℝ) I betaA 0 1 : E) = Y a)
    (hBv : (mfderiv 𝓘(ℝ, ℝ) I betaB 0 1 : E) = Y b) :
    ∃ f : ℝ → ℝ → M, IsSmoothVariation (I := I) f ∧
      (∀ t ∈ Icc a b, f 0 =ᶠ[𝓝 t] gamma) ∧
      (∀ t ∈ Icc a b,
        (fun r => (mfderiv 𝓘(ℝ, ℝ) I (fun e => f e r) 0 1 : E)) =ᶠ[𝓝 t] Y) ∧
      (fun e => f e a) =ᶠ[𝓝 0] betaA ∧ (fun e => f e b) =ᶠ[𝓝 0] betaB := by
  let L : ℝ → TangentBundle I M := fun t => ⟨gamma t, Y t⟩
  let U := (fun t : ℝ => a + t) ⁻¹' J
  have hU : IsOpen U := hJ.preimage (continuous_const.add continuous_id)
  have hLU : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t => L (a + t)) U :=
    hY.comp (contMDiff_const.add contMDiff_id).contMDiffOn (fun _ ht => ht)
  have hseg : Icc (0 : ℝ) (b - a) ⊆ U := by
    intro t ht
    exact habJ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨Z, hZ, hZgerm⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_global_smooth_curve_eq_near_interval
      (I := I.tangent) (sub_pos.mpr hab).le hU hseg hLU
  let Z' : ℝ → TangentBundle I M := fun t => Z (t - a)
  have hZ' : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ Z' :=
    hZ.comp (contMDiff_id.sub contMDiff_const)
  have hZ'eq (t : ℝ) (ht : t ∈ Icc a b) : Z' =ᶠ[𝓝 t] L := by
    have heq := (hZgerm (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp_tendsto
      (continuous_id.sub continuous_const).continuousAt.tendsto
    filter_upwards [heq] with r hr
    have hsum : a + (r - a) = r := by ring
    simpa only [Z', Function.comp_apply, Pi.sub_apply, id_eq, hsum] using hr
  let gamma' : ℝ → M := fun t => (Z' t).proj
  let Y' : ℝ → E := fun t => (Z' t).snd
  have hY' : ContMDiff 𝓘(ℝ, ℝ) I.tangent (8 : ℕ)
      (fun t => (⟨gamma' t, Y' t⟩ : TangentBundle I M)) :=
    hZ'.of_le (WithTop.coe_le_coe.mpr le_top)
  have hbase (t : ℝ) (ht : t ∈ Icc a b) : gamma' =ᶠ[𝓝 t] gamma := by
    filter_upwards [hZ'eq t ht] with r hr
    exact congrArg (fun z : TangentBundle I M => z.proj) hr
  have hfield (t : ℝ) (ht : t ∈ Icc a b) : Y' =ᶠ[𝓝 t] Y := by
    filter_upwards [hZ'eq t ht] with r hr
    exact congrArg (fun z : TangentBundle I M => (z.snd : E)) hr
  obtain ⟨f0, _, hf0, _, hcenter0, _, hfield0, _, _, _, _⟩ :=
    exists_var_pair g gamma' Y' Y' (a - 1) (b + 1) hY' hY'
  let F0 : ℝ × ℝ → M := fun z => f0 z.1 z.2
  have hF0 : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (8 : ℕ) F0 := by
    have hh := hf0
    change ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I (8 : ℕ) F0 at hh
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hh
    exact hh
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hbig (t : ℝ) (ht : t ∈ Icc a b) : t ∈ uIcc (a - 1) (b + 1) := by
    rw [uIcc_of_le (by linarith : a - 1 ≤ b + 1)]
    constructor <;> linarith [ht.1, ht.2]
  have hA0' : betaA 0 = F0 (0, a) := by
    change betaA 0 = f0 0 a
    rw [hcenter0]
    exact hA0.trans ((hbase a ha).self_of_nhds.symm)
  have hB0' : betaB 0 = F0 (0, b) := by
    change betaB 0 = f0 0 b
    rw [hcenter0]
    exact hB0.trans ((hbase b hb).self_of_nhds.symm)
  have hAv' : (mfderiv 𝓘(ℝ, ℝ) I betaA 0 1 : E) =
      (mfderiv 𝓘(ℝ, ℝ) I (fun e => F0 (e, a)) 0 1 : E) := by
    exact hAv.trans (((hfield0 a (hbig a ha)).trans (hfield a ha).self_of_nhds).symm)
  have hBv' : (mfderiv 𝓘(ℝ, ℝ) I betaB 0 1 : E) =
      (mfderiv 𝓘(ℝ, ℝ) I (fun e => F0 (e, b)) 0 1 : E) := by
    exact hBv.trans (((hfield0 b (hbig b hb)).trans (hfield b hb).self_of_nhds).symm)
  obtain ⟨dA, hdA, hdAP, FA, hFA, hFA0, hFAv, hFAA, hFAB⟩ :=
    correct_variation_endpoint F0 hP h0 hF0.contMDiffOn betaA
      hbetaA a b hab.ne hA0' hAv'
  have h0A : (0 : ℝ) ∈ Ioo (-dA) dA := ⟨neg_neg_of_pos hdA, hdA⟩
  have hB0A : betaB 0 = FA (0, b) := hB0'.trans (hFA0 b).symm
  have hBvA : (mfderiv 𝓘(ℝ, ℝ) I betaB 0 1 : E) =
      (mfderiv 𝓘(ℝ, ℝ) I (fun e => FA (e, b)) 0 1 : E) :=
    hBv'.trans (hFAv b).symm
  obtain ⟨dB, hdB, hdBA, FB, hFB, hFB0, hFBv, hFBB, hFBA⟩ :=
    correct_variation_endpoint FA isOpen_Ioo h0A hFA betaB
      (hbetaB.mono hdAP)
      b a hab.ne' hB0A hBvA
  obtain ⟨sigma, hsigma, hsigmaId, hsigmaBound⟩ :=
    DifferentialGeometry.exists_smooth_bounded_eventuallyEq_id (half_pos hdB)
  have hsigma0 : sigma 0 = 0 := hsigmaId.self_of_nhds
  have hsigmaRange (e : ℝ) : sigma e ∈ Ioo (-dB) dB := by
    have h := (abs_le.mp (hsigmaBound e))
    constructor <;> linarith [h.1, h.2]
  let f : ℝ → ℝ → M := fun e t => FB (sigma e, t)
  have hf : IsSmoothVariation (I := I) f := by
    have hcomp : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (8 : ℕ) (fun z : ℝ × ℝ => FB (sigma z.1, z.2)) :=
      hFB.comp_contMDiff
        (((hsigma.comp contDiff_fst).prodMk contDiff_snd).of_le
          (WithTop.coe_le_coe.mpr le_top)).contMDiff
        (fun z => ⟨hsigmaRange z.1, mem_univ _⟩)
    change ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I (8 : ℕ) (fun z : ℝ × ℝ => f z.1 z.2)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hcomp
  have hfinalCenter (t : ℝ) : f 0 t = gamma' t := by
    change FB (sigma 0, t) = gamma' t
    rw [hsigma0, hFB0, hFA0]
    exact hcenter0 t
  have hfinalField (t : ℝ) : (mfderiv 𝓘(ℝ, ℝ) I (fun e => f e t) 0 1 : E) =
      (mfderiv 𝓘(ℝ, ℝ) I (fun e => F0 (e, t)) 0 1 : E) := by
    have heq : (fun e => f e t) =ᶠ[𝓝 0] fun e => FB (e, t) := by
      filter_upwards [hsigmaId] with e he
      exact congrArg (fun z => FB (z, t)) he
    have hvel := congrArg (fun D : ℝ →L[ℝ] E => D 1) (heq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := I))
    exact hvel.trans ((hFBv t).trans (hFAv t))
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · intro t ht
    filter_upwards [hbase t ht] with r hr
    exact (hfinalCenter r).trans hr
  · intro t ht
    filter_upwards [hfield t ht, Ioo_mem_nhds (show a - 1 < t by linarith [ht.1])
      (show t < b + 1 by linarith [ht.2])] with r hr hlarge
    exact (hfinalField r).trans ((hfield0 r (by
      rw [uIcc_of_le (by linarith : a - 1 ≤ b + 1)]
      exact ⟨hlarge.1.le, hlarge.2.le⟩)).trans hr)
  · filter_upwards [hsigmaId, isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-dB) dB from
      ⟨neg_neg_of_pos hdB, hdB⟩)] with e he heB
    change sigma e = e at he
    change FB (sigma e, a) = betaA e
    rw [he, hFBA e heB]
    exact hFAA e (hdBA heB)
  · filter_upwards [hsigmaId, isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-dB) dB from
      ⟨neg_neg_of_pos hdB, hdB⟩)] with e he heB
    change sigma e = e at he
    change FB (sigma e, b) = betaB e
    rw [he]
    exact hFBB e heB

end DifferentialGeometry.Geometry.Riemannian.Variation

namespace DifferentialGeometry.Geometry.Riemannian.Variation

universe uM uE uH

theorem exists_compatible_variations_of_endpoint_fields
    {n : ℕ} {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Fin (n + 1) → Type uM} [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    (g : (i : Fin (n + 1)) → SmoothRiemannianMetric I (M i))
    (alpha : (i : Fin (n + 1)) → ℝ → M i) (Y : Fin (n + 1) → ℝ → E)
    (a b : Fin (n + 1) → ℝ) (hab : ∀ i, a i < b i)
    (J : Fin (n + 1) → Set ℝ) (hJ : ∀ i, IsOpen (J i))
    (hseg : ∀ i, Icc (a i) (b i) ⊆ J i)
    (hY : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => (⟨alpha i t, Y i t⟩ : TangentBundle I (M i))) (J i))
    (F : (i : Fin n) → M i.castSucc → M i.succ)
    (U : (i : Fin n) → Set (M i.castSucc)) (hUopen : ∀ i, IsOpen (U i))
    (hF : ∀ i, ContMDiffOn I I (8 : ℕ) (F i) (U i))
    (hsource : ∀ i, alpha i.castSucc (b i.castSucc) ∈ U i)
    (hpoint : ∀ i, F i (alpha i.castSucc (b i.castSucc)) = alpha i.succ (a i.succ))
    (hfield : ∀ i,
      (mfderiv I I (F i : M i.castSucc → M i.succ) (alpha i.castSucc (b i.castSucc))
        (Y i.castSucc (b i.castSucc)) : E) = Y i.succ (a i.succ))
    (hfirst : Y 0 (a 0) = 0) :
    ∃ f : (i : Fin (n + 1)) → ℝ → ℝ → M i,
      (∀ i, IsSmoothVariation (I := I) (f i)) ∧
      (∀ i t, t ∈ Icc (a i) (b i) → f i 0 =ᶠ[𝓝 t] alpha i) ∧
      (∀ i t, t ∈ Icc (a i) (b i) →
        (fun r => (mfderiv 𝓘(ℝ, ℝ) I (fun e => f i e r) 0 1 : E)) =ᶠ[𝓝 t] Y i) ∧
      (∀ᶠ e in 𝓝 (0 : ℝ), f 0 e (a 0) = alpha 0 (a 0)) ∧
      ∀ᶠ e in 𝓝 (0 : ℝ), ∀ i : Fin n,
        f i.castSucc e (b i.castSucc) ∈ U i ∧
        F i (f i.castSucc e (b i.castSucc)) = f i.succ e (a i.succ) := by
  classical
  let V : (i : Fin (n + 1)) → Set (M i) :=
    Fin.lastCases (motive := fun i => Set (M i)) univ U
  have hV (i : Fin (n + 1)) : V i ∈ 𝓝 (alpha i (b i)) := by
    cases i using Fin.lastCases with
    | last => simp only [V, Fin.lastCases_last]; exact univ_mem
    | cast i =>
      simpa only [V, Fin.lastCases_castSucc] using (hUopen i).mem_nhds (hsource i)
  have hex (i : Fin (n + 1)) := exists_contMDiff_curve_with_velocity_range_subset
    (I := I) (BoundarylessManifold.isInteriorPoint (I := I)) (Y i (b i)) (hV i)
  choose beta hbeta hrange hjet using hex
  have hbeta0 (i : Fin (n + 1)) : beta i 0 = alpha i (b i) :=
    congrArg TotalSpace.proj (hjet i)
  have hbetav (i : Fin (n + 1)) :
      (mfderiv 𝓘(ℝ, ℝ) I (beta i) 0 1 : E) = Y i (b i) :=
    congrArg (fun z : TangentBundle I (M i) => (z.2 : E)) (hjet i)
  have hbetaSource (i : Fin n) (e : ℝ) : beta i.castSucc e ∈ U i := by
    simpa only [V, Fin.lastCases_castSucc] using hrange i.castSucc (mem_range_self e)
  let betaA : (i : Fin (n + 1)) → ℝ → M i :=
    Fin.cases (motive := fun i => ℝ → M i) (fun _ => alpha 0 (a 0))
      (fun i e => F i (beta i.castSucc e))
  have hbetaA (i : Fin (n + 1)) : ContMDiff 𝓘(ℝ, ℝ) I (8 : ℕ) (betaA i) := by
    cases i using Fin.cases with
    | zero => simpa only [betaA, Fin.cases_zero] using
        (contMDiff_const : ContMDiff 𝓘(ℝ, ℝ) I (8 : ℕ) (fun _ : ℝ => alpha 0 (a 0)))
    | succ i =>
      simpa only [betaA, Fin.cases_succ, Function.comp_def] using
        (hF i).comp_contMDiff
          ((hbeta i.castSucc).of_le (WithTop.coe_le_coe.mpr le_top)) (hbetaSource i)
  have hbetaA0 (i : Fin (n + 1)) : betaA i 0 = alpha i (a i) := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i => simpa only [betaA, Fin.cases_succ, hbeta0] using hpoint i
  have hbetaAv (i : Fin (n + 1)) :
      (mfderiv 𝓘(ℝ, ℝ) I (betaA i) 0 1 : E) = Y i (a i) := by
    cases i using Fin.cases with
    | zero =>
      simp only [betaA, Fin.cases_zero, mfderiv_const, hfirst]
      rfl
    | succ i =>
      have heq := mfderiv_comp_apply 0
        (((hF i _ (hbetaSource i 0)).contMDiffAt
          ((hUopen i).mem_nhds (hbetaSource i 0))).mdifferentiableAt (by norm_num))
        ((hbeta i.castSucc).mdifferentiableAt (by simp)) (1 : ℝ)
      change (mfderiv 𝓘(ℝ, ℝ) I (betaA i.succ) 0 1 : E) =
        (mfderiv I I (F i : M i.castSucc → M i.succ) (beta i.castSucc 0) : E →L[ℝ] E)
          (mfderiv 𝓘(ℝ, ℝ) I (beta i.castSucc) 0 1) at heq
      have hmap : (mfderiv I I (F i : M i.castSucc → M i.succ) (beta i.castSucc 0) : E →L[ℝ] E) =
          mfderiv I I (F i : M i.castSucc → M i.succ) (alpha i.castSucc (b i.castSucc)) :=
        mfderiv_congr_point (hbeta0 i.castSucc)
      rw [hbetav] at heq
      exact heq.trans ((congrArg (fun L : E →L[ℝ] E => L (Y i.castSucc (b i.castSucc)))
        hmap).trans (hfield i))
  have hvar (i : Fin (n + 1)) := exists_var_with_endpoint_paths
    (g i) (alpha i) (Y i) (hab i) (hJ i) (hseg i) (hY i)
    (betaA i) (beta i) isOpen_univ (mem_univ (0 : ℝ))
    (hbetaA i).contMDiffOn
    ((hbeta i).of_le (WithTop.coe_le_coe.mpr le_top)).contMDiffOn
    (hbetaA0 i) (hbeta0 i) (hbetaAv i) (hbetav i)
  choose f hf hcenter hvariation hleft hright using hvar
  refine ⟨f, hf, hcenter, hvariation, ?_, ?_⟩
  · filter_upwards [hleft 0] with e he
    exact he
  · have hjoin (i : Fin n) : ∀ᶠ e in 𝓝 (0 : ℝ),
        f i.castSucc e (b i.castSucc) ∈ U i ∧
        F i (f i.castSucc e (b i.castSucc)) = f i.succ e (a i.succ) := by
      filter_upwards [hright i.castSucc, hleft i.succ] with e heR heL
      rw [heR, heL]
      exact ⟨hbetaSource i e, rfl⟩
    exact eventually_all.mpr hjoin

end DifferentialGeometry.Geometry.Riemannian.Variation
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Variation/Field/PrescribedEndpoints.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Regularized/LagrangianRegularity.lean ======
section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Set
open scoped Manifold ContDiff Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Tensor0SBundle
open MeasureTheory

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : RealTimeInterval}

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [SigmaCompactSpace M] in
private theorem lRegularizedScalar_contDiffOn_two
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : Real) (f : Real → Real → M) (hf : IsSmoothVariation (I := I) f) :
    ContDiffOn Real 2
      (fun p : Real × Real ↦ S.scalar (T - p.2 ^ 2) (f p.1 p.2))
      {p : Real × Real | T - p.2 ^ 2 ∈ D.regular} := by
  intro p hp
  have hfAt : ContMDiffAt
      (𝓘(Real, Real).prod 𝓘(Real, Real)) I (2 : WithTop ℕ∞)
      (fun q : Real × Real ↦ f q.1 q.2) p :=
    (hf : ContMDiff _ _ (8 : Nat) _).contMDiffAt.of_le (by norm_num)
  have harg : ContMDiffAt
      (𝓘(Real, Real).prod 𝓘(Real, Real))
      (𝓘(Real, Real).prod I) (2 : WithTop ℕ∞)
      (fun q : Real × Real ↦ (T - q.2 ^ 2, f q.1 q.2)) p :=
    (contMDiffAt_const.sub (contMDiffAt_snd.pow 2)).prodMk hfAt
  have hscalar₀ : ContMDiffAt
      (𝓘(Real, Real).prod I) 𝓘(Real, Real) (∞ : WithTop ℕ∞)
      (fun q : Real × M ↦ S.scalar q.1 q.2)
      (T - p.2 ^ 2, f p.1 p.2) :=
    (scalar_joint (I := I) S hS).contMDiffAt
      (prod_mem_nhds (D.regular_isOpen.mem_nhds hp) Filter.univ_mem)
  have hscalarMD : ContMDiffAt
      (𝓘(Real, Real).prod 𝓘(Real, Real)) 𝓘(Real, Real)
      (2 : WithTop ℕ∞)
      (fun q : Real × Real ↦ S.scalar (T - q.2 ^ 2) (f q.1 q.2)) p :=
    (hscalar₀.of_le (by
      change (↑(2 : ENat) : WithTop ENat) ≤ ↑(⊤ : ENat)
      exact WithTop.coe_le_coe.mpr le_top)).comp p harg
  have hscalar : ContDiffAt Real 2
      (fun q : Real × Real ↦ S.scalar (T - q.2 ^ 2) (f q.1 q.2)) p := by
    rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod]
    exact hscalarMD
  exact hscalar.contDiffWithinAt

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [SigmaCompactSpace M] in
private theorem lRegularizedSpeed_contDiffOn_two
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : Real) (f : Real → Real → M) (hf : IsSmoothVariation (I := I) f) :
    ContDiffOn Real 2
      (fun p : Real × Real ↦
        (S.base.metric (T - p.2 ^ 2)).inner (f p.1 p.2)
          (lVelocity (I := I) (f p.1) p.2)
          (lVelocity (I := I) (f p.1) p.2))
      {p : Real × Real | T - p.2 ^ 2 ∈ D.regular} := by
  intro p hp
  have hfAt : ContMDiffAt
      (𝓘(Real, Real).prod 𝓘(Real, Real)) I (2 : WithTop ℕ∞)
      (fun q : Real × Real ↦ f q.1 q.2) p :=
    (hf : ContMDiff _ _ (8 : Nat) _).contMDiffAt.of_le (by norm_num)
  have harg : ContMDiffAt
      (𝓘(Real, Real).prod 𝓘(Real, Real))
      (𝓘(Real, Real).prod I) (2 : WithTop ℕ∞)
      (fun q : Real × Real ↦ (T - q.2 ^ 2, f q.1 q.2)) p :=
    (contMDiffAt_const.sub (contMDiffAt_snd.pow 2)).prodMk hfAt
  have hmetric₀ := hS.smoothMetric.metricCLMSmoothAt
    (t := T - p.2 ^ 2) (x := f p.1 p.2)
    (D.regular_isOpen.mem_nhds hp)
  have hmetric : ContMDiffAt
      (𝓘(Real, Real).prod 𝓘(Real, Real))
      (I.prod 𝓘(Real, E →L[Real] E →L[Real] Real)) (2 : WithTop ℕ∞)
      (fun q : Real × Real ↦
        TotalSpace.mk' (E →L[Real] E →L[Real] Real)
          (E := fun y ↦ TangentSpace I y →L[Real]
            TangentSpace I y →L[Real] Real)
          (f q.1 q.2) ((S.base.metric (T - q.2 ^ 2)).inner (f q.1 q.2))) p := by
    have hcomp := (hmetric₀.of_le (by
        change (↑(2 : ENat) : WithTop ENat) ≤ ↑(⊤ : ENat)
        exact WithTop.coe_le_coe.mpr le_top)).comp p harg
    rw [SolutionOn.family_metric] at hcomp
    with_unfolding_all exact hcomp
  have hvel : ContMDiffAt
      (𝓘(Real, Real).prod 𝓘(Real, Real))
      (I.prod 𝓘(Real, E)) (2 : WithTop ℕ∞)
      (fun q : Real × Real ↦
        (TotalSpace.mk' E (E := TangentSpace I) (f q.1 q.2)
          (lVelocity (I := I) (f q.1) q.2) : TangentBundle I M)) p := by
    simpa only [lVelocity] using
      ((velocity_totalSpace_contMDiff (I := I) (M := M) f hf) p).of_le
        (by norm_num)
  have htotal := ContMDiffAt.clm_bundle_apply₂
    (E₁ := fun y : M ↦ TangentSpace I y)
    (E₂ := fun y : M ↦ TangentSpace I y)
    (E₃ := fun _ : M ↦ Real) hmetric hvel hvel
  have hscalar : ContMDiffAt
      (𝓘(Real, Real).prod 𝓘(Real, Real)) 𝓘(Real, Real)
      (2 : WithTop ℕ∞)
      (fun q : Real × Real ↦
        (S.base.metric (T - q.2 ^ 2)).inner (f q.1 q.2)
          (lVelocity (I := I) (f q.1) q.2)
          (lVelocity (I := I) (f q.1) q.2)) p := by
    rw [Bundle.contMDiffAt_totalSpace] at htotal
    with_unfolding_all exact htotal.2
  have hcd : ContDiffAt Real 2
      (fun q : Real × Real ↦
        (S.base.metric (T - q.2 ^ 2)).inner (f q.1 q.2)
          (lVelocity (I := I) (f q.1) q.2)
          (lVelocity (I := I) (f q.1) q.2)) p := by
    rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod]
    exact hscalar
  exact hcd.contDiffWithinAt

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [SigmaCompactSpace M] in
theorem lRegularizedLagrangian_contDiffOn_two
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : Real) (f : Real → Real → M) (hf : IsSmoothVariation (I := I) f) :
    ContDiffOn Real 2
      (fun p : Real × Real ↦ lRegularizedLagrangian S T (f p.1) p.2)
      {p : Real × Real | T - p.2 ^ 2 ∈ D.regular} := by
  have hscalar := lRegularizedScalar_contDiffOn_two (I := I) S hS T f hf
  have hspeed := lRegularizedSpeed_contDiffOn_two (I := I) S hS T f hf
  simpa only [lRegularizedLagrangian] using
    (contDiffOn_const.mul hspeed).add
      ((contDiffOn_const.mul (contDiffOn_snd.pow 2)).mul hscalar)

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Regularized/LagrangianRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/AdaptedField/ExistenceIcc.lean ======
section

end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/AdaptedField/ExistenceIcc.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Hamilton/TraceIntegralGeodesic.lean ======
section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

theorem integral_lHamSq_mul_eq_of_geodesic
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) (alpha : ℝ → M) {a l r : ℝ}
    (hl : 0 < l) (hlr : l ≤ r)
    (hgeo : IsLRegularizedGeodesicOn S T alpha (Ioo l r))
    (hcont : ContinuousOn (lRegularizedLagrangian S T alpha) (Icc l r))
    (hHam : IntervalIntegrable (lHamSq S T alpha) volume l r) :
    4 * (∫ s in l..r, ((s - a) / s) ^ 2 * lHamSq S T alpha s) =
      (∫ s in l..r, (1 - a ^ 2 / s ^ 2) * lRegularizedLagrangian S T alpha s) -
        (((r - a) ^ 2 / r) * lRegularizedLagrangian S T alpha r -
          ((l - a) ^ 2 / l) * lRegularizedLagrangian S T alpha l) := by
  let L := lRegularizedLagrangian S T alpha
  let q : ℝ → ℝ := fun s => ((s - a) / s) ^ 2
  have hnonzero (s : ℝ) (hs : s ∈ Icc l r) : s ≠ 0 := (hl.trans_le hs.1).ne'
  have hL : ContinuousOn L (Icc l r) := hcont
  have hq : ContinuousOn q (Icc l r) :=
    ((continuousOn_id.sub continuousOn_const).div continuousOn_id hnonzero).pow 2
  have hc : ContinuousOn (fun s : ℝ => 1 - a ^ 2 / s ^ 2) (Icc l r) :=
    continuousOn_const.sub (continuousOn_const.div (continuousOn_id.pow 2)
      (fun s hs => pow_ne_zero 2 (hnonzero s hs)))
  have hLagInt : IntervalIntegrable L volume l r := hL.intervalIntegrable_of_Icc hlr
  have hweightedLag : IntervalIntegrable (fun s => (1 - a ^ 2 / s ^ 2) * L s)
      volume l r :=
    hLagInt.continuousOn_mul (by simpa only [uIcc_of_le hlr] using hc)
  have hweightedHam : IntervalIntegrable (fun s => q s * lHamSq S T alpha s)
      volume l r :=
    hHam.continuousOn_mul (by simpa only [uIcc_of_le hlr] using hq)
  have hcurve : IsLRegularizedCurveOn S T alpha (Ioo l r) (alpha 0)
      ((1 / 2 : ℝ) • lVelocity (I := I) alpha 0) := by
    refine ⟨rfl, ?_, hgeo⟩
    rw [two_smul, ← add_smul]
    norm_num
  have hderiv (s : ℝ) (hs : s ∈ Ioo l r) :
      HasDerivAt (fun t => q t * (t * L t))
        ((1 - a ^ 2 / s ^ 2) * L s - 4 * (q s * lHamSq S T alpha s)) s := by
    have hs0 := hnonzero s (Ioo_subset_Icc_self hs)
    have hqd : HasDerivAt q (2 * ((s - a) / s) * (a / s ^ 2)) s := by
      have hh := (((hasDerivAt_id s).sub_const a).div (hasDerivAt_id s) hs0).pow 2
      change HasDerivAt q _ s at hh
      apply hh.congr_deriv
      simp only [Pi.div_apply, id_eq, mul_one, one_mul]
      ring
    have he := lLagMul_deriv S hS T hcurve hs
    have hp := hqd.mul he
    apply hp.congr_deriv
    dsimp only [L, q]
    field_simp [hs0]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlr
    (hq.mul (continuousOn_id.mul hL)) hderiv
    (hweightedLag.sub (hweightedHam.const_mul 4))
  rw [intervalIntegral.integral_sub hweightedLag (hweightedHam.const_mul 4),
    intervalIntegral.integral_const_mul] at hFTC
  have hend (s : ℝ) (hs0 : s ≠ 0) : q s * (s * L s) = ((s - a) ^ 2 / s) * L s := by
    dsimp only [q]
    field_simp [hs0]
  change (∫ s in l..r, (1 - a ^ 2 / s ^ 2) * L s) -
    4 * (∫ s in l..r, q s * lHamSq S T alpha s) = q r * (r * L r) - q l * (l * L l) at hFTC
  rw [hend r (hnonzero r ⟨hlr, le_rfl⟩), hend l hl.ne'] at hFTC
  change 4 * (∫ s in l..r, q s * lHamSq S T alpha s) = _
  linarith

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Hamilton/TraceIntegralGeodesic.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Index/MinimizerNonnegativitySum.lean ======
section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

section finiteFamily

open Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Variation
open scoped Manifold ContDiff _root_.Topology BigOperators

universe uι uM uE uH

variable {ι : Type uι} [Fintype ι]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : ι → Type uM} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
  {D : ι → RealTimeInterval}

theorem sum_lRegularizedIndex_nonneg_of_isLocalMin_sum_action
    (S : (i : ι) → SolutionOn (I := I) (M := M i) (D i))
    (hS : ∀ i, IsSolutionOn (S i)) (T : ℝ) (a b : ι → ℝ)
    (f : (i : ι) → ℝ → ℝ → M i)
    (hf : ∀ i, IsSmoothVariation (I := I) (f i))
    (hgeo : ∀ i, IsLRegularizedGeodesicOn (S i) T (f i 0) (uIcc (a i) (b i)))
    (hmin : IsLocalMin
      (fun e => ∑ i, lRegularizedAction (S i) T (f i e) (a i) (b i)) 0)
    (hboundary : (∑ i,
      (((S i).base.metric (T - (b i) ^ 2)).inner (f i 0 (b i))
        (covDerivAlong (I := I) ((S i).base.metric (T - (b i) ^ 2))
          (fun e => f i e (b i))
          (fun e => lVelocity (I := I) (fun z => f i z (b i)) e) 0)
        (lVelocity (I := I) (f i 0) (b i)) -
      ((S i).base.metric (T - (a i) ^ 2)).inner (f i 0 (a i))
        (covDerivAlong (I := I) ((S i).base.metric (T - (a i) ^ 2))
          (fun e => f i e (a i))
          (fun e => lVelocity (I := I) (fun z => f i z (a i)) e) 0)
        (lVelocity (I := I) (f i 0) (a i)))) = 0) :
    0 ≤ ∑ i, lRegularizedIndex (S i) T (f i 0)
      (fun r => lVelocity (I := I) (fun e => f i e r) 0)
      (fun r => lVelocity (I := I) (fun e => f i e r) 0) (a i) (b i) := by
  let L (i : ι) (e : ℝ) := lRegularizedAction (S i) T (f i e) (a i) (b i)
  let Q (i : ι) := lRegularizedIndex (S i) T (f i 0)
    (fun r => lVelocity (I := I) (fun e => f i e r) 0)
    (fun r => lVelocity (I := I) (fun e => f i e r) 0) (a i) (b i)
  let A (i : ι) (r : ℝ) := ((S i).base.metric (T - r ^ 2)).inner (f i 0 r)
    (covDerivAlong (I := I) ((S i).base.metric (T - r ^ 2))
      (fun e => f i e r) (fun e => lVelocity (I := I) (fun z => f i z r) e) 0)
    (lVelocity (I := I) (f i 0) r)
  let F (e : ℝ) := ∑ i, L i e
  have hC (i : ι) : ContDiff ℝ 2 (L i) :=
    contDiff_lRegularizedAction (S i) (hS i) T (f i) (hf i) (a i) (b i)
      (fun r hr => (hgeo i r hr).1)
  have hDiff (i : ι) (e : ℝ) : DifferentiableAt ℝ (L i) e :=
    (hC i).differentiable (by norm_num) e
  have hfirst : HasDerivAt F (∑ i, deriv (L i) 0) 0 :=
    HasDerivAt.fun_sum (fun i _ => (hDiff i 0).hasDerivAt)
  have hfirst0 : HasDerivAt F 0 0 :=
    hfirst.congr_deriv (hmin.hasDerivAt_eq_zero hfirst)
  have hderiv : deriv F = fun e => ∑ i, deriv (L i) e := by
    funext e
    exact deriv_fun_sum (fun i _ => hDiff i e)
  have hsecond (i : ι) :
      HasDerivAt (deriv (L i)) (2 * Q i + A i (b i) - A i (a i)) 0 :=
    lRegularizedAction_second_variation_moving_endpoints
      (S i) (hS i) T (f i) (hf i) (a i) (b i) (hgeo i)
  have hsum : HasDerivAt (deriv F)
      (∑ i, (2 * Q i + A i (b i) - A i (a i))) 0 := by
    rw [hderiv]
    exact HasDerivAt.fun_sum (fun i _ => hsecond i)
  have hsum_eq : (∑ i, (2 * Q i + A i (b i) - A i (a i))) = 2 * ∑ i, Q i := by
    calc
      (∑ i, (2 * Q i + A i (b i) - A i (a i))) =
          (∑ i, (2 * Q i + (A i (b i) - A i (a i)))) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 2 * (∑ i, Q i) + ∑ i, (A i (b i) - A i (a i)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = 2 * ∑ i, Q i := by rw [hboundary]; ring
  have hnonneg := second_deriv_nonneg_of_isLocalMin hmin hfirst0
    (hsum.congr_deriv hsum_eq)
  change 0 ≤ ∑ i, Q i
  linarith

end finiteFamily

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Index/MinimizerNonnegativitySum.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Index/FiniteVariation.lean ======
section

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Set Bundle Filter MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

universe uM uE uH

private theorem exists_compatible_lAdapted_frames
    {n : ℕ} {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Fin (n + 1) → Type uM} [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    {D : Fin (n + 1) → RealTimeInterval}
    (S : (i : Fin (n + 1)) → SolutionOn (I := I) (M := M i) (D i))
    (hS : ∀ i, IsSolutionOn (S i)) (T : ℝ)
    (alpha : (i : Fin (n + 1)) → ℝ → M i)
    (halpha : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (alpha i))
    (a b lo hi : Fin (n + 1) → ℝ)
    (hlo : ∀ i, lo i < a i) (hab : ∀ i, a i ≤ b i) (hhi : ∀ i, b i < hi i)
    (hreg : ∀ i, ∀ r ∈ Ioo (lo i) (hi i), T - r ^ 2 ∈ (D i).regular)
    (Phi : (i : Fin n) → TangentSpace I (alpha i.castSucc (b i.castSucc)) ≃ₗ[ℝ]
      TangentSpace I (alpha i.succ (a i.succ)))
    (hPhi : ∀ i V W,
      ((S i.succ).base.metric (T - (a i.succ) ^ 2)).inner (alpha i.succ (a i.succ))
        (Phi i V) (Phi i W) =
      ((S i.castSucc).base.metric (T - (b i.castSucc) ^ 2)).inner
        (alpha i.castSucc (b i.castSucc)) V W)
    (V : Fin (Module.finrank ℝ E) → TangentSpace I (alpha (Fin.last n) (b (Fin.last n))))
    (hV : ∀ k l,
      ((S (Fin.last n)).base.metric (T - (b (Fin.last n)) ^ 2)).inner
        (alpha (Fin.last n) (b (Fin.last n))) (V k) (V l) = if k = l then 1 else 0) :
    ∃ (P : (i : Fin (n + 1)) → Fin (Module.finrank ℝ E) → ∀ r, TangentSpace I (alpha i r))
      (Omega : Fin (n + 1) → Set ℝ),
      (∀ i, IsOpen (Omega i) ∧ Icc (a i) (b i) ⊆ Omega i ∧ Omega i ⊆ Ioo (lo i) (hi i)) ∧
      (∀ i k, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
        (fun r => (TotalSpace.mk' E (E := (TangentSpace I : M i → Type _))
          (alpha i r) (P i k r) : TangentBundle I (M i))) (Omega i)) ∧
      (∀ i k, IsLAdapted (S i) T (alpha i) (P i k) (Omega i)) ∧
      (∀ k, P (Fin.last n) k (b (Fin.last n)) = V k) ∧
      (∀ i k, Phi i (P i.castSucc k (b i.castSucc)) = P i.succ k (a i.succ)) ∧
      ∀ i r, r ∈ Icc (a i) (b i) → ∀ k l,
        ((S i).base.metric (T - r ^ 2)).inner (alpha i r) (P i k r) (P i l r) =
          if k = l then 1 else 0 := by
  classical
  by_cases hdim : Module.finrank ℝ E = 0
  · have hempty (k : Fin (Module.finrank ℝ E)) : False := by
      have hk := k.isLt
      omega
    refine ⟨fun _ _ _ => 0, fun i => Ioo (lo i) (hi i), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      exact ⟨isOpen_Ioo, fun r hr => ⟨(hlo i).trans_le hr.1, hr.2.trans_lt (hhi i)⟩, Subset.rfl⟩
    · intro i k
      exact (hempty k).elim
    · intro i k
      exact (hempty k).elim
    · intro k
      exact (hempty k).elim
    · intro i k
      exact (hempty k).elim
    · intro i r hr k l
      exact (hempty k).elim
  let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  have hex (i : Fin (n + 1)) (W : TangentSpace I (alpha i (b i))) :=
    exists_lAdaptedField_on_Icc (S i) (hS i) T (alpha i) (halpha i)
      (hab i) isOpen_Ioo
      (fun r hr => ⟨(hlo i).trans_le hr.1, hr.2.trans_lt (hhi i)⟩) (hreg i) W
  choose field dom hdomOpen hdomIcc hdomSub hfieldSmooth hfieldEnd hfieldAdapt using hex
  let P : (i : Fin (n + 1)) → Fin (Module.finrank ℝ E) →
      ∀ r, TangentSpace I (alpha i r) := fun i k =>
    Fin.reverseInduction (motive := fun i => ∀ r, TangentSpace I (alpha i r))
      (field (Fin.last n) (V k))
      (fun j next => field j.castSucc ((Phi j).symm (next (a j.succ)))) i
  have hPlast (k : Fin (Module.finrank ℝ E)) :
      P (Fin.last n) k = field (Fin.last n) (V k) := by
    simp only [P, Fin.reverseInduction_last]
  have hPold (i : Fin n) (k : Fin (Module.finrank ℝ E)) :
      P i.castSucc k = field i.castSucc ((Phi i).symm (P i.succ k (a i.succ))) := by
    simp only [P, Fin.reverseInduction_castSucc]
  let target (i : Fin (n + 1)) (k : Fin (Module.finrank ℝ E)) :
      TangentSpace I (alpha i (b i)) :=
    Fin.lastCases (motive := fun i => TangentSpace I (alpha i (b i)))
      (V k) (fun j => (Phi j).symm (P j.succ k (a j.succ))) i
  have hPeq (i : Fin (n + 1)) (k : Fin (Module.finrank ℝ E)) :
      P i k = field i (target i k) := by
    cases i using Fin.lastCases with
    | last => simpa only [target, Fin.lastCases_last] using hPlast k
    | cast i => simpa only [target, Fin.lastCases_castSucc] using hPold i k
  let Omega (i : Fin (n + 1)) : Set ℝ := ⋂ k, dom i (target i k)
  have hOmOpen (i : Fin (n + 1)) : IsOpen (Omega i) :=
    isOpen_iInter_of_finite fun k => hdomOpen i (target i k)
  have hOmIcc (i : Fin (n + 1)) : Icc (a i) (b i) ⊆ Omega i := by
    intro r hr
    exact mem_iInter.mpr fun k => hdomIcc i (target i k) hr
  have hOmDom (i : Fin (n + 1)) (k : Fin (Module.finrank ℝ E)) :
      Omega i ⊆ dom i (target i k) := fun _ hr => mem_iInter.mp hr k
  have hOmSub (i : Fin (n + 1)) : Omega i ⊆ Ioo (lo i) (hi i) :=
    (hOmDom i ⟨0, Nat.pos_of_ne_zero hdim⟩).trans (hdomSub i _)
  have hPsmooth (i : Fin (n + 1)) (k : Fin (Module.finrank ℝ E)) :
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
        (fun r => (TotalSpace.mk' E (E := (TangentSpace I : M i → Type _))
          (alpha i r) (P i k r) : TangentBundle I (M i))) (Omega i) := by
    rw [hPeq]
    exact (hfieldSmooth i (target i k)).mono (hOmDom i k)
  have hPadapt (i : Fin (n + 1)) (k : Fin (Module.finrank ℝ E)) :
      IsLAdapted (S i) T (alpha i) (P i k) (Omega i) := by
    rw [hPeq]
    exact fun r hr => hfieldAdapt i (target i k) r (hOmDom i k hr)
  have hPend (k : Fin (Module.finrank ℝ E)) : P (Fin.last n) k (b (Fin.last n)) = V k := by
    rw [hPlast]
    exact hfieldEnd _ _
  have hmatch (i : Fin n) (k : Fin (Module.finrank ℝ E)) :
      Phi i (P i.castSucc k (b i.castSucc)) = P i.succ k (a i.succ) := by
    rw [hPold, hfieldEnd]
    exact (Phi i).apply_symm_apply _
  have hdiff (i : Fin (n + 1)) (k : Fin (Module.finrank ℝ E))
      (r : ℝ) (hr : r ∈ Icc (a i) (b i)) :
      DifferentiableAt ℝ (chartRepAt (I := I) (alpha i) (P i k) r) r :=
    differentiableAt_chartRepAt_of_contMDiffAt_two
      (((hPsmooth i k).contMDiffAt ((hOmOpen i).mem_nhds (hOmIcc i hr))).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
  have hinner (i : Fin (n + 1)) (r : ℝ) (hr : r ∈ Icc (a i) (b i))
      (k l : Fin (Module.finrank ℝ E)) :
      ((S i).base.metric (T - r ^ 2)).inner (alpha i r) (P i k r) (P i l r) =
        ((S i).base.metric (T - (b i) ^ 2)).inner (alpha i (b i))
          (P i k (b i)) (P i l (b i)) := by
    have hsub : Icc r (b i) ⊆ Icc (a i) (b i) := Icc_subset_Icc_left hr.1
    exact metric_inner_eq_of_isLAdapted (S i) (hS i) T (alpha i) (P i k) (P i l) hr.2
      (fun t ht => hreg i t (hOmSub i (hOmIcc i (hsub ht))))
      (fun t _ => (halpha i).mdifferentiableAt (by simp))
      (fun t ht => hdiff i k t (hsub ht)) (fun t ht => hdiff i l t (hsub ht))
      (fun t ht => hPadapt i k t (hOmIcc i (hsub ht)))
      (fun t ht => hPadapt i l t (hOmIcc i (hsub ht)))
  refine ⟨P, Omega, fun i => ⟨hOmOpen i, hOmIcc i, hOmSub i⟩,
    hPsmooth, hPadapt, hPend, hmatch, ?_⟩
  intro i
  induction i using Fin.reverseInduction with
  | last =>
    intro r hr k l
    rw [hinner _ r hr k l, hPend k, hPend l]
    exact hV k l
  | cast i ih =>
    intro r hr k l
    rw [hinner _ r hr k l, ← hPhi i, hmatch i k, hmatch i l]
    exact ih _ ⟨le_rfl, hab i.succ⟩ k l

private theorem exists_compatible_variations_of_lAdapted_frames
    {n : ℕ} {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Fin (n + 1) → Type uM} [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    {D : Fin (n + 1) → RealTimeInterval}
    (S : (i : Fin (n + 1)) → SolutionOn (I := I) (M := M i) (D i))
    (hS : ∀ i, IsSolutionOn (S i)) (T : ℝ)
    (alpha : (i : Fin (n + 1)) → ℝ → M i)
    (halpha : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (alpha i))
    (a b lo hi : Fin (n + 1) → ℝ)
    (hlo : ∀ i, lo i < a i) (hab : ∀ i, a i < b i) (hhi : ∀ i, b i < hi i)
    (hadj : ∀ i : Fin n, b i.castSucc = a i.succ)
    (hreg : ∀ i, ∀ r ∈ Ioo (lo i) (hi i), T - r ^ 2 ∈ (D i).regular)
    (F : (i : Fin n) → PartialDiffeomorph I I (M i.castSucc) (M i.succ) ∞)
    (hsource : ∀ i, alpha i.castSucc (b i.castSucc) ∈ (F i).source)
    (hpoint : ∀ i, F i (alpha i.castSucc (b i.castSucc)) = alpha i.succ (a i.succ))
    (hmetric : ∀ i X Y,
      ((S i.succ).base.metric (T - (a i.succ) ^ 2)).inner
        (F i (alpha i.castSucc (b i.castSucc)))
        (mfderiv I I (F i : M i.castSucc → M i.succ) (alpha i.castSucc (b i.castSucc)) X)
        (mfderiv I I (F i : M i.castSucc → M i.succ) (alpha i.castSucc (b i.castSucc)) Y) =
      ((S i.castSucc).base.metric (T - (b i.castSucc) ^ 2)).inner
        (alpha i.castSucc (b i.castSucc)) X Y)
    (V : Fin (Module.finrank ℝ E) → TangentSpace I (alpha (Fin.last n) (b (Fin.last n))))
    (hV : ∀ k l,
      ((S (Fin.last n)).base.metric (T - (b (Fin.last n)) ^ 2)).inner
        (alpha (Fin.last n) (b (Fin.last n))) (V k) (V l) = if k = l then 1 else 0) :
    a 0 < b (Fin.last n) ∧
    ∃ (P : (i : Fin (n + 1)) → Fin (Module.finrank ℝ E) → ∀ r, TangentSpace I (alpha i r))
      (Omega : Fin (n + 1) → Set ℝ),
      (∀ i, IsOpen (Omega i) ∧ Icc (a i) (b i) ⊆ Omega i ∧ Omega i ⊆ Ioo (lo i) (hi i)) ∧
      (∀ i k, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
        (fun r => (TotalSpace.mk' E (E := (TangentSpace I : M i → Type _))
          (alpha i r) (P i k r) : TangentBundle I (M i))) (Omega i)) ∧
      (∀ i k, IsLAdapted (S i) T (alpha i) (P i k) (Omega i)) ∧
      (∀ k, P (Fin.last n) k (b (Fin.last n)) = V k) ∧
      (∀ i k,
        mfderiv I I (F i : M i.castSucc → M i.succ) (alpha i.castSucc (b i.castSucc))
          (P i.castSucc k (b i.castSucc)) = P i.succ k (a i.succ)) ∧
      (∀ i r, r ∈ Icc (a i) (b i) → ∀ k l,
        ((S i).base.metric (T - r ^ 2)).inner (alpha i r) (P i k r) (P i l r) =
          if k = l then 1 else 0) ∧
      ∀ k : Fin (Module.finrank ℝ E), ∃ f : (i : Fin (n + 1)) → ℝ → ℝ → M i,
        (∀ i, IsSmoothVariation (I := I) (f i)) ∧
        (∀ i t, t ∈ Icc (a i) (b i) → f i 0 =ᶠ[𝓝 t] alpha i) ∧
        (∀ i t, t ∈ Icc (a i) (b i) →
          (fun r => (mfderiv 𝓘(ℝ, ℝ) I (fun e => f i e r) 0 1 : E)) =ᶠ[𝓝 t]
            (fun r => ((r - a 0) / (b (Fin.last n) - a 0)) • P i k r)) ∧
        (∀ᶠ e in 𝓝 (0 : ℝ), f 0 e (a 0) = alpha 0 (a 0)) ∧
        ∀ᶠ e in 𝓝 (0 : ℝ), ∀ i : Fin n,
          f i.castSucc e (b i.castSucc) ∈ (F i).source ∧
          F i (f i.castSucc e (b i.castSucc)) = f i.succ e (a i.succ) := by
  classical
  have hspan (i : Fin (n + 1)) : a i < b (Fin.last n) := by
    induction i using Fin.reverseInduction with
    | last => exact hab _
    | cast i ih => exact (hab i.castSucc).trans ((hadj i).trans_lt ih)
  let Phi (i : Fin n) : TangentSpace I (alpha i.castSucc (b i.castSucc)) ≃ₗ[ℝ]
      TangentSpace I (alpha i.succ (a i.succ)) :=
    ((F i).isLocalDiffeomorphAt I I ∞ (hsource i)).mfderivToContinuousLinearEquiv
      (by simp) |>.toLinearEquiv
  have hPhi (i : Fin n) (X Y : TangentSpace I (alpha i.castSucc (b i.castSucc))) :
      ((S i.succ).base.metric (T - (a i.succ) ^ 2)).inner (alpha i.succ (a i.succ))
        (Phi i X) (Phi i Y) =
      ((S i.castSucc).base.metric (T - (b i.castSucc) ^ 2)).inner
        (alpha i.castSucc (b i.castSucc)) X Y := by
    change ((S i.succ).base.metric (T - (a i.succ) ^ 2)).inner (alpha i.succ (a i.succ))
      (mfderiv I I (F i : M i.castSucc → M i.succ) (alpha i.castSucc (b i.castSucc)) X)
      (mfderiv I I (F i : M i.castSucc → M i.succ) (alpha i.castSucc (b i.castSucc)) Y) = _
    have heq := congrArg (fun p : M i.succ =>
      ((S i.succ).base.metric (T - (a i.succ) ^ 2)).inner p
        (mfderiv I I (F i : M i.castSucc → M i.succ) (alpha i.castSucc (b i.castSucc)) X)
        (mfderiv I I (F i : M i.castSucc → M i.succ) (alpha i.castSucc (b i.castSucc)) Y))
      (hpoint i)
    exact heq.symm.trans (hmetric i X Y)
  obtain ⟨P, Omega, hOmega, hP, hAdapt, hEnd, hMatch, hON⟩ :=
    exists_compatible_lAdapted_frames S hS T alpha halpha a b lo hi hlo
      (fun i => (hab i).le) hhi hreg Phi hPhi V hV
  refine ⟨hspan 0, P, Omega, hOmega, hP, hAdapt, hEnd, hMatch, hON, ?_⟩
  intro k
  let chi : ℝ → ℝ := fun r => (r - a 0) / (b (Fin.last n) - a 0)
  let Y : Fin (n + 1) → ℝ → E := fun i r => chi r • P i k r
  have hchi : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ chi :=
    (contMDiff_id.sub contMDiff_const).div_const _
  have hY (i : Fin (n + 1)) : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r => (⟨alpha i r, Y i r⟩ : TangentBundle I (M i))) (Omega i) :=
    hchi.contMDiffOn.smul_bundle (hP i k)
  have hfield (i : Fin n) :
      (mfderiv I I (F i : M i.castSucc → M i.succ) (alpha i.castSucc (b i.castSucc))
        (Y i.castSucc (b i.castSucc)) : E) = Y i.succ (a i.succ) := by
    change Phi i (chi (b i.castSucc) • P i.castSucc k (b i.castSucc)) =
      chi (a i.succ) • P i.succ k (a i.succ)
    rw [map_smul, hMatch, hadj]
  have hfirst : Y 0 (a 0) = 0 := by
    simp only [Y, chi, sub_self, zero_div, zero_smul]
    rfl
  exact exists_compatible_variations_of_endpoint_fields
    (fun i => (S i).base.metric (T - (a i) ^ 2)) alpha Y a b hab
    Omega (fun i => (hOmega i).1) (fun i => (hOmega i).2.1) hY
    (fun i => (F i : M i.castSucc → M i.succ)) (fun i => (F i).source)
    (fun i => (F i).open_source)
    (fun i => (F i).contMDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))
    hsource hpoint hfield hfirst

private theorem finite_piece_weighted_trace_bound
    {n : ℕ} {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Fin (n + 1) → Type uM} [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    {D : Fin (n + 1) → RealTimeInterval}
    (S : (i : Fin (n + 1)) → SolutionOn (I := I) (M := M i) (D i))
    (hS : ∀ i, IsSolutionOn (S i)) (T : ℝ)
    (alpha : (i : Fin (n + 1)) → ℝ → M i)
    (s : Fin (n + 2) → ℝ) (hs : Monotone s) (ha : 0 < s 0)
    (hav : s 0 < s (Fin.last (n + 1)))
    (P : (i : Fin (n + 1)) → Fin (Module.finrank ℝ E) →
      ∀ t, TangentSpace I (alpha i t))
    (hgeo : ∀ i, IsLRegularizedGeodesicOn (S i) T (alpha i)
      (Ioo (s i.castSucc) (s i.succ)))
    (hLag : ∀ i, ContinuousOn (lRegularizedLagrangian (S i) T (alpha i))
      (Icc (s i.castSucc) (s i.succ)))
    (hHam : ∀ i, IntervalIntegrable (lHamSq (S i) T (alpha i)) volume
      (s i.castSucc) (s i.succ))
    (hreg : ∀ i, ∀ t ∈ Icc (s i.castSucc) (s i.succ), T - t ^ 2 ∈ (D i).regular)
    (halpha : ∀ i, ∀ t ∈ Icc (s i.castSucc) (s i.succ),
      MDifferentiableAt 𝓘(ℝ, ℝ) I (alpha i) t)
    (hP : ∀ i k t, t ∈ Icc (s i.castSucc) (s i.succ) →
      DifferentiableAt ℝ (chartRepAt (I := I) (alpha i) (P i k) t) t)
    (hDP : ∀ i k, IsLAdapted (S i) T (alpha i) (P i k)
      (Icc (s i.castSucc) (s i.succ)))
    (hON : ∀ i k l,
      ((S i).base.metric (T - (s i.succ) ^ 2)).inner (alpha i (s i.succ))
        (P i k (s i.succ)) (P i l (s i.succ)) = if k = l then 1 else 0)
    (hindexInt : ∀ i k, IntervalIntegrable
      (lRegularizedIndexIntegrand (S i) T (alpha i)
        (fun t => ((t - s 0) / (s (Fin.last (n + 1)) - s 0)) • P i k t)
        (fun t => ((t - s 0) / (s (Fin.last (n + 1)) - s 0)) • P i k t))
      volume (s i.castSucc) (s i.succ))
    (hscalar : ∀ i : Fin n,
      (S i.castSucc).scalar (T - (s i.castSucc.succ) ^ 2)
          (alpha i.castSucc (s i.castSucc.succ)) =
        (S i.succ).scalar (T - (s i.succ.castSucc) ^ 2)
          (alpha i.succ (s i.succ.castSucc)))
    (hlag : ∀ i : Fin n,
      lRegularizedLagrangian (S i.castSucc) T (alpha i.castSucc) (s i.castSucc.succ) =
        lRegularizedLagrangian (S i.succ) T (alpha i.succ) (s i.succ.castSucc))
    (hfinal : lVelocity (I := I) (alpha (Fin.last n)) (s (Fin.last (n + 1))) = 0)
    (hindex : ∀ k : Fin (Module.finrank ℝ E), 0 ≤ ∑ i : Fin (n + 1),
      lRegularizedIndex (S i) T (alpha i)
        (fun t => ((t - s 0) / (s (Fin.last (n + 1)) - s 0)) • P i k t)
        (fun t => ((t - s 0) / (s (Fin.last (n + 1)) - s 0)) • P i k t)
        (s i.castSucc) (s i.succ)) :
    (∑ i : Fin (n + 1), ∫ t in (s i.castSucc)..(s i.succ),
      (1 - (s 0) ^ 2 / t ^ 2) * lRegularizedLagrangian (S i) T (alpha i) t) +
      2 * s (Fin.last (n + 1)) *
        (S (Fin.last n)).scalar (T - (s (Fin.last (n + 1))) ^ 2)
          (alpha (Fin.last n) (s (Fin.last (n + 1)))) *
        (s (Fin.last (n + 1)) - s 0) ^ 2 ≤
      2 * (Module.finrank ℝ E : ℝ) * (s (Fin.last (n + 1)) - s 0) := by
  classical
  let a := s 0
  let v := s (Fin.last (n + 1))
  let delta := v - a
  let chi : ℝ → ℝ := fun t => (t - a) / delta
  let L (i : Fin (n + 1)) := lRegularizedLagrangian (S i) T (alpha i)
  let R (i : Fin (n + 1)) (t : ℝ) := (S i).scalar (T - t ^ 2) (alpha i t)
  let J (i : Fin (n + 1)) := ∑ k : Fin (Module.finrank ℝ E),
    lRegularizedIndex (S i) T (alpha i) (fun t => chi t • P i k t)
      (fun t => chi t • P i k t) (s i.castSucc) (s i.succ)
  let A (i : Fin (n + 1)) := ∫ t in (s i.castSucc)..(s i.succ),
    (1 - a ^ 2 / t ^ 2) * L i t
  let Q (i : Fin (n + 1)) (t : ℝ) := t * (t - a) ^ 2 * R i t
  let F (i : Fin (n + 1)) (t : ℝ) := ((t - a) ^ 2 / t) * L i t
  have hd : 0 < delta := sub_pos.mpr hav
  have hv : 0 < v := ha.trans hav
  have hleft (i : Fin (n + 1)) : a ≤ s i.castSucc := hs (Fin.zero_le _)
  have hordered (i : Fin (n + 1)) : s i.castSucc ≤ s i.succ :=
    hs i.castSucc_le_succ
  have hpos (i : Fin (n + 1)) : 0 < s i.castSucc := ha.trans_le (hleft i)
  have hpiece (i : Fin (n + 1)) :
      4 * delta ^ 2 * J i =
        2 * (Module.finrank ℝ E : ℝ) * (s i.succ - s i.castSucc) -
          4 * (Q i (s i.succ) - Q i (s i.castSucc)) - A i +
          (F i (s i.succ) - F i (s i.castSucc)) := by
    have hnonzero (t : ℝ) (ht : t ∈ Icc (s i.castSucc) (s i.succ)) : t ≠ 0 :=
      ((hpos i).trans_le ht.1).ne'
    have hweight : ContinuousOn (fun t => (chi t / t) ^ 2)
        (uIcc (s i.castSucc) (s i.succ)) := by
      rw [uIcc_of_le (hordered i)]
      exact (((continuousOn_id.sub continuousOn_const).div_const delta).div
        continuousOn_id hnonzero).pow 2
    have hHamChi := (hHam i).continuousOn_mul hweight
    have hchi (t : ℝ) (_ht : t ∈ Icc (s i.castSucc) (s i.succ)) :
        HasDerivAt chi (1 / delta) t :=
      ((hasDerivAt_id t).sub_const a).div_const delta
    have htrace := lRegularizedIndex_trace_smul_function (S i) (hS i) T (alpha i)
      (P i) chi (fun _ => 1 / delta) (s i.castSucc) (s i.succ) (hpos i) (hordered i)
      hchi (hreg i) (halpha i) (hP i) (hDP i) (hON i) (hindexInt i)
      intervalIntegrable_const hHamChi
    have hHamEq :
        (∫ t in (s i.castSucc)..(s i.succ), (chi t / t) ^ 2 * lHamSq (S i) T (alpha i) t) =
          (∫ t in (s i.castSucc)..(s i.succ),
            ((t - a) / t) ^ 2 * lHamSq (S i) T (alpha i) t) / delta ^ 2 := by
      rw [← intervalIntegral.integral_div]
      apply intervalIntegral.integral_congr
      intro t ht
      have ht0 := hnonzero t (by simpa only [uIcc_of_le (hordered i)] using ht)
      dsimp only [chi]
      field_simp [hd.ne', ht0]
    have ht : 4 * delta ^ 2 * J i =
        2 * (Module.finrank ℝ E : ℝ) * (s i.succ - s i.castSucc) -
          4 * (Q i (s i.succ) - Q i (s i.castSucc)) -
          4 * (∫ t in (s i.castSucc)..(s i.succ),
            ((t - a) / t) ^ 2 * lHamSq (S i) T (alpha i) t) := by
      change J i = _ at htrace
      rw [htrace, hHamEq, intervalIntegral.integral_const]
      dsimp only [Q, R, chi]
      simp only [smul_eq_mul]
      field_simp [hd.ne']
      ring
    have he := integral_lHamSq_mul_eq_of_geodesic (S i) (hS i) T (alpha i) (a := a)
      (ha.trans_le (hleft i)) (hordered i) (hgeo i) (hLag i) (hHam i)
    change 4 * (∫ t in (s i.castSucc)..(s i.succ),
      ((t - a) / t) ^ 2 * lHamSq (S i) T (alpha i) t) =
        A i - (F i (s i.succ) - F i (s i.castSucc)) at he
    linarith
  have telescope (f g : Fin (n + 1) → ℝ)
      (hmatch : ∀ i : Fin n, f i.castSucc = g i.succ) :
      (∑ i : Fin (n + 1), (f i - g i)) = f (Fin.last n) - g 0 := by
    rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc f, Fin.sum_univ_succ g]
    have hmid : (∑ i : Fin n, f i.castSucc) = ∑ i : Fin n, g i.succ :=
      Finset.sum_congr rfl (fun i _ => hmatch i)
    rw [hmid]
    ring
  have ht : (∑ i : Fin (n + 1), (s i.succ - s i.castSucc)) = delta := by
    exact telescope (fun i => s i.succ) (fun i => s i.castSucc) (fun _ => rfl)
  have hQ : (∑ i : Fin (n + 1), (Q i (s i.succ) - Q i (s i.castSucc))) =
      v * delta ^ 2 * R (Fin.last n) v := by
    have hh := telescope (fun i => Q i (s i.succ)) (fun i => Q i (s i.castSucc))
      (fun i => by dsimp only [Q, R]; rw [hscalar i]; simp only [Fin.castSucc_succ])
    simpa only [Q, a, v, delta, Fin.succ_last, Fin.castSucc_zero, sub_self,
      zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, zero_mul, sub_zero] using hh
  have hF : (∑ i : Fin (n + 1), (F i (s i.succ) - F i (s i.castSucc))) =
      (delta ^ 2 / v) * L (Fin.last n) v := by
    have hh := telescope (fun i => F i (s i.succ)) (fun i => F i (s i.castSucc))
      (fun i => by dsimp only [F, L]; rw [hlag i]; simp only [Fin.castSucc_succ])
    simpa only [F, a, v, delta, Fin.succ_last, Fin.castSucc_zero, sub_self,
      zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_div, zero_mul, sub_zero] using hh
  have hsum := congrArg (fun f : Fin (n + 1) → ℝ => ∑ i, f i) (funext hpiece)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_sub_distrib] at ht hQ hF
  rw [ht, hQ, hF] at hsum
  have hLv : L (Fin.last n) v = 2 * v ^ 2 * R (Fin.last n) v := by
    dsimp only [L, lRegularizedLagrangian, lRegularizedSpeedSq]
    rw [hfinal]
    simp only [map_zero, zero_add, mul_zero]
    rfl
  have hflux : (delta ^ 2 / v) * L (Fin.last n) v =
      2 * v * R (Fin.last n) v * delta ^ 2 := by
    rw [hLv]
    field_simp [hv.ne']
  rw [hflux] at hsum
  have hnonneg : 0 ≤ ∑ i : Fin (n + 1), J i := by
    dsimp only [J]
    rw [Finset.sum_comm]
    exact Finset.sum_nonneg (fun k _ => hindex k)
  have hp := mul_nonneg (show 0 ≤ 4 * delta ^ 2 by positivity) hnonneg
  change (∑ i : Fin (n + 1), A i) +
    2 * v * R (Fin.last n) v * delta ^ 2 ≤ 2 * (Module.finrank ℝ E : ℝ) * delta
  linarith

private theorem lagrangian_continuousOn_and_hamilton_intervalIntegrable_on_piece
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (T : ℝ) (alpha : ℝ → M)
    (halpha : ContMDiff 𝓘(ℝ, ℝ) I (8 : ℕ) alpha)
    {a b lo hi : ℝ} (hlo : lo < a) (hab : a ≤ b) (hhi : b < hi)
    (hreg : ∀ r ∈ Ioo lo hi, T - r ^ 2 ∈ D.regular)
    (hgeo : IsLRegularizedGeodesicOn S T alpha (Icc a b)) :
    ContinuousOn (lRegularizedLagrangian S T alpha) (Icc a b) ∧
      IntervalIntegrable (lHamSq S T alpha) volume a b := by
  let L := lRegularizedLagrangian S T alpha
  let F : ℝ → ℝ := fun r => r * L r
  have hf : IsSmoothVariation (I := I) (fun _ : ℝ => alpha) :=
    halpha.comp contMDiff_snd
  have hfamily := lRegularizedLagrangian_contDiffOn_two S hS T (fun _ : ℝ => alpha) hf
  have hpair : ContDiff ℝ 2 (fun r : ℝ => ((0 : ℝ), r)) :=
    contDiff_const.prodMk contDiff_id
  have hL : ContDiffOn ℝ 2 L (Ioo lo hi) := by
    change ContDiffOn ℝ 2
      ((fun p : ℝ × ℝ => lRegularizedLagrangian S T alpha p.2) ∘
        fun r : ℝ => ((0 : ℝ), r)) (Ioo lo hi)
    exact hfamily.comp hpair.contDiffOn (fun r hr => hreg r hr)
  have hseg : Icc a b ⊆ Ioo lo hi :=
    fun r hr => ⟨hlo.trans_le hr.1, hr.2.trans_lt hhi⟩
  have hcont : ContinuousOn L (Icc a b) := hL.continuousOn.mono hseg
  have hF : ContDiffOn ℝ 2 F (Ioo lo hi) := contDiffOn_id.mul hL
  have hdcont : ContinuousOn (deriv F) (Icc a b) :=
    (hF.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)).mono hseg
  have hIntL : IntervalIntegrable L volume a b := hcont.intervalIntegrable_of_Icc hab
  have hIntD : IntervalIntegrable (deriv F) volume a b :=
    hdcont.intervalIntegrable_of_Icc hab
  have hInt : IntervalIntegrable (fun r => (L r - deriv F r) / 4) volume a b :=
    (hIntL.sub hIntD).div_const 4
  have hcurve : IsLRegularizedCurveOn S T alpha (Icc a b) (alpha 0)
      ((1 / 2 : ℝ) • lVelocity (I := I) alpha 0) := by
    refine ⟨rfl, ?_, hgeo⟩
    rw [two_smul, ← add_smul]
    norm_num
  refine ⟨hcont, hInt.congr ?_⟩
  intro r hr
  have hr' : r ∈ Icc a b := Ioc_subset_Icc_self (by simpa only [uIoc_of_le hab] using hr)
  have hderiv : deriv F r = L r - 4 * lHamSq S T alpha r :=
    (lLagMul_deriv S hS T hcurve hr').deriv
  change (L r - deriv F r) / 4 = lHamSq S T alpha r
  rw [hderiv]
  ring

theorem sum_integral_lRegularizedLagrangian_mul_add_scalar_le_of_variational_minimum
    {n : ℕ} {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Fin (n + 1) → Type uM} [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    {D : Fin (n + 1) → RealTimeInterval}
    (S : (i : Fin (n + 1)) → SolutionOn (I := I) (M := M i) (D i))
    (hS : ∀ i, IsSolutionOn (S i)) (T : ℝ)
    (alpha : (i : Fin (n + 1)) → ℝ → M i)
    (halpha : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (alpha i))
    (s : Fin (n + 2) → ℝ) (hs : StrictMono s) (ha : 0 < s 0)
    (lo hi : Fin (n + 1) → ℝ)
    (hlo : ∀ i, lo i < s i.castSucc) (hhi : ∀ i, s i.succ < hi i)
    (hreg : ∀ i, ∀ r ∈ Ioo (lo i) (hi i), T - r ^ 2 ∈ (D i).regular)
    (hgeo : ∀ i, IsLRegularizedGeodesicOn (S i) T (alpha i)
      (Icc (s i.castSucc) (s i.succ)))
    (F : (i : Fin n) → PartialDiffeomorph I I (M i.castSucc) (M i.succ) ∞)
    (hsource : ∀ i, alpha i.castSucc (s i.castSucc.succ) ∈ (F i).source)
    (hpoint : ∀ i,
      F i (alpha i.castSucc (s i.castSucc.succ)) = alpha i.succ (s i.succ.castSucc))
    (hmetric : ∀ (i : Fin n) (x : M i.castSucc), x ∈ (F i).source →
      ∀ X Y : TangentSpace I x,
      ((S i.castSucc).base.metric (T - (s i.castSucc.succ) ^ 2)).inner x X Y =
        ((S i.succ).base.metric (T - (s i.castSucc.succ) ^ 2)).inner (F i x)
          (mfderiv I I (F i : M i.castSucc → M i.succ) x X)
          (mfderiv I I (F i : M i.castSucc → M i.succ) x Y))
    (hvelocity : ∀ i : Fin n,
      (mfderiv I I (F i : M i.castSucc → M i.succ)
        (alpha i.castSucc (s i.castSucc.succ))
        (lVelocity (I := I) (alpha i.castSucc) (s i.castSucc.succ)) : E) =
          lVelocity (I := I) (alpha i.succ) (s i.succ.castSucc))
    (hfinal : lVelocity (I := I) (alpha (Fin.last n)) (s (Fin.last (n + 1))) = 0)
    (hmin : ∀ f : (i : Fin (n + 1)) → ℝ → ℝ → M i,
      (∀ i, IsSmoothVariation (I := I) (f i)) →
      (∀ i r, r ∈ Icc (s i.castSucc) (s i.succ) → f i 0 =ᶠ[𝓝 r] alpha i) →
      (∀ᶠ e in 𝓝 (0 : ℝ), f 0 e (s 0) = alpha 0 (s 0)) →
      (∀ᶠ e in 𝓝 (0 : ℝ), ∀ i : Fin n,
        f i.castSucc e (s i.castSucc.succ) ∈ (F i).source ∧
        F i (f i.castSucc e (s i.castSucc.succ)) = f i.succ e (s i.succ.castSucc)) →
      IsLocalMin (fun e => ∑ i : Fin (n + 1),
        lRegularizedAction (S i) T (f i e) (s i.castSucc) (s i.succ)) 0) :
    (∑ i : Fin (n + 1), ∫ r in (s i.castSucc)..(s i.succ),
      (1 - (s 0) ^ 2 / r ^ 2) * lRegularizedLagrangian (S i) T (alpha i) r) +
      2 * s (Fin.last (n + 1)) *
        (S (Fin.last n)).scalar (T - (s (Fin.last (n + 1))) ^ 2)
          (alpha (Fin.last n) (s (Fin.last (n + 1)))) *
        (s (Fin.last (n + 1)) - s 0) ^ 2 ≤
      2 * (Module.finrank ℝ E : ℝ) * (s (Fin.last (n + 1)) - s 0) := by
  classical
  by_cases hE : Module.finrank ℝ E = 0
  · have : Subsingleton E := (Module.finrank_eq_zero_iff_of_free ℝ E).mp hE
    have hscalarZero (i : Fin (n + 1)) (t : ℝ) (x : M i) : (S i).scalar t x = 0 :=
      metricScalarAt_eq_zero_of_finrank_eq_zero ((S i).base.metric t) hE x
    have hlagZero (i : Fin (n + 1)) (r : ℝ) :
        lRegularizedLagrangian (S i) T (alpha i) r = 0 := by
      have hv : lVelocity (I := I) (alpha i) r = 0 := by
        change (_ : E) = _
        exact Subsingleton.elim _ _
      dsimp only [lRegularizedLagrangian]
      rw [hv, hscalarZero]
      simp
    simp only [hlagZero, hscalarZero, mul_zero, intervalIntegral.integral_zero,
      Finset.sum_const_zero, zero_add, hE, Nat.cast_zero, zero_mul, le_refl]
  · have : NeZero (Module.finrank ℝ E) := ⟨hE⟩
    have hscalar (i : Fin n) :
        (S i.castSucc).scalar (T - (s i.castSucc.succ) ^ 2)
            (alpha i.castSucc (s i.castSucc.succ)) =
          (S i.succ).scalar (T - (s i.succ.castSucc) ^ 2)
            (alpha i.succ (s i.succ.castSucc)) := by
      have h := metricScalarAt_eq_of_partialDiffeomorph_inner
        ((S i.castSucc).base.metric (T - (s i.castSucc.succ) ^ 2))
        ((S i.succ).base.metric (T - (s i.castSucc.succ) ^ 2))
        (F i) ⟨(F i).source, (F i).open_source⟩ (fun _ hx => hx)
        (hmetric i) (hsource i)
      calc
        (S i.castSucc).scalar (T - (s i.castSucc.succ) ^ 2)
            (alpha i.castSucc (s i.castSucc.succ)) =
            metricScalarAt ((S i.castSucc).base.metric (T - (s i.castSucc.succ) ^ 2))
              (alpha i.castSucc (s i.castSucc.succ)) := rfl
        _ = metricScalarAt ((S i.succ).base.metric (T - (s i.castSucc.succ) ^ 2))
              (F i (alpha i.castSucc (s i.castSucc.succ))) := h
        _ = (S i.succ).scalar (T - (s i.succ.castSucc) ^ 2)
              (alpha i.succ (s i.succ.castSucc)) := by
          rw [hpoint i]
          rfl
    have hlag (i : Fin n) :
        lRegularizedLagrangian (S i.castSucc) T (alpha i.castSucc) (s i.castSucc.succ) =
          lRegularizedLagrangian (S i.succ) T (alpha i.succ) (s i.succ.castSucc) := by
      dsimp only [lRegularizedLagrangian]
      rw [hmetric i _ (hsource i), hvelocity i, hpoint i, hscalar i]
      rfl
    obtain ⟨V, hV⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I)
      ((S (Fin.last n)).base.metric (T - (s (Fin.last (n + 1))) ^ 2))
      (alpha (Fin.last n) (s (Fin.last (n + 1))))
    let a : Fin (n + 1) → ℝ := fun i => s i.castSucc
    let b : Fin (n + 1) → ℝ := fun i => s i.succ
    have hab (i : Fin (n + 1)) : a i < b i := hs i.castSucc_lt_succ
    have hadj (i : Fin n) : b i.castSucc = a i.succ := rfl
    have hcoeff (i : Fin (n + 1)) :
        ContinuousOn (lRegularizedLagrangian (S i) T (alpha i)) (Icc (a i) (b i)) ∧
          IntervalIntegrable (lHamSq (S i) T (alpha i)) volume (a i) (b i) :=
      lagrangian_continuousOn_and_hamilton_intervalIntegrable_on_piece
        (S i) (hS i) T (alpha i)
        ((halpha i).of_le (by decide : (8 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))
        (hlo i) (hab i).le (hhi i) (hreg i) (hgeo i)
    have hpointMetric (i : Fin n) (X Y : TangentSpace I (alpha i.castSucc (b i.castSucc))) :
        ((S i.succ).base.metric (T - (a i.succ) ^ 2)).inner
          (F i (alpha i.castSucc (b i.castSucc)))
          (mfderiv I I (F i : M i.castSucc → M i.succ)
            (alpha i.castSucc (b i.castSucc)) X)
          (mfderiv I I (F i : M i.castSucc → M i.succ)
            (alpha i.castSucc (b i.castSucc)) Y) =
        ((S i.castSucc).base.metric (T - (b i.castSucc) ^ 2)).inner
          (alpha i.castSucc (b i.castSucc)) X Y :=
      (hmetric i _ (hsource i) X Y).symm
    obtain ⟨hspan, P, Omega, hOmega, hP, hAdapt, hEnd, hMatch, hON, hvar⟩ :=
      exists_compatible_variations_of_lAdapted_frames S hS T alpha halpha
        a b lo hi hlo hab hhi hadj hreg F hsource hpoint hpointMetric V hV
    let chi : ℝ → ℝ := fun r => (r - s 0) / (s (Fin.last (n + 1)) - s 0)
    let Y (i : Fin (n + 1)) (k : Fin (Module.finrank ℝ E)) (r : ℝ) := chi r • P i k r
    have hregClosed (i : Fin (n + 1)) (r : ℝ) (hr : r ∈ Icc (a i) (b i)) :
        T - r ^ 2 ∈ (D i).regular :=
      hreg i r ⟨(hlo i).trans_le hr.1, hr.2.trans_lt (hhi i)⟩
    have hchi : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 chi :=
      (contMDiff_id.sub contMDiff_const).div_const _
    have hY (i : Fin (n + 1)) (k : Fin (Module.finrank ℝ E)) :
        ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2
          (fun r => (TotalSpace.mk' E (E := (TangentSpace I : M i → Type _))
            (alpha i r) (Y i k r) : TangentBundle I (M i))) (Omega i) :=
      hchi.contMDiffOn.smul_bundle ((hP i k).of_le (by decide : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))
    have hindexInt (i : Fin (n + 1)) (k : Fin (Module.finrank ℝ E)) :
        IntervalIntegrable (lRegularizedIndexIntegrand (S i) T (alpha i)
          (Y i k) (Y i k)) volume (a i) (b i) := by
      apply intervalIntegrable_lRegularizedIndexIntegrand_of_contMDiffOn
        (S i) (hS i) T (a i) (b i) (alpha i) (Y i k) (Y i k) (hOmega i).1
      · simpa only [uIcc_of_le (hab i).le] using (hOmega i).2.1
      · exact hY i k
      · exact hY i k
      · simpa only [uIcc_of_le (hab i).le] using hregClosed i
    have hindex (k : Fin (Module.finrank ℝ E)) :
        0 ≤ ∑ i : Fin (n + 1), lRegularizedIndex (S i) T (alpha i)
          (Y i k) (Y i k) (a i) (b i) := by
      obtain ⟨f, hf, hcenter, hfield, hfirst, hjoin⟩ := hvar k
      have hvel (i : Fin (n + 1)) (r : ℝ) (hr : r ∈ Icc (a i) (b i)) :
          lVelocity (I := I) (f i 0) r = lVelocity (I := I) (alpha i) r := by
        unfold lVelocity
        rw [(hcenter i r hr).mfderiv_eq]
        rfl
      have hfgeo (i : Fin (n + 1)) :
          IsLRegularizedGeodesicOn (S i) T (f i 0) (uIcc (a i) (b i)) := by
        rw [uIcc_of_le (hab i).le]
        exact (hgeo i).congr_of_eventuallyEq (hcenter i)
      have hfvelocity (i : Fin n) :
          (mfderiv I I (F i : M i.castSucc → M i.succ)
            (f i.castSucc 0 (b i.castSucc))
            (lVelocity (I := I) (f i.castSucc 0) (b i.castSucc)) : E) =
              lVelocity (I := I) (f i.succ 0) (a i.succ) := by
        rw [hvel _ _ (right_mem_Icc.mpr (hab _).le),
          hvel _ _ (left_mem_Icc.mpr (hab _).le),
          (hcenter _ _ (right_mem_Icc.mpr (hab _).le)).self_of_nhds]
        exact hvelocity i
      have hflast : lVelocity (I := I) (f (Fin.last n) 0) (b (Fin.last n)) = 0 := by
        rw [hvel _ _ (right_mem_Icc.mpr (hab _).le)]
        exact hfinal
      have hboundary := sum_variation_acceleration_boundary_eq_zero
        (fun i r => (S i).base.metric (T - r ^ 2)) a b f
        (fun i => ((hf i.castSucc : ContMDiff _ _ _ _).comp
          (contMDiff_id.prodMk contMDiff_const)).contMDiffAt.of_le (by norm_num)) F
        (fun i x hx X Y => by
        have hclock : s i.castSucc.succ = s i.succ.castSucc := rfl
        simpa only [a, b, hclock] using hmetric i x hx X Y)
        hjoin hfvelocity (alpha 0 (s 0)) hfirst hflast
      have hnonneg := sum_lRegularizedIndex_nonneg_of_isLocalMin_sum_action
        S hS T a b f hf hfgeo (hmin f hf hcenter hfirst hjoin) hboundary
      have heq : (∑ i : Fin (n + 1), lRegularizedIndex (S i) T (f i 0)
          (fun r => lVelocity (I := I) (fun e => f i e r) 0)
          (fun r => lVelocity (I := I) (fun e => f i e r) 0) (a i) (b i)) =
          ∑ i : Fin (n + 1), lRegularizedIndex (S i) T (alpha i)
            (Y i k) (Y i k) (a i) (b i) := by
        apply Finset.sum_congr rfl
        intro i _
        apply lRegularizedIndex_congr_of_eventuallyEq
        · intro r hr
          rw [uIoo_of_le (hab i).le] at hr
          exact hcenter i r (Ioo_subset_Icc_self hr)
        · intro r hr
          rw [uIoo_of_le (hab i).le] at hr
          exact hfield i r (Ioo_subset_Icc_self hr)
        · intro r hr
          rw [uIoo_of_le (hab i).le] at hr
          exact hfield i r (Ioo_subset_Icc_self hr)
      exact heq ▸ hnonneg
    have hPdiff (i : Fin (n + 1)) (k : Fin (Module.finrank ℝ E))
        (r : ℝ) (hr : r ∈ Icc (a i) (b i)) :
        DifferentiableAt ℝ (chartRepAt (I := I) (alpha i) (P i k) r) r := by
      apply differentiableAt_chartRepAt_of_contMDiffAt_two
      exact ((hP i k).of_le (by decide : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)) r ((hOmega i).2.1 hr)).contMDiffAt
        ((hOmega i).1.mem_nhds ((hOmega i).2.1 hr))
    exact finite_piece_weighted_trace_bound S hS T alpha s hs.monotone ha hspan P
      (fun i r hr => hgeo i r (Ioo_subset_Icc_self hr))
      (fun i => (hcoeff i).1) (fun i => (hcoeff i).2) hregClosed
      (fun i r _ => (halpha i).mdifferentiableAt (by simp)) hPdiff
      (fun i k r hr => hAdapt i k r ((hOmega i).2.1 hr))
      (fun i k l => hON i (b i) (right_mem_Icc.mpr (hab i).le) k l)
      hindexInt hscalar hlag hfinal hindex

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Index/FiniteVariation.lean ======
