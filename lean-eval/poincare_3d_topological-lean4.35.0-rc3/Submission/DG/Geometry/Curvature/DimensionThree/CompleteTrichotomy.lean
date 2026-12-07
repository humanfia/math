-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/UniversalCover/Flat.lean, DifferentialGeometry/Geometry/Metric/UniversalCover/ParallelSubbundle.lean, DifferentialGeometry/Geometry/Metric/UniversalCover/ParallelLineSplitting.lean, DifferentialGeometry/Geometry/Curvature/DimensionThree/CompleteTrichotomy.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Exponential.RadialFlat
import Submission.DG.Geometry.Metric.UniversalCover.Completeness
import Submission.DG.Geometry.Metric.UniversalCover.Curvature
import Submission.DG.Geometry.Metric.UniversalCover.Coordinates
import Submission.DG.Bundle.SmoothSubbundle.Basic
import Submission.DG.Geometry.Connection.ParallelLine
import Submission.DG.Geometry.Connection.LeviCivita.Christoffel.CorrectionContraction
import Submission.DG.Geometry.Connection.GlobalParallelLineSplitting
import Submission.DG.Geometry.Curvature.DimensionOne.Flat
import Submission.DG.Geometry.Curvature.DimensionThree.ScalarPositivity
import Submission.DG.Geometry.Curvature.DimensionThree.RankTrichotomy
import Submission.DG.Geometry.Curvature.DimensionThree.CurvatureOperator.Metric
import Submission.DG.Geometry.Curvature.Coordinates.RiemannTensorBridge
import Submission.DG.Geometry.Curvature.Product
import Submission.DG.Geometry.Metric.Product
import Submission.DG.Geometry.Metric.Construction.CompactPerturbationCompleteness
import Submission.DG.Geometry.Metric.Pullback.Cross
import Submission.DG.Geometry.Metric.Convergence.Naturality.PullbackCross

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/UniversalCover/Flat.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Tensor0SBundle
open scoped Bundle Manifold ContDiff

namespace DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [ConnectedSpace M] [Nonempty M]

def HasEuclideanUniversalCover
    (g : SmoothRiemannianMetric I M) : Prop :=
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  let _ : SemilocallySimplyConnectedSpace M :=
    manifold_semilocallySimplyConnectedSpace (I := I)
  let _ : Inhabited M := ⟨Classical.choice (inferInstance : Nonempty M)⟩
  let gtilde := liftedMetric (I := I) g
  ∃ (p : UniversalCover M)
      (F : Diffeomorph (modelWithCornersSelf Real E) I E (UniversalCover M) ∞),
    ∀ (z : E) (a b : TangentSpace (modelWithCornersSelf Real E) z),
      gtilde.inner (F z)
          (mfderiv (modelWithCornersSelf Real E) I F z a)
          (mfderiv (modelWithCornersSelf Real E) I F z b) =
        gtilde.inner p
          (show TangentSpace I p from (show E from a))
          (show TangentSpace I p from (show E from b))

theorem hasEuclideanUniversalCover_of_riemannOp_eq_zero
    (g : SmoothRiemannianMetric I M)
    (hg : DifferentialGeometry.RiemannianMetricComplete (I := I) g)
    (hR : ∀ x (X Y Z : TangentSpace I x),
      riemannOp (LeviCivita (I := I) g) x X Y Z = 0) :
    HasEuclideanUniversalCover (I := I) (M := M) g := by
  let : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  let : SemilocallySimplyConnectedSpace M :=
    manifold_semilocallySimplyConnectedSpace (I := I)
  let : Inhabited M := ⟨Classical.choice (inferInstance : Nonempty M)⟩
  let : SecondCountableTopology H := ModelWithCorners.secondCountableTopology I
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let : RegularSpace (UniversalCover M) := uc_regularSpace (M := M) I
  let : LocallyPathConnectedSpace (UniversalCover M) :=
    ChartedSpace.locallyPathConnectedSpace H (UniversalCover M)
  let gtilde := liftedMetric (I := I) g
  let : PseudoEMetricSpace (UniversalCover M) :=
    ucPseudoEMetricSpace (I := I) (M := M) gtilde
  let (x : UniversalCover M) : NormedAddCommGroup (TangentSpace I x) :=
    (gtilde.toRiemannianMetric.toCore x).toNormedAddCommGroupOfTopology
      (gtilde.toRiemannianMetric.continuousAt x)
      (gtilde.toRiemannianMetric.isVonNBounded x)
  let (x : UniversalCover M) : InnerProductSpace Real (TangentSpace I x) :=
    .ofCoreOfTopology (gtilde.toRiemannianMetric.toCore x)
      (gtilde.toRiemannianMetric.continuousAt x)
      (gtilde.toRiemannianMetric.isVonNBounded x)
  let : RiemannianBundle (fun x : UniversalCover M => TangentSpace I x) :=
    ⟨gtilde.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E
      (fun x : UniversalCover M => TangentSpace I x) :=
    ⟨gtilde.inner, gtilde.contMDiff.continuous, by intro x v w; rfl⟩
  let : IsRiemannianManifold I (UniversalCover M) :=
    isRiemannianManifold (I := I) (M := M) gtilde
  have hgtilde : DifferentialGeometry.RiemannianMetricComplete (I := I) gtilde :=
    liftedMetric_complete (I := I) (M := M) g hg
  let : CompleteSpace (UniversalCover M) := hgtilde.complete
  have hEnorm : IsMetricNorm (I := I) (M := UniversalCover M) gtilde := by
    intro x v
    exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) gtilde x v
  have hRtilde : ∀ x (X Y Z : TangentSpace I x),
      riemannOp (LeviCivita (I := I) gtilde) x X Y Z = 0 := by
    intro x X Y Z
    rw [riemannOp_lifted_natural (I := I) (M := M) g x X Y Z
      (chartRiemannBasisIdentity_holds (I := I) gtilde x)
      (chartRiemannBasisIdentity_holds (I := I) g (proj x))]
    exact hR (proj x) X Y Z
  let p : UniversalCover M :=
    Classical.choice (inferInstance : Nonempty (UniversalCover M))
  let F := Exponential.expMapIntrinsicDiffeomorphOfRiemannOpEqZero
    (I := I) gtilde hEnorm hRtilde p
  refine ⟨p, F, ?_⟩
  intro z a b
  have hF := Exponential.expMapIntrinsic_diffeomorph_isometry_of_riemannOp_eq_zero
    (I := I) gtilde hEnorm hRtilde p z a b
  change gtilde.inner (F z)
      (mfderiv (modelWithCornersSelf Real E) I F z a)
      (mfderiv (modelWithCornersSelf Real E) I F z b) = _
  rw [show gtilde.inner p
      (show TangentSpace I p from (show E from a))
      (show TangentSpace I p from (show E from b)) =
      inner Real
        (show TangentSpace I p from (show E from a))
        (show TangentSpace I p from (show E from b)) from rfl]
  simpa [F] using hF

end DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/UniversalCover/Flat.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/UniversalCover/ParallelSubbundle.lean ======
section


open Set Filter Bundle
open scoped Topology ContDiff Manifold

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [LocallyPathConnectedSpace M]
variable [SemilocallySimplyConnectedSpace M] [Inhabited M]

private theorem proj_mem_chart_source
    (a x : UniversalCover M) (hx : x ∈ (chartAt H a).source) :
    proj x ∈ (chartAt H (proj a)).source := by
  have hx' : x ∈ (localSection a).source ∩
      (localSection a) ⁻¹' (chartAt H (proj a)).source := by
    rw [← coverChartAt_source_eq a]
    exact hx
  have hproj : (localSection a) x = proj x := by
    have h := congrArg (fun f => f x) (proj_eq_localSection a)
    exact h.symm
  simpa only [Set.mem_preimage, hproj] using hx'.2

private theorem contMDiffAt_lift_tangent_section
    (s : ∀ x : M, TangentSpace I x)
    (a : UniversalCover M)
    (hs : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E x (s x)) (proj a)) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : UniversalCover M =>
        (TotalSpace.mk' E x (s (proj x)) :
          TotalSpace E (TangentSpace I : UniversalCover M → Type _))) a := by
  refine (Bundle.contMDiffAt_section
    (s := fun x : UniversalCover M =>
      (show TangentSpace I x from s (proj x))) a).2 ?_
  have hsBase := hs
  rw [Bundle.contMDiffAt_section] at hsBase
  have hcomp := hsBase.comp a
    (proj_contMDiff (I := I) (M := M)).contMDiffAt
  apply hcomp.congr_of_eventuallyEq
  have hnhds : (chartAt H a).source ∈ 𝓝 a :=
    (chartAt H a).open_source.mem_nhds (mem_chart_source H a)
  filter_upwards [hnhds] with x hx
  have hpx := proj_mem_chart_source a x hx
  have hUC := Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
    (trivializationAt E (TangentSpace I : UniversalCover M → Type _) a)
    hx (s (proj x))
  have hBase := Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
    (trivializationAt E (TangentSpace I : M → Type _) (proj a))
    hpx (s (proj x))
  have hcoords :
      (trivializationAt E (TangentSpace I : UniversalCover M → Type _) a).continuousLinearMapAt
          ℝ x =
        (trivializationAt E (TangentSpace I : M → Type _) (proj a)).continuousLinearMapAt
          ℝ (proj x) := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx,
      TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hpx]
    exact uc_tangentBundleCore_coordChange_agree (I := I) x a
      ⟨mem_chart_source H x, hx⟩
  rw [Function.comp_apply]
  calc
    (trivializationAt E (TangentSpace I : UniversalCover M → Type _) a
          ⟨x, s (proj x)⟩).2 =
        (trivializationAt E (TangentSpace I : UniversalCover M → Type _) a).continuousLinearMapAt
          ℝ x (s (proj x)) := hUC.symm
    _ = (trivializationAt E (TangentSpace I : M → Type _) (proj a)).continuousLinearMapAt
          ℝ (proj x) (s (proj x)) :=
      congrArg (fun L : E →L[ℝ] E => L (s (proj x))) hcoords
    _ = (trivializationAt E (TangentSpace I : M → Type _) (proj a)
          ⟨proj x, s (proj x)⟩).2 := hBase

private theorem contMDiff_lift_tangent_section
    (s : ∀ x : M, TangentSpace I x)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E x (s x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : UniversalCover M =>
        (TotalSpace.mk' E x (s (proj x)) :
          TotalSpace E (TangentSpace I : UniversalCover M → Type _))) := by
  intro a
  exact contMDiffAt_lift_tangent_section (I := I) (M := M) s a (hs (proj a))

private theorem contMDiffOn_lift_tangent_section
    (s : ∀ x : M, TangentSpace I x) {U : Set M}
    (hs : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E x (s x)) U)
    (hU : IsOpen U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : UniversalCover M =>
        (TotalSpace.mk' E x (s (proj x)) :
          TotalSpace E (TangentSpace I : UniversalCover M → Type _)))
      (proj ⁻¹' U) := by
  intro a ha
  exact (contMDiffAt_lift_tangent_section (I := I) (M := M) s a
    ((hs (proj a) ha).contMDiffAt (hU.mem_nhds ha))).contMDiffWithinAt

def liftTangentSection
    (s : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) :
    ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : UniversalCover M → Type _) where
  toFun x := s (proj x)
  contMDiff_toFun := contMDiff_lift_tangent_section (I := I) (M := M) s s.contMDiff

@[simp]
theorem liftTangentSection_apply
    (s : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) (x : UniversalCover M) :
    liftTangentSection (I := I) (M := M) s x = s (proj x) :=
  rfl

def liftTangentSubbundle
    (S : ContMDiffVectorSubbundle
      (I := I) (F := E) (V := (TangentSpace I : M → Type _))
      (n := (∞ : WithTop ℕ∞))) :
    ContMDiffVectorSubbundle
      (I := I) (F := E)
      (V := (TangentSpace I : UniversalCover M → Type _))
      (n := (∞ : WithTop ℕ∞)) where
  fiber x := S.fiber (proj x)
  rank := S.rank
  exists_isSubbundleFrameOn x := by
    obtain ⟨U, s, hU, hx, hs⟩ := S.exists_frame (proj x)
    refine ⟨proj ⁻¹' U, fun i y => s i (proj y),
      hU.preimage (proj_contMDiff (I := I) (M := M)).continuous, hx, ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      exact hs.linearIndependent hy
    · intro y hy
      exact hs.spans hy
    · intro i
      exact contMDiffOn_lift_tangent_section (I := I) (M := M) (s i)
        (hs.contMDiffOn i) hU

@[simp]
theorem liftTangentSubbundle_fiber
    (S : ContMDiffVectorSubbundle
      (I := I) (F := E) (V := (TangentSpace I : M → Type _))
      (n := (∞ : WithTop ℕ∞)))
    (x : UniversalCover M) :
    (liftTangentSubbundle (I := I) (M := M) S).fiber x = S.fiber (proj x) :=
  rfl

@[simp]
theorem liftTangentSubbundle_rank
    (S : ContMDiffVectorSubbundle
      (I := I) (F := E) (V := (TangentSpace I : M → Type _))
      (n := (∞ : WithTop ℕ∞))) :
    (liftTangentSubbundle (I := I) (M := M) S).rank = S.rank :=
  rfl

private theorem trivToE_lifted_apply
    (a x : UniversalCover M) (hx : x ∈ (chartAt H a).source) (v : E) :
    DifferentialGeometry.Geometry.Connection.trivToE (I := I) a x v =
      DifferentialGeometry.Geometry.Connection.trivToE (I := I) (proj a) (proj x) v := by
  have hpx := proj_mem_chart_source a x hx
  have hcoords :
      (trivializationAt E (TangentSpace I : UniversalCover M → Type _) a).continuousLinearMapAt
          ℝ x =
        (trivializationAt E (TangentSpace I : M → Type _) (proj a)).continuousLinearMapAt
          ℝ (proj x) := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx,
      TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hpx]
    exact uc_tangentBundleCore_coordChange_agree (I := I) x a
      ⟨mem_chart_source H x, hx⟩
  exact congrArg (fun L : E →L[ℝ] E => L v) hcoords

private theorem trivFromE_lifted_apply
    (a x : UniversalCover M) (hx : x ∈ (chartAt H a).source) (v : E) :
    DifferentialGeometry.Geometry.Connection.trivFromE (I := I) a x v =
      DifferentialGeometry.Geometry.Connection.trivFromE (I := I) (proj a) (proj x) v := by
  have hpx := proj_mem_chart_source a x hx
  have hcoords :
      (trivializationAt E (TangentSpace I : UniversalCover M → Type _) a).symmL ℝ x =
        (trivializationAt E (TangentSpace I : M → Type _) (proj a)).symmL ℝ (proj x) := by
    rw [TangentBundle.symmL_trivializationAt_eq_core hx,
      TangentBundle.symmL_trivializationAt_eq_core hpx]
    exact uc_tangentBundleCore_coordChange_agree (I := I) a x
      ⟨hx, mem_chart_source H x⟩
  exact congrArg (fun L : E →L[ℝ] E => L v) hcoords

omit [IsManifold I ∞ M] in
private theorem proj_extChartAt_symm
    (a : UniversalCover M) {y : E} (hy : y ∈ (extChartAt I a).target) :
    proj ((extChartAt I a).symm y) =
      (extChartAt I (proj a)).symm y := by
  let x : UniversalCover M := (extChartAt I a).symm y
  have hxExt : x ∈ (extChartAt I a).source :=
    (extChartAt I a).map_target hy
  have hx : x ∈ (chartAt H a).source := by
    simpa only [extChartAt_source] using hxExt
  have hpx := proj_mem_chart_source a x hx
  have hpxExt : proj x ∈ (extChartAt I (proj a)).source := by
    simpa only [extChartAt_source] using hpx
  calc
    proj x = (extChartAt I (proj a)).symm
        (extChartAt I (proj a) (proj x)) :=
      ((extChartAt I (proj a)).left_inv hpxExt).symm
    _ = (extChartAt I (proj a)).symm (extChartAt I a x) := by
      rw [extChartAt_proj_eq (I := I) (M := M) a x]
    _ = (extChartAt I (proj a)).symm y := by
      rw [(extChartAt I a).right_inv hy]

open DifferentialGeometry.Geometry.Connection

variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [ConnectedSpace M] in
theorem leviCivita_lift_tangent_section
    (g : SmoothRiemannianMetric I M)
    (s : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (x : UniversalCover M) (v : TangentSpace I x) :
    (LeviCivita (I := I) (liftedMetric (I := I) g))
        (liftTangentSection (I := I) (M := M) s) x v =
      (LeviCivita (I := I) g) s (proj x) v := by
  let vBase : TangentSpace I (proj x) := v
  change (LeviCivita (I := I) (liftedMetric (I := I) g))
      (liftTangentSection (I := I) (M := M) s) x v =
    (LeviCivita (I := I) g) s (proj x) vBase
  have hgoodLift : x ∈ chartLeviCivitaGoodSet (I := I) x :=
    self_mem_chartLeviCivitaGoodSet (I := I) x
  have hgoodBase : proj x ∈ chartLeviCivitaGoodSet (I := I) (proj x) :=
    self_mem_chartLeviCivitaGoodSet (I := I) (proj x)
  have hsLiftMD :=
    (liftTangentSection (I := I) (M := M) s).mdifferentiableAt (x := x)
  have hsMD := s.mdifferentiableAt (x := proj x)
  rw [LeviCivita_chart_apply (I := I) (liftedMetric (I := I) g) x hgoodLift hsLiftMD v,
    LeviCivita_chart_apply (I := I) g (proj x) hgoodBase hsMD vBase]
  rw [chartLeviCivita_apply (I := I) (liftedMetric (I := I) g) x
      (liftTangentSection (I := I) (M := M) s) hgoodLift v,
    chartLeviCivita_apply (I := I) g (proj x) s hgoodBase vBase]
  have hchart : x ∈ (chartAt H x).source := mem_chart_source H x
  have hvalue :
      chartESectionRepr (I := I) x
          (liftTangentSection (I := I) (M := M) s) x =
        chartESectionRepr (I := I) (proj x) s (proj x) := by
    change trivToE (I := I) x x (s (proj x)) =
      trivToE (I := I) (proj x) (proj x) (s (proj x))
    exact trivToE_lifted_apply (I := I) (M := M) x x hchart (s (proj x))
  have hrep :
      (chartESectionRepr (I := I) x
          (liftTangentSection (I := I) (M := M) s) ∘
          (extChartAt I x).symm) =ᶠ[𝓝 (extChartAt I x x)]
        (chartESectionRepr (I := I) (proj x) s ∘
          (extChartAt I (proj x)).symm) := by
    have htarget : (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) :=
      (isOpen_extChartAt_target (I := I) x).mem_nhds
        ((extChartAt I x).map_source (mem_extChartAt_source x))
    filter_upwards [htarget] with y hy
    let z : UniversalCover M := (extChartAt I x).symm y
    have hzExt : z ∈ (extChartAt I x).source := (extChartAt I x).map_target hy
    have hz : z ∈ (chartAt H x).source := by
      simpa only [extChartAt_source] using hzExt
    have hproj := proj_extChartAt_symm (I := I) (M := M) x hy
    have htriv := trivToE_lifted_apply (I := I) (M := M) x z hz (s (proj z))
    change trivToE (I := I) x z (s (proj z)) =
      trivToE (I := I) (proj x) ((extChartAt I (proj x)).symm y)
        (s ((extChartAt I (proj x)).symm y))
    rw [← hproj]
    exact htriv
  have hderiv :
      fderiv ℝ
          (chartESectionRepr (I := I) x
            (liftTangentSection (I := I) (M := M) s) ∘
            (extChartAt I x).symm)
          (extChartAt I x x) =
        fderiv ℝ
          (chartESectionRepr (I := I) (proj x) s ∘
            (extChartAt I (proj x)).symm)
          (extChartAt I (proj x) (proj x)) := by
    rw [← extChartAt_proj_eq (I := I) (M := M) x x]
    exact Filter.EventuallyEq.fderiv_eq hrep
  have hcorrection :
      christoffelCorrection (I := I) (liftedMetric (I := I) g) x x
          (chartESectionRepr (I := I) (proj x) s (proj x)) v =
        christoffelCorrection (I := I) g (proj x) (proj x)
          (chartESectionRepr (I := I) (proj x) s (proj x)) vBase := by
    rw [correction_eq_contr, correction_eq_contr]
    rw [trivToE_lifted_apply (I := I) (M := M) x x hchart v]
    exact chartChristoffelContraction_lifted (I := I) (M := M) g x x hchart
      (trivToE (I := I) (proj x) (proj x) vBase)
      (chartESectionRepr (I := I) (proj x) s (proj x))
  rw [trivToE_lifted_apply (I := I) (M := M) x x hchart v,
    hvalue, hderiv, hcorrection]
  exact trivFromE_lifted_apply (I := I) (M := M) x x hchart _

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [ConnectedSpace M] in
private theorem exists_local_parallel_unit_section_liftTangentSubbundle
    (g : SmoothRiemannianMetric I M)
    (S : ContMDiffVectorSubbundle
      (I := I) (F := E) (V := (TangentSpace I : M → Type _))
      (n := (∞ : WithTop ℕ∞)))
    (hSrank : S.rank = 1)
    (hS : DifferentialGeometry.Geometry.Connection.IsParallelSubmoduleFamily g S.fiber)
    (x : UniversalCover M) :
    ∃ (U : Set (UniversalCover M))
      (s : ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : UniversalCover M → Type _)),
      IsOpen U ∧ x ∈ U ∧
      (∀ y ∈ U, s y ∈
        (liftTangentSubbundle (I := I) (M := M) S).fiber y) ∧
      (∀ y ∈ U,
        (liftedMetric (I := I) g).inner y (s y) (s y) = 1) ∧
      (∀ y ∈ U, ∀ v : TangentSpace I y,
        (LeviCivita (I := I) (liftedMetric (I := I) g)) s y v = 0) := by
  obtain ⟨U, s, hU, hx, hs_mem, hs_unit, hs_parallel⟩ :=
    DifferentialGeometry.Geometry.Connection.ContMDiffVectorSubbundle.exists_local_parallel_unit_section_of_rank_eq_one
      g S hSrank hS (proj x)
  let s' := liftTangentSection (I := I) (M := M) s
  refine ⟨proj ⁻¹' U, s',
    hU.preimage (proj_contMDiff (I := I) (M := M)).continuous, hx, ?_, ?_, ?_⟩
  · intro y hy
    exact hs_mem (proj y) hy
  · intro y hy
    exact hs_unit (proj y) hy
  · intro y hy v
    rw [leviCivita_lift_tangent_section (I := I) (M := M)]
    exact hs_parallel (proj y) hy v

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [ConnectedSpace M] in
private theorem liftTangentSubbundle_isCovariantlyInvariant_of_rank_eq_one
    (g : SmoothRiemannianMetric I M)
    (S : ContMDiffVectorSubbundle
      (I := I) (F := E) (V := (TangentSpace I : M → Type _))
      (n := (∞ : WithTop ℕ∞)))
    (hSrank : S.rank = 1)
    (hS : DifferentialGeometry.Geometry.Connection.IsParallelSubmoduleFamily g S.fiber) :
    DifferentialGeometry.Geometry.Connection.IsCovariantlyInvariantSubmoduleFamily
      (LeviCivita (I := I) (liftedMetric (I := I) g))
      (liftTangentSubbundle (I := I) (M := M) S).fiber := by
  intro sigma U hU hsigma x hx v
  let S' := liftTangentSubbundle (I := I) (M := M) S
  let g' := liftedMetric (I := I) g
  obtain ⟨W, e, hW, hxW, he_mem, he_unit, he_parallel⟩ :=
    exists_local_parallel_unit_section_liftTangentSubbundle
      (I := I) (M := M) g S hSrank hS x
  let f : UniversalCover M → ℝ := fun z => g'.inner z (sigma z) (e z)
  have hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.metric_inner_contMDiffAt
      (I := I) g' sigma.contMDiff.contMDiffAt e.contMDiff.contMDiffAt le_rfl
  have hfe : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun z : UniversalCover M =>
        TotalSpace.mk' E z (f z • e z)) x :=
    (hf.mdifferentiableAt (by simp)).smul_section
      (e.contMDiff.mdifferentiableAt (by simp))
  have heq : (fun z => sigma z) =ᶠ[𝓝 x] fun z => f z • e z := by
    filter_upwards [hU.mem_nhds hx, hW.mem_nhds hxW] with z hzU hzW
    have he_ne : e z ≠ 0 := by
      intro he0
      have := he_unit z hzW
      rw [he0] at this
      simp at this
    have hfin : Module.finrank ℝ (S'.fiber z) = 1 := by
      rw [S'.finrank_fiber]
      exact hSrank
    have hspan : S'.fiber z = ℝ ∙ e z :=
      eq_span_singleton_of_mem_of_finrank_eq_one
        hfin (he_mem z hzW) he_ne
    have hsigma_mem := hsigma z hzU
    change sigma z ∈ S'.fiber z at hsigma_mem
    rw [hspan, Submodule.mem_span_singleton] at hsigma_mem
    obtain ⟨a, ha⟩ := hsigma_mem
    have hfa : f z = a := by
      simp only [f, g']
      rw [← ha, map_smul, smul_apply, smul_eq_mul, he_unit z hzW, mul_one]
    change sigma z = f z • e z
    rw [hfa]
    exact ha.symm
  have hcov :=
    (LeviCivita (I := I) g').isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      sigma.mdifferentiableAt hfe (Filter.univ_mem : Set.univ ∈ 𝓝 x) heq
  have hleibniz :=
    (LeviCivita (I := I) g').isCovariantDerivativeOnUniv.leibniz
      (e.contMDiff.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp))
  have hcovv := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x => L v)
    hcov
  have hleibnizv := congrArg
    (fun L : TangentSpace I x →L[ℝ] TangentSpace I x => L v) hleibniz
  have he_ne : e x ≠ 0 := by
    intro he0
    have := he_unit x hxW
    rw [he0] at this
    simp at this
  have hfin : Module.finrank ℝ (S'.fiber x) = 1 := by
    rw [S'.finrank_fiber]
    exact hSrank
  have hspan : S'.fiber x = ℝ ∙ e x :=
    eq_span_singleton_of_mem_of_finrank_eq_one
      hfin (he_mem x hxW) he_ne
  have he_parallel' : (LeviCivita (I := I) g') e x v = 0 :=
    he_parallel x hxW v
  change (LeviCivita (I := I) g') sigma x v ∈ S'.fiber x
  rw [hcovv]
  change (LeviCivita (I := I) g') (f • fun z => e z) x v ∈ S'.fiber x
  rw [hleibnizv]
  simp only [add_apply, smul_apply,
    he_parallel', smul_zero, zero_add]
  rw [hspan]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton (e x)))

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [ConnectedSpace M] in
theorem liftTangentSubbundle_isParallel_of_rank_eq_one
    (g : SmoothRiemannianMetric I M)
    (S : ContMDiffVectorSubbundle
      (I := I) (F := E) (V := (TangentSpace I : M → Type _))
      (n := (∞ : WithTop ℕ∞)))
    (hSrank : S.rank = 1)
    (hS : DifferentialGeometry.Geometry.Connection.IsParallelSubmoduleFamily g S.fiber) :
    DifferentialGeometry.Geometry.Connection.IsParallelSubmoduleFamily
      (liftedMetric (I := I) g)
      (liftTangentSubbundle (I := I) (M := M) S).fiber := by
  apply DifferentialGeometry.Geometry.Connection.ContMDiffVectorSubbundle.isParallelSubmoduleFamily_of_rank_eq_one
    (I := I) (liftedMetric (I := I) g)
      (liftTangentSubbundle (I := I) (M := M) S)
  · simpa using hSrank
  · exact liftTangentSubbundle_isCovariantlyInvariant_of_rank_eq_one
      (I := I) (M := M) g S hSrank hS

end DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/UniversalCover/ParallelSubbundle.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/UniversalCover/ParallelLineSplitting.lean ======
section


open Bundle
open scoped Manifold ContDiff Topology

set_option autoImplicit false

universe uH uM

noncomputable section

namespace DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover

structure GlobalSurfaceProductSplitting
    {H : Type uH} [TopologicalSpace H]
    {I : ModelWithCorners ℝ
      (DifferentialGeometry.Topology.Morse.MorseModel 3) H}
    [I.Boundaryless]
    {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] [ConnectedSpace M] [LocallyPathConnectedSpace M]
    [DifferentialGeometry.Geometry.Riemannian.Topology.SemilocallySimplyConnectedSpace M]
    [Inhabited M]
    (g : SmoothRiemannianMetric I M) where
  N : Type uM
  [topologyN : TopologicalSpace N]
  [chartedN : ChartedSpace
    (DifferentialGeometry.Topology.Morse.MorseModel 2) N]
  [manifoldN : IsManifold
    (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2))
    (↑(⊤ : ℕ∞) : WithTop ℕ∞) N]
  [t2N : T2Space N]
  [sigmaN : SigmaCompactSpace N]
  metricN : SmoothRiemannianMetric
    (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)) N
  connectedN : ConnectedSpace N
  simplyConnectedN : SimplyConnectedSpace N
  completeN : DifferentialGeometry.RiemannianMetricComplete
    (I := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)) metricN
  F : Diffeomorph
    ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)).prod
      𝓘(ℝ, ℝ)) I (N × ℝ) (UniversalCover M)
    (↑(⊤ : ℕ∞) : WithTop ℕ∞)
  line : ContMDiffVectorSubbundle
    (I := I) (F := DifferentialGeometry.Topology.Morse.MorseModel 3)
    (V := (TangentSpace I : UniversalCover M → Type _))
    (n := (∞ : WithTop ℕ∞))
  line_rank : line.rank = 1
  line_parallel : DifferentialGeometry.Geometry.Connection.IsParallelSubmoduleFamily
    (liftedMetric (I := I) g) line.fiber
  line_compatibility : ∀ (y : N) (t : ℝ),
      line.fiber (F (y, t)) =
        ℝ ∙
          ((mfderiv
            ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)).prod
              𝓘(ℝ, ℝ)) I (fun z : N × ℝ => F z) (y, t))
            (show TangentSpace
              ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)).prod
                𝓘(ℝ, ℝ)) (y, t) from (0, 1)))
  isometry : ∀ (y : N) (t : ℝ)
      (u v : TangentSpace
        (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)) y)
      (r q : ℝ),
    (liftedMetric (I := I) g).inner (F (y, t))
        ((mfderiv
          ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)).prod
            𝓘(ℝ, ℝ)) I (fun z : N × ℝ => F z) (y, t))
          (show TangentSpace
            ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)).prod
              𝓘(ℝ, ℝ)) (y, t) from (u, r)))
        ((mfderiv
          ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)).prod
            𝓘(ℝ, ℝ)) I (fun z : N × ℝ => F z) (y, t))
          (show TangentSpace
            ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)).prod
              𝓘(ℝ, ℝ)) (y, t) from (v, q))) =
      metricN.inner y u v + r * q

def HasGlobalSurfaceProductSplitting
    {H : Type uH} [TopologicalSpace H]
    {I : ModelWithCorners ℝ
      (DifferentialGeometry.Topology.Morse.MorseModel 3) H}
    [I.Boundaryless]
    {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] [ConnectedSpace M] [Nonempty M]
    (g : SmoothRiemannianMetric I M) : Prop :=
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  let _ : DifferentialGeometry.Geometry.Riemannian.Topology.SemilocallySimplyConnectedSpace M :=
    manifold_semilocallySimplyConnectedSpace (I := I)
  let _ : Inhabited M := ⟨Classical.choice (inferInstance : Nonempty M)⟩
  Nonempty (GlobalSurfaceProductSplitting (I := I) (M := M) g)

theorem exists_global_product_diffeomorph_of_parallel_line
    {m : ℕ}
    {H : Type uH} [TopologicalSpace H]
    {I : ModelWithCorners ℝ
      (DifferentialGeometry.Topology.Morse.MorseModel (m + 1)) H}
    [I.Boundaryless]
    {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] [ConnectedSpace M] [Nonempty M]
    (g : SmoothRiemannianMetric I M)
    (hg : DifferentialGeometry.RiemannianMetricComplete (I := I) g)
    (S : ContMDiffVectorSubbundle
      (I := I) (F := DifferentialGeometry.Topology.Morse.MorseModel (m + 1))
      (V := TangentSpace I) (n := (∞ : WithTop ℕ∞)))
    (hSrank : S.rank = 1)
    (hS : DifferentialGeometry.Geometry.Connection.IsParallelSubmoduleFamily g S.fiber) :
  let _ : LocallyPathConnectedSpace H :=
      I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace H M
  let _ : DifferentialGeometry.Geometry.Riemannian.Topology.SemilocallySimplyConnectedSpace M :=
    manifold_semilocallySimplyConnectedSpace (I := I)
  let _ : Inhabited M := ⟨Classical.choice (inferInstance : Nonempty M)⟩
    ∃ (N : Type uM) (_ : TopologicalSpace N)
      (hcs : ChartedSpace
        (DifferentialGeometry.Topology.Morse.MorseModel m) N),
      let _ := hcs
      ∃ hmanifold : IsManifold
          (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m))
          (↑(⊤ : ℕ∞) : WithTop ℕ∞) N,
        let _ := hmanifold
        ∃ ht2 : T2Space N,
          let _ := ht2
          ∃ hσ : SigmaCompactSpace N,
            let _ := hσ
            ∃ h : SmoothRiemannianMetric
                (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)) N,
              And (ConnectedSpace N)
              (And (SimplyConnectedSpace N)
              (And (DifferentialGeometry.RiemannianMetricComplete
                (I := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)) h)
              (∃ F : Diffeomorph
                  ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod
                    𝓘(ℝ, ℝ)) I (N × ℝ) (UniversalCover M)
                  (↑(⊤ : ℕ∞) : WithTop ℕ∞),
                And
                  (∀ (y : N) (t : ℝ),
                    (liftTangentSubbundle (I := I) (M := M) S).fiber (F (y, t)) =
                      ℝ ∙
                        ((mfderiv
                          ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod
                            𝓘(ℝ, ℝ)) I
                          (fun z : N × ℝ => F z) (y, t))
                          (show TangentSpace
                            ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod
                              𝓘(ℝ, ℝ)) (y, t) from (0, 1))))
                  (∀ (y : N) (t : ℝ)
                      (u v : TangentSpace
                        (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)) y)
                      (r q : ℝ),
                    (liftedMetric (I := I) g).inner (F (y, t))
                        ((mfderiv
                          ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod
                            𝓘(ℝ, ℝ)) I
                          (fun z : N × ℝ => F z) (y, t))
                          (show TangentSpace
                            ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod
                              𝓘(ℝ, ℝ)) (y, t) from (u, r)))
                        ((mfderiv
                          ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod
                            𝓘(ℝ, ℝ)) I
                          (fun z : N × ℝ => F z) (y, t))
                          (show TangentSpace
                            ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod
                              𝓘(ℝ, ℝ)) (y, t) from (v, q))) =
                      h.inner y u v + r * q)))) := by
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace H M
  let _ : SemilocallySimplyConnectedSpace M :=
    manifold_semilocallySimplyConnectedSpace (I := I)
  let _ : Inhabited M := ⟨Classical.choice (inferInstance : Nonempty M)⟩
  let _ : SecondCountableTopology H :=
    ModelWithCorners.secondCountableTopology I
  let _ : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact H M
  have hg' : DifferentialGeometry.RiemannianMetricComplete
      (I := I) (liftedMetric (I := I) g) :=
    liftedMetric_complete (I := I) (M := M) g hg
  have hS' := liftTangentSubbundle_isParallel_of_rank_eq_one
    (I := I) (M := M) g S hSrank hS
  exact
    DifferentialGeometry.Geometry.Connection.ContMDiffVectorSubbundle.exists_global_product_diffeomorph_of_rank_eq_one
      (I := I) (M := UniversalCover M)
      (liftedMetric (I := I) g) hg'
      (liftTangentSubbundle (I := I) (M := M) S)
      (show (liftTangentSubbundle (I := I) (M := M) S).rank = 1 from by simpa using hSrank) hS'

theorem hasGlobalSurfaceProductSplitting_of_parallel_line
    {H : Type uH} [TopologicalSpace H]
    {I : ModelWithCorners ℝ
      (DifferentialGeometry.Topology.Morse.MorseModel 3) H}
    [I.Boundaryless]
    {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] [ConnectedSpace M] [Nonempty M]
    (g : SmoothRiemannianMetric I M)
    (hg : DifferentialGeometry.RiemannianMetricComplete (I := I) g)
    (S : ContMDiffVectorSubbundle
      (I := I) (F := DifferentialGeometry.Topology.Morse.MorseModel 3)
      (V := TangentSpace I) (n := (∞ : WithTop ℕ∞)))
    (hSrank : S.rank = 1)
    (hS : DifferentialGeometry.Geometry.Connection.IsParallelSubmoduleFamily g S.fiber) :
    HasGlobalSurfaceProductSplitting (I := I) (M := M) g := by
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace H M
  let _ : DifferentialGeometry.Geometry.Riemannian.Topology.SemilocallySimplyConnectedSpace M :=
    manifold_semilocallySimplyConnectedSpace (I := I)
  let _ : Inhabited M := ⟨Classical.choice (inferInstance : Nonempty M)⟩
  have hS' := liftTangentSubbundle_isParallel_of_rank_eq_one
    (I := I) (M := M) g S hSrank hS
  obtain ⟨N, topologyN, hcs, hmanifold, ht2, hσ, h,
      hconnected, hsimplyConnected, hhcomplete, F, hF, hmetric⟩ :=
    exists_global_product_diffeomorph_of_parallel_line
      (I := I) (M := M) (m := 2) g hg S hSrank hS
  let _ : TopologicalSpace N := topologyN
  let _ : ChartedSpace
      (DifferentialGeometry.Topology.Morse.MorseModel 2) N := hcs
  let _ : IsManifold
      (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2))
      (↑(⊤ : ℕ∞) : WithTop ℕ∞) N := hmanifold
  let _ : T2Space N := ht2
  let _ : SigmaCompactSpace N := hσ
  exact ⟨{
    N := N
    metricN := h
    connectedN := hconnected
    simplyConnectedN := hsimplyConnected
    completeN := hhcomplete
    F := F
    line := liftTangentSubbundle (I := I) (M := M) S
    line_rank := by simpa using hSrank
    line_parallel := hS'
    line_compatibility := hF
    isometry := hmetric
  }⟩

end DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/UniversalCover/ParallelLineSplitting.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/DimensionThree/CompleteTrichotomy.lean ======
section


set_option autoImplicit false

noncomputable section

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ
  (DifferentialGeometry.Topology.Morse.MorseModel 3) H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
variable [SigmaCompactSpace M] [ConnectedSpace M] [Nonempty M]

noncomputable local instance completeTrichotomyTwoFormFiniteDimensional
    (x : M) :
    FiniteDimensional Real (TangentSpace I x [⋀^Fin 2]→L[Real] Real) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis Real (TangentSpace I x))).finiteDimensional_of_finite

omit [SigmaCompactSpace M] [ConnectedSpace M] [Nonempty M] in
private theorem riemannOp_eq_zero_of_curvatureOperatorEndomorphismAt_eq_zero
    (g : SmoothRiemannianMetric I M) (x : M)
    (hzero : curvatureOperatorEndomorphismAt (I := I) g x
      ⟨metricRm04 (I := I) g x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) g x⟩ = 0) :
    ∀ X Y Z : TangentSpace I x,
      riemannOp (LeviCivita (I := I) g) x X Y Z = 0 := by
  obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (I := I) g x
    (by
      exact (show Module.finrank Real (TangentSpace I x) =
        Module.finrank Real
          (DifferentialGeometry.Topology.Morse.MorseModel 3) from rfl).trans
        (by simp [DifferentialGeometry.Topology.Morse.MorseModel]))
  have hAzero :
      (⟨metricRm04 (I := I) g x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) g x⟩ :
        algebraicCurvatureTensorSubmodule (I := I) (M := M) x) = 0 := by
    apply curvatureOperatorMatrixAt_eq_zero_of_orthonormal
      (I := I) g x basis horth
    ext i j
    have hpair : curvatureOperatorPairingAt (I := I) g x
        ⟨metricRm04 (I := I) g x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) g x⟩
        (curvatureTwoFormBasisAt (I := I) basis i)
        (curvatureTwoFormBasisAt (I := I) basis j) = 0 := by
      rw [← twoFormMetricData_inner_curvatureOperatorEndomorphismAt, hzero]
      simp
    rw [curvatureOperatorPairingAt_curvatureTwoFormBasisAt
      (I := I) g x basis horth] at hpair
    change 2 * curvatureOperatorMatrixAt (I := I) x basis
      ⟨metricRm04 (I := I) g x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) g x⟩ i j = 0 at hpair
    have hij : curvatureOperatorMatrixAt (I := I) x basis
        ⟨metricRm04 (I := I) g x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) g x⟩ i j = 0 := by
      linarith
    simpa using hij
  have hRmzero : metricRm04 (I := I) g x = 0 :=
    congrArg Subtype.val hAzero
  intro X Y Z
  let R := riemannOp (LeviCivita (I := I) g) x X Y Z
  have hinner : g.inner x R R = 0 := by
    rw [← DifferentialGeometry.rm04_eq_inner_riem (I := I) g x X Y Z R]
    have happly := congrArg
      (fun A : Tensor04At (I := I) (M := M) x => A (vec4 X Y Z R)) hRmzero
    simpa using happly
  by_contra hR
  exact (ne_of_gt (g.pos x R hR)) hinner


def HasCurvatureSurfaceProductSplitting
    (g : SmoothRiemannianMetric I M) : Prop :=
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  let _ : DifferentialGeometry.Geometry.Riemannian.Topology.SemilocallySimplyConnectedSpace M :=
    DifferentialGeometry.Geometry.Riemannian.Topology.manifold_semilocallySimplyConnectedSpace
      (I := I)
  let _ : Inhabited M := ⟨Classical.choice (inferInstance : Nonempty M)⟩
  ∃ (S : ContMDiffVectorSubbundle
      (I := I) (F := DifferentialGeometry.Topology.Morse.MorseModel 3)
      (V := TangentSpace I) (n := (∞ : WithTop ℕ∞)))
    (P : GlobalSurfaceProductSplitting (I := I) (M := M) g),
    let _ : TopologicalSpace P.N := P.topologyN
    let _ : ChartedSpace (DifferentialGeometry.Topology.Morse.MorseModel 2) P.N := P.chartedN
    let _ : IsManifold (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2))
        (↑(⊤ : ℕ∞) : WithTop ℕ∞) P.N := P.manifoldN
    let _ : T2Space P.N := P.t2N
    let _ : SigmaCompactSpace P.N := P.sigmaN
    And (S.rank = 1)
      (And
        (∀ x, S.fiber x = curvatureOperatorImageAnnihilatorAt (I := I) g x
          ⟨metricRm04 (I := I) g x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) g x⟩)
        (And
          (∀ y : DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M,
            P.line.fiber y =
              (liftTangentSubbundle (I := I) (M := M) S).fiber y)
          (∀ y : P.N,
            0 < metricScalarAt
              (I := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2))
              P.metricN y)))

omit [Nonempty M] in
theorem _root_.DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover.GlobalSurfaceProductSplitting.pullbackMetric_eq_prod
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ
      (DifferentialGeometry.Topology.Morse.MorseModel 3) H}
    [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] [ConnectedSpace M]
    [LocallyPathConnectedSpace M]
    [DifferentialGeometry.Geometry.Riemannian.Topology.SemilocallySimplyConnectedSpace M]
    [Inhabited M]
    (g : SmoothRiemannianMetric I M)
    (P : DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover.GlobalSurfaceProductSplitting
      (I := I) (M := M) g) :
    let _ : TopologicalSpace P.N := P.topologyN
    let _ : ChartedSpace (DifferentialGeometry.Topology.Morse.MorseModel 2) P.N := P.chartedN
    let _ : IsManifold (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2))
        (↑(⊤ : ℕ∞) : WithTop ℕ∞) P.N := P.manifoldN
    let _ : T2Space P.N := P.t2N
    let _ : SigmaCompactSpace P.N := P.sigmaN
    Diffeomorph.pullbackMetricCross
        (I := (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)).prod 𝓘(ℝ, ℝ))
        (J := I) (liftedMetric (I := I) g) P.F =
      P.metricN.prod (flatModelMetric ℝ) := by
  let _ : TopologicalSpace P.N := P.topologyN
  let _ : ChartedSpace (DifferentialGeometry.Topology.Morse.MorseModel 2) P.N := P.chartedN
  let _ : IsManifold (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2))
      (↑(⊤ : ℕ∞) : WithTop ℕ∞) P.N := P.manifoldN
  let _ : T2Space P.N := P.t2N
  let _ : SigmaCompactSpace P.N := P.sigmaN
  apply SmoothRiemannianMetric.ext_inner
  intro z u v
  rw [Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.prod_inner]
  have hflat : (flatModelMetric ℝ).inner z.2 u.2 v.2 = u.2 * v.2 := by
    change inner ℝ u.2 v.2 = _
    rw [RCLike.inner_apply]
    simp
    ring
  rw [hflat]
  convert P.isometry z.1 z.2 u.1 v.1 u.2 v.2 using 1
  all_goals rfl

variable {N : Type*} [TopologicalSpace N]
  [ChartedSpace (DifferentialGeometry.Topology.Morse.MorseModel 2) N]
  [IsManifold (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2))
    (↑(⊤ : ℕ∞) : WithTop ℕ∞) N]
  [T2Space N]

theorem metricScalarAt_prod_flat
    (g : SmoothRiemannianMetric
      (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)) N)
    (y : N) (t : ℝ) :
    metricScalarAt
        (I := (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)).prod
          𝓘(ℝ, ℝ))
        (g.prod (flatModelMetric ℝ)) (y, t) =
      metricScalarAt
        (I := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)) g y := by
  rw [Curvature.metricScalarAt_productMetric,
    metricScalarAt_eq_zero_of_finrank_le_one (flatModelMetric ℝ)
      (by simp : Module.finrank ℝ ℝ ≤ 1), add_zero]

theorem curvatureOperator_time_slice_rank_trichotomy_of_complete_metric_nonnegative_reaction_constant_rank_parallel_kernel
    (g : SmoothRiemannianMetric I M)
    (hg : DifferentialGeometry.RiemannianMetricComplete (I := I) g)
    (hpositive : ∀ x,
      ∀ a : TangentSpace I x [⋀^Fin 2]→L[Real] Real,
        0 ≤ (twoFormMetricData (I := I) g x).inner
          (curvatureOperatorEndomorphismAt (I := I) g x
            ⟨metricRm04 (I := I) g x,
              metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) g x⟩ a) a)
    (hnull : ∀ x,
      ∀ a : TangentSpace I x [⋀^Fin 2]→L[Real] Real,
        curvatureOperatorEndomorphismAt (I := I) g x
            ⟨metricRm04 (I := I) g x,
              metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) g x⟩ a = 0 →
          curvatureOperatorReactionEndomorphism3
            (curvatureOperatorEndomorphismAt (I := I) g x
              ⟨metricRm04 (I := I) g x,
                metricRm04At_mem_algebraicCurvatureTensorSubmodule
                  (I := I) g x⟩).toLinearMap a = 0)
    (hrank : ∀ x y,
      Module.finrank Real
          (curvatureOperatorImageAt (I := I) g x
            ⟨metricRm04 (I := I) g x,
              metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) g x⟩) =
        Module.finrank Real
          (curvatureOperatorImageAt (I := I) g y
            ⟨metricRm04 (I := I) g y,
              metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) g y⟩))
    (hkernel : IsParallelContinuousAlternatingSubmoduleFamily g
      (fun x => curvatureOperatorKernelAt (I := I) g x
        ⟨metricRm04 (I := I) g x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) g x⟩)) :
    (And
      (∀ x, curvatureOperatorEndomorphismAt (I := I) g x
        ⟨metricRm04 (I := I) g x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) g x⟩ = 0)
      (HasEuclideanUniversalCover
        (E := DifferentialGeometry.Topology.Morse.MorseModel 3)
        (I := I) (M := M) g)) ∨
      (And
        (∀ x, Module.finrank Real
          (curvatureOperatorImageAt (I := I) g x
              ⟨metricRm04 (I := I) g x,
                metricRm04At_mem_algebraicCurvatureTensorSubmodule
                  (I := I) g x⟩) = 1)
        (HasCurvatureSurfaceProductSplitting (I := I) (M := M) g)) ∨
      And
        (∀ x, Module.finrank Real
          (curvatureOperatorImageAt (I := I) g x
            ⟨metricRm04 (I := I) g x,
              metricRm04At_mem_algebraicCurvatureTensorSubmodule
                  (I := I) g x⟩) = 3)
        (∀ x, ∀ a : TangentSpace I x [⋀^Fin 2]→L[Real] Real, a ≠ 0 →
          0 < (twoFormMetricData (I := I) g x).inner
            (curvatureOperatorEndomorphismAt (I := I) g x
              ⟨metricRm04 (I := I) g x,
                metricRm04At_mem_algebraicCurvatureTensorSubmodule
                  (I := I) g x⟩ a) a) := by
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  let _ : DifferentialGeometry.Geometry.Riemannian.Topology.SemilocallySimplyConnectedSpace M :=
    DifferentialGeometry.Geometry.Riemannian.Topology.manifold_semilocallySimplyConnectedSpace
      (I := I)
  let _ : Inhabited M := ⟨Classical.choice (inferInstance : Nonempty M)⟩
  have hE : Module.finrank Real
      (DifferentialGeometry.Topology.Morse.MorseModel 3) = 3 := by
    simp [DifferentialGeometry.Topology.Morse.MorseModel]
  have htri := curvatureOperator_time_slice_trichotomy_of_metric_nonnegative_reaction_constant_rank_parallel_kernel
    (I := I) hE g hpositive hnull hrank hkernel
  rcases htri with hzero | hline | hpositiveRank
  · refine Or.inl ⟨hzero, ?_⟩
    let : NeZero (Module.finrank Real
        (DifferentialGeometry.Topology.Morse.MorseModel 3)) :=
      ⟨by rw [hE]; norm_num⟩
    apply hasEuclideanUniversalCover_of_riemannOp_eq_zero (I := I) g hg
    intro x
    exact riemannOp_eq_zero_of_curvatureOperatorEndomorphismAt_eq_zero
      (I := I) g x (hzero x)
  · refine Or.inr (Or.inl ⟨hline.1, ?_⟩)
    obtain ⟨S, hSrank, hSfiber, hSparallel⟩ :=
      exists_smooth_parallel_curvatureOperatorImageLine
        (I := I) hE g (metricRm04 (I := I) g)
        (fun x => metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) g x) hline.1 hkernel
    obtain ⟨N, topologyN, hcs, hmanifold, ht2, hσ, h,
        hconnected, hsimplyConnected, hhcomplete, F, hF, hmetric⟩ :=
      exists_global_product_diffeomorph_of_parallel_line
        (I := I) (M := M) (m := 2) g hg S hSrank hSparallel
    let _ : TopologicalSpace N := topologyN
    let _ : ChartedSpace
        (DifferentialGeometry.Topology.Morse.MorseModel 2) N := hcs
    let _ : IsManifold
        (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2))
        (↑(⊤ : ℕ∞) : WithTop ℕ∞) N := hmanifold
    let _ : T2Space N := ht2
    let _ : SigmaCompactSpace N := hσ
    have hS' := liftTangentSubbundle_isParallel_of_rank_eq_one
      (I := I) (M := M) g S hSrank hSparallel
    let P : GlobalSurfaceProductSplitting (I := I) (M := M) g := {
      N := N
      metricN := h
      connectedN := hconnected
      simplyConnectedN := hsimplyConnected
      completeN := hhcomplete
      F := F
      line := liftTangentSubbundle (I := I) (M := M) S
      line_rank := by simpa using hSrank
      line_parallel := hS'
      line_compatibility := hF
      isometry := hmetric
    }
    have hfactor : ∀ y : P.N,
        metricScalarAt
            (I := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2))
            P.metricN y =
          metricScalarAt (I := I) (liftedMetric (I := I) g) (P.F (y, 0)) := by
      intro y
      have hprod := metricScalarAt_prod_flat P.metricN y (0 : ℝ)
      have hpull := DifferentialGeometry.CheegerGromovCompactness.metricScalar_cross
        (I := (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)).prod
          𝓘(ℝ, ℝ))
        (J := I) (g := liftedMetric (I := I) g) (Phi := P.F) (x := (y, 0))
      have heq := P.pullbackMetric_eq_prod g
      have heqscalar := congrArg
          (fun q : SmoothRiemannianMetric
            ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)).prod 𝓘(ℝ, ℝ))
            (P.N × ℝ) => metricScalarAt
              (I := (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)).prod
                𝓘(ℝ, ℝ)) q (y, 0)) heq
      rw [hprod] at heqscalar
      exact heqscalar.symm.trans hpull
    refine ⟨S, P, hSrank, ?_, ?_, ?_⟩
    · intro x
      exact hSfiber x
    · intro y
      rw [liftTangentSubbundle_fiber]
    · intro y
      calc
        metricScalarAt
            (I := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2))
            P.metricN y =
            metricScalarAt (I := I) (liftedMetric (I := I) g) (P.F (y, 0)) :=
          hfactor y
        _ = metricScalarAt (I := I) g (proj (P.F (y, 0))) :=
          DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover.metricScalarAt_lifted
            (I := I) g (P.F (y, 0))
        _ > 0 := metricScalarAt_pos_of_curvatureOperator_rank_one
          (I := I) g (proj (P.F (y, 0)))
          (hpositive (proj (P.F (y, 0)))) (hline.1 (proj (P.F (y, 0))))
  · exact Or.inr (Or.inr hpositiveRank)

end DifferentialGeometry.Geometry.Curvature.DimensionThree
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/DimensionThree/CompleteTrichotomy.lean ======
