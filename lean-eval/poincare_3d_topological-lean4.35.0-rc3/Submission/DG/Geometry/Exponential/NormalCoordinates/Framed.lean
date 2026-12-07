-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Comparison/NormalCoordinates/Basic.lean, DifferentialGeometry/Geometry/Exponential/NormalCoordinates/Frame.lean, DifferentialGeometry/Geometry/Exponential/NormalCoordinates/Framed.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Exponential.LocalDiffeomorphism
import Submission.DG.Geometry.Metric.Coordinates.InnerExpansion
import Submission.DG.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Comparison/NormalCoordinates/Basic.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Set Function Filter Metric Bundle Manifold
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace NormalCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Integral.Measure

section NormalChart

variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

def expMapDiffeo (g : SmoothRiemannianMetric I M) (p : M) :
    PartialDiffeomorph 𝓘(ℝ, E) I E M 1 :=
  Classical.choose (exists_exp_pd_chart (I := I) g p)

omit [NeZero (Module.finrank ℝ E)] in
lemma zero_mem_expMapDiffeo_source (g : SmoothRiemannianMetric I M) (p : M) :
    (0 : E) ∈ (expMapDiffeo (I := I) g p).source :=
  (Classical.choose_spec (exists_exp_pd_chart (I := I) g p)).1

omit [NeZero (Module.finrank ℝ E)] in
lemma expMapDiffeo_apply_eq (g : SmoothRiemannianMetric I M) (p : M)
    {v : E} (hv : v ∈ (expMapDiffeo (I := I) g p).source) :
    expMapDiffeo (I := I) g p v =
      (expMap (I := I) g p (show TangentSpace I p from v) : M) :=
  (Classical.choose_spec (exists_exp_pd_chart (I := I) g p)).2.1 v hv

omit [NeZero (Module.finrank ℝ E)] in
lemma exp_target_sub_chart (g : SmoothRiemannianMetric I M) (p : M) :
    (expMapDiffeo (I := I) g p).target ⊆ (chartAt H p).source :=
  (Classical.choose_spec (exists_exp_pd_chart (I := I) g p)).2.2

omit [NeZero (Module.finrank ℝ E)] in
lemma expMapDiffeo_zero (g : SmoothRiemannianMetric I M) (p : M) :
    expMapDiffeo (I := I) g p (0 : E) = p := by
  classical
  rw [expMapDiffeo_apply_eq (I := I) g p (zero_mem_expMapDiffeo_source (I := I) g p)]
  exact expMap_zero (I := I) g p

omit [NeZero (Module.finrank ℝ E)] in
lemma p_mem_expMapDiffeo_target (g : SmoothRiemannianMetric I M) (p : M) :
    p ∈ (expMapDiffeo (I := I) g p).target := by
  classical
  have h := (expMapDiffeo (I := I) g p).map_source
    (zero_mem_expMapDiffeo_source (I := I) g p)
  rw [expMapDiffeo_zero] at h
  exact h

def normalChartAt (g : SmoothRiemannianMetric I M) (p : M) :
    PartialDiffeomorph I 𝓘(ℝ, E) M E 1 :=
  (expMapDiffeo (I := I) g p).symm

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma normalChartAt_source_eq (g : SmoothRiemannianMetric I M) (p : M) :
    (normalChartAt (I := I) g p).source = (expMapDiffeo (I := I) g p).target := rfl

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma normalChartAt_target_eq (g : SmoothRiemannianMetric I M) (p : M) :
    (normalChartAt (I := I) g p).target = (expMapDiffeo (I := I) g p).source := rfl

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma normalChartAt_toPartialEquiv (g : SmoothRiemannianMetric I M) (p : M) :
    (normalChartAt (I := I) g p).toPartialEquiv =
      (expMapDiffeo (I := I) g p).toPartialEquiv.symm := rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma normalChartAt_open_source (g : SmoothRiemannianMetric I M) (p : M) :
    IsOpen (normalChartAt (I := I) g p).source :=
  (normalChartAt (I := I) g p).open_source

omit [NeZero (Module.finrank ℝ E)] in
lemma normalChartAt_open_target (g : SmoothRiemannianMetric I M) (p : M) :
    IsOpen (normalChartAt (I := I) g p).target :=
  (normalChartAt (I := I) g p).open_target

omit [NeZero (Module.finrank ℝ E)] in
theorem normalChartAt_source (g : SmoothRiemannianMetric I M) (p : M) :
    p ∈ (normalChartAt (I := I) g p).source := by
  rw [normalChartAt_source_eq]
  exact p_mem_expMapDiffeo_target (I := I) g p

omit [NeZero (Module.finrank ℝ E)] in
theorem normalChartAt_centre (g : SmoothRiemannianMetric I M) (p : M) :
    normalChartAt (I := I) g p p = (0 : E) := by
  classical
  have h_inv : (expMapDiffeo (I := I) g p).symm
      ((expMapDiffeo (I := I) g p) (0 : E)) = (0 : E) :=
    (expMapDiffeo (I := I) g p).left_inv (zero_mem_expMapDiffeo_source (I := I) g p)
  rw [expMapDiffeo_zero] at h_inv
  exact h_inv

omit [NeZero (Module.finrank ℝ E)] in
lemma zero_mem_normalChartAt_target (g : SmoothRiemannianMetric I M) (p : M) :
    (0 : E) ∈ (normalChartAt (I := I) g p).target := by
  rw [normalChartAt_target_eq]
  exact zero_mem_expMapDiffeo_source (I := I) g p

omit [NeZero (Module.finrank ℝ E)] in
lemma normalChartAt_symm_zero (g : SmoothRiemannianMetric I M) (p : M) :
    (normalChartAt (I := I) g p).symm (0 : E) = p := by
  classical
  have : (normalChartAt (I := I) g p).symm (0 : E) =
      (expMapDiffeo (I := I) g p) (0 : E) := rfl
  rw [this]
  exact expMapDiffeo_zero (I := I) g p

omit [NeZero (Module.finrank ℝ E)] in
lemma normalChartAt_left_inv (g : SmoothRiemannianMetric I M) (p : M)
    {q : M} (hq : q ∈ (normalChartAt (I := I) g p).source) :
    (normalChartAt (I := I) g p).symm (normalChartAt (I := I) g p q) = q :=
  (normalChartAt (I := I) g p).left_inv hq

omit [NeZero (Module.finrank ℝ E)] in
lemma normalChartAt_right_inv (g : SmoothRiemannianMetric I M) (p : M)
    {y : E} (hy : y ∈ (normalChartAt (I := I) g p).target) :
    normalChartAt (I := I) g p ((normalChartAt (I := I) g p).symm y) = y :=
  (normalChartAt (I := I) g p).right_inv hy

omit [NeZero (Module.finrank ℝ E)] in
lemma normalChartAt_symm_apply (g : SmoothRiemannianMetric I M) (p : M)
    {v : E} (hv : v ∈ (normalChartAt (I := I) g p).symm.source) :
    (normalChartAt (I := I) g p).symm v =
      (expMap (I := I) g p (show TangentSpace I p from v) : M) := by
  classical
  have hv' : v ∈ (expMapDiffeo (I := I) g p).source := by
    have : (normalChartAt (I := I) g p).symm.source =
        (normalChartAt (I := I) g p).target := rfl
    rw [this] at hv
    rw [normalChartAt_target_eq] at hv
    exact hv
  have h_fun : (normalChartAt (I := I) g p).symm v =
      (expMapDiffeo (I := I) g p) v := rfl
  rw [h_fun]
  exact expMapDiffeo_apply_eq (I := I) g p hv'

omit [NeZero (Module.finrank ℝ E)] in
lemma normalChartAt_contMDiffOn (g : SmoothRiemannianMetric I M) (p : M) :
    ContMDiffOn I 𝓘(ℝ, E) 1 (normalChartAt (I := I) g p)
      (normalChartAt (I := I) g p).source :=
  (normalChartAt (I := I) g p).contMDiffOn_toFun

omit [NeZero (Module.finrank ℝ E)] in
lemma normalChartAt_symm_contMDiffOn (g : SmoothRiemannianMetric I M) (p : M) :
    ContMDiffOn 𝓘(ℝ, E) I 1 (normalChartAt (I := I) g p).symm
      (normalChartAt (I := I) g p).target :=
  (normalChartAt (I := I) g p).contMDiffOn_invFun

omit [NeZero (Module.finrank ℝ E)] in
private lemma expMapDiffeo_mdifferentiableAt_zero
    (g : SmoothRiemannianMetric I M) (p : M) :
    MDifferentiableAt 𝓘(ℝ, E) I (expMapDiffeo (I := I) g p) (0 : E) :=
  ((expMapDiffeo (I := I) g p).contMDiffOn_toFun.mdifferentiableOn one_ne_zero
    (0 : E) (zero_mem_expMapDiffeo_source (I := I) g p)).mdifferentiableAt
      ((expMapDiffeo (I := I) g p).open_source.mem_nhds
        (zero_mem_expMapDiffeo_source (I := I) g p))

omit [NeZero (Module.finrank ℝ E)] in
private lemma normalChartAt_mdifferentiableAt_p
    (g : SmoothRiemannianMetric I M) (p : M) :
    MDifferentiableAt I 𝓘(ℝ, E) (normalChartAt (I := I) g p) p :=
  ((normalChartAt (I := I) g p).contMDiffOn_toFun.mdifferentiableOn one_ne_zero
    p (normalChartAt_source (I := I) g p)).mdifferentiableAt
      ((normalChartAt (I := I) g p).open_source.mem_nhds
        (normalChartAt_source (I := I) g p))

omit [NeZero (Module.finrank ℝ E)] in
private lemma mfderiv_expMapDiffeo_at_zero
    (g : SmoothRiemannianMetric I M) (p : M) :
    mfderiv 𝓘(ℝ, E) I (expMapDiffeo (I := I) g p) (0 : E) =
      mfderiv 𝓘(ℝ, E) I
        (fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M))
        (0 : E) := by
  classical
  have h_eventually : expMapDiffeo (I := I) g p =ᶠ[nhds (0 : E)]
      (fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M)) := by
    refine Filter.eventuallyEq_of_mem
      ((expMapDiffeo (I := I) g p).open_source.mem_nhds
        (zero_mem_expMapDiffeo_source (I := I) g p)) ?_
    intro v hv
    exact expMapDiffeo_apply_eq (I := I) g p hv
  exact h_eventually.mfderiv_eq

omit [NeZero (Module.finrank ℝ E)] in
private lemma mfderiv_expMapDiffeo_at_zero_eq_id
    (g : SmoothRiemannianMetric I M) (p : M) :
    mfderiv 𝓘(ℝ, E) I (expMapDiffeo (I := I) g p) (0 : E) =
      ContinuousLinearMap.id ℝ E := by
  rw [mfderiv_expMapDiffeo_at_zero (I := I) g p]
  exact mfderiv_expMap_at_zero (I := I) g p

omit [NeZero (Module.finrank ℝ E)] in
private lemma mfderiv_normalChartAt_comp_expMapDiffeo
    (g : SmoothRiemannianMetric I M) (p : M) :
    (mfderiv I 𝓘(ℝ, E) (normalChartAt (I := I) g p) p).comp
        (mfderiv 𝓘(ℝ, E) I (expMapDiffeo (I := I) g p) (0 : E)) =
      ContinuousLinearMap.id ℝ E := by
  classical
  have h_eventually : (normalChartAt (I := I) g p) ∘ (expMapDiffeo (I := I) g p)
      =ᶠ[nhds (0 : E)] (_root_.id : E → E) := by
    refine Filter.eventuallyEq_of_mem
      ((expMapDiffeo (I := I) g p).open_source.mem_nhds
        (zero_mem_expMapDiffeo_source (I := I) g p)) ?_
    intro v hv
    change (normalChartAt (I := I) g p) ((expMapDiffeo (I := I) g p) v) = v
    exact (expMapDiffeo (I := I) g p).left_inv hv
  have h_mfderiv_id : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (_root_.id : E → E) (0 : E) =
      ContinuousLinearMap.id ℝ E := mfderiv_id
  have h_mfderiv_comp_eq :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
        (normalChartAt (I := I) g p ∘ expMapDiffeo (I := I) g p) (0 : E) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (_root_.id : E → E) (0 : E) :=
    h_eventually.mfderiv_eq
  have h_normal_diff : MDifferentiableAt I 𝓘(ℝ, E) (normalChartAt (I := I) g p)
      ((expMapDiffeo (I := I) g p) (0 : E)) := by
    rw [expMapDiffeo_zero (I := I) g p]
    exact normalChartAt_mdifferentiableAt_p (I := I) g p
  have h_expMap_diff : MDifferentiableAt 𝓘(ℝ, E) I (expMapDiffeo (I := I) g p)
      (0 : E) := expMapDiffeo_mdifferentiableAt_zero (I := I) g p
  have h_chain := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := I) (I'' := 𝓘(ℝ, E))
    (f := expMapDiffeo (I := I) g p)
    (g := normalChartAt (I := I) g p) (x := (0 : E))
    h_normal_diff h_expMap_diff
  rw [expMapDiffeo_zero (I := I) g p] at h_chain
  rw [h_chain, h_mfderiv_id] at h_mfderiv_comp_eq
  exact h_mfderiv_comp_eq

omit [NeZero (Module.finrank ℝ E)] in
theorem mfderiv_normalChartAt_self (g : SmoothRiemannianMetric I M) (p : M) :
    mfderiv I 𝓘(ℝ, E) (normalChartAt (I := I) g p) p =
      ContinuousLinearMap.id ℝ E := by
  classical
  have h := mfderiv_normalChartAt_comp_expMapDiffeo (I := I) g p
  rw [mfderiv_expMapDiffeo_at_zero_eq_id (I := I) g p] at h
  rw [normalChartAt_centre (I := I) g p]
  let B : TangentSpace 𝓘(ℝ, E) (0 : E) →L[ℝ] TangentSpace I p :=
    ContinuousLinearMap.id ℝ E
  let C : TangentSpace I p →L[ℝ] TangentSpace 𝓘(ℝ, E) (0 : E) :=
    ContinuousLinearMap.id ℝ E
  have hB : (ContinuousLinearMap.id ℝ E :
      TangentSpace 𝓘(ℝ, E) (0 : E) →L[ℝ] TangentSpace I p) = B := rfl
  rw [hB] at h
  ext v
  have happ := DFunLike.congr_fun h (C v)
  have hBC : B (C v) = v := by
    with_unfolding_all rfl
  rw [ContinuousLinearMap.comp_apply] at happ
  change mfderiv I 𝓘(ℝ, E) (normalChartAt (I := I) g p) p v = v
  exact ((congrArg
      (fun w => mfderiv I 𝓘(ℝ, E) (normalChartAt (I := I) g p) p w)
      hBC.symm).trans happ).trans hBC

omit [NeZero (Module.finrank ℝ E)] in
theorem mfderiv_normalChartAt_symm_zero (g : SmoothRiemannianMetric I M) (p : M) :
    mfderiv 𝓘(ℝ, E) I (normalChartAt (I := I) g p).symm (0 : E) =
      ContinuousLinearMap.id ℝ E := by
  have h_eq : mfderiv 𝓘(ℝ, E) I (normalChartAt (I := I) g p).symm (0 : E) =
      mfderiv 𝓘(ℝ, E) I (expMapDiffeo (I := I) g p) (0 : E) := rfl
  rw [h_eq]
  exact mfderiv_expMapDiffeo_at_zero_eq_id (I := I) g p

omit [NeZero (Module.finrank ℝ E)] in
theorem normalChartAt_metric_pullback_at_origin
    (g : SmoothRiemannianMetric I M) (p : M) (v w : E) :
    g.inner p
        (mfderiv 𝓘(ℝ, E) I (normalChartAt (I := I) g p).symm (0 : E) v)
        (mfderiv 𝓘(ℝ, E) I (normalChartAt (I := I) g p).symm (0 : E) w) =
      g.inner p v w := by
  rw [mfderiv_normalChartAt_symm_zero (I := I) g p]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem normalChartAt_metric_at_origin
    (g : SmoothRiemannianMetric I M) (p : M) (v w : E) :
    g.inner p
        (mfderiv 𝓘(ℝ, E) I (normalChartAt (I := I) g p).symm (0 : E) v)
        (mfderiv 𝓘(ℝ, E) I (normalChartAt (I := I) g p).symm (0 : E) w) =
      g.inner p v w :=
  normalChartAt_metric_pullback_at_origin (I := I) g p v w

section MapCoordinateRepresentation

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [T2Space (TangentBundle I N)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem mfderiv_eq_fderiv_normalChartAt
    [Module.Finite ℝ E]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (F : M → N) (p : M)
    (hF : DifferentiableAt ℝ
      (fun z => normalChartAt (I := I) h (F p)
        (F ((normalChartAt (I := I) g p).symm z))) (0 : E))
    (heq : F =ᶠ[nhds p] fun q =>
      (normalChartAt (I := I) h (F p)).symm
        (normalChartAt (I := I) h (F p)
          (F ((normalChartAt (I := I) g p).symm
            (normalChartAt (I := I) g p q))))) :
    mfderiv I I F p = fderiv ℝ
      (fun z => normalChartAt (I := I) h (F p)
        (F ((normalChartAt (I := I) g p).symm z))) (0 : E) := by
  classical
  have hcp : normalChartAt (I := I) g p p = 0 :=
    normalChartAt_centre (I := I) g p
  have hcFp : normalChartAt (I := I) h (F p) (F p) = 0 :=
    normalChartAt_centre (I := I) h (F p)
  have hcsymm0 : (normalChartAt (I := I) g p).symm (0 : E) = p :=
    normalChartAt_symm_zero (I := I) g p
  have hpsrc : p ∈ (normalChartAt (I := I) g p).source :=
    normalChartAt_source (I := I) g p
  have hcm : MDifferentiableAt I 𝓘(ℝ, E)
      (normalChartAt (I := I) g p) p :=
    (normalChartAt (I := I) g p).mdifferentiableAt one_ne_zero hpsrc
  have hFm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E)
      (fun z => normalChartAt (I := I) h (F p)
        (F ((normalChartAt (I := I) g p).symm z)))
      (normalChartAt (I := I) g p p) := by
    rw [hcp]
    exact hF.mdifferentiableAt
  have hFc_m : MDifferentiableAt I 𝓘(ℝ, E)
      (fun q => (fun z => normalChartAt (I := I) h (F p)
        (F ((normalChartAt (I := I) g p).symm z)))
          (normalChartAt (I := I) g p q)) p :=
    hFm.comp p hcm
  have h0tgt : (0 : E) ∈ (normalChartAt (I := I) h (F p)).symm.source := by
    change (0 : E) ∈ (expMapDiffeo (I := I) h (F p)).source
    exact zero_mem_expMapDiffeo_source (I := I) h (F p)
  have hdsymm_m : MDifferentiableAt 𝓘(ℝ, E) I
      ((normalChartAt (I := I) h (F p)).symm)
      ((fun z => normalChartAt (I := I) h (F p)
        (F ((normalChartAt (I := I) g p).symm z)))
          (normalChartAt (I := I) g p p)) := by
    have hval : (fun z => normalChartAt (I := I) h (F p)
        (F ((normalChartAt (I := I) g p).symm z)))
          (normalChartAt (I := I) g p p) = 0 := by
      simp only [hcp, hcsymm0, hcFp]
    rw [hval]
    exact (normalChartAt (I := I) h (F p)).symm.mdifferentiableAt
      one_ne_zero h0tgt
  rw [Filter.EventuallyEq.mfderiv_eq heq]
  have hsplit := mfderiv_comp (I := I) (I' := 𝓘(ℝ, E)) (I'' := I) p hdsymm_m hFc_m
  rw [show (fun q => (normalChartAt (I := I) h (F p)).symm
        (normalChartAt (I := I) h (F p)
          (F ((normalChartAt (I := I) g p).symm
            (normalChartAt (I := I) g p q))))) =
      ((normalChartAt (I := I) h (F p)).symm : E → N) ∘
        (fun q => (fun z => normalChartAt (I := I) h (F p)
            (F ((normalChartAt (I := I) g p).symm z)))
              (normalChartAt (I := I) g p q)) from rfl, hsplit]
  have hinner := mfderiv_comp (I := I) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) p hFm hcm
  rw [show (fun q => (fun z => normalChartAt (I := I) h (F p)
        (F ((normalChartAt (I := I) g p).symm z)))
          (normalChartAt (I := I) g p q)) =
      ((fun z => normalChartAt (I := I) h (F p)
          (F ((normalChartAt (I := I) g p).symm z))) ∘
        (normalChartAt (I := I) g p : M → E)) from rfl] at hsplit ⊢
  rw [hinner] at hsplit ⊢
  have hd0 : (fun z => normalChartAt (I := I) h (F p)
      (F ((normalChartAt (I := I) g p).symm z)))
        (normalChartAt (I := I) g p p) = 0 := by
    simp only [hcp, hcsymm0, hcFp]
  rw [hd0, mfderiv_normalChartAt_symm_zero (I := I) h (F p),
    mfderiv_normalChartAt_self (I := I) g p]
  have hmodel : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
      (fun z => normalChartAt (I := I) h (F p)
        (F ((normalChartAt (I := I) g p).symm z)))
      (normalChartAt (I := I) g p p) =
        fderiv ℝ (fun z => normalChartAt (I := I) h (F p)
          (F ((normalChartAt (I := I) g p).symm z))) (0 : E) := by
    rw [hcp]
    exact mfderiv_eq_fderiv
  rw [hmodel]
  ext v
  rfl

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem eventuallyEq_normalChartAt_roundtrip
    [Module.Finite ℝ E]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    {F : M → N} {p : M}
    (hsrc : ∀ᶠ q in nhds p, q ∈ (normalChartAt (I := I) g p).source)
    (hFsrc : ∀ᶠ q in nhds p,
      F q ∈ (normalChartAt (I := I) h (F p)).source) :
    F =ᶠ[nhds p] fun q =>
      (normalChartAt (I := I) h (F p)).symm
        (normalChartAt (I := I) h (F p)
          (F ((normalChartAt (I := I) g p).symm
            (normalChartAt (I := I) g p q)))) := by
  filter_upwards [hsrc, hFsrc] with q hq hFq
  rw [normalChartAt_left_inv (I := I) g p hq,
    normalChartAt_left_inv (I := I) h (F p) hFq]

end MapCoordinateRepresentation

omit [NeZero (Module.finrank ℝ E)] in
theorem normalChartAt_expMap_smul
    (g : SmoothRiemannianMetric I M) (p : M) (v : E) (s : ℝ)
    (hsv : s • v ∈ (normalChartAt (I := I) g p).target) :
    normalChartAt (I := I) g p
      (expMap (I := I) g p (show TangentSpace I p from s • v)) = s • v := by
  classical
  have hsv' : s • v ∈ (expMapDiffeo (I := I) g p).source := by
    rw [← normalChartAt_target_eq (I := I) g p]; exact hsv
  have h_eq_exp : expMapDiffeo (I := I) g p (s • v) =
      (expMap (I := I) g p (show TangentSpace I p from s • v) : M) :=
    expMapDiffeo_apply_eq (I := I) g p hsv'
  have h_inv : (expMapDiffeo (I := I) g p).symm
      ((expMapDiffeo (I := I) g p) (s • v)) = s • v :=
    (expMapDiffeo (I := I) g p).left_inv hsv'
  have h_norm : normalChartAt (I := I) g p
      ((expMap (I := I) g p (show TangentSpace I p from s • v) : M)) = s • v := by
    rw [← h_eq_exp]; exact h_inv
  exact h_norm

def radialChartCurve (g : SmoothRiemannianMetric I M) (p : M) (v : E) : ℝ → E :=
  fun s => normalChartAt (I := I) g p
    (expMap (I := I) g p (show TangentSpace I p from s • v))

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma radialChartCurve_def
    (g : SmoothRiemannianMetric I M) (p : M) (v : E) (s : ℝ) :
    radialChartCurve (I := I) g p v s =
      normalChartAt (I := I) g p
        (expMap (I := I) g p (show TangentSpace I p from s • v)) := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem radialChartCurve_eq_linear
    (g : SmoothRiemannianMetric I M) (p : M) (v : E) (s : ℝ)
    (hsv : s • v ∈ (normalChartAt (I := I) g p).target) :
    radialChartCurve (I := I) g p v s = s • v :=
  normalChartAt_expMap_smul (I := I) g p v s hsv

def radialDomain (g : SmoothRiemannianMetric I M) (p : M) (v : E) : Set ℝ :=
  {s : ℝ | s • v ∈ (normalChartAt (I := I) g p).target}

omit [NeZero (Module.finrank ℝ E)] in
lemma zero_mem_radialDomain (g : SmoothRiemannianMetric I M) (p : M) (v : E) :
    (0 : ℝ) ∈ radialDomain (I := I) g p v := by
  classical
  change (0 : ℝ) • v ∈ (normalChartAt (I := I) g p).target
  rw [zero_smul]
  exact zero_mem_normalChartAt_target (I := I) g p

omit [NeZero (Module.finrank ℝ E)] in
lemma radialDomain_isOpen (g : SmoothRiemannianMetric I M) (p : M) (v : E) :
    IsOpen (radialDomain (I := I) g p v) := by
  classical
  have h_cont : Continuous fun s : ℝ => s • v :=
    continuous_id.smul continuous_const
  exact (normalChartAt_open_target (I := I) g p).preimage h_cont

omit [NeZero (Module.finrank ℝ E)] in
theorem radialChartCurve_eventuallyEq
    (g : SmoothRiemannianMetric I M) (p : M) (v : E) :
    radialChartCurve (I := I) g p v =ᶠ[nhds (0 : ℝ)] (fun s : ℝ => s • v) := by
  classical
  refine Filter.eventuallyEq_of_mem
    ((radialDomain_isOpen (I := I) g p v).mem_nhds
      (zero_mem_radialDomain (I := I) g p v)) ?_
  intro s hs
  exact radialChartCurve_eq_linear (I := I) g p v s hs

omit [NeZero (Module.finrank ℝ E)] in
theorem radialChartCurve_hasDerivAt_zero
    (g : SmoothRiemannianMetric I M) (p : M) (v : E) :
    HasDerivAt (radialChartCurve (I := I) g p v) v (0 : ℝ) := by
  classical
  have h_linear : HasDerivAt (fun s : ℝ => s • v) v (0 : ℝ) := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  exact h_linear.congr_of_eventuallyEq
    (radialChartCurve_eventuallyEq (I := I) g p v)

omit [NeZero (Module.finrank ℝ E)] in
theorem radialChartCurve_secondDeriv_zero
    (g : SmoothRiemannianMetric I M) (p : M) (v : E) :
    HasDerivAt (fun s : ℝ => deriv (radialChartCurve (I := I) g p v) s)
      (0 : E) (0 : ℝ) := by
  classical
  have h_deriv_eq : (fun s : ℝ => deriv (radialChartCurve (I := I) g p v) s)
      =ᶠ[nhds (0 : ℝ)] (fun _ : ℝ => v) := by
    have h_curve_eq := radialChartCurve_eventuallyEq (I := I) g p v
    refine Filter.eventually_iff_exists_mem.mpr ?_
    refine ⟨radialDomain (I := I) g p v, ?_, ?_⟩
    · exact (radialDomain_isOpen (I := I) g p v).mem_nhds
        (zero_mem_radialDomain (I := I) g p v)
    · intro s hs
      have hs_nhd : radialChartCurve (I := I) g p v =ᶠ[nhds s] (fun t : ℝ => t • v) := by
        refine Filter.eventuallyEq_of_mem
          ((radialDomain_isOpen (I := I) g p v).mem_nhds hs) ?_
        intro t ht
        exact radialChartCurve_eq_linear (I := I) g p v t ht
      have h_deriv : deriv (radialChartCurve (I := I) g p v) s =
          deriv (fun t : ℝ => t • v) s := hs_nhd.deriv_eq
      have hlin : HasDerivAt (fun t : ℝ => t • v) v s := by
        simpa using (hasDerivAt_id s).smul_const v
      change deriv (radialChartCurve (I := I) g p v) s = v
      rw [h_deriv]; exact hlin.deriv
  have h_const : HasDerivAt (fun _ : ℝ => v) (0 : E) (0 : ℝ) := hasDerivAt_const 0 v
  exact h_const.congr_of_eventuallyEq h_deriv_eq

omit [NeZero (Module.finrank ℝ E)] in
theorem normalChartAt_radial_secondDeriv_zero
    (g : SmoothRiemannianMetric I M) (p : M) (v : E) :
    HasDerivAt (fun s : ℝ => deriv (radialChartCurve (I := I) g p v) s)
      (0 : E) (0 : ℝ) :=
  radialChartCurve_secondDeriv_zero (I := I) g p v

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E] in
theorem polarization_of_symm_quadratic_eventually_zero
    {F : Type*} [AddCommGroup F] [Module ℝ F]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] F)
    (hsymm : ∀ u w : E, B u w = B w u)
    (hzero : ∀ᶠ u in nhds (0 : E), B u u = 0) :
    ∀ᶠ p : E × E in nhds ((0 : E), (0 : E)), B p.1 p.2 = 0 := by
  classical
  rcases Filter.eventually_iff_exists_mem.mp hzero with ⟨U, hU_mem, hU⟩
  rcases _root_.mem_nhds_iff.mp hU_mem with ⟨V, hV_sub, hV_open, hV_mem⟩
  have h_add_cont : Continuous fun q : E × E => q.1 + q.2 :=
    continuous_fst.add continuous_snd
  have h_add_zero : (0 : E) + (0 : E) = 0 := by simp
  have h_pre_open : IsOpen ((fun q : E × E => q.1 + q.2) ⁻¹' V) :=
    hV_open.preimage h_add_cont
  have h_pre_mem : ((0 : E), (0 : E)) ∈ (fun q : E × E => q.1 + q.2) ⁻¹' V := by
    change (0 : E) + (0 : E) ∈ V
    rw [h_add_zero]; exact hV_mem
  set W : Set (E × E) :=
    (V ×ˢ V) ∩ ((fun q : E × E => q.1 + q.2) ⁻¹' V) with hW_def
  have hW_open : IsOpen W :=
    (hV_open.prod hV_open).inter h_pre_open
  have hW_mem : ((0 : E), (0 : E)) ∈ W :=
    ⟨⟨hV_mem, hV_mem⟩, h_pre_mem⟩
  refine Filter.eventually_iff_exists_mem.mpr ⟨W, hW_open.mem_nhds hW_mem, ?_⟩
  intro p hp
  have h1 : B p.1 p.1 = 0 := hU _ (hV_sub hp.1.1)
  have h2 : B p.2 p.2 = 0 := hU _ (hV_sub hp.1.2)
  have h3 : B (p.1 + p.2) (p.1 + p.2) = 0 := hU _ (hV_sub hp.2)
  have h_expand : B (p.1 + p.2) (p.1 + p.2) =
      B p.1 p.1 + B p.1 p.2 + B p.2 p.1 + B p.2 p.2 := by
    have hL : B (p.1 + p.2) = B p.1 + B p.2 := map_add B p.1 p.2
    have hR1 : B p.1 (p.1 + p.2) = B p.1 p.1 + B p.1 p.2 :=
      map_add (B p.1) p.1 p.2
    have hR2 : B p.2 (p.1 + p.2) = B p.2 p.1 + B p.2 p.2 :=
      map_add (B p.2) p.1 p.2
    rw [hL, LinearMap.add_apply, hR1, hR2]
    abel
  rw [h_expand] at h3
  have hsym' : B p.2 p.1 = B p.1 p.2 := hsymm p.2 p.1
  rw [hsym'] at h3
  rw [h1, h2] at h3
  have h_double : B p.1 p.2 + B p.1 p.2 = 0 := by
    have heq : (0 : F) + B p.1 p.2 + B p.1 p.2 + 0 = B p.1 p.2 + B p.1 p.2 := by abel
    rw [heq] at h3
    exact h3
  have h_two_smul : (2 : ℝ) • B p.1 p.2 = 0 := by
    rw [two_smul]; exact h_double
  rcases (smul_eq_zero.mp h_two_smul) with h2_eq | hresult
  · exact absurd h2_eq two_ne_zero
  · exact hresult

end NormalChart

end NormalCoordinates
end Riemannian
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/NormalCoordinates/Basic.lean ======

-- ====== begin DifferentialGeometry/Geometry/Exponential/NormalCoordinates/Frame.lean ======
section


set_option autoImplicit false

noncomputable section


universe u uE uH

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace NormalCoordinates

open Module DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff RealInnerProductSpace

section Normed

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

noncomputable def normalBasis (g : SmoothRiemannianMetric I M) (x : M) :
    Module.Basis (Fin (Module.finrank Real E)) Real (TangentSpace I x) := by
  let D := (tangentMetricData (I := I) g x).metric
  letI : InnerProductSpace.Core Real (TangentSpace I x) := D.toCore
  letI : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real (TangentSpace I x) _ _ _ D.toCore
  letI : InnerProductSpace Real (TangentSpace I x) :=
    @InnerProductSpace.ofCore Real (TangentSpace I x) _ _ _ D.toCore.toCore
  have hdim : Module.finrank Real (TangentSpace I x) = Module.finrank Real E := by
    change Module.finrank Real E = Module.finrank Real E
    rfl
  exact ((stdOrthonormalBasis Real (TangentSpace I x)).reindex (finCongr hdim)).toBasis

theorem normalBasis_inner (g : SmoothRiemannianMetric I M) (x : M)
    (i j : Fin (Module.finrank Real E)) :
    g.inner x (normalBasis (I := I) g x i) (normalBasis (I := I) g x j) =
      if i = j then (1 : Real) else 0 := by
  let D := (tangentMetricData (I := I) g x).metric
  let : InnerProductSpace.Core Real (TangentSpace I x) := D.toCore
  let : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real (TangentSpace I x) _ _ _ D.toCore
  let : InnerProductSpace Real (TangentSpace I x) :=
    @InnerProductSpace.ofCore Real (TangentSpace I x) _ _ _ D.toCore.toCore
  have hdim : Module.finrank Real (TangentSpace I x) = Module.finrank Real E := by
    change Module.finrank Real E = Module.finrank Real E
    rfl
  let ob := (stdOrthonormalBasis Real (TangentSpace I x)).reindex (finCongr hdim)
  have hinner : Inner.inner Real (ob i) (ob j) = D.inner (ob i) (ob j) :=
    MetricFiberData.toCore_inner D (ob i) (ob j)
  have hob := ob.inner_eq_ite i j
  change g.inner x (ob i) (ob j) = if i = j then (1 : Real) else 0
  rw [← TangentMetricData.inner_eq
    (tangentMetricData (I := I) g x) (ob i) (ob j)]
  change D.inner (ob i) (ob j) = if i = j then (1 : Real) else 0
  rw [← hinner]
  exact hob

noncomputable def euclideanNormalFrame (g : SmoothRiemannianMetric I M) (x : M) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] TangentSpace I x := by
  let _ : T2Space (TangentSpace I x) := by
    change T2Space E
    infer_instance
  exact ((EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis.equiv
    (normalBasis (I := I) g x) (Equiv.refl _)).toContinuousLinearEquiv

@[simp] theorem euclideanNormalFrame_single (g : SmoothRiemannianMetric I M) (x : M)
    (i : Fin (Module.finrank ℝ E)) :
    euclideanNormalFrame g x (EuclideanSpace.single i 1) =
      normalBasis g x i := by
  rw [← EuclideanSpace.basisFun_apply]
  simp only [euclideanNormalFrame, LinearEquiv.coe_toContinuousLinearEquiv']
  exact Module.Basis.equiv_apply _ _ _ _

theorem euclideanNormalFrame_inner (g : SmoothRiemannianMetric I M) (x : M)
    (v w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    g.inner x (euclideanNormalFrame g x v) (euclideanNormalFrame g x w) = inner ℝ v w := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let L := (euclideanNormalFrame (I := I) g x).toContinuousLinearMap
  let G : F →L[ℝ] F →L[ℝ] ℝ :=
    (ContinuousLinearMap.precomp ℝ L).comp ((g.inner x).comp L)
  have hG : G = (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ) := by
    let b := (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis
    apply LinearMap.ofClass_injective
    apply b.ext
    intro i
    apply LinearMap.ofClass_injective
    apply b.ext
    intro j
    change g.inner x
      (euclideanNormalFrame g x (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i))
      (euclideanNormalFrame g x (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ j)) =
      inner ℝ (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i)
        (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ j)
    have hb (k : Fin (Module.finrank ℝ E)) :
        euclideanNormalFrame g x
          (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k) = normalBasis g x k := by
      simpa only [EuclideanSpace.basisFun_apply] using euclideanNormalFrame_single g x k
    rw [hb i, hb j, normalBasis_inner]
    exact ((EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).inner_eq_ite i j).symm
  exact congrArg (fun B : F →L[ℝ] F →L[ℝ] ℝ => B v w) hG

theorem euclideanNormalFrame_sqrt (g : SmoothRiemannianMetric I M) (x : M)
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    Real.sqrt (g.inner x (euclideanNormalFrame g x v) (euclideanNormalFrame g x v)) = ‖v‖ := by
  rw [euclideanNormalFrame_inner, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg v)]

end Normed

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]


noncomputable def normalFrame (g : SmoothRiemannianMetric I M) (x : M) :
    E ≃L[Real] TangentSpace I x := by
  let _ : T2Space (TangentSpace I x) := by
    change T2Space E
    infer_instance
  exact
  ((stdOrthonormalBasis Real E).toBasis.equiv
    (normalBasis (I := I) g x)
    (Equiv.refl (Fin (Module.finrank Real E)))).toContinuousLinearEquiv

@[simp] theorem normalFrame_basis (g : SmoothRiemannianMetric I M) (x : M)
    (i : Fin (Module.finrank Real E)) :
    normalFrame (I := I) g x ((stdOrthonormalBasis Real E) i) =
      normalBasis (I := I) g x i := by
  simp only [normalFrame, LinearEquiv.coe_toContinuousLinearEquiv',     ]
  change ((stdOrthonormalBasis Real E).toBasis.equiv
      (normalBasis (I := I) g x) (Equiv.refl (Fin (Module.finrank Real E))))
        ((stdOrthonormalBasis Real E).toBasis i) = normalBasis (I := I) g x i
  exact Basis.equiv_apply _ _ _ _

noncomputable def frameMetric (g : SmoothRiemannianMetric I M) (x : M) :
    E →L[Real] E →L[Real] Real :=
  let L := (normalFrame (I := I) g x).toContinuousLinearMap
  (ContinuousLinearMap.precomp Real L).comp ((g.inner x).comp L)

theorem frameMetric_apply (g : SmoothRiemannianMetric I M) (x : M) (v w : E) :
    frameMetric (I := I) g x v w =
      g.inner x (normalFrame (I := I) g x v) (normalFrame (I := I) g x w) := by
  simp [frameMetric]

theorem frameMetric_eq (g : SmoothRiemannianMetric I M) (x : M) :
    frameMetric (I := I) g x = (innerSL Real : E →L[Real] E →L[Real] Real) := by
  classical
  let b := (stdOrthonormalBasis Real E).toBasis
  apply LinearMap.ofClass_injective
  apply b.ext
  intro i
  apply LinearMap.ofClass_injective
  apply b.ext
  intro j
  change frameMetric (I := I) g x (b i) (b j) =
    (innerSL Real : E →L[Real] E →L[Real] Real) (b i) (b j)
  dsimp only [b]
  change g.inner x
      (normalFrame (I := I) g x ((stdOrthonormalBasis Real E) i))
      (normalFrame (I := I) g x ((stdOrthonormalBasis Real E) j)) =
    Inner.inner Real ((stdOrthonormalBasis Real E) i)
      ((stdOrthonormalBasis Real E) j)
  rw [normalFrame_basis, normalFrame_basis, normalBasis_inner]
  exact ((stdOrthonormalBasis Real E).inner_eq_ite i j).symm

theorem normalFrame_inner (g : SmoothRiemannianMetric I M) (x : M) (v w : E) :
    g.inner x (normalFrame (I := I) g x v) (normalFrame (I := I) g x w) =
      Inner.inner Real v w := by
  rw [← frameMetric_apply (I := I) g x, frameMetric_eq (I := I) g x]
  rfl

theorem normalFrame_normSq (g : SmoothRiemannianMetric I M) (x : M) (v : E) :
    g.inner x (normalFrame (I := I) g x v) (normalFrame (I := I) g x v) =
      ‖v‖ ^ 2 := by
  rw [normalFrame_inner, real_inner_self_eq_norm_sq]

theorem normalFrame_sqrt (g : SmoothRiemannianMetric I M) (x : M) (v : E) :
    Real.sqrt
        (g.inner x (normalFrame (I := I) g x v)
          (normalFrame (I := I) g x v)) =
      ‖v‖ := by
  rw [normalFrame_normSq, Real.sqrt_sq (norm_nonneg v)]

theorem normalFrame_restrictOpen
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) [T2Space U]
    (x : U) (v : E) :
    (normalFrame (g.restrictOpen U) x v : E) = (normalFrame g (x : M) v : E) := rfl

end NormalCoordinates
end Riemannian
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/NormalCoordinates/Frame.lean ======

-- ====== begin DifferentialGeometry/Geometry/Exponential/NormalCoordinates/Framed.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

open Bundle Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace NormalCoordinates

open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space (TangentBundle I M)]

noncomputable def framedExpMap (g : SmoothRiemannianMetric I M) (p : M) :
    E -> M :=
  fun z => expMap (I := I) g p (normalFrame (I := I) g p z)

omit [CompleteSpace E] [NeZero (Module.finrank Real E)] [I.Boundaryless]
    [T2Space (TangentBundle I M)] in
@[simp] theorem framedExpMap_apply (g : SmoothRiemannianMetric I M) (p : M)
    (z : E) :
    framedExpMap (I := I) g p z =
      expMap (I := I) g p (normalFrame (I := I) g p z) := by
  rfl

noncomputable def framedExpDiffeo (g : SmoothRiemannianMetric I M) (p : M) :
    PartialDiffeomorph (modelWithCornersSelf Real E) I E M 1 := by
  let Φ := expMapDiffeo (I := I) g p
  let L : E ≃L[Real] E :=
    (normalFrame (I := I) g p).trans
      (tangentSpaceModelContinuousLinearEquiv (I := I) p)
  exact
    { toPartialEquiv :=
        { toFun := fun z => Φ (L z)
          invFun := fun q => L.symm (Φ.symm q)
          source := L ⁻¹' Φ.source
          target := Φ.target
          map_source' := by
            intro z hz
            exact Φ.map_source hz
          map_target' := by
            intro q hq
            change L (L.symm (Φ.symm q)) ∈ Φ.source
            rw [L.apply_symm_apply]
            exact Φ.map_target hq
          left_inv' := by
            intro z hz
            calc
              L.symm (Φ.symm (Φ (L z))) = L.symm (L z) :=
                congrArg L.symm (Φ.left_inv hz)
              _ = z := L.symm_apply_apply z
          right_inv' := by
            intro q hq
            rw [L.apply_symm_apply]
            exact Φ.right_inv hq }
      open_source := Φ.open_source.preimage L.continuous
      open_target := Φ.open_target
      contMDiffOn_toFun :=
        Φ.contMDiffOn_toFun.comp
          L.toContinuousLinearMap.contMDiff.contMDiffOn (fun _ hz => hz)
      contMDiffOn_invFun :=
        L.symm.toContinuousLinearMap.contMDiff.comp_contMDiffOn
          Φ.contMDiffOn_invFun }

noncomputable def framedChartAt (g : SmoothRiemannianMetric I M) (p : M) :
    PartialDiffeomorph I (modelWithCornersSelf Real E) M E 1 :=
  (framedExpDiffeo (I := I) g p).symm

omit [NeZero (Module.finrank Real E)] in
@[simp] theorem framedExp_source (g : SmoothRiemannianMetric I M) (p : M) :
    (framedExpDiffeo (I := I) g p).source =
      (fun z => tangentSpaceModelContinuousLinearEquiv (I := I) p
        (normalFrame (I := I) g p z)) ⁻¹'
        (expMapDiffeo (I := I) g p).source := by
  rfl

omit [NeZero (Module.finrank Real E)] in
@[simp] theorem framedExp_target (g : SmoothRiemannianMetric I M) (p : M) :
    (framedExpDiffeo (I := I) g p).target =
      (expMapDiffeo (I := I) g p).target := by
  rfl

omit [NeZero (Module.finrank Real E)] in
@[simp] theorem framedExp_apply (g : SmoothRiemannianMetric I M) (p : M)
    (z : E) :
    framedExpDiffeo (I := I) g p z =
      expMapDiffeo (I := I) g p
        (tangentSpaceModelContinuousLinearEquiv (I := I) p
          (normalFrame (I := I) g p z)) := by
  rfl

omit [CompleteSpace E] [NeZero (Module.finrank Real E)] [I.Boundaryless]
    [T2Space (TangentBundle I M)] in
theorem framed_norm_lt_iff (g : SmoothRiemannianMetric I M) (p : M)
    (z : E) (r : Real) :
    Real.sqrt
        (g.inner p (normalFrame (I := I) g p z)
          (normalFrame (I := I) g p z)) < r ↔
      z ∈ Metric.ball (0 : E) r := by
  rw [normalFrame_sqrt, Metric.mem_ball, dist_zero_right]

omit [NeZero (Module.finrank Real E)] in
@[simp] theorem framedChart_apply (g : SmoothRiemannianMetric I M) (p : M)
    (q : M) :
    framedChartAt (I := I) g p q =
      (normalFrame (I := I) g p).symm
        ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm
          (normalChartAt (I := I) g p q)) := by
  rfl

omit [NeZero (Module.finrank Real E)] in
theorem zero_mem_framedExp_source (g : SmoothRiemannianMetric I M) (p : M) :
    (0 : E) ∈ (framedExpDiffeo (I := I) g p).source := by
  rw [framedExp_source]
  change tangentSpaceModelContinuousLinearEquiv (I := I) p
      (normalFrame (I := I) g p 0) ∈ (expMapDiffeo (I := I) g p).source
  rw [map_zero, map_zero]
  exact zero_mem_expMapDiffeo_source (I := I) g p

omit [NeZero (Module.finrank Real E)] in
theorem framedExp_zero (g : SmoothRiemannianMetric I M) (p : M) :
    framedExpDiffeo (I := I) g p (0 : E) = p := by
  rw [framedExp_apply, map_zero]
  exact expMapDiffeo_zero (I := I) g p

omit [NeZero (Module.finrank Real E)] in
theorem framedChart_centre (g : SmoothRiemannianMetric I M) (p : M) :
    framedChartAt (I := I) g p p = (0 : E) := by
  rw [framedChart_apply, normalChartAt_centre]
  rw [map_zero, map_zero]

noncomputable def framedTransition (g : SmoothRiemannianMetric I M) (p q : M) :
    E -> E :=
  fun z => framedChartAt (I := I) g q (framedExpDiffeo (I := I) g p z)

omit [NeZero (Module.finrank Real E)] in
@[simp] theorem framedTrans_apply (g : SmoothRiemannianMetric I M) (p q : M)
    (z : E) :
    framedTransition (I := I) g p q z =
      framedChartAt (I := I) g q (framedExpDiffeo (I := I) g p z) := by
  rfl

omit [NeZero (Module.finrank Real E)] in
theorem framedExp_eq_expMap (g : SmoothRiemannianMetric I M) (p : M)
    {z : E} (hz : z ∈ (framedExpDiffeo (I := I) g p).source) :
    framedExpDiffeo (I := I) g p z =
      framedExpMap (I := I) g p z := by
  rw [framedExpMap_apply, framedExp_apply]
  rw [expMapDiffeo_apply_eq (I := I) g p (by
    rw [framedExp_source] at hz
    exact hz)]
  exact congrArg (expMap (I := I) g p)
    (tangentSpaceModelContinuousLinearEquiv_apply (I := I) p
      (normalFrame (I := I) g p z))

omit [NeZero (Module.finrank Real E)] in
theorem mfderiv_framedExp (g : SmoothRiemannianMetric I M) (p : M)
    {z : E} (hz : z ∈ (framedExpDiffeo (I := I) g p).source) :
    mfderiv (modelWithCornersSelf Real E) I
        (fun w : E => framedExpDiffeo (I := I) g p w) z =
      (mfderiv (modelWithCornersSelf Real E) I
        (fun u : E => expMapDiffeo (I := I) g p u)
        (tangentSpaceModelContinuousLinearEquiv (I := I) p
          (normalFrame (I := I) g p z))).comp
          ((tangentSpaceModelContinuousLinearEquiv (I := I) p).toContinuousLinearMap.comp
            (normalFrame (I := I) g p).toContinuousLinearMap) := by
  let Φ := expMapDiffeo (I := I) g p
  let L : E ≃L[Real] E :=
    (normalFrame (I := I) g p).trans
      (tangentSpaceModelContinuousLinearEquiv (I := I) p)
  let L0 : E →L[Real] E := L.toContinuousLinearMap
  have hzraw : L0 z ∈ Φ.source := by
    rw [framedExp_source] at hz
    exact hz
  have hΦ : MDifferentiableAt (modelWithCornersSelf Real E) I
      (fun u : E => Φ u) (L0 z) :=
    Φ.mdifferentiableAt one_ne_zero hzraw
  have hL : MDifferentiableAt (modelWithCornersSelf Real E)
      (modelWithCornersSelf Real E) (fun w : E => L0 w) z :=
    L0.contMDiff.mdifferentiableAt one_ne_zero
  have hchain := mfderiv_comp (I := modelWithCornersSelf Real E)
    (I' := modelWithCornersSelf Real E) (I'' := I) z hΦ hL
  have hLderiv : mfderiv (modelWithCornersSelf Real E)
      (modelWithCornersSelf Real E) (fun w : E => L0 w) z = L0 := by
    exact L0.mfderiv_eq
  rw [hLderiv] at hchain
  have hfun : (fun w : E => framedExpDiffeo (I := I) g p w) =
      fun w : E => Φ (L0 w) := by
    funext w
    exact framedExp_apply (I := I) g p w
  rw [hfun]
  change @Eq (E →L[Real] E) _ _ at hchain ⊢
  change @Eq (E →L[Real] E)
    (mfderiv (modelWithCornersSelf Real E) I (fun w : E => Φ (L0 w)) z)
    ((mfderiv (modelWithCornersSelf Real E) I (fun u : E => Φ u) (L0 z)).comp L0)
      at hchain ⊢
  exact hchain

noncomputable def framedMetric (g : SmoothRiemannianMetric I M) (p : M) :
    E -> E →L[Real] E →L[Real] Real :=
  fun z =>
    let D : E →L[Real] TangentSpace I (framedExpDiffeo (I := I) g p z) :=
      mfderiv (modelWithCornersSelf Real E) I
        (fun w : E => framedExpDiffeo (I := I) g p w) z
    (ContinuousLinearMap.precomp Real D).comp
      ((g.inner (framedExpDiffeo (I := I) g p z)).comp D)

omit [NeZero (Module.finrank Real E)] in
theorem framedMetric_apply (g : SmoothRiemannianMetric I M) (p : M)
    (z v w : E) :
    framedMetric (I := I) g p z v w =
      g.inner (framedExpDiffeo (I := I) g p z)
        (mfderiv (modelWithCornersSelf Real E) I
          (fun q : E => framedExpDiffeo (I := I) g p q) z v)
        (mfderiv (modelWithCornersSelf Real E) I
          (fun q : E => framedExpDiffeo (I := I) g p q) z w) := by
  simp only [framedMetric, ContinuousLinearMap.comp_apply]
  rfl

omit [NeZero (Module.finrank Real E)] in
@[simp] theorem framedMetric_zero (g : SmoothRiemannianMetric I M) (p : M) :
    framedMetric (I := I) g p 0 =
      (innerSL Real : E →L[Real] E →L[Real] Real) := by
  ext v w
  rw [framedMetric_apply, framedExp_zero,
    mfderiv_framedExp (I := I) g p (zero_mem_framedExp_source (I := I) g p),
    map_zero]
  calc
    g.inner p
        (mfderiv (modelWithCornersSelf Real E) I
          (fun u : E => expMapDiffeo (I := I) g p u) 0
          (tangentSpaceModelContinuousLinearEquiv (I := I) p
            (normalFrame (I := I) g p v)))
        (mfderiv (modelWithCornersSelf Real E) I
          (fun u : E => expMapDiffeo (I := I) g p u) 0
          (tangentSpaceModelContinuousLinearEquiv (I := I) p
            (normalFrame (I := I) g p w))) =
      g.inner p (normalFrame (I := I) g p v)
        (normalFrame (I := I) g p w) :=
      by
        change g.inner p
            (mfderiv (modelWithCornersSelf Real E) I
              (normalChartAt (I := I) g p).symm 0
              (tangentSpaceModelContinuousLinearEquiv (I := I) p
                (normalFrame (I := I) g p v)))
            (mfderiv (modelWithCornersSelf Real E) I
              (normalChartAt (I := I) g p).symm 0
              (tangentSpaceModelContinuousLinearEquiv (I := I) p
                (normalFrame (I := I) g p w))) = _
        simpa only [tangentSpaceModelContinuousLinearEquiv_apply] using
          normalChartAt_metric_pullback_at_origin (I := I) g p
            (tangentSpaceModelContinuousLinearEquiv (I := I) p
              (normalFrame (I := I) g p v))
            (tangentSpaceModelContinuousLinearEquiv (I := I) p
              (normalFrame (I := I) g p w))
    _ = Inner.inner Real v w := normalFrame_inner (I := I) g p v w
    _ = (innerSL Real : E →L[Real] E →L[Real] Real) v w := rfl

end NormalCoordinates
end Riemannian
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/NormalCoordinates/Framed.lean ======
