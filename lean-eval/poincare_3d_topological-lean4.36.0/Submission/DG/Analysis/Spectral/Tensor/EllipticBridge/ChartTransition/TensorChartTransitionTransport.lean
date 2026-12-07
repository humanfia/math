-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/ChartTransition/TensorChartTransition.lean, DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/ChartTransition/ChartTransitionTransportCLM.lean, DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/ChartTransition/TensorChartTransitionTransport.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.VectorBundle.Basic
import Mathlib.Topology.VectorBundle.Hom
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.Representation.TensorReprFromFrame
import Submission.DG.Analysis.Spectral.Tensor.EllipticBridge.AbstractChartPullCutoff
import Submission.DG.Analysis.Sobolev.Chart.CrossChartBounds.CrossChartBoundStrict

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/ChartTransition/TensorChartTransition.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

@[reducible] private def rsTriv (r s : ℕ) (α : M) :
    Trivialization (TensorRSModel r s ℝ E)
      (Bundle.TotalSpace.proj (F := TensorRSModel r s ℝ E)
        (E := fun y : M => TensorRSSpace r s I y)) :=
  trivializationAt (TensorRSModel r s ℝ E)
    (fun y : M => TensorRSSpace r s I y) α

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma rsTriv_baseSet (r s : ℕ) (α : M) :
    (rsTriv (E := E) (I := I) (M := M) r s α).baseSet = (chartAt H α).source := by
  classical
  change ((trivializationAt (Tensor0SModel r ℝ E)
        (fun x : M => Tensor0SSpace r I x) α).baseSet) ∩
      ((trivializationAt (Tensor0SModel s ℝ E)
        (fun x : M => Tensor0SSpace s I x) α).baseSet) =
    (chartAt H α).source
  change (trivializationAt E (TangentSpace I) α).baseSet ∩
      (trivializationAt E (TangentSpace I) α).baseSet = (chartAt H α).source
  rw [Set.inter_self]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tensorTrivProj_eq_clmAt
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M) (x : M) :
    tensorTrivProj (I := I) (M := M) g r s S α x =
      (rsTriv (E := E) (I := I) (M := M) r s α).continuousLinearMapAt ℝ x
        (S.toSection x) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma coordChangeL_apply_eq_clmAt_symmL
    (r s : ℕ) (γ α : M) {x : M}
    (hxγ : x ∈ (chartAt H γ).source) (hxα : x ∈ (chartAt H α).source)
    (w : TensorRSModel r s ℝ E) :
    ((rsTriv (E := E) (I := I) (M := M) r s γ).coordChangeL ℝ
        (rsTriv (E := E) (I := I) (M := M) r s α) x) w =
      (rsTriv (E := E) (I := I) (M := M) r s α).continuousLinearMapAt ℝ x
        ((rsTriv (E := E) (I := I) (M := M) r s γ).symmL ℝ x w) := by
  let _ : NormedAddCommGroup (TensorRSModel r s ℝ E) :=
    tensorRSModelNormedAddCommGroup r s
  let _ : NormedSpace ℝ (TensorRSModel r s ℝ E) :=
    tensorRSModelNormedSpace r s
  let _ : TopologicalSpace (TotalSpace (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y)) :=
    tensorRSBundleTopology r s
  let _ : FiberBundle (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) :=
    tensorRSBundleFiber r s
  let _ : VectorBundle ℝ (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) :=
    tensorRSBundle_vector r s
  have hxγ' : x ∈ (rsTriv (E := E) (I := I) (M := M) r s γ).baseSet := by
    rw [rsTriv_baseSet]; exact hxγ
  have hxα' : x ∈ (rsTriv (E := E) (I := I) (M := M) r s α).baseSet := by
    rw [rsTriv_baseSet]; exact hxα
  rw [Bundle.Trivialization.coordChangeL_apply _ _ ⟨hxγ', hxα'⟩,
    Bundle.Trivialization.continuousLinearMapAt_apply,
    Bundle.Trivialization.coe_linearMapAt_of_mem _ hxα',
    Bundle.Trivialization.symmL_apply _ hxγ' w]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tensorTrivProj_chartTransition
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (γ α : M) {x : M}
    (hxγ : x ∈ (chartAt H γ).source) (hxα : x ∈ (chartAt H α).source) :
    tensorTrivProj (I := I) (M := M) g r s S α x =
      ((rsTriv (E := E) (I := I) (M := M) r s γ).coordChangeL ℝ
          (rsTriv (E := E) (I := I) (M := M) r s α) x)
        (tensorTrivProj (I := I) (M := M) g r s S γ x) := by
  let _ : NormedAddCommGroup (TensorRSModel r s ℝ E) :=
    tensorRSModelNormedAddCommGroup r s
  let _ : NormedSpace ℝ (TensorRSModel r s ℝ E) :=
    tensorRSModelNormedSpace r s
  let _ : TopologicalSpace (TotalSpace (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y)) :=
    tensorRSBundleTopology r s
  let _ : FiberBundle (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) :=
    tensorRSBundleFiber r s
  let _ : VectorBundle ℝ (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) :=
    tensorRSBundle_vector r s
  have hxγ' : x ∈ (rsTriv (E := E) (I := I) (M := M) r s γ).baseSet := by
    rw [rsTriv_baseSet]; exact hxγ
  rw [tensorTrivProj_eq_clmAt (I := I) (M := M) g r s S γ x,
    coordChangeL_apply_eq_clmAt_symmL (E := E) (I := I) (M := M) r s γ α
      hxγ hxα]
  rw [Bundle.Trivialization.symmL_continuousLinearMapAt _ hxγ' (S.toSection x)]
  exact (tensorTrivProj_eq_clmAt (I := I) (M := M) g r s S α x)

def transitionCoeff
    (r s : ℕ) (γ α : M)
    (P₀ Q : TensorCompIdx (E := E) r s) (x : M) : ℝ :=
  let _ : NormedAddCommGroup (TensorRSModel r s ℝ E) :=
    tensorRSModelNormedAddCommGroup r s
  let _ : NormedSpace ℝ (TensorRSModel r s ℝ E) :=
    tensorRSModelNormedSpace r s
  let _ : TopologicalSpace (TotalSpace (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y)) :=
    tensorRSBundleTopology r s
  let _ : FiberBundle (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) :=
    tensorRSBundleFiber r s
  let _ : VectorBundle ℝ (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) :=
    tensorRSBundle_vector r s
  tensorChartComponentProjection (E := E) r s P₀.1 P₀.2
    (((rsTriv (E := E) (I := I) (M := M) r s γ).coordChangeL ℝ
        (rsTriv (E := E) (I := I) (M := M) r s α) x)
      (tensorChartBasisElement (E := E) r s Q.1 Q.2))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma contMDiffOn_rsCoordChangeL (r s : ℕ) (γ α : M) :
    ContMDiffOn I (modelWithCornersSelf ℝ
        (TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E)) ∞
      (fun x : M =>
        ((rsTriv (E := E) (I := I) (M := M) r s γ).coordChangeL ℝ
          (rsTriv (E := E) (I := I) (M := M) r s α) x :
          TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E))
      ((chartAt H γ).source ∩ (chartAt H α).source) := by
  let _ : NormedAddCommGroup (TensorRSModel r s ℝ E) :=
    tensorRSModelNormedAddCommGroup r s
  let _ : NormedSpace ℝ (TensorRSModel r s ℝ E) :=
    tensorRSModelNormedSpace r s
  let _ : TopologicalSpace (TotalSpace (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y)) :=
    tensorRSBundleTopology r s
  let _ : FiberBundle (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) :=
    tensorRSBundleFiber r s
  let _ : VectorBundle ℝ (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) :=
    tensorRSBundle_vector r s
  let _ : ContMDiffVectorBundle (∞ : WithTop ℕ∞) (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) I :=
    tensorRSBundle_smooth ∞ r s
  have h := contMDiffOn_coordChangeL (n := (∞ : WithTop ℕ∞)) (IB := I)
    (F := TensorRSModel r s ℝ E)
    (E := fun y : M => TensorRSSpace r s I y)
    (rsTriv (E := E) (I := I) (M := M) r s γ)
    (rsTriv (E := E) (I := I) (M := M) r s α)
  rwa [rsTriv_baseSet, rsTriv_baseSet] at h

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma contMDiffOn_transitionCoeff
    (r s : ℕ) (γ α : M) (P₀ Q : TensorCompIdx (E := E) r s) :
    ContMDiffOn I (modelWithCornersSelf ℝ ℝ) ∞
      (transitionCoeff (E := E) (I := I) (M := M) r s γ α P₀ Q)
      ((chartAt H γ).source ∩ (chartAt H α).source) := by
  let _ : NormedAddCommGroup (TensorRSModel r s ℝ E) :=
    tensorRSModelNormedAddCommGroup r s
  let _ : NormedSpace ℝ (TensorRSModel r s ℝ E) :=
    tensorRSModelNormedSpace r s
  have hcoord := contMDiffOn_rsCoordChangeL (E := E) (I := I) (M := M) r s γ α
  have hcoord_app : ContMDiffOn I
      (modelWithCornersSelf ℝ (TensorRSModel r s ℝ E)) ∞
      (fun x : M =>
        ((rsTriv (E := E) (I := I) (M := M) r s γ).coordChangeL ℝ
          (rsTriv (E := E) (I := I) (M := M) r s α) x :
          TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E)
            (tensorChartBasisElement (E := E) r s Q.1 Q.2))
      ((chartAt H γ).source ∩ (chartAt H α).source) :=
    hcoord.clm_apply contMDiffOn_const
  have hproj : ContMDiff
      (modelWithCornersSelf ℝ (TensorRSModel r s ℝ E))
      (modelWithCornersSelf ℝ ℝ) ∞
      (tensorChartComponentProjection (E := E) r s P₀.1 P₀.2) :=
    (tensorChartComponentProjection (E := E) r s P₀.1 P₀.2).contMDiff
  exact hproj.comp_contMDiffOn hcoord_app

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem tensorChartComponentRaw_eq_transitionCoeff_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (γ α : M)
    (P₀ : TensorCompIdx (E := E) r s)
    {x : M} (hx : x ∈ (chartAt H γ).source ∩ (chartAt H α).source) :
    tensorChartComponentRaw (I := I) (M := M) g r s S α P₀.1 P₀.2 x =
      ∑ Q : TensorCompIdx (E := E) r s,
        transitionCoeff (E := E) (I := I) (M := M) r s γ α P₀ Q x *
          tensorChartComponentRaw (I := I) (M := M) g r s S γ Q.1 Q.2 x := by
  classical
  let _ : NormedAddCommGroup (TensorRSModel r s ℝ E) :=
    tensorRSModelNormedAddCommGroup r s
  let _ : NormedSpace ℝ (TensorRSModel r s ℝ E) :=
    tensorRSModelNormedSpace r s
  obtain ⟨hxγ, hxα⟩ := hx
  rw [tensorChartComponentRaw_def (I := I) (M := M) g r s S α P₀.1 P₀.2]
  rw [tensorTrivProj_chartTransition (E := E) (I := I) (M := M)
    g r s S γ α hxγ hxα]
  set L : TensorRSModel r s ℝ E ≃L[ℝ] TensorRSModel r s ℝ E :=
    (rsTriv (E := E) (I := I) (M := M) r s γ).coordChangeL ℝ
      (rsTriv (E := E) (I := I) (M := M) r s α) x with hL_def
  have hsum := tensorRSModel_eq_sum_basis (E := E) r s
    (tensorTrivProj (I := I) (M := M) g r s S γ x)
  conv_lhs => rw [hsum]
  rw [show (∑ Idx : Fin r → Fin (Module.finrank ℝ E),
            ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
              tensorChartComponentProjection (E := E) r s Idx Jdx
                  (tensorTrivProj (I := I) (M := M) g r s S γ x) •
                tensorChartBasisElement (E := E) r s Idx Jdx) =
        ∑ Q : TensorCompIdx (E := E) r s,
          tensorChartComponentProjection (E := E) r s Q.1 Q.2
              (tensorTrivProj (I := I) (M := M) g r s S γ x) •
            tensorChartBasisElement (E := E) r s Q.1 Q.2 from
    (Finset.sum_product'
      (s := (Finset.univ : Finset (Fin r → Fin (Module.finrank ℝ E))))
      (t := (Finset.univ : Finset (Fin s → Fin (Module.finrank ℝ E))))
      (f := fun Idx Jdx =>
        tensorChartComponentProjection (E := E) r s Idx Jdx
            (tensorTrivProj (I := I) (M := M) g r s S γ x) •
          tensorChartBasisElement (E := E) r s Idx Jdx)).symm]
  rw [map_sum L, map_sum (tensorChartComponentProjection (E := E) r s P₀.1 P₀.2)]
  refine Finset.sum_congr rfl ?_
  intro Q _
  rw [map_smul L, map_smul (tensorChartComponentProjection (E := E) r s P₀.1 P₀.2),
    smul_eq_mul]
  rw [show tensorChartComponentProjection (E := E) r s P₀.1 P₀.2
          (L (tensorChartBasisElement (E := E) r s Q.1 Q.2)) =
        transitionCoeff (E := E) (I := I) (M := M) r s γ α P₀ Q x from by
      rw [hL_def]; rfl]
  rw [tensorChartComponentRaw_def (I := I) (M := M) g r s S γ Q.1 Q.2]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem tensorChartComponentRaw_chartTransition_decomp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (γ α : M)
    (P₀ : TensorCompIdx (E := E) r s) :
    ∃ c : TensorCompIdx (E := E) r s → M → ℝ,
      (∀ Q, ContMDiffOn I (modelWithCornersSelf ℝ ℝ) ∞ (c Q)
        ((chartAt H γ).source ∩ (chartAt H α).source)) ∧
      ∀ x ∈ (chartAt H γ).source ∩ (chartAt H α).source,
        tensorChartComponentRaw (I := I) (M := M) g r s S α P₀.1 P₀.2 x =
          ∑ Q : TensorCompIdx (E := E) r s,
            c Q x *
              tensorChartComponentRaw (I := I) (M := M) g r s S γ Q.1 Q.2 x := by
  classical
  refine ⟨transitionCoeff (E := E) (I := I) (M := M) r s γ α P₀, ?_, ?_⟩
  · intro Q
    exact contMDiffOn_transitionCoeff (E := E) (I := I) (M := M) r s γ α P₀ Q
  · intro x hx
    exact tensorChartComponentRaw_eq_transitionCoeff_sum
      (E := E) (I := I) (M := M) g r s S γ α P₀ hx

section UniformBound

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma pouTsupport_inter_isCompact (γ α : M) :
    IsCompact
      (tsupport (fun x : M =>
          ((chartAtlasPOU I M γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
        tsupport (fun x : M =>
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) :=
  (pouTsupport_isCompact (I := I) (M := M) γ).inter_right
    (isClosed_tsupport _)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma pouTsupport_subset_chartSource (γ : M) :
    tsupport (fun x : M =>
        ((chartAtlasPOU I M γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ⊆
      (chartAt H γ).source :=
  DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M γ

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma pouTsupport_inter_subset_chartSource_inter (γ α : M) :
    tsupport (fun x : M =>
        ((chartAtlasPOU I M γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
      tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ⊆
      (chartAt H γ).source ∩ (chartAt H α).source := by
  intro x hx
  exact ⟨pouTsupport_subset_chartSource (I := I) (M := M) γ hx.1,
    pouTsupport_subset_chartSource (I := I) (M := M) α hx.2⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma exists_transitionCoeff_bound_on_pouTsupport_pair
    (r s : ℕ) (γ α : M) (P₀ Q : TensorCompIdx (E := E) r s) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
          tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x),
        |transitionCoeff (E := E) (I := I) (M := M) r s γ α P₀ Q b| ≤ C := by
  classical
  set K : Set M := tsupport (fun x : M =>
        ((chartAtlasPOU I M γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
      tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) with hK_def
  by_cases hK_empty : K = ∅
  · refine ⟨0, le_refl 0, ?_⟩
    intro b hb
    rw [hK_empty] at hb
    exact absurd hb (Set.notMem_empty b)
  · have hK_ne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hK_empty
    have hK_compact : IsCompact K :=
      pouTsupport_inter_isCompact (I := I) (M := M) γ α
    have hK_sub : K ⊆ (chartAt H γ).source ∩ (chartAt H α).source :=
      pouTsupport_inter_subset_chartSource_inter (I := I) (M := M) γ α
    have h_cont_overlap : ContinuousOn
        (transitionCoeff (E := E) (I := I) (M := M) r s γ α P₀ Q)
        ((chartAt H γ).source ∩ (chartAt H α).source) :=
      (contMDiffOn_transitionCoeff (E := E) (I := I) (M := M)
        r s γ α P₀ Q).continuousOn
    have h_cont_K : ContinuousOn
        (transitionCoeff (E := E) (I := I) (M := M) r s γ α P₀ Q) K :=
      h_cont_overlap.mono hK_sub
    have h_abs_cont_K : ContinuousOn
        (fun b => |transitionCoeff (E := E) (I := I) (M := M)
          r s γ α P₀ Q b|) K :=
      continuous_abs.comp_continuousOn h_cont_K
    obtain ⟨b_max, _hb_max_mem, hb_max⟩ :=
      hK_compact.exists_isMaxOn hK_ne h_abs_cont_K
    set C₀ : ℝ := |transitionCoeff (E := E) (I := I) (M := M)
      r s γ α P₀ Q b_max| with hC₀_def
    have hC₀_nn : 0 ≤ C₀ := abs_nonneg _
    refine ⟨C₀, hC₀_nn, ?_⟩
    intro b hb
    exact hb_max hb

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma chartAtlasPOU_tsupport_eq_empty_of_notMem_finset
    {γ : M} (hγ : γ ∉ chartAtlasPOUFinset (I := I) (M := M)) :
    tsupport (fun x : M =>
        ((chartAtlasPOU I M γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) = ∅ := by
  classical
  have h_support_empty :
      Function.support (fun x : M =>
        ((chartAtlasPOU I M γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) = ∅ := by
    ext x
    simp only [Function.mem_support, ne_eq, Set.mem_empty_iff_false, iff_false,
      Decidable.not_not]
    exact DifferentialGeometry.Integral.Measure.chartAtlasPOU_weight_zero_of_notMem
      (I := I) (M := M) hγ x
  unfold tsupport
  rw [h_support_empty, closure_empty]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma pouTsupport_inter_eq_empty_of_left_notMem_finset
    {γ : M} (hγ : γ ∉ chartAtlasPOUFinset (I := I) (M := M)) (α : M) :
    tsupport (fun x : M =>
        ((chartAtlasPOU I M γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
      tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) = ∅ := by
  rw [chartAtlasPOU_tsupport_eq_empty_of_notMem_finset
    (I := I) (M := M) hγ]
  exact Set.empty_inter _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma pouTsupport_inter_eq_empty_of_right_notMem_finset
    (γ : M) {α : M} (hα : α ∉ chartAtlasPOUFinset (I := I) (M := M)) :
    tsupport (fun x : M =>
        ((chartAtlasPOU I M γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
      tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) = ∅ := by
  rw [chartAtlasPOU_tsupport_eq_empty_of_notMem_finset
    (I := I) (M := M) hα]
  exact Set.inter_empty _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma exists_transitionCoeff_bound_on_pouTsupport_joint_PQ
    (r s : ℕ) (γ α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ P₀ Q : TensorCompIdx (E := E) r s,
      ∀ b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
          tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x),
        |transitionCoeff (E := E) (I := I) (M := M) r s γ α P₀ Q b| ≤ C := by
  classical
  suffices h_aux :
      ∀ T : Finset (TensorCompIdx (E := E) r s × TensorCompIdx (E := E) r s),
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ PQ ∈ T,
          ∀ b ∈ tsupport (fun x : M =>
                ((chartAtlasPOU I M γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
              tsupport (fun x : M =>
                ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x),
            |transitionCoeff (E := E) (I := I) (M := M)
              r s γ α PQ.1 PQ.2 b| ≤ C by
    obtain ⟨C, hC_nn, hC_le⟩ := h_aux
      (Finset.univ : Finset (TensorCompIdx (E := E) r s ×
        TensorCompIdx (E := E) r s))
    refine ⟨C, hC_nn, ?_⟩
    intro P₀ Q b hb
    exact hC_le (P₀, Q) (Finset.mem_univ _) b hb
  intro T
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨0, le_refl 0, ?_⟩
    intro PQ hPQ
    exact absurd hPQ (Finset.notMem_empty _)
  | insert PQ T' _hPQ_notin ih =>
    obtain ⟨C_T, hC_T_nn, hC_T_le⟩ := ih
    obtain ⟨C_PQ, hC_PQ_nn, hC_PQ_le⟩ :=
      exists_transitionCoeff_bound_on_pouTsupport_pair
        (E := E) (I := I) (M := M) r s γ α PQ.1 PQ.2
    refine ⟨max C_T C_PQ, le_max_of_le_left hC_T_nn, ?_⟩
    intro QQ hQQ b hb
    rcases Finset.mem_insert.mp hQQ with heq | hin
    · subst heq
      exact le_trans (hC_PQ_le b hb) (le_max_right _ _)
    · exact le_trans (hC_T_le QQ hin b hb) (le_max_left _ _)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma exists_transitionCoeff_uniform_bound_on_pouTsupport
    (r s : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ γ α : M, ∀ P₀ Q : TensorCompIdx (E := E) r s, ∀ b : M,
        b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
          tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        |transitionCoeff (E := E) (I := I) (M := M) r s γ α P₀ Q b| ≤ K := by
  classical
  suffices h_aux :
      ∀ S : Finset (M × M),
        ∃ K : ℝ, 0 ≤ K ∧
          ∀ γα ∈ S,
          ∀ P₀ Q : TensorCompIdx (E := E) r s, ∀ b : M,
            b ∈ tsupport (fun x : M =>
                ((chartAtlasPOU I M γα.1 : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
              tsupport (fun x : M =>
                ((chartAtlasPOU I M γα.2 : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
            |transitionCoeff (E := E) (I := I) (M := M)
              r s γα.1 γα.2 P₀ Q b| ≤ K by
    obtain ⟨K, hK_nn, hK_le⟩ := h_aux
      (chartAtlasPOUFinset (I := I) (M := M) ×ˢ
        chartAtlasPOUFinset (I := I) (M := M))
    refine ⟨K, hK_nn, ?_⟩
    intro γ α P₀ Q b hb
    by_cases hγ : γ ∈ chartAtlasPOUFinset (I := I) (M := M)
    · by_cases hα : α ∈ chartAtlasPOUFinset (I := I) (M := M)
      · have hmem : (γ, α) ∈
            chartAtlasPOUFinset (I := I) (M := M) ×ˢ
              chartAtlasPOUFinset (I := I) (M := M) :=
          Finset.mem_product.mpr ⟨hγ, hα⟩
        exact hK_le (γ, α) hmem P₀ Q b hb
      · have h_empty := pouTsupport_inter_eq_empty_of_right_notMem_finset
          (I := I) (M := M) γ hα
        rw [h_empty] at hb
        exact absurd hb (Set.notMem_empty b)
    · have h_empty := pouTsupport_inter_eq_empty_of_left_notMem_finset
        (I := I) (M := M) hγ α
      rw [h_empty] at hb
      exact absurd hb (Set.notMem_empty b)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, le_refl 0, ?_⟩
    intro γα hγα
    exact absurd hγα (Finset.notMem_empty _)
  | insert γα S' _hγα_notin ih =>
    obtain ⟨K_S, hK_S_nn, hK_S_le⟩ := ih
    obtain ⟨K_γα, hK_γα_nn, hK_γα_le⟩ :=
      exists_transitionCoeff_bound_on_pouTsupport_joint_PQ
        (E := E) (I := I) (M := M) r s γα.1 γα.2
    refine ⟨max K_S K_γα, le_max_of_le_left hK_S_nn, ?_⟩
    intro δβ hδβ P₀ Q b hb
    rcases Finset.mem_insert.mp hδβ with heq | hin
    · subst heq
      exact le_trans (hK_γα_le P₀ Q b hb) (le_max_right _ _)
    · exact le_trans (hK_S_le δβ hin P₀ Q b hb) (le_max_left _ _)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem transitionCoeff_le_uniform_on_pouTsupport
    (r s : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ γ α : M, ∀ P₀ Q : TensorCompIdx (E := E) r s, ∀ b : M,
        b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
          tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        |transitionCoeff (E := E) (I := I) (M := M) r s γ α P₀ Q b| ≤ K :=
  exists_transitionCoeff_uniform_bound_on_pouTsupport
    (E := E) (I := I) (M := M) r s

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma isOpen_extCoordChange_source (γ α : M) :
    IsOpen (((extChartAt I γ).symm ≫ extChartAt I α).source) := by
  classical
  rw [ext_coord_change_source (I := I) α γ, I.image_eq, I.range_eq_univ,
    Set.inter_univ]
  exact ((chartAt H γ).symm ≫ₕ chartAt H α).open_source.preimage I.continuous_symm

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma pouTsupport_inter_image_extChartAt_isCompact (γ α : M) :
    IsCompact
      ((extChartAt I γ) '' (tsupport (fun x : M =>
          ((chartAtlasPOU I M γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
        tsupport (fun x : M =>
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x))) := by
  classical
  have hK_compact : IsCompact (tsupport (fun x : M =>
        ((chartAtlasPOU I M γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
      tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) :=
    pouTsupport_inter_isCompact (I := I) (M := M) γ α
  have h_cont : ContinuousOn (extChartAt I γ) (chartAt H γ).source := by
    have h := continuousOn_extChartAt (I := I) γ
    rw [extChartAt_source (I := I)] at h
    exact h
  have hK_sub : tsupport (fun x : M =>
        ((chartAtlasPOU I M γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
      tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ⊆
      (chartAt H γ).source := fun x hx =>
    pouTsupport_subset_chartSource (I := I) (M := M) γ hx.1
  exact hK_compact.image_of_continuousOn (h_cont.mono hK_sub)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma extChartAt_mem_extCoordChange_source
    {γ α : M} {b : M}
    (hbγ : b ∈ (chartAt H γ).source) (hbα : b ∈ (chartAt H α).source) :
    extChartAt I γ b ∈ ((extChartAt I γ).symm ≫ extChartAt I α).source := by
  classical
  have h_image := OpenPartialHomeomorph.extend_image_source_inter
    (I := I) (f := chartAt H γ) (f' := chartAt H α)
  change extChartAt I γ b ∈ (I.extendCoordChange (chartAt H γ) (chartAt H α)).source
  rw [← h_image]
  exact ⟨b, ⟨hbγ, hbα⟩, rfl⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma pouTsupport_inter_image_subset_extCoordChange_source
    (γ α : M) :
    (extChartAt I γ) '' (tsupport (fun x : M =>
        ((chartAtlasPOU I M γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
      tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) ⊆
      ((extChartAt I γ).symm ≫ extChartAt I α).source := by
  classical
  rintro z ⟨b, hb, rfl⟩
  have hb_inter : b ∈ (chartAt H γ).source ∩ (chartAt H α).source :=
    pouTsupport_inter_subset_chartSource_inter (I := I) (M := M) γ α hb
  exact extChartAt_mem_extCoordChange_source
    (I := I) (M := M) hb_inter.1 hb_inter.2

omit [NeZero (Module.finrank ℝ E)] in
private lemma exists_fderiv_chartTransition_bound_on_pouTsupport_pair
    (γ α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
          tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x),
        ‖fderiv ℝ (extChartAt I α ∘ (extChartAt I γ).symm)
            (extChartAt I γ b)‖ ≤ C := by
  classical
  set U : Set E := ((extChartAt I γ).symm ≫ extChartAt I α).source with hU_def
  have hU_open : IsOpen U :=
    isOpen_extCoordChange_source (I := I) (M := M) γ α
  have h_contDiff : ContDiffOn ℝ ∞
      (extChartAt I α ∘ (extChartAt I γ).symm) U :=
    contDiffOn_ext_coord_change (I := I) (n := ∞) α γ
  have h_one_le : (1 : WithTop ℕ∞) ≤ ∞ := by
    exact_mod_cast (by decide : (1 : ℕ∞) ≤ ⊤)
  have h_cont_fderiv : ContinuousOn
      (fderiv ℝ (extChartAt I α ∘ (extChartAt I γ).symm)) U :=
    h_contDiff.continuousOn_fderiv_of_isOpen hU_open h_one_le
  have h_cont_norm : ContinuousOn
      (fun y : E => ‖fderiv ℝ (extChartAt I α ∘ (extChartAt I γ).symm) y‖) U :=
    continuous_norm.comp_continuousOn h_cont_fderiv
  set K_E : Set E := (extChartAt I γ) '' (tsupport (fun x : M =>
        ((chartAtlasPOU I M γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
      tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) with hKE_def
  have hKE_compact : IsCompact K_E :=
    pouTsupport_inter_image_extChartAt_isCompact (I := I) (M := M) γ α
  have hKE_subset_U : K_E ⊆ U :=
    pouTsupport_inter_image_subset_extCoordChange_source (I := I) (M := M) γ α
  by_cases hKE_empty : K_E = ∅
  · refine ⟨0, le_refl 0, ?_⟩
    intro b hb
    have h_mem : extChartAt I γ b ∈ K_E := ⟨b, hb, rfl⟩
    rw [hKE_empty] at h_mem
    exact absurd h_mem (Set.notMem_empty _)
  · have hKE_ne : K_E.Nonempty := Set.nonempty_iff_ne_empty.mpr hKE_empty
    have h_cont_norm_KE : ContinuousOn
        (fun y : E => ‖fderiv ℝ (extChartAt I α ∘ (extChartAt I γ).symm) y‖)
        K_E := h_cont_norm.mono hKE_subset_U
    obtain ⟨y_max, _hy_mem, hy_max⟩ :=
      hKE_compact.exists_isMaxOn hKE_ne h_cont_norm_KE
    set C₀ : ℝ := ‖fderiv ℝ (extChartAt I α ∘ (extChartAt I γ).symm) y_max‖
      with hC₀_def
    have hC₀_nn : 0 ≤ C₀ := norm_nonneg _
    refine ⟨C₀, hC₀_nn, ?_⟩
    intro b hb
    have h_mem : extChartAt I γ b ∈ K_E := ⟨b, hb, rfl⟩
    exact hy_max h_mem

omit [NeZero (Module.finrank ℝ E)] in
private lemma exists_fderiv_chartTransition_uniform_bound_on_pouTsupport :
    ∃ K_jacobian : ℝ, 0 ≤ K_jacobian ∧
      ∀ γ α : M, ∀ b : M,
        b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
          tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ‖fderiv ℝ (extChartAt I α ∘ (extChartAt I γ).symm)
            (extChartAt I γ b)‖ ≤ K_jacobian := by
  classical
  suffices h_aux :
      ∀ S : Finset (M × M),
        ∃ K_jacobian : ℝ, 0 ≤ K_jacobian ∧
          ∀ γα ∈ S, ∀ b : M,
            b ∈ tsupport (fun x : M =>
                ((chartAtlasPOU I M γα.1 : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
              tsupport (fun x : M =>
                ((chartAtlasPOU I M γα.2 : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
            ‖fderiv ℝ (extChartAt I γα.2 ∘ (extChartAt I γα.1).symm)
                (extChartAt I γα.1 b)‖ ≤ K_jacobian by
    obtain ⟨K_jacobian, hK_nn, hK_le⟩ := h_aux
      (chartAtlasPOUFinset (I := I) (M := M) ×ˢ
        chartAtlasPOUFinset (I := I) (M := M))
    refine ⟨K_jacobian, hK_nn, ?_⟩
    intro γ α b hb
    by_cases hγ : γ ∈ chartAtlasPOUFinset (I := I) (M := M)
    · by_cases hα : α ∈ chartAtlasPOUFinset (I := I) (M := M)
      · have hmem : (γ, α) ∈
            chartAtlasPOUFinset (I := I) (M := M) ×ˢ
              chartAtlasPOUFinset (I := I) (M := M) :=
          Finset.mem_product.mpr ⟨hγ, hα⟩
        exact hK_le (γ, α) hmem b hb
      · have h_empty := pouTsupport_inter_eq_empty_of_right_notMem_finset
          (I := I) (M := M) γ hα
        rw [h_empty] at hb
        exact absurd hb (Set.notMem_empty b)
    · have h_empty := pouTsupport_inter_eq_empty_of_left_notMem_finset
        (I := I) (M := M) hγ α
      rw [h_empty] at hb
      exact absurd hb (Set.notMem_empty b)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, le_refl 0, ?_⟩
    intro γα hγα
    exact absurd hγα (Finset.notMem_empty _)
  | insert γα S' _hγα_notin ih =>
    obtain ⟨K_S, hK_S_nn, hK_S_le⟩ := ih
    obtain ⟨K_γα, hK_γα_nn, hK_γα_le⟩ :=
      exists_fderiv_chartTransition_bound_on_pouTsupport_pair
        (E := E) (I := I) (M := M) γα.1 γα.2
    refine ⟨max K_S K_γα, le_max_of_le_left hK_S_nn, ?_⟩
    intro δβ hδβ b hb
    rcases Finset.mem_insert.mp hδβ with heq | hin
    · subst heq
      exact le_trans (hK_γα_le b hb) (le_max_right _ _)
    · exact le_trans (hK_S_le δβ hin b hb) (le_max_left _ _)

omit [NeZero (Module.finrank ℝ E)] in
theorem chartTransition_fderiv_le_uniform_on_pouTsupport :
    ∃ K_jacobian : ℝ, 0 ≤ K_jacobian ∧
      ∀ γ α : M, ∀ b : M,
        b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
          tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ‖fderiv ℝ (extChartAt I α ∘ (extChartAt I γ).symm)
            (extChartAt I γ b)‖ ≤ K_jacobian :=
  exists_fderiv_chartTransition_uniform_bound_on_pouTsupport
    (E := E) (I := I) (M := M)

end UniformBound

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/ChartTransition/TensorChartTransition.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/ChartTransition/ChartTransitionTransportCLM.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section


open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private lemma ae_eq_of_ae_eq_restrict_of_eqOn_compl
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f h : X → ℝ} {s : Set X} (hs : MeasurableSet s)
    (h_restrict : f =ᵐ[μ.restrict s] h)
    (h_compl : ∀ x, x ∉ s → f x = h x) :
    f =ᵐ[μ] h := by
  rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
  have h_diff_subset : {x | ¬ f x = h x} ⊆ s := by
    intro x hx
    by_contra hxs
    exact hx (h_compl x hxs)
  have h_inter : {x | ¬ f x = h x} = {x | ¬ f x = h x} ∩ s :=
    (Set.inter_eq_left.mpr h_diff_subset).symm
  rw [Filter.EventuallyEq, MeasureTheory.ae_iff] at h_restrict
  rw [MeasureTheory.Measure.restrict_apply₀'] at h_restrict
  · rwa [h_inter]
  · exact hs.nullMeasurableSet


def transportCoeffManifold
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s) : M → ℝ :=
  fun x =>
    ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
      ((chartKernelCutoff (I := I) (M := M) β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
        transitionCoeff (E := E) (I := I) (M := M) r s β α P₀ Q x

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
@[simp] lemma transportCoeffManifold_apply
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s) (x : M) :
    transportCoeffManifold (I := I) (M := M) r s β α P₀ Q x =
      ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
        ((chartKernelCutoff (I := I) (M := M) β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
          transitionCoeff (E := E) (I := I) (M := M) r s β α P₀ Q x := rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma transportCoeffManifold_eq_zero_of_cutoffα_zero
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s) {x : M}
    (hx : ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x = 0) :
    transportCoeffManifold (I := I) (M := M) r s β α P₀ Q x = 0 := by
  rw [transportCoeffManifold_apply, hx]; ring

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma transportCoeffManifold_eq_zero_of_cutoffβ_zero
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s) {x : M}
    (hx : ((chartKernelCutoff (I := I) (M := M) β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x = 0) :
    transportCoeffManifold (I := I) (M := M) r s β α P₀ Q x = 0 := by
  rw [transportCoeffManifold_apply, hx]; ring

private def transportSupportSet (α β : M) : Set M :=
  tsupport ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) : M → ℝ) ∩
    tsupport ((chartKernelCutoff (I := I) (M := M) β : C^∞⟮I, M; ℝ⟯) : M → ℝ)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma transportSupportSet_isCompact (α β : M) :
    IsCompact (transportSupportSet (I := I) (M := M) α β) :=
  (chartKernelCutoff_hasCompactSupport (I := I) (M := M) α).inter_right
    (isClosed_tsupport _)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma transportSupportSet_isClosed (α β : M) :
    IsClosed (transportSupportSet (I := I) (M := M) α β) :=
  (isClosed_tsupport _).inter (isClosed_tsupport _)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma transportSupportSet_subset_sourceα (α β : M) :
    transportSupportSet (I := I) (M := M) α β ⊆ (chartAt H α).source :=
  fun _ hx => chartKernelCutoff_tsupport_subset_source (I := I) (M := M) α hx.1

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma transportSupportSet_subset_sourceβ (α β : M) :
    transportSupportSet (I := I) (M := M) α β ⊆ (chartAt H β).source :=
  fun _ hx => chartKernelCutoff_tsupport_subset_source (I := I) (M := M) β hx.2

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma tsupport_transportCoeffManifold_subset
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s) :
    tsupport (transportCoeffManifold (I := I) (M := M) r s β α P₀ Q) ⊆
      transportSupportSet (I := I) (M := M) α β := by
  refine closure_minimal ?_ (transportSupportSet_isClosed (I := I) (M := M) α β)
  intro x hx
  rw [Function.mem_support] at hx
  refine ⟨?_, ?_⟩
  · by_contra hxα
    exact hx (transportCoeffManifold_eq_zero_of_cutoffα_zero
      (I := I) (M := M) r s β α P₀ Q
      (image_eq_zero_of_notMem_tsupport hxα))
  · by_contra hxβ
    exact hx (transportCoeffManifold_eq_zero_of_cutoffβ_zero
      (I := I) (M := M) r s β α P₀ Q
      (image_eq_zero_of_notMem_tsupport hxβ))

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem hasCompactSupport_transportCoeffManifold
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s) :
    HasCompactSupport (transportCoeffManifold (I := I) (M := M) r s β α P₀ Q) :=
  HasCompactSupport.of_support_subset_isCompact
    (transportSupportSet_isCompact (I := I) (M := M) α β)
    (fun _ hx => tsupport_transportCoeffManifold_subset
      (I := I) (M := M) r s β α P₀ Q (subset_tsupport _ hx))

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma tsupport_transportCoeffManifold_subset_sourceα
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s) :
    tsupport (transportCoeffManifold (I := I) (M := M) r s β α P₀ Q) ⊆
      (chartAt H α).source :=
  (tsupport_transportCoeffManifold_subset (I := I) (M := M) r s β α P₀ Q).trans
    (transportSupportSet_subset_sourceα (I := I) (M := M) α β)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma tsupport_transportCoeffManifold_subset_sourceβ
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s) :
    tsupport (transportCoeffManifold (I := I) (M := M) r s β α P₀ Q) ⊆
      (chartAt H β).source :=
  (tsupport_transportCoeffManifold_subset (I := I) (M := M) r s β α P₀ Q).trans
    (transportSupportSet_subset_sourceβ (I := I) (M := M) α β)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem contMDiff_transportCoeffManifold
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s) :
    ContMDiff I (𝓘(ℝ, ℝ)) ∞
      (transportCoeffManifold (I := I) (M := M) r s β α P₀ Q) := by
  classical
  intro x
  by_cases hx_overlap : x ∈ (chartAt H β).source ∩ (chartAt H α).source
  · have hcutα : ContMDiffAt I (𝓘(ℝ, ℝ)) ∞
        (fun y : M => ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) :
          M → ℝ) y) x :=
      ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯).contMDiff).contMDiffAt
    have hcutβ : ContMDiffAt I (𝓘(ℝ, ℝ)) ∞
        (fun y : M => ((chartKernelCutoff (I := I) (M := M) β : C^∞⟮I, M; ℝ⟯) :
          M → ℝ) y) x :=
      ((chartKernelCutoff (I := I) (M := M) β : C^∞⟮I, M; ℝ⟯).contMDiff).contMDiffAt
    have h_overlap_open : IsOpen
        ((chartAt H β).source ∩ (chartAt H α).source) :=
      (chartAt H β).open_source.inter (chartAt H α).open_source
    have hcoeff_on :=
      contMDiffOn_transitionCoeff (E := E) (I := I) (M := M) r s β α P₀ Q
    have hcoeff_at : ContMDiffAt I (𝓘(ℝ, ℝ)) ∞
        (transitionCoeff (E := E) (I := I) (M := M) r s β α P₀ Q) x :=
      hcoeff_on.contMDiffAt (h_overlap_open.mem_nhds hx_overlap)
    have hprod : ContMDiffAt I (𝓘(ℝ, ℝ)) ∞
        (transportCoeffManifold (I := I) (M := M) r s β α P₀ Q) x := by
      have := (hcutα.mul hcutβ).mul hcoeff_at
      unfold transportCoeffManifold
      convert this using 1
    exact hprod
  · have hsupp_sub := tsupport_transportCoeffManifold_subset
      (I := I) (M := M) r s β α P₀ Q
    have hx_notin : x ∉ tsupport (transportCoeffManifold
        (I := I) (M := M) r s β α P₀ Q) := by
      intro hxsupp
      have hxss := hsupp_sub hxsupp
      exact hx_overlap ⟨transportSupportSet_subset_sourceβ
        (I := I) (M := M) α β hxss,
        transportSupportSet_subset_sourceα (I := I) (M := M) α β hxss⟩
    refine ContMDiffAt.congr_of_eventuallyEq
      (f := fun _ : M => (0 : ℝ)) contMDiffAt_const ?_
    have hopen : IsOpen (tsupport (transportCoeffManifold
        (I := I) (M := M) r s β α P₀ Q))ᶜ :=
      (isClosed_tsupport _).isOpen_compl
    filter_upwards [hopen.mem_nhds hx_notin] with y hy
    have hy_notin : y ∉ Function.support (transportCoeffManifold
        (I := I) (M := M) r s β α P₀ Q) := fun h => hy (subset_tsupport _ h)
    by_contra hne
    exact hy_notin hne

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma continuous_transportCoeffManifold
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s) :
    Continuous (transportCoeffManifold (I := I) (M := M) r s β α P₀ Q) :=
  (contMDiff_transportCoeffManifold (I := I) (M := M) r s β α P₀ Q).continuous

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem exists_bound_transportCoeffManifold
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x, |transportCoeffManifold (I := I) (M := M) r s β α P₀ Q x| ≤ C := by
  obtain ⟨C, hC⟩ :=
    (hasCompactSupport_transportCoeffManifold (I := I) (M := M) r s β α P₀
      Q).exists_bound_of_continuous
      (continuous_transportCoeffManifold (I := I) (M := M) r s β α P₀ Q)
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  have hx := hC x
  rw [Real.norm_eq_abs] at hx
  exact hx.trans (le_max_left _ _)

private def transportCoeffPushed
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s) : EuclN → ℝ :=
  chartPushedRaw (I := I) (M := M) α
    (transportCoeffManifold (I := I) (M := M) r s β α P₀ Q)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma exists_bound_transportCoeffPushed
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ y, |transportCoeffPushed (I := I) (M := M) r s β α P₀ Q y| ≤ C := by
  obtain ⟨C, hC_nn, hC⟩ :=
    exists_bound_transportCoeffManifold (I := I) (M := M) r s β α P₀ Q
  refine ⟨C, hC_nn, fun y => ?_⟩
  unfold transportCoeffPushed
  by_cases hy : y ∈ chartTargetEuclid (I := I) (M := M) α
  · rw [chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy]
    exact hC _
  · rw [chartPushedRaw_apply_of_notMem (I := I) (M := M) α _ hy, abs_zero]
    exact hC_nn

private structure TransportDiffeoData
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s) where
  Ωαβ : Set EuclN
  Ωβα : Set EuclN
  hΩαβ_open : IsOpen Ωαβ
  hΩαβ_subset_target : Ωαβ ⊆ chartTargetEuclid (I := I) (M := M) α
  hΩβα_subset_target : Ωβα ⊆ chartTargetEuclid (I := I) (M := M) β
  Φ : SmoothDiffeoBoundedAtOrder (Module.finrank ℝ E) Ωαβ Ωβα 0
  hΦ_eq : ∀ y ∈ Ωαβ, Φ.toFun y = chartTransitionEuclid (I := I) (M := M) α β y
  hsupp_subset : ∀ y, transportCoeffPushed (I := I) (M := M) r s β α P₀ Q y ≠ 0 →
    y ∈ Ωαβ

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma exists_transportDiffeoData
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s) :
    Nonempty (TransportDiffeoData (I := I) (M := M) r s β α P₀ Q) := by
  classical
  obtain ⟨Ωαβ, Ωβα, hΩαβ_open, _hΩβα_open, hΩαβ_subset_target,
    hΩβα_subset_target, _hΩαβ_overlap, _hΩβα_overlap, h_image_subset, Φ,
    hΦ_eq, _hΦ_inv_eq⟩ :=
    chartTransition_smoothDiffeoBoundedAtOrder_strict (I := I) (M := M)
      α β
      (transportSupportSet_isCompact (I := I) (M := M) α β)
      (transportSupportSet_subset_sourceα (I := I) (M := M) α β)
      (transportSupportSet_subset_sourceβ (I := I) (M := M) α β)
      0
  refine ⟨{
    Ωαβ := Ωαβ
    Ωβα := Ωβα
    hΩαβ_open := hΩαβ_open
    hΩαβ_subset_target := hΩαβ_subset_target
    hΩβα_subset_target := hΩβα_subset_target
    Φ := Φ
    hΦ_eq := hΦ_eq
    hsupp_subset := ?_ }⟩
  intro y hy
  by_cases hy_target : y ∈ chartTargetEuclid (I := I) (M := M) α
  · set z : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hz_def
    have hsymm_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
      rw [chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy_target
      exact hy_target
    have hcoeff_ne : transportCoeffManifold (I := I) (M := M) r s β α P₀ Q z ≠ 0 := by
      intro h0
      apply hy
      unfold transportCoeffPushed
      rw [chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy_target, ← hz_def, h0]
    have hz_support : z ∈ transportSupportSet (I := I) (M := M) α β :=
      tsupport_transportCoeffManifold_subset (I := I) (M := M) r s β α P₀ Q
        (subset_tsupport _ (Function.mem_support.mpr hcoeff_ne))
    have hy_eq_image : (toEuclidean (E := E)) (extChartAt I α z) = y := by
      rw [hz_def, (extChartAt I α).right_inv hsymm_target]
      exact (toEuclidean (E := E)).apply_symm_apply y
    have hy_in_image :
        y ∈ ((toEuclidean : E ≃L[ℝ] _) ∘ extChartAt I α) ''
          (transportSupportSet (I := I) (M := M) α β) :=
      ⟨z, hz_support, hy_eq_image⟩
    exact h_image_subset hy_in_image
  · exact absurd
      (by unfold transportCoeffPushed
          exact chartPushedRaw_apply_of_notMem (I := I) (M := M) α _ hy_target) hy

private def transportFun
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s)
    (f : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ :=
  fun y => transportCoeffPushed (I := I) (M := M) r s β α P₀ Q y *
    (f : EuclN → ℝ) (chartTransitionEuclid (I := I) (M := M) α β y)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma transportFun_eq_comp_Φ
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s)
    (D : TransportDiffeoData (I := I) (M := M) r s β α P₀ Q)
    (f : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
    transportFun (I := I) (M := M) r s β α P₀ Q f =
      fun y => transportCoeffPushed (I := I) (M := M) r s β α P₀ Q y *
        (f : EuclN → ℝ) (D.Φ.toFun y) := by
  funext y
  unfold transportFun
  by_cases hy : transportCoeffPushed (I := I) (M := M) r s β α P₀ Q y = 0
  · rw [hy, zero_mul, zero_mul]
  · rw [D.hΦ_eq y (D.hsupp_subset y hy)]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma transportFun_eq_zero_off_Ωαβ
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s)
    (D : TransportDiffeoData (I := I) (M := M) r s β α P₀ Q)
    (f : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) {y : EuclN}
    (hy : y ∉ D.Ωαβ) :
    transportFun (I := I) (M := M) r s β α P₀ Q f y = 0 := by
  unfold transportFun
  have hcoeff : transportCoeffPushed (I := I) (M := M) r s β α P₀ Q y = 0 := by
    by_contra hne
    exact hy (D.hsupp_subset y hne)
  rw [hcoeff, zero_mul]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma transportFun_eq_indicator
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s)
    (D : TransportDiffeoData (I := I) (M := M) r s β α P₀ Q)
    (f : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
    transportFun (I := I) (M := M) r s β α P₀ Q f =
      D.Ωαβ.indicator (fun y => transportCoeffPushed
        (I := I) (M := M) r s β α P₀ Q y * (f : EuclN → ℝ) (D.Φ.toFun y)) := by
  funext y
  by_cases hy : y ∈ D.Ωαβ
  · rw [Set.indicator_of_mem hy,
      transportFun_eq_comp_Φ (I := I) (M := M) r s β α P₀ Q D f]
  · rw [Set.indicator_of_notMem hy,
      transportFun_eq_zero_off_Ωαβ (I := I) (M := M) r s β α P₀ Q D f hy]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma chartLebesgueMeasure_restrict_Ωαβ
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s)
    (D : TransportDiffeoData (I := I) (M := M) r s β α P₀ Q) :
    (chartLebesgueMeasure (I := I) (M := M) α).restrict D.Ωαβ =
      (volume : Measure EuclN).restrict D.Ωαβ := by
  rw [chartLebesgueMeasure, Measure.restrict_restrict_of_subset D.hΩαβ_subset_target]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma Ωαβ_measurableSet
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s)
    (D : TransportDiffeoData (I := I) (M := M) r s β α P₀ Q) :
    MeasurableSet D.Ωαβ :=
  D.hΩαβ_open.measurableSet

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
private lemma aestronglyMeasurable_transportCoeffPushed
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s) :
    AEStronglyMeasurable
      (transportCoeffPushed (I := I) (M := M) r s β α P₀ Q)
      (chartLebesgueMeasure (I := I) (M := M) α) := by
  classical
  unfold transportCoeffPushed chartLebesgueMeasure
  refine ContinuousOn.aestronglyMeasurable ?_
    (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α).measurableSet
  have h_inner : ContinuousOn
      (fun y : EuclN => (transportCoeffManifold
        (I := I) (M := M) r s β α P₀ Q)
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
      (chartTargetEuclid (I := I) (M := M) α) := by
    refine (continuous_transportCoeffManifold
      (I := I) (M := M) r s β α P₀ Q).comp_continuousOn ?_
    refine (continuousOn_extChartAt_symm α).comp
      (toEuclidean (E := E)).symm.continuous.continuousOn ?_
    intro y hy
    rw [chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy
    exact hy
  refine h_inner.congr ?_
  intro y hy
  exact chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
private lemma aestronglyMeasurable_transportFun
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s)
    (D : TransportDiffeoData (I := I) (M := M) r s β α P₀ Q)
    (f : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
    AEStronglyMeasurable (transportFun (I := I) (M := M) r s β α P₀ Q f)
      (chartLebesgueMeasure (I := I) (M := M) α) := by
  classical
  rw [transportFun_eq_indicator (I := I) (M := M) r s β α P₀ Q D f]
  rw [aestronglyMeasurable_indicator_iff
    (Ωαβ_measurableSet (I := I) (M := M) r s β α P₀ Q D),
    chartLebesgueMeasure_restrict_Ωαβ (I := I) (M := M) r s β α P₀ Q D]
  have h_coeff : AEStronglyMeasurable
      (transportCoeffPushed (I := I) (M := M) r s β α P₀ Q)
      ((volume : Measure EuclN).restrict D.Ωαβ) := by
    have h := aestronglyMeasurable_transportCoeffPushed
      (I := I) (M := M) r s β α P₀ Q
    rw [← chartLebesgueMeasure_restrict_Ωαβ (I := I) (M := M) r s β α P₀ Q D]
    exact h.restrict
  have h_f_meas : AEStronglyMeasurable (f : EuclN → ℝ)
      ((volume : Measure EuclN).restrict D.Ωβα) :=
    (Lp.aestronglyMeasurable f).mono_measure
      (by rw [chartLebesgueMeasure]
          exact Measure.restrict_mono D.hΩβα_subset_target le_rfl)
  have h_comp : AEStronglyMeasurable (fun y => (f : EuclN → ℝ) (D.Φ.toFun y))
      ((volume : Measure EuclN).restrict D.Ωαβ) :=
    h_f_meas.comp_quasiMeasurePreserving D.Φ.toFun_quasiMeasurePreserving
  exact h_coeff.mul h_comp

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
private lemma exists_eLpNorm_transportFun_bound
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s)
    (D : TransportDiffeoData (I := I) (M := M) r s β α P₀ Q) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ f : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β),
        eLpNorm (transportFun (I := I) (M := M) r s β α P₀ Q f) 2
            (chartLebesgueMeasure (I := I) (M := M) α) ≤
          ENNReal.ofReal K * eLpNorm (f : EuclN → ℝ) 2
            (chartLebesgueMeasure (I := I) (M := M) β) := by
  classical
  obtain ⟨C, hC_nn, hC⟩ :=
    exists_bound_transportCoeffPushed (I := I) (M := M) r s β α P₀ Q
  set Kchg : ℝ := (1 / D.Φ.jacobianLowerBound) ^ (1 / (2 : ℝ≥0∞).toReal)
    with hKchg_def
  have hjLB_pos : 0 < D.Φ.jacobianLowerBound := D.Φ.jacobian_lower_bound_pos
  have hKchg_nn : 0 ≤ Kchg := by
    rw [hKchg_def]
    have h_inv_nn : (0 : ℝ) ≤ 1 / D.Φ.jacobianLowerBound := by positivity
    exact Real.rpow_nonneg h_inv_nn _
  refine ⟨C * Kchg, mul_nonneg hC_nn hKchg_nn, fun f => ?_⟩
  have h_pointwise : ∀ y, ‖transportFun (I := I) (M := M) r s β α P₀ Q f y‖ ≤
      ‖(C • D.Ωαβ.indicator (fun y => (f : EuclN → ℝ) (D.Φ.toFun y))) y‖ := by
    intro y
    rw [transportFun_eq_indicator (I := I) (M := M) r s β α P₀ Q D f]
    by_cases hy : y ∈ D.Ωαβ
    · rw [Set.indicator_of_mem hy, Pi.smul_apply, Set.indicator_of_mem hy,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, smul_eq_mul, abs_mul]
      refine mul_le_mul_of_nonneg_right ((hC _).trans ?_) (abs_nonneg _)
      exact le_abs_self C
    · rw [Set.indicator_of_notMem hy, norm_zero]
      positivity
  have h_step1 : eLpNorm (transportFun (I := I) (M := M) r s β α P₀ Q f) 2
      (chartLebesgueMeasure (I := I) (M := M) α) ≤
        ENNReal.ofReal C *
          eLpNorm (D.Ωαβ.indicator (fun y => (f : EuclN → ℝ) (D.Φ.toFun y))) 2
            (chartLebesgueMeasure (I := I) (M := M) α) := by
    have h_transport_meas : AEStronglyMeasurable
        (transportFun (I := I) (M := M) r s β α P₀ Q f)
        (chartLebesgueMeasure (I := I) (M := M) α) := by
      rw [transportFun_eq_indicator (I := I) (M := M) r s β α P₀ Q D f]
      rw [aestronglyMeasurable_indicator_iff
        (Ωαβ_measurableSet (I := I) (M := M) r s β α P₀ Q D),
        chartLebesgueMeasure_restrict_Ωαβ (I := I) (M := M) r s β α P₀ Q D]
      have h_coeff : AEStronglyMeasurable
          (transportCoeffPushed (I := I) (M := M) r s β α P₀ Q)
          ((volume : Measure EuclN).restrict D.Ωαβ) := by
        have h := aestronglyMeasurable_transportCoeffPushed
          (I := I) (M := M) r s β α P₀ Q
        rw [← chartLebesgueMeasure_restrict_Ωαβ
          (I := I) (M := M) r s β α P₀ Q D]
        exact h.restrict
      have h_f_meas : AEStronglyMeasurable (f : EuclN → ℝ)
          ((volume : Measure EuclN).restrict D.Ωβα) :=
        (Lp.aestronglyMeasurable f).mono_measure
          (by rw [chartLebesgueMeasure]
              exact Measure.restrict_mono D.hΩβα_subset_target le_rfl)
      have h_comp : AEStronglyMeasurable
          (fun y => (f : EuclN → ℝ) (D.Φ.toFun y))
          ((volume : Measure EuclN).restrict D.Ωαβ) :=
        h_f_meas.comp_quasiMeasurePreserving D.Φ.toFun_quasiMeasurePreserving
      exact h_coeff.mul h_comp
    refine (eLpNorm_mono_ae
      h_transport_meas
      (Filter.Eventually.of_forall h_pointwise)).trans ?_
    refine (eLpNorm_const_smul_le).trans ?_
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hC_nn]
  have h_indic : eLpNorm
      (D.Ωαβ.indicator (fun y => (f : EuclN → ℝ) (D.Φ.toFun y))) 2
        (chartLebesgueMeasure (I := I) (M := M) α) =
      eLpNorm (fun y => (f : EuclN → ℝ) (D.Φ.toFun y)) 2
        ((volume : Measure EuclN).restrict D.Ωαβ) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict
      (Ωαβ_measurableSet (I := I) (M := M) r s β α P₀ Q D).nullMeasurableSet,
      chartLebesgueMeasure_restrict_Ωαβ (I := I) (M := M) r s β α P₀ Q D]
  have h_chg : eLpNorm (fun y => (f : EuclN → ℝ) (D.Φ.toFun y)) 2
      ((volume : Measure EuclN).restrict D.Ωαβ) ≤
        ENNReal.ofReal Kchg *
          eLpNorm (f : EuclN → ℝ) 2 ((volume : Measure EuclN).restrict D.Ωβα) := by
    rw [hKchg_def]
    exact D.Φ.eLpNorm_comp_toFun_le_const (by norm_num) (by norm_num)
      D.hΩαβ_open (f : EuclN → ℝ)
  have h_mono : eLpNorm (f : EuclN → ℝ) 2
      ((volume : Measure EuclN).restrict D.Ωβα) ≤
        eLpNorm (f : EuclN → ℝ) 2 (chartLebesgueMeasure (I := I) (M := M) β) := by
    have h_le : (volume : Measure EuclN).restrict D.Ωβα ≤
        chartLebesgueMeasure (I := I) (M := M) β :=
      Measure.restrict_mono D.hΩβα_subset_target le_rfl
    exact eLpNorm_mono_measure _ h_le
  calc eLpNorm (transportFun (I := I) (M := M) r s β α P₀ Q f) 2
        (chartLebesgueMeasure (I := I) (M := M) α)
      ≤ ENNReal.ofReal C *
          eLpNorm (D.Ωαβ.indicator (fun y => (f : EuclN → ℝ) (D.Φ.toFun y))) 2
            (chartLebesgueMeasure (I := I) (M := M) α) := h_step1
    _ = ENNReal.ofReal C * eLpNorm (fun y => (f : EuclN → ℝ) (D.Φ.toFun y)) 2
            ((volume : Measure EuclN).restrict D.Ωαβ) := by rw [h_indic]
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal Kchg *
            eLpNorm (f : EuclN → ℝ) 2
              ((volume : Measure EuclN).restrict D.Ωβα)) :=
          mul_le_mul_of_nonneg_left h_chg (zero_le)
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal Kchg *
            eLpNorm (f : EuclN → ℝ) 2 (chartLebesgueMeasure (I := I) (M := M) β)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h_mono (zero_le)) (zero_le)
    _ = ENNReal.ofReal (C * Kchg) *
            eLpNorm (f : EuclN → ℝ) 2 (chartLebesgueMeasure (I := I) (M := M) β) := by
          rw [ENNReal.ofReal_mul hC_nn, mul_assoc]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
private lemma memLp_transportFun
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s)
    (D : TransportDiffeoData (I := I) (M := M) r s β α P₀ Q)
    (f : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
    MemLp (transportFun (I := I) (M := M) r s β α P₀ Q f) 2
      (chartLebesgueMeasure (I := I) (M := M) α) := by
  rw [memLp_iff]
  obtain ⟨K, hK_nn, hK⟩ :=
    exists_eLpNorm_transportFun_bound (I := I) (M := M) r s β α P₀ Q D
  refine lt_of_le_of_lt (hK f) ?_
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  exact Lp.memLp f

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma transportFun_aux_ae_eq
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s)
    (D : TransportDiffeoData (I := I) (M := M) r s β α P₀ Q)
    {u₁ u₂ : EuclN → ℝ}
    (huv : u₁ =ᵐ[chartLebesgueMeasure (I := I) (M := M) β] u₂) :
    (fun y => transportCoeffPushed (I := I) (M := M) r s β α P₀ Q y *
        u₁ (chartTransitionEuclid (I := I) (M := M) α β y)) =ᵐ[
        chartLebesgueMeasure (I := I) (M := M) α]
      fun y => transportCoeffPushed (I := I) (M := M) r s β α P₀ Q y *
        u₂ (chartTransitionEuclid (I := I) (M := M) α β y) := by
  classical
  set Ωαβ := D.Ωαβ with hΩαβ_def
  have hΩαβ_meas : MeasurableSet Ωαβ :=
    Ωαβ_measurableSet (I := I) (M := M) r s β α P₀ Q D
  have huv_Ωβα : u₁ =ᵐ[(volume : Measure EuclN).restrict D.Ωβα] u₂ :=
    huv.filter_mono
      (ae_mono (Measure.restrict_mono D.hΩβα_subset_target le_rfl))
  have h_comp_Ωαβ : (fun y => u₁ (D.Φ.toFun y)) =ᵐ[
      (volume : Measure EuclN).restrict Ωαβ]
        fun y => u₂ (D.Φ.toFun y) :=
    MeasureTheory.QuasiMeasurePreserving.ae_eq_comp D.Φ.toFun_quasiMeasurePreserving huv_Ωβα
  have h_meas_eq : (chartLebesgueMeasure (I := I) (M := M) α).restrict Ωαβ =
      (volume : Measure EuclN).restrict Ωαβ :=
    chartLebesgueMeasure_restrict_Ωαβ (I := I) (M := M) r s β α P₀ Q D
  have h_restrict : (fun y => transportCoeffPushed
      (I := I) (M := M) r s β α P₀ Q y *
        u₁ (chartTransitionEuclid (I := I) (M := M) α β y)) =ᵐ[
      (chartLebesgueMeasure (I := I) (M := M) α).restrict Ωαβ]
        fun y => transportCoeffPushed (I := I) (M := M) r s β α P₀ Q y *
          u₂ (chartTransitionEuclid (I := I) (M := M) α β y) := by
    rw [h_meas_eq]
    have h_self : ∀ᵐ y ∂((volume : Measure EuclN).restrict Ωαβ), y ∈ Ωαβ :=
      self_mem_ae_restrict hΩαβ_meas
    filter_upwards [h_comp_Ωαβ, h_self] with y hy_eq hy_mem
    have hΦ : chartTransitionEuclid (I := I) (M := M) α β y = D.Φ.toFun y :=
      (D.hΦ_eq y hy_mem).symm
    rw [hΦ, hy_eq]
  refine ae_eq_of_ae_eq_restrict_of_eqOn_compl hΩαβ_meas h_restrict ?_
  intro y hy
  have hcoeff : transportCoeffPushed (I := I) (M := M) r s β α P₀ Q y = 0 := by
    by_contra hne
    exact hy (D.hsupp_subset y hne)
  rw [hcoeff, zero_mul, zero_mul]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma transportFun_ae_eq_of_coeFn_ae_eq
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s)
    (D : TransportDiffeoData (I := I) (M := M) r s β α P₀ Q)
    {f₁ f₂ : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)}
    (h : (f₁ : EuclN → ℝ) =ᵐ[chartLebesgueMeasure (I := I) (M := M) β]
      (f₂ : EuclN → ℝ)) :
    transportFun (I := I) (M := M) r s β α P₀ Q f₁ =ᵐ[
        chartLebesgueMeasure (I := I) (M := M) α]
      transportFun (I := I) (M := M) r s β α P₀ Q f₂ :=
  transportFun_aux_ae_eq (I := I) (M := M) r s β α P₀ Q D h

private def transportLp
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s)
    (D : TransportDiffeoData (I := I) (M := M) r s β α P₀ Q)
    (f : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) :=
  (memLp_transportFun (I := I) (M := M) r s β α P₀ Q D f).toLp _

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
private lemma transportLp_coeFn
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s)
    (D : TransportDiffeoData (I := I) (M := M) r s β α P₀ Q)
    (f : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
    ((transportLp (I := I) (M := M) r s β α P₀ Q D f :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) =ᵐ[
        chartLebesgueMeasure (I := I) (M := M) α]
      transportFun (I := I) (M := M) r s β α P₀ Q f := by
  unfold transportLp
  exact MemLp.coeFn_toLp _

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
private lemma transportLp_add
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s)
    (D : TransportDiffeoData (I := I) (M := M) r s β α P₀ Q)
    (f₁ f₂ : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
    transportLp (I := I) (M := M) r s β α P₀ Q D (f₁ + f₂) =
      transportLp (I := I) (M := M) r s β α P₀ Q D f₁ +
        transportLp (I := I) (M := M) r s β α P₀ Q D f₂ := by
  classical
  apply Lp.ext
  refine (transportLp_coeFn (I := I) (M := M) r s β α P₀ Q D (f₁ + f₂)).trans ?_
  have h_sum : transportFun (I := I) (M := M) r s β α P₀ Q (f₁ + f₂) =ᵐ[
      chartLebesgueMeasure (I := I) (M := M) α]
        fun y => transportCoeffPushed (I := I) (M := M) r s β α P₀ Q y *
          (((f₁ : EuclN → ℝ) + (f₂ : EuclN → ℝ))
            (chartTransitionEuclid (I := I) (M := M) α β y)) :=
    transportFun_aux_ae_eq (I := I) (M := M) r s β α P₀ Q D
      (Lp.coeFn_add f₁ f₂)
  refine h_sum.trans ?_
  have h_split : (fun y => transportCoeffPushed
      (I := I) (M := M) r s β α P₀ Q y *
        (((f₁ : EuclN → ℝ) + (f₂ : EuclN → ℝ))
          (chartTransitionEuclid (I := I) (M := M) α β y))) =
      fun y => transportFun (I := I) (M := M) r s β α P₀ Q f₁ y +
        transportFun (I := I) (M := M) r s β α P₀ Q f₂ y := by
    funext y
    unfold transportFun
    simp only [Pi.add_apply]
    ring
  rw [h_split]
  refine (Filter.EventuallyEq.add
    (transportLp_coeFn (I := I) (M := M) r s β α P₀ Q D f₁)
    (transportLp_coeFn (I := I) (M := M) r s β α P₀ Q D f₂)).symm.trans
    (Lp.coeFn_add _ _).symm

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
private lemma transportLp_smul
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s)
    (D : TransportDiffeoData (I := I) (M := M) r s β α P₀ Q)
    (c : ℝ) (f : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
    transportLp (I := I) (M := M) r s β α P₀ Q D (c • f) =
      c • transportLp (I := I) (M := M) r s β α P₀ Q D f := by
  classical
  apply Lp.ext
  refine (transportLp_coeFn (I := I) (M := M) r s β α P₀ Q D (c • f)).trans ?_
  have h_smul : transportFun (I := I) (M := M) r s β α P₀ Q (c • f) =ᵐ[
      chartLebesgueMeasure (I := I) (M := M) α]
        fun y => transportCoeffPushed (I := I) (M := M) r s β α P₀ Q y *
          ((c • (f : EuclN → ℝ))
            (chartTransitionEuclid (I := I) (M := M) α β y)) :=
    transportFun_aux_ae_eq (I := I) (M := M) r s β α P₀ Q D
      (Lp.coeFn_smul c f)
  refine h_smul.trans ?_
  have h_eq : (fun y => transportCoeffPushed
      (I := I) (M := M) r s β α P₀ Q y *
        ((c • (f : EuclN → ℝ))
          (chartTransitionEuclid (I := I) (M := M) α β y))) =
      fun y => c • transportFun (I := I) (M := M) r s β α P₀ Q f y := by
    funext y
    unfold transportFun
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [h_eq]
  refine ((transportLp_coeFn (I := I) (M := M) r s β α P₀ Q D f).const_smul
    c).symm.trans (Lp.coeFn_smul c _).symm

private def transportLpLin
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s)
    (D : TransportDiffeoData (I := I) (M := M) r s β α P₀ Q) :
    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β) →ₗ[ℝ]
      Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) where
  toFun f := transportLp (I := I) (M := M) r s β α P₀ Q D f
  map_add' f₁ f₂ := transportLp_add (I := I) (M := M) r s β α P₀ Q D f₁ f₂
  map_smul' c f := transportLp_smul (I := I) (M := M) r s β α P₀ Q D c f

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
@[simp] private lemma transportLpLin_apply
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s)
    (D : TransportDiffeoData (I := I) (M := M) r s β α P₀ Q)
    (f : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
    transportLpLin (I := I) (M := M) r s β α P₀ Q D f =
      transportLp (I := I) (M := M) r s β α P₀ Q D f := rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
private lemma transportLpLin_norm_le
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s)
    (D : TransportDiffeoData (I := I) (M := M) r s β α P₀ Q) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ f : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β),
        ‖transportLpLin (I := I) (M := M) r s β α P₀ Q D f‖ ≤ K * ‖f‖ := by
  classical
  obtain ⟨K, hK_nn, hK⟩ :=
    exists_eLpNorm_transportFun_bound (I := I) (M := M) r s β α P₀ Q D
  refine ⟨K, hK_nn, fun f => ?_⟩
  have h_norm_eq : ‖transportLpLin (I := I) (M := M) r s β α P₀ Q D f‖ =
      (eLpNorm (transportFun (I := I) (M := M) r s β α P₀ Q f) 2
        (chartLebesgueMeasure (I := I) (M := M) α)).toReal := by
    rw [transportLpLin_apply]
    unfold transportLp
    exact MeasureTheory.Lp.norm_toLp _ _
  rw [h_norm_eq]
  have h_f_norm : ‖f‖ = (eLpNorm (f : EuclN → ℝ) 2
      (chartLebesgueMeasure (I := I) (M := M) β)).toReal := by
    rw [Lp.norm_def]
  have h_rhs_ne_top :
      ENNReal.ofReal K *
        eLpNorm (f : EuclN → ℝ) 2 (chartLebesgueMeasure (I := I) (M := M) β) ≠
          (⊤ : ℝ≥0∞) :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp f)).ne
  have h_toReal_le :
      (eLpNorm (transportFun (I := I) (M := M) r s β α P₀ Q f) 2
        (chartLebesgueMeasure (I := I) (M := M) α)).toReal ≤
        (ENNReal.ofReal K *
          eLpNorm (f : EuclN → ℝ) 2
            (chartLebesgueMeasure (I := I) (M := M) β)).toReal :=
    ENNReal.toReal_mono h_rhs_ne_top (hK f)
  refine h_toReal_le.trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK_nn, h_f_norm]

private def transportDiffeoData
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s) :
    TransportDiffeoData (I := I) (M := M) r s β α P₀ Q :=
  (exists_transportDiffeoData (I := I) (M := M) r s β α P₀ Q).some

def chartTransitionTransportCLM
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s) :
    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β) →L[ℝ]
      Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) :=
  (transportLpLin (I := I) (M := M) r s β α P₀ Q
    (transportDiffeoData (I := I) (M := M) r s β α P₀ Q)).mkContinuous
    (transportLpLin_norm_le (I := I) (M := M) r s β α P₀ Q
      (transportDiffeoData (I := I) (M := M) r s β α P₀ Q)).choose
    (transportLpLin_norm_le (I := I) (M := M) r s β α P₀ Q
      (transportDiffeoData (I := I) (M := M) r s β α P₀ Q)).choose_spec.2

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
lemma chartTransitionTransportCLM_coeFn
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s)
    (f : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
    ((chartTransitionTransportCLM (I := I) (M := M) r s β α P₀ Q f :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) =ᵐ[
        chartLebesgueMeasure (I := I) (M := M) α]
      transportFun (I := I) (M := M) r s β α P₀ Q f := by
  have h_eq : chartTransitionTransportCLM (I := I) (M := M) r s β α P₀ Q f =
      transportLp (I := I) (M := M) r s β α P₀ Q
        (transportDiffeoData (I := I) (M := M) r s β α P₀ Q) f := by
    unfold chartTransitionTransportCLM
    rw [LinearMap.mkContinuous_apply, transportLpLin_apply]
  rw [h_eq]
  exact transportLp_coeFn (I := I) (M := M) r s β α P₀ Q
    (transportDiffeoData (I := I) (M := M) r s β α P₀ Q) f

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartTransitionTransportCLM_coeFn_aeEq
    (r s : ℕ) (β α : M)
    (P₀ Q : TensorCompIdx (E := E) r s)
    (f : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
    ((chartTransitionTransportCLM (I := I) (M := M) r s β α P₀ Q f :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) =ᵐ[
        chartLebesgueMeasure (I := I) (M := M) α]
      (fun y => chartPushedRaw (I := I) (M := M) α
          (transportCoeffManifold (I := I) (M := M) r s β α P₀ Q) y *
        (f : EuclN → ℝ) (chartTransitionEuclid (I := I) (M := M) α β y)) := by
  refine (chartTransitionTransportCLM_coeFn
    (I := I) (M := M) r s β α P₀ Q f).trans ?_
  refine Filter.EventuallyEq.of_eq ?_
  funext y
  rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma transportFun_tensorChartComponent_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (β α : M)
    (S : SmoothCcTensor g r s)
    (P₀ Q : TensorCompIdx (E := E) r s) :
    (fun y => transportCoeffPushed (I := I) (M := M) r s β α P₀ Q y *
        tensorChartComponent (I := I) (M := M) g r s S β Q.1 Q.2
          (chartTransitionEuclid (I := I) (M := M) α β y)) =
      chartPushedRaw (I := I) (M := M) α
        (fun x => transportCoeffManifold (I := I) (M := M) r s β α P₀ Q x *
          tensorChartComponentPou (I := I) (M := M) g r s S β Q.1 Q.2 x) := by
  classical
  funext y
  by_cases hy : y ∈ chartTargetEuclid (I := I) (M := M) α
  · set z : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hz_def
    have hsymm_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
      rw [chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy
      exact hy
    have h_rhs : chartPushedRaw (I := I) (M := M) α
        (fun x => transportCoeffManifold (I := I) (M := M) r s β α P₀ Q x *
          tensorChartComponentPou (I := I) (M := M) g r s S β Q.1 Q.2 x) y =
        transportCoeffManifold (I := I) (M := M) r s β α P₀ Q z *
          tensorChartComponentPou (I := I) (M := M) g r s S β Q.1 Q.2 z := by
      rw [chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy, ← hz_def]
    have h_coeff_push : transportCoeffPushed
        (I := I) (M := M) r s β α P₀ Q y =
          transportCoeffManifold (I := I) (M := M) r s β α P₀ Q z := by
      unfold transportCoeffPushed
      rw [chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy, ← hz_def]
    rw [h_rhs, h_coeff_push]
    by_cases hcoeff : transportCoeffManifold (I := I) (M := M) r s β α P₀ Q z = 0
    · rw [hcoeff, zero_mul, zero_mul]
    · have hz_support : z ∈ transportSupportSet (I := I) (M := M) α β :=
        tsupport_transportCoeffManifold_subset (I := I) (M := M) r s β α P₀ Q
          (subset_tsupport _ (Function.mem_support.mpr hcoeff))
      have hz_chartα : z ∈ (chartAt H α).source :=
        transportSupportSet_subset_sourceα (I := I) (M := M) α β hz_support
      have hz_chartβ : z ∈ (chartAt H β).source :=
        transportSupportSet_subset_sourceβ (I := I) (M := M) α β hz_support
      have hy_eq_image : (toEuclidean (E := E)) (extChartAt I α z) = y := by
        rw [hz_def, (extChartAt I α).right_inv hsymm_target]
        exact (toEuclidean (E := E)).apply_symm_apply y
      have hT_eq : chartTransitionEuclid (I := I) (M := M) α β y =
          (toEuclidean (E := E)) (extChartAt I β z) := by
        rw [← hy_eq_image]
        exact chartTransitionEuclid_eq_chartα_image (I := I) (M := M) α β hz_chartα
      rw [hT_eq, tensorChartComponent_def]
      have hz_extβ_source : z ∈ (extChartAt I β).source := by
        rw [extChartAt_source (I := I)]; exact hz_chartβ
      have h_imageβ_mem :
          (toEuclidean (E := E)) (extChartAt I β z) ∈
            chartTargetEuclid (I := I) (M := M) β := by
        refine ⟨extChartAt I β z, ?_, rfl⟩
        exact (extChartAt I β).map_source hz_extβ_source
      rw [chartPushedRaw_apply_of_mem (I := I) (M := M) β _ h_imageβ_mem]
      rw [(toEuclidean (E := E)).symm_apply_apply,
        (extChartAt I β).left_inv hz_extβ_source]
  · have h_lhs : transportCoeffPushed (I := I) (M := M) r s β α P₀ Q y = 0 := by
      unfold transportCoeffPushed
      exact chartPushedRaw_apply_of_notMem (I := I) (M := M) α _ hy
    rw [h_lhs, zero_mul,
      chartPushedRaw_apply_of_notMem (I := I) (M := M) α _ hy]

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartTransitionTransportCLM_coeFn_smooth
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (β α : M)
    (S : SmoothCcTensor g r s)
    (P₀ Q : TensorCompIdx (E := E) r s) :
    ((chartTransitionTransportCLM (I := I) (M := M) r s β α P₀ Q
        (tensorL2ChartComponent (I := I) (M := M) g r s
          (S : TensorL2 r s g) β Q) :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) =ᵐ[
        chartLebesgueMeasure (I := I) (M := M) α]
      chartPushedRaw (I := I) (M := M) α
        (fun x => transportCoeffManifold (I := I) (M := M) r s β α P₀ Q x *
          tensorChartComponentPou (I := I) (M := M) g r s S β Q.1 Q.2 x) := by
  classical
  refine (chartTransitionTransportCLM_coeFn (I := I) (M := M) r s β α P₀ Q
    (tensorL2ChartComponent (I := I) (M := M) g r s
      (S : TensorL2 r s g) β Q)).trans ?_
  have h_comp : transportFun (I := I) (M := M) r s β α P₀ Q
      (tensorL2ChartComponent (I := I) (M := M) g r s
        (S : TensorL2 r s g) β Q) =ᵐ[chartLebesgueMeasure (I := I) (M := M) α]
        fun y => transportCoeffPushed (I := I) (M := M) r s β α P₀ Q y *
          tensorChartComponent (I := I) (M := M) g r s S β Q.1 Q.2
            (chartTransitionEuclid (I := I) (M := M) α β y) :=
    transportFun_aux_ae_eq (I := I) (M := M) r s β α P₀ Q
      (transportDiffeoData (I := I) (M := M) r s β α P₀ Q)
      (tensorL2ChartComponent_smoothToTensorL2_coeFn
        (I := I) (M := M) g r s S β Q)
  refine h_comp.trans ?_
  rw [transportFun_tensorChartComponent_eq (I := I) (M := M) g r s β α S P₀ Q]

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/ChartTransition/ChartTransitionTransportCLM.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/ChartTransition/TensorChartTransitionTransport.lean ======
section

open DifferentialGeometry.Geometry.Curvature


noncomputable section


open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
lemma coeFn_finsetSum_chartL2
    (α : M) {ι : Type*} (s : Finset ι)
    (G : ι → Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
    (((∑ a ∈ s, G a) : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
        EuclN → ℝ)
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) α]
      fun y => ∑ a ∈ s, ((G a : EuclN → ℝ) y) := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero _ _ _
  | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      refine (Lp.coeFn_add (G a) (∑ b ∈ t, G b)).trans ?_
      filter_upwards [ih] with y hy
      rw [Pi.add_apply, hy, Finset.sum_insert ha]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma transportChartCenters_finite (α : M) :
    {β : M |
        (Function.support
            (fun x : M => ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
          tsupport
            ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) :
              M → ℝ)).Nonempty}.Finite := by
  classical
  have hlf : LocallyFinite
      (fun β : M =>
        Function.support
          (fun x : M => ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) :=
    (chartAtlasPOU I M).locallyFinite
  have hcompact : IsCompact
      (tsupport
        ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) : M → ℝ)) :=
    chartKernelCutoff_hasCompactSupport (I := I) (M := M) α
  exact hlf.finite_nonempty_inter_compact hcompact

def transportChartCenters (α : M) : Finset M :=
  (transportChartCenters_finite (I := I) (M := M) α).toFinset

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma mem_transportChartCenters (α β : M) :
    β ∈ transportChartCenters (I := I) (M := M) α ↔
      (Function.support
          (fun x : M => ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
        tsupport
          ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) :
            M → ℝ)).Nonempty := by
  unfold transportChartCenters
  rw [Set.Finite.mem_toFinset]
  rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma mem_transportChartCenters_of_pou_cutoff_ne
    (α β : M) {x : M}
    (hβ : ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x ≠ 0)
    (hα : ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x ≠ 0) :
    β ∈ transportChartCenters (I := I) (M := M) α := by
  rw [mem_transportChartCenters]
  exact ⟨x, hβ, subset_tsupport _ hα⟩

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma sum_chartAtlasPOU_transportChartCenters_eq_one
    (α : M) {x : M}
    (hα : ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x ≠ 0) :
    ∑ β ∈ transportChartCenters (I := I) (M := M) α,
        ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x = 1 := by
  classical
  have hsubset :
      (chartAtlasPOU I M).finsupport x ⊆
        transportChartCenters (I := I) (M := M) α := by
    intro β hβ
    rw [SmoothPartitionOfUnity.mem_finsupport] at hβ
    exact mem_transportChartCenters_of_pou_cutoff_ne
      (I := I) (M := M) α β hβ hα
  exact (chartAtlasPOU I M).sum_finsupport' x (Set.mem_univ x) hsubset

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma pou_smul_raw_eq_transition_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (β α : M)
    (P₀ : TensorCompIdx (E := E) r s) {x : M}
    (hx_α : x ∈ (chartAt H α).source) :
    ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
        tensorChartComponentRaw (I := I) (M := M) g r s S α P₀.1 P₀.2 x =
      ∑ Q : TensorCompIdx (E := E) r s,
        ((chartKernelCutoff (I := I) (M := M) β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
          transitionCoeff (E := E) (I := I) (M := M) r s β α P₀ Q x *
            tensorChartComponentPou (I := I) (M := M) g r s S β Q.1 Q.2 x := by
  classical
  by_cases hβ : ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x = 0
  · rw [hβ, zero_mul]
    refine (Finset.sum_eq_zero (fun Q _ => ?_)).symm
    unfold tensorChartComponentPou
    rw [hβ]
    ring
  · have hx_support : x ∈
        tsupport
          (fun y : M => ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) y) :=
      subset_tsupport _ hβ
    have hx_β : x ∈ (chartAt H β).source :=
      chartAtlasPOU_isSubordinate I M β hx_support
    have hχβ : ((chartKernelCutoff (I := I) (M := M) β : C^∞⟮I, M; ℝ⟯) :
        M → ℝ) x = 1 :=
      chartKernelCutoff_eqOn_one (I := I) (M := M) β hx_support
    have hdecomp :=
      tensorChartComponentRaw_eq_transitionCoeff_sum
        (E := E) (I := I) (M := M) g r s S β α P₀ ⟨hx_β, hx_α⟩
    rw [hdecomp, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun Q _ => ?_)
    unfold tensorChartComponentPou
    rw [hχβ]
    ring

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma cutoffComponentScalar_eq_pou_transport_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (P₀ : TensorCompIdx (E := E) r s) (x : M) :
    cutoffComponentScalar (I := I) (M := M) g r s S α P₀.1 P₀.2 x =
      ∑ β ∈ transportChartCenters (I := I) (M := M) α,
        ∑ Q : TensorCompIdx (E := E) r s,
          transportCoeffManifold (I := I) (M := M) r s β α P₀ Q x *
            tensorChartComponentPou (I := I) (M := M) g r s S β Q.1 Q.2 x := by
  classical
  unfold cutoffComponentScalar
  set χα : ℝ := ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) :
    M → ℝ) x with hχα_def
  by_cases hχα : χα = 0
  · rw [hχα, zero_mul]
    refine (Finset.sum_eq_zero (fun β _ => Finset.sum_eq_zero (fun Q _ => ?_))).symm
    rw [transportCoeffManifold_apply]
    rw [show ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x
          = χα from rfl, hχα]
    ring
  · have hx_support : x ∈
        tsupport
          ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) : M → ℝ) :=
      subset_tsupport _ hχα
    have hx_α : x ∈ (chartAt H α).source :=
      chartKernelCutoff_tsupport_subset_source (I := I) (M := M) α hx_support
    have h_rhs :
        (∑ β ∈ transportChartCenters (I := I) (M := M) α,
          ∑ Q : TensorCompIdx (E := E) r s,
            transportCoeffManifold (I := I) (M := M) r s β α P₀ Q x *
              tensorChartComponentPou (I := I) (M := M) g r s S β Q.1 Q.2 x) =
        χα *
          ∑ β ∈ transportChartCenters (I := I) (M := M) α,
            ∑ Q : TensorCompIdx (E := E) r s,
              ((chartKernelCutoff (I := I) (M := M) β : C^∞⟮I, M; ℝ⟯) :
                  M → ℝ) x *
                transitionCoeff (E := E) (I := I) (M := M) r s β α P₀ Q x *
                tensorChartComponentPou (I := I) (M := M) g r s S β Q.1 Q.2 x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun β _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun Q _ => ?_)
      rw [transportCoeffManifold_apply,
        show ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x
          = χα from rfl]
      ring
    rw [h_rhs]
    have h_inner :
        (∑ β ∈ transportChartCenters (I := I) (M := M) α,
          ∑ Q : TensorCompIdx (E := E) r s,
            ((chartKernelCutoff (I := I) (M := M) β : C^∞⟮I, M; ℝ⟯) :
                M → ℝ) x *
              transitionCoeff (E := E) (I := I) (M := M) r s β α P₀ Q x *
              tensorChartComponentPou (I := I) (M := M) g r s S β Q.1 Q.2 x) =
        ∑ β ∈ transportChartCenters (I := I) (M := M) α,
          ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
            tensorChartComponentRaw (I := I) (M := M) g r s S α P₀.1 P₀.2 x := by
      refine Finset.sum_congr rfl (fun β _ => ?_)
      exact (pou_smul_raw_eq_transition_sum
        (I := I) (M := M) g r s S β α P₀ hx_α).symm
    rw [h_inner, ← Finset.sum_mul,
      sum_chartAtlasPOU_transportChartCenters_eq_one (I := I) (M := M) α hχα,
      one_mul]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
lemma chartPushedRaw_finsetSum
    (α : M) {ι : Type*} (s : Finset ι) (F : ι → M → ℝ) (y : EuclN) :
    chartPushedRaw I α (fun x : M => ∑ a ∈ s, F a x) y =
      ∑ a ∈ s, chartPushedRaw I α (F a) y := by
  classical
  by_cases hy : y ∈ chartTargetEuclid (I := I) (M := M) α
  · rw [chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy]
  · rw [chartPushedRaw_apply_of_notMem (I := I) (M := M) α _ hy]
    refine (Finset.sum_eq_zero (fun a _ => ?_)).symm
    rw [chartPushedRaw_apply_of_notMem (I := I) (M := M) α _ hy]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma cutoffComponentEuclid_eq_pou_transport_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (P₀ : TensorCompIdx (E := E) r s) (y : EuclN) :
    cutoffComponentEuclid (I := I) (M := M) g r s S α P₀.1 P₀.2 y =
      ∑ β ∈ transportChartCenters (I := I) (M := M) α,
        ∑ Q : TensorCompIdx (E := E) r s,
          chartPushedRaw I α
            (fun x : M =>
              transportCoeffManifold (I := I) (M := M) r s β α P₀ Q x *
                tensorChartComponentPou (I := I) (M := M) g r s S β Q.1 Q.2 x)
            y := by
  classical
  rw [cutoffComponentEuclid_eq_chartPushedRaw (I := I) (M := M) g r s S α
    P₀.1 P₀.2]
  have h_scalar :
      cutoffComponentScalar (I := I) (M := M) g r s S α P₀.1 P₀.2 =
        fun x : M =>
          ∑ β ∈ transportChartCenters (I := I) (M := M) α,
            ∑ Q : TensorCompIdx (E := E) r s,
              transportCoeffManifold (I := I) (M := M) r s β α P₀ Q x *
                tensorChartComponentPou (I := I) (M := M) g r s S β Q.1 Q.2 x := by
    funext x
    exact cutoffComponentScalar_eq_pou_transport_sum
      (I := I) (M := M) g r s S α P₀ x
  rw [h_scalar]
  rw [chartPushedRaw_finsetSum (I := I) (M := M) α
    (transportChartCenters (I := I) (M := M) α)
    (fun β x => ∑ Q : TensorCompIdx (E := E) r s,
      transportCoeffManifold (I := I) (M := M) r s β α P₀ Q x *
        tensorChartComponentPou (I := I) (M := M) g r s S β Q.1 Q.2 x) y]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  exact chartPushedRaw_finsetSum (I := I) (M := M) α
    (Finset.univ : Finset (TensorCompIdx (E := E) r s))
    (fun Q x => transportCoeffManifold (I := I) (M := M) r s β α P₀ Q x *
      tensorChartComponentPou (I := I) (M := M) g r s S β Q.1 Q.2 x) y

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
lemma finsetSum_ae_eq
    (α : M) {ι : Type*} (s : Finset ι) {f h : ι → EuclN → ℝ}
    (hfh : ∀ a ∈ s,
      f a =ᵐ[chartLebesgueMeasure (I := I) (M := M) α] h a) :
    (fun y => ∑ a ∈ s, f a y) =ᵐ[chartLebesgueMeasure (I := I) (M := M) α]
      fun y => ∑ a ∈ s, h a y := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
      have hfh_a : f a =ᵐ[chartLebesgueMeasure (I := I) (M := M) α] h a :=
        hfh a (Finset.mem_insert_self a t)
      have hfh_t : ∀ b ∈ t,
          f b =ᵐ[chartLebesgueMeasure (I := I) (M := M) α] h b :=
        fun b hb => hfh b (Finset.mem_insert_of_mem hb)
      filter_upwards [hfh_a, ih hfh_t] with y hya hyt
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hya, hyt]

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma tensorL2ChartComponentCutoff_smooth_eq_transport_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (P₀ : TensorCompIdx (E := E) r s) :
    tensorL2ChartComponentCutoff (I := I) (M := M) g r s
        (S : TensorL2 r s g) α P₀ =
      ∑ β ∈ transportChartCenters (I := I) (M := M) α,
        ∑ Q : TensorCompIdx (E := E) r s,
          chartTransitionTransportCLM (I := I) (M := M) r s β α P₀ Q
            (tensorL2ChartComponent (I := I) (M := M) g r s
              (S : TensorL2 r s g) β Q) := by
  classical
  apply Lp.ext
  refine (tensorL2ChartComponentCutoff_smoothToTensorL2_coeFn
    (I := I) (M := M) g r s S α P₀).trans ?_
  have h_rhs_coeFn :
      ((∑ β ∈ transportChartCenters (I := I) (M := M) α,
          ∑ Q : TensorCompIdx (E := E) r s,
            chartTransitionTransportCLM (I := I) (M := M) r s β α P₀ Q
              (tensorL2ChartComponent (I := I) (M := M) g r s
                (S : TensorL2 r s g) β Q)) :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) =ᵐ[
          chartLebesgueMeasure (I := I) (M := M) α]
        fun y => ∑ β ∈ transportChartCenters (I := I) (M := M) α,
          ∑ Q : TensorCompIdx (E := E) r s,
            chartPushedRaw I α
              (fun x : M =>
                transportCoeffManifold (I := I) (M := M) r s β α P₀ Q x *
                  tensorChartComponentPou (I := I) (M := M) g r s S β Q.1 Q.2 x)
              y := by
    refine (coeFn_finsetSum_chartL2 (I := I) (M := M) α
      (transportChartCenters (I := I) (M := M) α)
      (fun β => ∑ Q : TensorCompIdx (E := E) r s,
        chartTransitionTransportCLM (I := I) (M := M) r s β α P₀ Q
          (tensorL2ChartComponent (I := I) (M := M) g r s
            (S : TensorL2 r s g) β Q))).trans ?_
    refine finsetSum_ae_eq (I := I) (M := M) α
      (transportChartCenters (I := I) (M := M) α) (fun β _ => ?_)
    refine (coeFn_finsetSum_chartL2 (I := I) (M := M) α
      (Finset.univ : Finset (TensorCompIdx (E := E) r s))
      (fun Q => chartTransitionTransportCLM (I := I) (M := M) r s β α P₀ Q
        (tensorL2ChartComponent (I := I) (M := M) g r s
          (S : TensorL2 r s g) β Q))).trans ?_
    refine finsetSum_ae_eq (I := I) (M := M) α
      (Finset.univ : Finset (TensorCompIdx (E := E) r s)) (fun Q _ => ?_)
    exact chartTransitionTransportCLM_coeFn_smooth
      (I := I) (M := M) g r s β α S P₀ Q
  have h_pointwise :
      cutoffComponentEuclid (I := I) (M := M) g r s S α P₀.1 P₀.2 =
        fun y => ∑ β ∈ transportChartCenters (I := I) (M := M) α,
          ∑ Q : TensorCompIdx (E := E) r s,
            chartPushedRaw I α
              (fun x : M =>
                transportCoeffManifold (I := I) (M := M) r s β α P₀ Q x *
                  tensorChartComponentPou (I := I) (M := M) g r s S β Q.1 Q.2 x)
              y := by
    funext y
    exact cutoffComponentEuclid_eq_pou_transport_sum
      (I := I) (M := M) g r s S α P₀ y
  rw [h_pointwise]
  exact h_rhs_coeFn.symm

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma continuous_transport_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : TensorCompIdx (E := E) r s) :
    Continuous (fun u : TensorL2 r s g =>
      ∑ β ∈ transportChartCenters (I := I) (M := M) α,
        ∑ Q : TensorCompIdx (E := E) r s,
          chartTransitionTransportCLM (I := I) (M := M) r s β α P₀ Q
            (tensorL2ChartComponent (I := I) (M := M) g r s u β Q)) := by
  classical
  refine continuous_finsetSum _ (fun β _ => ?_)
  refine continuous_finsetSum _ (fun Q _ => ?_)
  exact (chartTransitionTransportCLM (I := I) (M := M) r s β α P₀ Q).continuous.comp
    (continuous_tensorL2ChartComponent (I := I) (M := M) g r s β Q)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
theorem tensorL2ChartComponentCutoff_eq_pou_transport_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u : TensorL2 r s g) (α : M)
    (P₀ : TensorCompIdx (E := E) r s) :
    tensorL2ChartComponentCutoff (I := I) (M := M) g r s u α P₀ =
      ∑ β ∈ transportChartCenters (I := I) (M := M) α,
        ∑ Q : TensorCompIdx (E := E) r s,
          chartTransitionTransportCLM (I := I) (M := M) r s β α P₀ Q
            (tensorL2ChartComponent (I := I) (M := M) g r s u β Q) := by
  classical
  set lhs : TensorL2 r s g → Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) :=
    fun v => tensorL2ChartComponentCutoff (I := I) (M := M) g r s v α P₀
    with hlhs_def
  set rhs : TensorL2 r s g → Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) :=
    fun v => ∑ β ∈ transportChartCenters (I := I) (M := M) α,
      ∑ Q : TensorCompIdx (E := E) r s,
        chartTransitionTransportCLM (I := I) (M := M) r s β α P₀ Q
          (tensorL2ChartComponent (I := I) (M := M) g r s v β Q)
    with hrhs_def
  suffices h_eq : lhs = rhs by
    exact congrFun h_eq u
  have h_lhs_cont : Continuous lhs := by
    rw [hlhs_def]
    have h_fun : (fun v : TensorL2 r s g =>
        tensorL2ChartComponentCutoff (I := I) (M := M) g r s v α P₀) =
        (tensorL2ChartComponentCutoffCLM (I := I) (M := M) g r s α P₀) := by
      funext v
      rw [tensorL2ChartComponentCutoffCLM_apply]
    rw [h_fun]
    exact (tensorL2ChartComponentCutoffCLM (I := I) (M := M) g r s α P₀).continuous
  have h_rhs_cont : Continuous rhs := by
    rw [hrhs_def]
    exact continuous_transport_sum (I := I) (M := M) g r s α P₀
  have h_denseRange :
      DenseRange ((↑) : SmoothCcTensor g r s → TensorL2 r s g) :=
    UniformSpace.Completion.denseRange_coe
  refine h_denseRange.equalizer h_lhs_cont h_rhs_cont ?_
  funext S
  rw [Function.comp_apply, Function.comp_apply, hlhs_def, hrhs_def]
  exact tensorL2ChartComponentCutoff_smooth_eq_transport_sum
    (I := I) (M := M) g r s S α P₀

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
theorem tensorL2ChartComponentCutoff_ae_eq_pou_transport_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u : TensorL2 r s g) (α : M)
    (P₀ : TensorCompIdx (E := E) r s) :
    ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s u α P₀ :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ)
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) α]
      (fun y => ∑ β ∈ transportChartCenters (I := I) (M := M) α,
        ∑ Q : TensorCompIdx (E := E) r s,
          ((chartTransitionTransportCLM (I := I) (M := M) r s β α P₀ Q
              (tensorL2ChartComponent (I := I) (M := M) g r s u β Q) :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) := by
  classical
  rw [tensorL2ChartComponentCutoff_eq_pou_transport_sum
    (I := I) (M := M) g r s u α P₀]
  refine (coeFn_finsetSum_chartL2 (I := I) (M := M) α
    (transportChartCenters (I := I) (M := M) α)
    (fun β => ∑ Q : TensorCompIdx (E := E) r s,
      chartTransitionTransportCLM (I := I) (M := M) r s β α P₀ Q
        (tensorL2ChartComponent (I := I) (M := M) g r s u β Q))).trans ?_
  refine finsetSum_ae_eq (I := I) (M := M) α
    (transportChartCenters (I := I) (M := M) α) (fun β _ => ?_)
  exact coeFn_finsetSum_chartL2 (I := I) (M := M) α
    (Finset.univ : Finset (TensorCompIdx (E := E) r s))
    (fun Q => chartTransitionTransportCLM (I := I) (M := M) r s β α P₀ Q
      (tensorL2ChartComponent (I := I) (M := M) g r s u β Q))

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/EllipticBridge/ChartTransition/TensorChartTransitionTransport.lean ======
