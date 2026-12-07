-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Tensor/UniformChartBounds/FiberNorm/SummandBound.lean, DifferentialGeometry/Analysis/Spectral/Tensor/UniformChartBounds/FiberNorm/ChartBound.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.TensorInner.FiberNorm.Defs
import Submission.DG.Analysis.Spectral.Tensor.UniformChartBounds.Metric.GramUpperBound
import Submission.DG.Analysis.Spectral.Tensor.ChartTensor.Components.Defs
import Submission.DG.Tensor.Multilinear.Bundle.Fiber
import Submission.DG.Geometry.Metric.Coordinates.QuadraticBounds
import Submission.DG.Analysis.Spectral.Tensor.UniformChartBounds.Metric.InverseGramLowerBound

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/UniformChartBounds/FiberNorm/SummandBound.lean ======
section

open DifferentialGeometry.TensorMetric
  (fiberNormSqSummand)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature


noncomputable section


open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartGramMatrix_pou_uniform_entry_bound
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {b : M}, b ∈ tsupport (fun x : M =>
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ∀ i j : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b i j| ≤ C := by
  classical
  set Kα : Set M := tsupport (fun x : M =>
    ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) with hKα_def
  have hKα_compact : IsCompact Kα :=
    pouTsupport_isCompact (I := I) (M := M) α
  have hKα_sub_base :
      Kα ⊆ (trivializationAt E (TangentSpace I) α).baseSet :=
    pouTsupport_subset_baseSet (I := I) (M := M) α
  have hKα_sub_source : Kα ⊆ (chartAt H α).source := by
    have h_set_eq : ((trivializationAt E (TangentSpace I) α).baseSet : Set M)
        = (chartAt H α).source :=
      trivializationAt_baseSet_eq_chartAt_source (I := I) (M := M) α
    rw [← h_set_eq]
    exact hKα_sub_base
  have hchoice : ∀ ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
      ∃ K : ℝ, 0 < K ∧
        ∀ b ∈ Kα, |DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b ij.1 ij.2| ≤ K := by
    intro ij
    exact chartGramMatrix_entry_isBounded_on_compact (I := I) (M := M)
      g α ij.1 ij.2 hKα_compact hKα_sub_source
  choose K hK_pos hK_le using hchoice
  set V : Finset (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) :=
    Finset.univ with hV_def
  set C : ℝ := ∑ ij ∈ V, K ij with hC_def
  have hC_nonneg : 0 ≤ C := by
    refine Finset.sum_nonneg ?_
    intro ij _
    exact le_of_lt (hK_pos ij)
  refine ⟨C, hC_nonneg, ?_⟩
  intro b hb i j
  have hK_ij_le_C : K (i, j) ≤ C := by
    refine Finset.single_le_sum (s := V) (f := fun ij => K ij) ?_
      (Finset.mem_univ (i, j))
    intro ij _
    exact le_of_lt (hK_pos ij)
  have h_entry : |DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b i j| ≤ K (i, j) :=
    hK_le (i, j) b hb
  linarith

omit [NeZero (Module.finrank ℝ E)] in
private lemma trivAt_cLMA_chartBasisVecFiber
    (α : M) (i : Fin (Module.finrank ℝ E)) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ b
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i b)
      = (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i := by
  set T : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)) :=
    trivializationAt E (TangentSpace I) α with hT_def
  have hb' : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa [hT_def] using hb
  have heq : DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i b = T.symm b ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) := by
    calc
      _ = (trivializationAt E (TangentSpace I) α).symm b ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) :=
        Trivialization.symmL_apply _ hb' _
      _ = T.symm b ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) := by rw [hT_def]
  rw [heq]
  have hSymmL : T.symm b ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
      = T.symmL ℝ b ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) := by
    rw [Trivialization.symmL_apply T hb]
  rw [hSymmL, Trivialization.continuousLinearMapAt_symmL T (b := b) hb]

omit [NeZero (Module.finrank ℝ E)] in
private lemma omega_eIdx_eq_sum_gram_compCLM
    (g : SmoothRiemannianMetric I M) (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (r : ℕ) (Idx : Fin r → Fin (Module.finrank ℝ E)) :
    (show ContinuousMultilinearMap ℝ (fun _ : Fin r => TangentSpace I b) ℝ from
      ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap
        (fun k : Fin r =>
          g.inner b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Idx k) b)))) =
      ∑ Idx' : Fin r → Fin (Module.finrank ℝ E),
        (∏ k : Fin r, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b (Idx k) (Idx' k)) •
          ((dualCoordinateProductMultilinearMap (E := E) r Idx').compContinuousLinearMap
            (fun _ : Fin r =>
              (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ b)) := by
  classical
  set T : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)) :=
    trivializationAt E (TangentSpace I) α with hT_def
  set cLMA : TangentSpace I b →L[ℝ] E := T.continuousLinearMapAt ℝ b with hcLMA_def
  refine ContinuousMultilinearMap.ext (fun v => ?_)
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]
  have h_inner_expand : ∀ k : Fin r,
      g.inner b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Idx k) b) (v k) =
        ∑ l : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b (Idx k) l *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord l) (cLMA (v k)) := by
    intro k
    set c : Fin (Module.finrank ℝ E) → ℝ :=
      fun l => ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord l) (cLMA (v k)) with hc_def
    have h_v_expand : v k =
        ∑ l : Fin (Module.finrank ℝ E),
          c l • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b := by
      have h_round : T.symmL ℝ b (cLMA (v k)) = v k :=
        T.symmL_continuousLinearMapAt (R := ℝ) hb (v k)
      have h_basis_expand :
          cLMA (v k) =
            ∑ l : Fin (Module.finrank ℝ E),
              c l • DifferentialGeometry.Tensor.Coordinates.chartModelBasis E l := by
        have hsum := (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).sum_repr (cLMA (v k))
        conv_lhs => rw [← hsum]
        refine Finset.sum_congr rfl ?_
        intro l _
        have h_c_eq : c l = ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (cLMA (v k))) l := by
          change ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord l) (cLMA (v k)) =
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (cLMA (v k))) l
          rw [Module.Basis.coord_apply]
        rw [h_c_eq]
      have : T.symmL ℝ b (cLMA (v k)) =
          ∑ l : Fin (Module.finrank ℝ E),
            c l • T.symmL ℝ b (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E l) := by
        rw [h_basis_expand, map_sum]
        refine Finset.sum_congr rfl ?_
        intro l _
        rw [map_smul]
      have h_basis_vec : ∀ l : Fin (Module.finrank ℝ E),
          T.symmL ℝ b (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E l) = DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b := by
        intro l
        with_unfolding_all
          rfl
      rw [← h_round, this]
      refine Finset.sum_congr rfl ?_
      intro l _
      rw [h_basis_vec l]
    calc g.inner b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Idx k) b) (v k)
        = g.inner b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Idx k) b)
            (∑ l : Fin (Module.finrank ℝ E),
              c l • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b) := by
          rw [h_v_expand]
      _ = ∑ l : Fin (Module.finrank ℝ E),
            c l * g.inner b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Idx k) b)
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b) := by
          rw [map_sum]
          refine Finset.sum_congr rfl ?_
          intro l _
          rw [map_smul, smul_eq_mul]
      _ = ∑ l : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b (Idx k) l * c l := by
          refine Finset.sum_congr rfl ?_
          intro l _
          rw [show g.inner b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Idx k) b)
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l b) =
              DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b (Idx k) l from
            (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply g α b (Idx k) l).symm]
          ring
  trans (∏ k : Fin r,
        ∑ l : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b (Idx k) l *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord l) (cLMA (v k)))
  · exact Finset.prod_congr rfl (fun k _ => h_inner_expand k)
  rw [Finset.prod_univ_sum]
  rw [Fintype.piFinset_univ]
  refine Eq.trans ?_ (sum_apply Finset.univ
    (fun Idx' : Fin r → Fin (Module.finrank ℝ E) =>
      (∏ k, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b (Idx k) (Idx' k)) •
        (dualCoordinateProductMultilinearMap (E := E) r Idx').compContinuousLinearMap
          (fun _ : Fin r => cLMA)) v).symm
  refine Finset.sum_congr rfl ?_
  intro Idx' _
  change ∏ i, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b (Idx i) (Idx' i) *
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord (Idx' i)) (cLMA (v i)) =
    (∏ k, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b (Idx k) (Idx' k)) •
      ((dualCoordinateProductMultilinearMap (E := E) r Idx').compContinuousLinearMap
        (fun _ : Fin r => cLMA)) v
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    dualCovariantCMM_apply, smul_eq_mul]
  rw [← Finset.prod_mul_distrib]

omit [NeZero (Module.finrank ℝ E)] in
private lemma section_compCLM_eval_eq_tensorChartComponentRaw
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (Idx' : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    Tensor0SSpace.eval
      ((S.toSection b : Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b)
        ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) r b).symm
          ((dualCoordinateProductMultilinearMap (E := E) r Idx').compContinuousLinearMap
            (fun _ : Fin r =>
              (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ b))))
        (fun k : Fin s => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Jdx k) b) =
      tensorChartComponentRaw (I := I) (M := M) g r s S α Idx' Jdx b := by
  classical
  set T : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)) :=
    trivializationAt E (TangentSpace I) α with hT_def
  set eRS := trivializationAt (TensorRSModel r s ℝ E)
    (fun y : M => TensorRSSpace r s I y) α with heRS_def
  set er := trivializationAt (Tensor0SModel r ℝ E)
    (fun y : M => Tensor0SSpace r I y) α with her_def
  set es := trivializationAt (Tensor0SModel s ℝ E)
    (fun y : M => Tensor0SSpace s I y) α with hes_def
  have hb_r : b ∈ er.baseSet := hb
  have hb_s : b ∈ es.baseSet := hb
  have hb_RS : b ∈ eRS.baseSet := ⟨hb_r, hb_s⟩
  have hA :
      tensor0SSpaceFiberContinuousLinearEquiv (I := I) r b
        (er.symmL ℝ b (dualCoordinateProductMultilinearMap (E := E) r Idx')) =
      (dualCoordinateProductMultilinearMap (E := E) r Idx').compContinuousLinearMap
        (fun _ : Fin r => T.continuousLinearMapAt ℝ b) :=
    Bundle.continuousMultilinearMap.triv_symmL_eq_compContinuousLinearMap
      (𝕜 := ℝ) (F := E) (E := (TangentSpace I : M → Type _)) (s := r)
      α b hb_r (dualCoordinateProductMultilinearMap (E := E) r Idx')
  have hA' :
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) r b).symm
        ((dualCoordinateProductMultilinearMap (E := E) r Idx').compContinuousLinearMap
          (fun _ : Fin r => T.continuousLinearMapAt ℝ b)) =
      er.symmL ℝ b (dualCoordinateProductMultilinearMap (E := E) r Idx') := by
    rw [← hA]
    exact (tensor0SSpaceFiberContinuousLinearEquiv (I := I) r b).symm_apply_apply _
  rw [hA']
  set X : Tensor0SSpace s I b :=
    (S.toSection b : Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b)
      (er.symmL ℝ b (dualCoordinateProductMultilinearMap (E := E) r Idx')) with hX_def
  have hForward :
      (eRS.continuousLinearMapAt ℝ b (S.toSection b) :
        Tensor0SModel r ℝ E →L[ℝ] Tensor0SModel s ℝ E)
        (dualCoordinateProductMultilinearMap (E := E) r Idx') =
        es.continuousLinearMapAt ℝ b X := by
    have h_coe := eRS.coe_linearMapAt_of_mem (R := ℝ) hb_RS
    have h := congrFun h_coe (S.toSection b)
    have h_cLMA :
        (eRS.continuousLinearMapAt ℝ b (S.toSection b) :
          Tensor0SModel r ℝ E →L[ℝ] Tensor0SModel s ℝ E) =
          (eRS ⟨b, S.toSection b⟩).2 := by
      simpa [Bundle.Trivialization.continuousLinearMapAt_apply] using h
    rw [h_cLMA]
    rfl
  have h_round :
      es.symmL ℝ b (es.continuousLinearMapAt ℝ b X) = X :=
    Bundle.Trivialization.symmL_continuousLinearMapAt es hb_s X
  have h_symmL_s :
      tensor0SSpaceFiberContinuousLinearEquiv (I := I) s b
          (es.symmL ℝ b (es.continuousLinearMapAt ℝ b X)) =
        (es.continuousLinearMapAt ℝ b X).compContinuousLinearMap
          (fun _ : Fin s => T.continuousLinearMapAt ℝ b) :=
    Bundle.continuousMultilinearMap.triv_symmL_eq_compContinuousLinearMap
      (𝕜 := ℝ) (F := E) (E := (TangentSpace I : M → Type _)) (s := s)
      α b hb_s (es.continuousLinearMapAt ℝ b X)
  have h_X_eval :
      Tensor0SSpace.eval X
        (fun k : Fin s => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Jdx k) b) =
        (es.continuousLinearMapAt ℝ b X)
          (fun k : Fin s =>
              T.continuousLinearMapAt ℝ b
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Jdx k) b)) := by
    conv_lhs => rw [← h_round]
    change (tensor0SSpaceFiberContinuousLinearEquiv (I := I) s b
      (es.symmL ℝ b (es.continuousLinearMapAt ℝ b X))) _ = _
    rw [h_symmL_s, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have h_basis_subst :
      (fun k : Fin s => T.continuousLinearMapAt ℝ b
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Jdx k) b)) =
        (fun k : Fin s => DifferentialGeometry.Tensor.Coordinates.chartModelBasis E (Jdx k)) := by
    funext k
    exact trivAt_cLMA_chartBasisVecFiber (I := I) α (Jdx k) hb
  rw [h_X_eval, h_basis_subst]
  change (es.continuousLinearMapAt ℝ b X)
          (fun k : Fin s => DifferentialGeometry.Tensor.Coordinates.chartModelBasis E (Jdx k)) =
        tensorChartComponentRaw (I := I) (M := M) g r s S α Idx' Jdx b
  have h_def : tensorChartComponentRaw (I := I) (M := M) g r s S α Idx' Jdx b =
      ((tensorTrivProj (I := I) (M := M) g r s S α b :
        Tensor0SModel r ℝ E →L[ℝ] Tensor0SModel s ℝ E)
        (dualCoordinateProductMultilinearMap (E := E) r Idx'))
        (fun k : Fin s => DifferentialGeometry.Tensor.Coordinates.chartModelBasis E (Jdx k)) := rfl
  rw [h_def]
  unfold tensorTrivProj
  rw [hForward]

omit [NeZero (Module.finrank ℝ E)] in
private lemma section_omega_eIdx_apply_eq_sum_gram_components
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    Tensor0SSpace.eval
      ((S.toSection b : Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b)
        ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) r b).symm
          ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap
            (fun k : Fin r =>
              g.inner b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Idx k) b)))))
        (fun k : Fin s => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Jdx k) b) =
      ∑ Idx' : Fin r → Fin (Module.finrank ℝ E),
        (∏ k : Fin r, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b (Idx k) (Idx' k)) *
          tensorChartComponentRaw (I := I) (M := M) g r s S α Idx' Jdx b := by
  classical
  set T : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)) :=
    trivializationAt E (TangentSpace I) α with hT_def
  have h_omega_eq :=
    omega_eIdx_eq_sum_gram_compCLM (I := I) (M := M) g α hb r Idx
  have h_omega_TSp :
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) r b).symm
        ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap
          (fun k : Fin r =>
            g.inner b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Idx k) b))) =
        ∑ Idx' : Fin r → Fin (Module.finrank ℝ E),
          (∏ k : Fin r, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b (Idx k) (Idx' k)) •
            (tensor0SSpaceFiberContinuousLinearEquiv (I := I) r b).symm
              ((dualCoordinateProductMultilinearMap (E := E) r Idx').compContinuousLinearMap
                (fun _ : Fin r => T.continuousLinearMapAt ℝ b)) := by
    have h := congrArg
      (fun A => (tensor0SSpaceFiberContinuousLinearEquiv (I := I) r b).symm A)
      h_omega_eq
    simpa only [map_sum, map_smul] using h
  rw [h_omega_TSp]
  rw [map_sum]
  change Tensor0SSpace.eval
    (∑ Idx' : Fin r → Fin (Module.finrank ℝ E),
      (S.toSection b : Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b)
        ((∏ k : Fin r, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b (Idx k) (Idx' k)) •
          (tensor0SSpaceFiberContinuousLinearEquiv (I := I) r b).symm
            ((dualCoordinateProductMultilinearMap (E := E) r Idx').compContinuousLinearMap
              (fun _ : Fin r => T.continuousLinearMapAt ℝ b))))
    (fun k : Fin s => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Jdx k) b) = _
  rw [Tensor0SSpace.eval_eq, Tensor0SSpace.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro Idx' _
  rw [map_smul]
  change Tensor0SSpace.eval
    ((∏ k : Fin r, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b (Idx k) (Idx' k)) •
      (S.toSection b : Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b)
        ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) r b).symm
          ((dualCoordinateProductMultilinearMap (E := E) r Idx').compContinuousLinearMap
            (fun _ : Fin r => T.continuousLinearMapAt ℝ b))))
    (fun k : Fin s => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Jdx k) b) = _
  rw [Tensor0SSpace.eval_smul, smul_eq_mul]
  rw [section_compCLM_eval_eq_tensorChartComponentRaw (I := I) (M := M)
    g r s S α hb Idx' Jdx]

private lemma sum_prod_gram_sq_le_uniform_const
    {r : ℕ} {n : ℕ}
    (G : Fin n → Fin n → ℝ)
    {C : ℝ} (_hC : 0 ≤ C)
    (hG : ∀ i j : Fin n, |G i j| ≤ C)
    (Idx : Fin r → Fin n) :
    ∑ Idx' : Fin r → Fin n,
        (∏ k : Fin r, G (Idx k) (Idx' k)) ^ 2 ≤
      (n : ℝ) ^ r * C ^ (2 * r) := by
  classical
  have h_per_Idx' : ∀ Idx' : Fin r → Fin n,
      (∏ k : Fin r, G (Idx k) (Idx' k)) ^ 2 ≤ C ^ (2 * r) := by
    intro Idx'
    have h_sq : (∏ k : Fin r, G (Idx k) (Idx' k)) ^ 2 =
        ∏ k : Fin r, G (Idx k) (Idx' k) ^ 2 := by
      rw [← Finset.prod_pow]
    rw [h_sq]
    have h_each : ∀ k : Fin r,
        G (Idx k) (Idx' k) ^ 2 ≤ C ^ 2 := by
      intro k
      have h_abs : |G (Idx k) (Idx' k)| ≤ C := hG (Idx k) (Idx' k)
      have h_abs2 : G (Idx k) (Idx' k) ^ 2 = |G (Idx k) (Idx' k)| ^ 2 := by
        rw [sq_abs]
      rw [h_abs2]
      exact pow_le_pow_left₀ (abs_nonneg _) h_abs 2
    have h_prod_le :
        ∏ k : Fin r, G (Idx k) (Idx' k) ^ 2 ≤ ∏ _k : Fin r, C ^ 2 := by
      refine Finset.prod_le_prod₀ ?_ ?_
      · intro k _
        exact sq_nonneg _
      · intro k _
        exact h_each k
    have h_const_prod : (∏ _k : Fin r, (C ^ 2 : ℝ)) = (C ^ 2) ^ r := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h_const_prod] at h_prod_le
    have hC2r : (C ^ 2) ^ r = C ^ (2 * r) := by
      rw [← pow_mul, mul_comm]
    rw [← hC2r]
    exact h_prod_le
  calc ∑ Idx' : Fin r → Fin n,
          (∏ k : Fin r, G (Idx k) (Idx' k)) ^ 2
      ≤ ∑ Idx' : Fin r → Fin n, C ^ (2 * r) := by
        refine Finset.sum_le_sum ?_
        intro Idx' _
        exact h_per_Idx' Idx'
    _ = ((Finset.univ : Finset (Fin r → Fin n)).card : ℝ) * C ^ (2 * r) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (n : ℝ) ^ r * C ^ (2 * r) := by
        rw [Finset.card_univ]
        congr 1
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        push_cast
        rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem fiberNormSqSummand_chartAlpha_le_raw_components_sq
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g r s),
        ∀ {b : M},
          b ∈ tsupport (fun x : M =>
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ∀ (Idx : Fin r → Fin (Module.finrank ℝ E))
          (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        fiberNormSqSummand (I := I) (M := M) g b r s (S.toSection b)
            (Module.finrank ℝ E)
            (fun i : Fin (Module.finrank ℝ E) =>
              DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i b)
            Idx Jdx ≤
          C *
            (∑ Idx' : Fin r → Fin (Module.finrank ℝ E),
              ∑ Jdx' : Fin s → Fin (Module.finrank ℝ E),
                (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx' Jdx' b) ^ 2) := by
  classical
  set n : ℕ := Module.finrank ℝ E with hn_def
  obtain ⟨CG, hCG_nonneg, hCG_bound⟩ :=
    chartGramMatrix_pou_uniform_entry_bound (I := I) (M := M) g α
  set C : ℝ := (n : ℝ) ^ r * CG ^ (2 * r) with hC_def
  have hC_nonneg : 0 ≤ C := by
    refine mul_nonneg ?_ ?_
    · exact pow_nonneg (Nat.cast_nonneg n) r
    · exact pow_nonneg hCG_nonneg (2 * r)
  refine ⟨C, hC_nonneg, ?_⟩
  intro S b hb Idx Jdx
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    have hsub :
        tsupport (fun x : M =>
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ⊆
        (trivializationAt E (TangentSpace I) α).baseSet :=
      pouTsupport_subset_baseSet (I := I) (M := M) α
    exact hsub hb
  unfold fiberNormSqSummand
  change (Tensor0SSpace.eval
      ((S.toSection b : Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b)
        ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) r b).symm
          ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap
            (fun k : Fin r =>
              g.inner b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Idx k) b)))))
      (fun k : Fin s => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (Jdx k) b)) ^ 2 ≤ _
  have h_expand :=
    section_omega_eIdx_apply_eq_sum_gram_components (I := I) (M := M)
      g r s S α hb_base Idx Jdx
  rw [h_expand]
  have h_CS :
      (∑ Idx' : Fin r → Fin n,
        (∏ k : Fin r, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b (Idx k) (Idx' k)) *
          tensorChartComponentRaw (I := I) (M := M) g r s S α Idx' Jdx b) ^ 2 ≤
      (∑ Idx' : Fin r → Fin n,
        (∏ k : Fin r, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b (Idx k) (Idx' k)) ^ 2) *
      (∑ Idx' : Fin r → Fin n,
        (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx' Jdx b) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ)
      (s := (Finset.univ : Finset (Fin r → Fin n)))
      (f := fun Idx' : Fin r → Fin n =>
        ∏ k : Fin r, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b (Idx k) (Idx' k))
      (g := fun Idx' : Fin r → Fin n =>
        tensorChartComponentRaw (I := I) (M := M) g r s S α Idx' Jdx b)
  have h_uniform :
      ∑ Idx' : Fin r → Fin n,
          (∏ k : Fin r, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b (Idx k) (Idx' k)) ^ 2 ≤
        (n : ℝ) ^ r * CG ^ (2 * r) :=
    sum_prod_gram_sq_le_uniform_const
      (n := n) (r := r)
      (G := fun i j : Fin n => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b i j)
      hCG_nonneg (fun i j => hCG_bound hb i j) Idx
  have h_sum_Jdx_nn :
      0 ≤ ∑ Idx' : Fin r → Fin n,
        (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx' Jdx b) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h_step :
      (∑ Idx' : Fin r → Fin n,
        (∏ k : Fin r, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b (Idx k) (Idx' k)) *
          tensorChartComponentRaw (I := I) (M := M) g r s S α Idx' Jdx b) ^ 2 ≤
      C * (∑ Idx' : Fin r → Fin n,
        (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx' Jdx b) ^ 2) := by
    calc (∑ Idx' : Fin r → Fin n,
          (∏ k : Fin r, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b (Idx k) (Idx' k)) *
            tensorChartComponentRaw (I := I) (M := M) g r s S α Idx' Jdx b) ^ 2
        ≤ (∑ Idx' : Fin r → Fin n,
            (∏ k : Fin r, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b (Idx k) (Idx' k)) ^ 2) *
          (∑ Idx' : Fin r → Fin n,
            (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx' Jdx b) ^ 2) :=
          h_CS
      _ ≤ ((n : ℝ) ^ r * CG ^ (2 * r)) *
          (∑ Idx' : Fin r → Fin n,
            (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx' Jdx b) ^ 2) := by
          exact mul_le_mul_of_nonneg_right h_uniform h_sum_Jdx_nn
      _ = C * (∑ Idx' : Fin r → Fin n,
            (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx' Jdx b) ^ 2) := by
          rw [hC_def]
  have h_single_Jdx_le_full :
      (∑ Idx' : Fin r → Fin n,
        (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx' Jdx b) ^ 2) ≤
      (∑ Idx' : Fin r → Fin n,
        ∑ Jdx' : Fin s → Fin n,
          (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx' Jdx' b) ^ 2) := by
    refine Finset.sum_le_sum ?_
    intro Idx' _
    refine Finset.single_le_sum (s := (Finset.univ : Finset (Fin s → Fin n)))
      (f := fun Jdx' : Fin s → Fin n =>
        (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx' Jdx' b) ^ 2) ?_
      (Finset.mem_univ Jdx)
    intro Jdx' _
    exact sq_nonneg _
  have h_final :
      (∑ Idx' : Fin r → Fin n,
        (∏ k : Fin r, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b (Idx k) (Idx' k)) *
          tensorChartComponentRaw (I := I) (M := M) g r s S α Idx' Jdx b) ^ 2 ≤
      C * (∑ Idx' : Fin r → Fin n,
        ∑ Jdx' : Fin s → Fin n,
          (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx' Jdx' b) ^ 2) :=
    h_step.trans (mul_le_mul_of_nonneg_left h_single_Jdx_le_full hC_nonneg)
  exact h_final

end Elliptic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/UniformChartBounds/FiberNorm/SummandBound.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/UniformChartBounds/FiberNorm/ChartBound.lean ======
section

open DifferentialGeometry.TensorMetric
  (fiberNormSqSummand
    fiberNormSqSummand_nonneg
    riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle Metric
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] in
private lemma exists_chartGramMatrix_quadForm_lower_bound_on_compact
    (g : SmoothRiemannianMetric I M) (α : M)
    {Kα : Set M} (hKα_compact : IsCompact Kα)
    (hKα_sub_baseSet :
      Kα ⊆ (trivializationAt E (TangentSpace I) α).baseSet) :
    ∃ c : ℝ, 0 < c ∧
      ∀ b : M, b ∈ Kα →
        ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
          c * (∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2) ≤
            ∑ i : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b i j * ξ i * ξ j := by
  obtain ⟨c, hc, hbound⟩ :=
    DifferentialGeometry.Tensor.Coordinates.exists_pos_mul_dotProduct_le_chartGramMatrix
      g α hKα_compact hKα_sub_baseSet
  refine ⟨c, hc, fun b hb ξ => ?_⟩
  simpa only [dotProduct, Matrix.mulVec, Finset.mul_sum, sq, mul_comm, mul_left_comm,
    mul_assoc] using hbound b hb ξ

omit [NeZero (Module.finrank ℝ E)] in
private lemma exists_chartGramMatrix_quadForm_lower_bound_on_pouTsupport
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M) :
    ∃ c : ℝ, 0 < c ∧
      ∀ b : M, b ∈ tsupport
          (fun x : M =>
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
          c * (∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2) ≤
            ∑ i : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b i j * ξ i * ξ j :=
  exists_chartGramMatrix_quadForm_lower_bound_on_compact
    (I := I) (M := M) g α
    (pouTsupport_isCompact (I := I) (M := M) α)
    (pouTsupport_subset_baseSet (I := I) (M := M) α)

omit [NeZero (Module.finrank ℝ E)] in
private lemma riemannianFiberNormSq_eq_sum_witness_orthonormal
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (b : M)
    (T : TensorRSSpace r s I b) :
    ∃ (n : ℕ) (e : Fin n → TangentSpace I b),
      n = Module.finrank ℝ (TangentSpace I b) ∧
      (∀ i j : Fin n, g.inner b (e i) (e j) =
        if i = j then (1 : ℝ) else 0) ∧
      riemannianFiberNormSq (I := I) (M := M) g r s b T =
        ∑ K : Fin r → Fin n, ∑ J : Fin s → Fin n,
          fiberNormSqSummand (I := I) (M := M) g b r s T n e K J := by
  classical
  let cd : InnerProductSpace.Core ℝ (TangentSpace I b) := g.toRiemannianMetric.toCore b
  have hc : ContinuousAt (fun v : TangentSpace I b => cd.inner v v) 0 :=
    g.toRiemannianMetric.continuousAt b
  have hb : Bornology.IsVonNBounded ℝ {v : TangentSpace I b |
      RCLike.re (cd.inner v v) < 1} :=
    g.toRiemannianMetric.isVonNBounded b
  let _ : NormedAddCommGroup (TangentSpace I b) :=
    cd.toNormedAddCommGroupOfTopology hc hb
  let _ : InnerProductSpace ℝ (TangentSpace I b) :=
    InnerProductSpace.ofCoreOfTopology cd hc hb
  let n : ℕ := Module.finrank ℝ (TangentSpace I b)
  let e : OrthonormalBasis (Fin n) ℝ (TangentSpace I b) := stdOrthonormalBasis ℝ _
  refine ⟨n, fun i => e i, rfl, ?_, ?_⟩
  · intro i j
    have horth : Orthonormal ℝ (fun i : Fin n => e i) := e.orthonormal
    have hite :=
      (orthonormal_iff_ite (𝕜 := ℝ) (E := TangentSpace I b)).mp horth i j
    have h_inner_eq : (inner ℝ (e i) (e j) : ℝ) = g.inner b (e i) (e j) := by
      change cd.inner (e i) (e j) = g.inner b (e i) (e j)
      rfl
    rw [← h_inner_eq]
    exact hite
  · rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma sum_sq_repr_le_inv_c
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    {c : ℝ} (hc_pos : 0 < c)
    (hG_lower :
      ∀ b : M, b ∈ tsupport
          (fun x : M =>
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
          c * (∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2) ≤
            ∑ i : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b i j * ξ i * ξ j)
    {b : M}
    (hb : b ∈ tsupport
        (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x))
    (A : Fin (Module.finrank ℝ E) → ℝ)
    (hA_one :
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b i j * A i * A j = 1) :
    (∑ i : Fin (Module.finrank ℝ E), A i ^ 2) ≤ 1 / c := by
  have hlower := hG_lower b hb A
  rw [hA_one] at hlower
  have h_div : c * (∑ i : Fin (Module.finrank ℝ E), A i ^ 2) / c ≤ 1 / c :=
    div_le_div_of_nonneg_right hlower (le_of_lt hc_pos) |>.trans_eq rfl
  have h_simpl :
      c * (∑ i : Fin (Module.finrank ℝ E), A i ^ 2) / c =
        ∑ i : Fin (Module.finrank ℝ E), A i ^ 2 := by
    field_simp
  rw [h_simpl] at h_div
  exact h_div

omit [NeZero (Module.finrank ℝ E)] in
private lemma mkPiAlgebra_inner_eK_expand_repr
    (g : SmoothRiemannianMetric I M) (α : M) {b : M}
    (_hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (r : ℕ) {n : ℕ}
    (e : Fin n → TangentSpace I b)
    (K : Fin r → Fin n)
    (A : Fin n → Fin (Module.finrank ℝ E) → ℝ)
    (hA :
      ∀ i : Fin n,
        e i = ∑ j : Fin (Module.finrank ℝ E),
          A i j • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b) :
    ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap
        (fun k : Fin r => g.inner b (e (K k)))) =
      ∑ I' : Fin r → Fin (Module.finrank ℝ E),
        (∏ k : Fin r, A (K k) (I' k)) •
          ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap
            (fun k : Fin r =>
              g.inner b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (I' k) b))) := by
  classical
  refine ContinuousMultilinearMap.ext (fun v => ?_)
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]
  have h_each : ∀ k : Fin r,
      g.inner b (e (K k)) (v k) =
        ∑ j : Fin (Module.finrank ℝ E),
          A (K k) j *
            g.inner b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b) (v k) := by
    intro k
    rw [hA (K k)]
    rw [map_sum, sum_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_smul, smul_apply, smul_eq_mul]
  trans (∏ k : Fin r,
        ∑ j : Fin (Module.finrank ℝ E),
          A (K k) j *
            g.inner b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b) (v k))
  · exact Finset.prod_congr rfl (fun k _ => h_each k)
  rw [Finset.prod_univ_sum]
  rw [Fintype.piFinset_univ]
  refine Eq.trans ?_ (sum_apply Finset.univ
    (fun I' : Fin r → Fin (Module.finrank ℝ E) =>
      (∏ k : Fin r, A (K k) (I' k)) •
        ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap
          (fun k : Fin r =>
            g.inner b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (I' k) b)))) v).symm
  refine Finset.sum_congr rfl ?_
  intro I' _
  change ∏ k, A (K k) (I' k) *
      g.inner b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (I' k) b) (v k) =
    (∏ k : Fin r, A (K k) (I' k)) •
      (((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap
        (fun k : Fin r =>
          g.inner b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (I' k) b))) v)
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, smul_eq_mul]
  rw [← Finset.prod_mul_distrib]

omit [NeZero (Module.finrank ℝ E)] in
private lemma tensor0S_apply_eJ_expand_repr
    {b : M}
    (s : ℕ) {n : ℕ}
    (e : Fin n → TangentSpace I b)
    (α : M)
    (A : Fin n → Fin (Module.finrank ℝ E) → ℝ)
    (hA :
      ∀ i : Fin n,
        e i = ∑ j : Fin (Module.finrank ℝ E),
          A i j • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b)
    (X : ContinuousMultilinearMap ℝ (fun _ : Fin s => TangentSpace I b) ℝ)
    (J : Fin s → Fin n) :
    X (fun k : Fin s => e (J k)) =
      ∑ J' : Fin s → Fin (Module.finrank ℝ E),
        (∏ l : Fin s, A (J l) (J' l)) *
          X (fun k : Fin s => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (J' k) b) := by
  classical
  have h_eq_fn :
      (fun k : Fin s => e (J k)) =
        fun k : Fin s =>
          ∑ j : Fin (Module.finrank ℝ E),
            A (J k) j • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b := by
    funext k; exact hA (J k)
  rw [h_eq_fn]
  rw [ContinuousMultilinearMap.map_sum_finset]
  refine Finset.sum_congr rfl ?_
  intro J' _
  rw [ContinuousMultilinearMap.map_smul_univ]
  rw [smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] in
private lemma fiberNormSqSummand_at_eg_le_chartAlpha_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ) {b : M}
    (α : M)
    (hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (T : TensorRSSpace r s I b)
    {n : ℕ} (e : Fin n → TangentSpace I b)
    (A : Fin n → Fin (Module.finrank ℝ E) → ℝ)
    (hA :
      ∀ i : Fin n,
        e i = ∑ j : Fin (Module.finrank ℝ E),
          A i j • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b)
    (K : Fin r → Fin n) (J : Fin s → Fin n) :
    fiberNormSqSummand (I := I) (M := M) g b r s T n e K J ≤
      (∏ k : Fin r,
        ∑ l : Fin (Module.finrank ℝ E), A (K k) l ^ 2) *
      ((∏ l : Fin s,
        ∑ m : Fin (Module.finrank ℝ E), A (J l) m ^ 2) *
        ∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            fiberNormSqSummand (I := I) (M := M) g b r s T
              (Module.finrank ℝ E)
              (fun i : Fin (Module.finrank ℝ E) =>
                DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i b) I' J') := by
  classical
  have h_cov_expand :=
    mkPiAlgebra_inner_eK_expand_repr (I := I) (M := M) g α hb_base r e K A hA
  have h_cov_expand_TSp :
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) r b).symm
        ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap
          (fun k : Fin r => g.inner b (e (K k)))) =
        ∑ I' : Fin r → Fin (Module.finrank ℝ E),
          (∏ k : Fin r, A (K k) (I' k)) •
            (tensor0SSpaceFiberContinuousLinearEquiv (I := I) r b).symm
              ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap
                (fun k : Fin r =>
                  g.inner b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (I' k) b))) := by
    have h := congrArg
      (fun X => (tensor0SSpaceFiberContinuousLinearEquiv (I := I) r b).symm X)
      h_cov_expand
    simpa only [map_sum, map_smul] using h
  have h_T_apply :
      (T : Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b)
        ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) r b).symm
          ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap
            (fun k : Fin r => g.inner b (e (K k))))) =
        ∑ I' : Fin r → Fin (Module.finrank ℝ E),
          (∏ k : Fin r, A (K k) (I' k)) •
            (T : Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b)
              ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) r b).symm
                ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap
                  (fun k : Fin r =>
                    g.inner b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (I' k) b)))) := by
    rw [h_cov_expand_TSp, map_sum]
    refine Finset.sum_congr rfl ?_
    intro I' _
    rw [map_smul]
  set XKJ : ℝ :=
    Tensor0SSpace.eval
      ((T : Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b)
        ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) r b).symm
          ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap
            (fun k : Fin r => g.inner b (e (K k))))))
      (fun k : Fin s => e (J k)) with hXKJ_def
  have h_XKJ_eq :
      XKJ =
        ∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            (∏ k : Fin r, A (K k) (I' k)) *
              ((∏ l : Fin s, A (J l) (J' l)) *
                Tensor0SSpace.eval
                  ((T : Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b)
                    ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) r b).symm
                      ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap
                        (fun k : Fin r =>
                          g.inner b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (I' k) b)))))
                  (fun k : Fin s => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (J' k) b)) := by
    rw [hXKJ_def, h_T_apply]
    rw [Tensor0SSpace.eval_eq, Tensor0SSpace.sum_apply]
    refine Finset.sum_congr rfl ?_
    intro I' _
    change Tensor0SSpace.eval
      ((∏ k : Fin r, A (K k) (I' k)) •
        (T : Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b)
          ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) r b).symm
            ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap
              (fun k : Fin r =>
                g.inner b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (I' k) b)))))
      (fun k : Fin s => e (J k)) = _
    rw [Tensor0SSpace.eval_smul, smul_eq_mul]
    have h_eval := tensor0S_apply_eJ_expand_repr (I := I) (M := M) (s := s)
      e α A hA
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) s b
        ((T : Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b)
          ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) r b).symm
            ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap
              (fun k : Fin r =>
                g.inner b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (I' k) b)))))) J
    change Tensor0SSpace.eval
        ((T : Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b)
          ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) r b).symm
            ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap
              (fun k : Fin r =>
                g.inner b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (I' k) b)))))
        (fun k : Fin s => e (J k)) =
      ∑ J' : Fin s → Fin (Module.finrank ℝ E),
        (∏ l : Fin s, A (J l) (J' l)) *
          Tensor0SSpace.eval
            ((T : Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b)
              ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) r b).symm
                ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap
                  (fun k : Fin r =>
                    g.inner b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (I' k) b)))))
            (fun k : Fin s => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (J' k) b) at h_eval
    rw [h_eval]
    rw [Finset.mul_sum]
  set Yfn : (Fin r → Fin (Module.finrank ℝ E)) × (Fin s → Fin (Module.finrank ℝ E)) → ℝ :=
    fun p =>
      Tensor0SSpace.eval
        ((T : Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b)
          ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) r b).symm
            ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap
              (fun k : Fin r =>
                g.inner b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (p.1 k) b)))))
        (fun k : Fin s => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (p.2 k) b)
    with hYfn_def
  set αfn : (Fin r → Fin (Module.finrank ℝ E)) × (Fin s → Fin (Module.finrank ℝ E)) → ℝ :=
    fun p =>
      (∏ k : Fin r, A (K k) (p.1 k)) * (∏ l : Fin s, A (J l) (p.2 l))
    with hαfn_def
  have h_XKJ_as_sum :
      XKJ =
        ∑ p : (Fin r → Fin (Module.finrank ℝ E)) × (Fin s → Fin (Module.finrank ℝ E)),
          αfn p * Yfn p := by
    rw [h_XKJ_eq]
    rw [show (Finset.univ : Finset ((Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)))) =
          (Finset.univ : Finset (Fin r → Fin (Module.finrank ℝ E))) ×ˢ
          (Finset.univ : Finset (Fin s → Fin (Module.finrank ℝ E))) from
        (Finset.univ_product_univ).symm]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl ?_
    intro I' _
    refine Finset.sum_congr rfl ?_
    intro J' _
    change (∏ k : Fin r, A (K k) (I' k)) *
        ((∏ l : Fin s, A (J l) (J' l)) * Yfn (I', J')) =
      αfn (I', J') * Yfn (I', J')
    rw [hαfn_def]
    ring
  have h_CS :
      XKJ ^ 2 ≤
        (∑ p : (Fin r → Fin (Module.finrank ℝ E)) × (Fin s → Fin (Module.finrank ℝ E)),
          αfn p ^ 2) *
        (∑ p : (Fin r → Fin (Module.finrank ℝ E)) × (Fin s → Fin (Module.finrank ℝ E)),
          Yfn p ^ 2) := by
    rw [h_XKJ_as_sum]
    exact Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) _ αfn Yfn
  have h_α_sq_split :
      (∑ p : (Fin r → Fin (Module.finrank ℝ E)) × (Fin s → Fin (Module.finrank ℝ E)),
        αfn p ^ 2) =
        (∑ I' : Fin r → Fin (Module.finrank ℝ E),
          (∏ k : Fin r, A (K k) (I' k)) ^ 2) *
        (∑ J' : Fin s → Fin (Module.finrank ℝ E),
          (∏ l : Fin s, A (J l) (J' l)) ^ 2) := by
    have h_expand :
        (∑ p : (Fin r → Fin (Module.finrank ℝ E)) × (Fin s → Fin (Module.finrank ℝ E)),
          αfn p ^ 2) =
          ∑ I' : Fin r → Fin (Module.finrank ℝ E),
            ∑ J' : Fin s → Fin (Module.finrank ℝ E),
              ((∏ k : Fin r, A (K k) (I' k)) ^ 2) *
              ((∏ l : Fin s, A (J l) (J' l)) ^ 2) := by
      rw [show (Finset.univ : Finset ((Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)))) =
            (Finset.univ : Finset (Fin r → Fin (Module.finrank ℝ E))) ×ˢ
            (Finset.univ : Finset (Fin s → Fin (Module.finrank ℝ E))) from
          (Finset.univ_product_univ).symm]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl ?_
      intro I' _
      refine Finset.sum_congr rfl ?_
      intro J' _
      rw [hαfn_def, mul_pow]
    rw [h_expand]
    rw [Finset.sum_mul_sum]
  have h_prod_sum_K :
      ∑ I' : Fin r → Fin (Module.finrank ℝ E),
        (∏ k : Fin r, A (K k) (I' k)) ^ 2 =
      ∏ k : Fin r, ∑ l : Fin (Module.finrank ℝ E), A (K k) l ^ 2 := by
    have h_each : ∀ I' : Fin r → Fin (Module.finrank ℝ E),
        (∏ k : Fin r, A (K k) (I' k)) ^ 2 =
          ∏ k : Fin r, (A (K k) (I' k)) ^ 2 := by
      intro I'
      rw [← Finset.prod_pow]
    have h_sum_prod :
        ∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∏ k : Fin r, (A (K k) (I' k)) ^ 2 =
        ∏ k : Fin r, ∑ l : Fin (Module.finrank ℝ E), A (K k) l ^ 2 := by
      rw [show ∏ k : Fin r, ∑ l : Fin (Module.finrank ℝ E), A (K k) l ^ 2 =
          ∑ I' ∈ Fintype.piFinset (fun _ : Fin r =>
              (Finset.univ : Finset (Fin (Module.finrank ℝ E)))),
            ∏ k : Fin r, (A (K k) (I' k)) ^ 2 from
        Finset.prod_univ_sum _ _]
      rw [Fintype.piFinset_univ]
    calc ∑ I' : Fin r → Fin (Module.finrank ℝ E),
            (∏ k : Fin r, A (K k) (I' k)) ^ 2
        = ∑ I' : Fin r → Fin (Module.finrank ℝ E),
            ∏ k : Fin r, (A (K k) (I' k)) ^ 2 :=
          Finset.sum_congr rfl (fun I' _ => h_each I')
      _ = ∏ k : Fin r, ∑ l : Fin (Module.finrank ℝ E), A (K k) l ^ 2 := h_sum_prod
  have h_prod_sum_J :
      ∑ J' : Fin s → Fin (Module.finrank ℝ E),
        (∏ l : Fin s, A (J l) (J' l)) ^ 2 =
      ∏ l : Fin s, ∑ m : Fin (Module.finrank ℝ E), A (J l) m ^ 2 := by
    have h_each : ∀ J' : Fin s → Fin (Module.finrank ℝ E),
        (∏ l : Fin s, A (J l) (J' l)) ^ 2 =
          ∏ l : Fin s, (A (J l) (J' l)) ^ 2 := by
      intro J'
      rw [← Finset.prod_pow]
    have h_sum_prod :
        ∑ J' : Fin s → Fin (Module.finrank ℝ E),
          ∏ l : Fin s, (A (J l) (J' l)) ^ 2 =
        ∏ l : Fin s, ∑ m : Fin (Module.finrank ℝ E), A (J l) m ^ 2 := by
      rw [show ∏ l : Fin s, ∑ m : Fin (Module.finrank ℝ E), A (J l) m ^ 2 =
          ∑ J' ∈ Fintype.piFinset (fun _ : Fin s =>
              (Finset.univ : Finset (Fin (Module.finrank ℝ E)))),
            ∏ l : Fin s, (A (J l) (J' l)) ^ 2 from
        Finset.prod_univ_sum _ _]
      rw [Fintype.piFinset_univ]
    calc ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            (∏ l : Fin s, A (J l) (J' l)) ^ 2
        = ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            ∏ l : Fin s, (A (J l) (J' l)) ^ 2 :=
          Finset.sum_congr rfl (fun J' _ => h_each J')
      _ = ∏ l : Fin s, ∑ m : Fin (Module.finrank ℝ E), A (J l) m ^ 2 := h_sum_prod
  rw [h_prod_sum_K, h_prod_sum_J] at h_α_sq_split
  rw [h_α_sq_split] at h_CS
  have h_Y_sum_split :
      (∑ p : (Fin r → Fin (Module.finrank ℝ E)) × (Fin s → Fin (Module.finrank ℝ E)),
        Yfn p ^ 2) =
        ∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            Yfn (I', J') ^ 2 := by
    rw [← Finset.univ_product_univ]
    rw [Finset.sum_product]
  rw [h_Y_sum_split] at h_CS
  have h_Y_eq_summand :
      ∀ I' : Fin r → Fin (Module.finrank ℝ E),
        ∀ J' : Fin s → Fin (Module.finrank ℝ E),
          Yfn (I', J') ^ 2 =
            fiberNormSqSummand (I := I) (M := M) g b r s T
              (Module.finrank ℝ E)
              (fun i : Fin (Module.finrank ℝ E) =>
                DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i b) I' J' := by
    intro I' J'
    rw [hYfn_def]
    rfl
  have h_Y_double_eq :
      (∑ I' : Fin r → Fin (Module.finrank ℝ E),
        ∑ J' : Fin s → Fin (Module.finrank ℝ E), Yfn (I', J') ^ 2) =
        ∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            fiberNormSqSummand (I := I) (M := M) g b r s T
              (Module.finrank ℝ E)
              (fun i : Fin (Module.finrank ℝ E) =>
                DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i b) I' J' := by
    refine Finset.sum_congr rfl (fun I' _ => ?_)
    refine Finset.sum_congr rfl (fun J' _ => ?_)
    exact h_Y_eq_summand I' J'
  rw [h_Y_double_eq] at h_CS
  have h_target_eq :
      fiberNormSqSummand (I := I) (M := M) g b r s T n e K J = XKJ ^ 2 := by
    unfold fiberNormSqSummand
    rfl
  rw [h_target_eq]
  have hgoal_eq :
      (∏ k : Fin r, ∑ l : Fin (Module.finrank ℝ E), A (K k) l ^ 2) *
        ((∏ l : Fin s, ∑ m : Fin (Module.finrank ℝ E), A (J l) m ^ 2) *
          ∑ I' : Fin r → Fin (Module.finrank ℝ E),
            ∑ J' : Fin s → Fin (Module.finrank ℝ E),
              fiberNormSqSummand (I := I) (M := M) g b r s T
                (Module.finrank ℝ E)
                (fun i : Fin (Module.finrank ℝ E) =>
                  DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i b) I' J') =
        (∏ k : Fin r, ∑ l : Fin (Module.finrank ℝ E), A (K k) l ^ 2) *
          (∏ l : Fin s, ∑ m : Fin (Module.finrank ℝ E), A (J l) m ^ 2) *
          ∑ I' : Fin r → Fin (Module.finrank ℝ E),
            ∑ J' : Fin s → Fin (Module.finrank ℝ E),
              fiberNormSqSummand (I := I) (M := M) g b r s T
                (Module.finrank ℝ E)
                (fun i : Fin (Module.finrank ℝ E) =>
                  DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i b) I' J' := by ring
  rw [hgoal_eq]
  exact h_CS

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
private lemma finrank_tangentSpace_eq (b : M) :
    Module.finrank ℝ (TangentSpace I b) = Module.finrank ℝ E := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem riemannianFiberNormSq_le_chartAlpha_summand_sum_on_pouTsupport
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g r s),
        ∀ {b : M},
          b ∈ tsupport (fun x : M =>
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
          riemannianFiberNormSq (I := I) (M := M) g r s b (S.toSection b) ≤
            C *
              (∑ Idx : Fin r → Fin (Module.finrank ℝ E),
                ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
                  fiberNormSqSummand (I := I) (M := M) g b r s (S.toSection b)
                    (Module.finrank ℝ E)
                    (fun i : Fin (Module.finrank ℝ E) =>
                      DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i b)
                    Idx Jdx) := by
  classical
  set n : ℕ := Module.finrank ℝ E with hn_def
  obtain ⟨c, hc_pos, hG_lower⟩ :=
    exists_chartGramMatrix_quadForm_lower_bound_on_pouTsupport (I := I) (M := M) g α
  set C : ℝ := (n : ℝ) ^ r * (n : ℝ) ^ s * ((1 : ℝ) / c) ^ (r + s) with hC_def
  have hcinv_nn : 0 ≤ (1 : ℝ) / c := by
    refine div_nonneg ?_ (le_of_lt hc_pos)
    exact zero_le_one
  have hcinv_pow_nn : 0 ≤ ((1 : ℝ) / c) ^ (r + s) := pow_nonneg hcinv_nn _
  have hn_pow_r_nn : 0 ≤ (n : ℝ) ^ r := pow_nonneg (Nat.cast_nonneg n) r
  have hn_pow_s_nn : 0 ≤ (n : ℝ) ^ s := pow_nonneg (Nat.cast_nonneg n) s
  have hC_nonneg : 0 ≤ C := by
    rw [hC_def]
    exact mul_nonneg (mul_nonneg hn_pow_r_nn hn_pow_s_nn) hcinv_pow_nn
  refine ⟨C, hC_nonneg, ?_⟩
  intro S b hb
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    have hsub :
        tsupport (fun x : M =>
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ⊆
        (trivializationAt E (TangentSpace I) α).baseSet :=
      pouTsupport_subset_baseSet (I := I) (M := M) α
    exact hsub hb
  obtain ⟨n', e, hn', he_orth, h_eq⟩ :=
    riemannianFiberNormSq_eq_sum_witness_orthonormal (I := I) (M := M)
      g r s b (S.toSection b)
  subst hn'
  set Bfam := DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hb_base with hBfam_def
  set A : Fin (Module.finrank ℝ (TangentSpace I b)) → Fin (Module.finrank ℝ E) → ℝ :=
    fun i j => Bfam.repr (e i) j with hA_def
  have hA_expand :
      ∀ i : Fin (Module.finrank ℝ (TangentSpace I b)),
        e i = ∑ j : Fin (Module.finrank ℝ E),
          A i j • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b := by
    intro i
    have h := Bfam.sum_repr (e i)
    have hBfam_apply : ∀ j : Fin (Module.finrank ℝ E),
        Bfam j = DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b := by
      intro j
      rw [hBfam_def]
      exact DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply (I := I) α hb_base j
    rw [← h]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hA_def, hBfam_apply j]
  have hA_sumsq_le : ∀ i : Fin (Module.finrank ℝ (TangentSpace I b)),
      (∑ j : Fin (Module.finrank ℝ E), A i j ^ 2) ≤ 1 / c := by
    intro i
    have h_one : g.inner b (e i) (e i) = 1 := by
      have := he_orth i i
      rw [ite_eq_left rfl] at this
      exact this
    have h_expand_inner :
        g.inner b (e i) (e i) =
          ∑ j : Fin (Module.finrank ℝ E),
            ∑ k : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b j k * A i j * A i k := by
      have h_ei : e i = ∑ j : Fin (Module.finrank ℝ E),
          A i j • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b := hA_expand i
      rw [h_ei]
      have hdotmul := DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_dotProduct_mulVec (I := I) g α b (A i)
      rw [← hdotmul]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      ring
    have hA_one :
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b j k * A i j * A i k = 1 := by
      rw [← h_expand_inner]; exact h_one
    exact sum_sq_repr_le_inv_c (I := I) (M := M) g α hc_pos hG_lower hb (A i) hA_one
  rw [h_eq]
  have h_inner_sum_nn :
      0 ≤ ∑ I' : Fin r → Fin (Module.finrank ℝ E),
        ∑ J' : Fin s → Fin (Module.finrank ℝ E),
          fiberNormSqSummand (I := I) (M := M) g b r s (S.toSection b)
            (Module.finrank ℝ E)
            (fun i : Fin (Module.finrank ℝ E) =>
              DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i b) I' J' := by
    refine Finset.sum_nonneg ?_
    intro I' _
    refine Finset.sum_nonneg ?_
    intro J' _
    exact fiberNormSqSummand_nonneg (I := I) (M := M) g b r s _ _ _ I' J'
  set RHSinner : ℝ :=
    ∑ I' : Fin r → Fin (Module.finrank ℝ E),
      ∑ J' : Fin s → Fin (Module.finrank ℝ E),
        fiberNormSqSummand (I := I) (M := M) g b r s (S.toSection b)
          (Module.finrank ℝ E)
          (fun i : Fin (Module.finrank ℝ E) =>
            DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i b) I' J'
    with hRHSinner_def
  have h_per_KJ :
      ∀ K : Fin r → Fin (Module.finrank ℝ (TangentSpace I b)),
        ∀ J : Fin s → Fin (Module.finrank ℝ (TangentSpace I b)),
          fiberNormSqSummand (I := I) (M := M) g b r s (S.toSection b)
              (Module.finrank ℝ (TangentSpace I b)) e K J ≤
            ((1 : ℝ) / c) ^ r * ((1 : ℝ) / c) ^ s * RHSinner := by
    intro K J
    have h_per :=
      fiberNormSqSummand_at_eg_le_chartAlpha_sum (I := I) (M := M)
        g r s α hb_base (S.toSection b) e A hA_expand K J
    have h_prod_K_le :
        (∏ k : Fin r,
          ∑ l : Fin (Module.finrank ℝ E), A (K k) l ^ 2) ≤ ((1 : ℝ) / c) ^ r := by
      have h_nn_k : ∀ k : Fin r, 0 ≤ ∑ l : Fin (Module.finrank ℝ E), A (K k) l ^ 2 := by
        intro k
        exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have h_per_k : ∀ k : Fin r,
          (∑ l : Fin (Module.finrank ℝ E), A (K k) l ^ 2) ≤ 1 / c :=
        fun k => hA_sumsq_le (K k)
      have h_prod_le :
          ∏ k : Fin r, ∑ l : Fin (Module.finrank ℝ E), A (K k) l ^ 2 ≤
            ∏ _k : Fin r, ((1 : ℝ) / c) :=
        Finset.prod_le_prod₀ (fun k _ => h_nn_k k) (fun k _ => h_per_k k)
      have h_const_prod : (∏ _k : Fin r, ((1 : ℝ) / c)) = ((1 : ℝ) / c) ^ r := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [h_const_prod] at h_prod_le
      exact h_prod_le
    have h_prod_J_le :
        (∏ l : Fin s,
          ∑ m : Fin (Module.finrank ℝ E), A (J l) m ^ 2) ≤ ((1 : ℝ) / c) ^ s := by
      have h_nn_l : ∀ l : Fin s, 0 ≤ ∑ m : Fin (Module.finrank ℝ E), A (J l) m ^ 2 := by
        intro l
        exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have h_per_l : ∀ l : Fin s,
          (∑ m : Fin (Module.finrank ℝ E), A (J l) m ^ 2) ≤ 1 / c :=
        fun l => hA_sumsq_le (J l)
      have h_prod_le :
          ∏ l : Fin s, ∑ m : Fin (Module.finrank ℝ E), A (J l) m ^ 2 ≤
            ∏ _l : Fin s, ((1 : ℝ) / c) :=
        Finset.prod_le_prod₀ (fun l _ => h_nn_l l) (fun l _ => h_per_l l)
      have h_const_prod : (∏ _l : Fin s, ((1 : ℝ) / c)) = ((1 : ℝ) / c) ^ s := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [h_const_prod] at h_prod_le
      exact h_prod_le
    have h_prod_J_sum_nn :
        0 ≤ (∏ l : Fin s,
          ∑ m : Fin (Module.finrank ℝ E), A (J l) m ^ 2) * RHSinner := by
      refine mul_nonneg ?_ h_inner_sum_nn
      exact Finset.prod_nonneg (fun l _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hb1 :
        (∏ k : Fin r,
          ∑ l : Fin (Module.finrank ℝ E), A (K k) l ^ 2) *
        ((∏ l : Fin s,
          ∑ m : Fin (Module.finrank ℝ E), A (J l) m ^ 2) * RHSinner) ≤
          ((1 : ℝ) / c) ^ r *
          ((∏ l : Fin s,
            ∑ m : Fin (Module.finrank ℝ E), A (J l) m ^ 2) * RHSinner) :=
      mul_le_mul_of_nonneg_right h_prod_K_le h_prod_J_sum_nn
    have hcinv_pow_r_nn : 0 ≤ ((1 : ℝ) / c) ^ r := pow_nonneg hcinv_nn r
    have hb2 :
        ((1 : ℝ) / c) ^ r *
          ((∏ l : Fin s,
            ∑ m : Fin (Module.finrank ℝ E), A (J l) m ^ 2) * RHSinner) ≤
          ((1 : ℝ) / c) ^ r * (((1 : ℝ) / c) ^ s * RHSinner) := by
      refine mul_le_mul_of_nonneg_left ?_ hcinv_pow_r_nn
      exact mul_le_mul_of_nonneg_right h_prod_J_le h_inner_sum_nn
    have h_combined :
        fiberNormSqSummand (I := I) (M := M) g b r s (S.toSection b)
            (Module.finrank ℝ (TangentSpace I b)) e K J ≤
          ((1 : ℝ) / c) ^ r * (((1 : ℝ) / c) ^ s * RHSinner) :=
      (h_per.trans hb1).trans hb2
    have h_alg :
        ((1 : ℝ) / c) ^ r * (((1 : ℝ) / c) ^ s * RHSinner) =
          ((1 : ℝ) / c) ^ r * ((1 : ℝ) / c) ^ s * RHSinner := by ring
    rw [h_alg] at h_combined
    exact h_combined
  have h_sum_le :
      (∑ K : Fin r → Fin (Module.finrank ℝ (TangentSpace I b)),
          ∑ J : Fin s → Fin (Module.finrank ℝ (TangentSpace I b)),
            fiberNormSqSummand (I := I) (M := M) g b r s (S.toSection b)
              (Module.finrank ℝ (TangentSpace I b)) e K J) ≤
        ∑ K : Fin r → Fin (Module.finrank ℝ (TangentSpace I b)),
          ∑ _J : Fin s → Fin (Module.finrank ℝ (TangentSpace I b)),
            ((1 : ℝ) / c) ^ r * ((1 : ℝ) / c) ^ s * RHSinner := by
    refine Finset.sum_le_sum (fun K _ => ?_)
    refine Finset.sum_le_sum (fun J _ => ?_)
    exact h_per_KJ K J
  refine h_sum_le.trans ?_
  set nt : ℕ := Module.finrank ℝ (TangentSpace I b) with hnt_def
  have hnt_eq_n : nt = n := by
    rw [hnt_def, hn_def]
    rfl
  have h_card_K : (Finset.univ : Finset (Fin r → Fin nt)).card = nt ^ r := by
    rw [Finset.card_univ]
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have h_card_J : (Finset.univ : Finset (Fin s → Fin nt)).card = nt ^ s := by
    rw [Finset.card_univ]
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have h_inner_const :
      ∀ _K : Fin r → Fin nt,
        (∑ _J : Fin s → Fin nt,
          ((1 : ℝ) / c) ^ r * ((1 : ℝ) / c) ^ s * RHSinner) =
        ((nt ^ s : ℕ) : ℝ) * (((1 : ℝ) / c) ^ r * ((1 : ℝ) / c) ^ s * RHSinner) := by
    intro _K
    rw [Finset.sum_const, h_card_J]
    rw [nsmul_eq_mul]
  have h_outer_const :
      (∑ _K : Fin r → Fin nt,
        ((nt ^ s : ℕ) : ℝ) * (((1 : ℝ) / c) ^ r * ((1 : ℝ) / c) ^ s * RHSinner)) =
      ((nt ^ r : ℕ) : ℝ) *
        (((nt ^ s : ℕ) : ℝ) * (((1 : ℝ) / c) ^ r * ((1 : ℝ) / c) ^ s * RHSinner)) := by
    rw [Finset.sum_const, h_card_K]
    rw [nsmul_eq_mul]
  have h_rhs_compute :
      (∑ _K : Fin r → Fin nt,
        ∑ _J : Fin s → Fin nt,
          ((1 : ℝ) / c) ^ r * ((1 : ℝ) / c) ^ s * RHSinner) =
      ((nt ^ r : ℕ) : ℝ) *
        (((nt ^ s : ℕ) : ℝ) * (((1 : ℝ) / c) ^ r * ((1 : ℝ) / c) ^ s * RHSinner)) := by
    have h_inner_eq :
        (∑ _K : Fin r → Fin nt,
          ∑ _J : Fin s → Fin nt,
            ((1 : ℝ) / c) ^ r * ((1 : ℝ) / c) ^ s * RHSinner) =
        ∑ _K : Fin r → Fin nt,
          ((nt ^ s : ℕ) : ℝ) * (((1 : ℝ) / c) ^ r * ((1 : ℝ) / c) ^ s * RHSinner) :=
      Finset.sum_congr rfl (fun K _ => h_inner_const K)
    rw [h_inner_eq, h_outer_const]
  rw [hnt_eq_n] at h_rhs_compute
  have h_final_alg :
      ((n ^ r : ℕ) : ℝ) *
        (((n ^ s : ℕ) : ℝ) *
          (((1 : ℝ) / c) ^ r * ((1 : ℝ) / c) ^ s * RHSinner)) =
        C * RHSinner := by
    rw [hC_def]
    push_cast
    have hpow_split : ((1 : ℝ) / c) ^ (r + s) = ((1 : ℝ) / c) ^ r * ((1 : ℝ) / c) ^ s :=
      pow_add _ _ _
    rw [hpow_split]
    ring
  exact le_of_eq (h_rhs_compute.trans h_final_alg)

end Elliptic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/UniformChartBounds/FiberNorm/ChartBound.lean ======
