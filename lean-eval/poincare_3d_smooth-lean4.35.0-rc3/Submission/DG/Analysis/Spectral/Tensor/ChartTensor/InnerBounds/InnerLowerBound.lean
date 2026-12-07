-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Tensor/Estimates/ChristoffelCorrection/ChristoffelBound.lean, DifferentialGeometry/Analysis/Spectral/Tensor/ChartTensor/Inner/InnerJointCont.lean, DifferentialGeometry/Analysis/Spectral/Tensor/ChartTensor/InnerBounds/InnerLowerBound.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Order.Compact
import Submission.DG.Geometry.Connection.LeviCivita.Chart.Local
import Submission.DG.Geometry.Connection.LeviCivita.Chart.Metric
import Submission.DG.Analysis.Integration.Measure.Riemannian.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Submission.DG.Analysis.Spectral.Tensor.ChartTensor.Inner.InnerBridge
import Submission.DG.Tensor.RSTensor.Defs
import Mathlib.Topology.MetricSpace.ProperSpace

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/Estimates/ChristoffelCorrection/ChristoffelBound.lean ======
section

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set Filter Topology
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure

omit [NeZero (Module.finrank ℝ E)] in
theorem chartImage_pouTsupport_isCompact
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] (α : M) :
    IsCompact ((extChartAt I α) ''
      (tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x))) := by
  classical
  have h_tsupp_compact : IsCompact (tsupport
      (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) :=
    (isClosed_tsupport _).isCompact
  have h_tsupp_sub_source :
      tsupport (fun x : M =>
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ⊆
        (chartAt H α).source :=
    (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M) α
  have h_tsupp_sub_extSource :
      tsupport (fun x : M =>
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ⊆
        (extChartAt I α).source := by
    intro x hx
    rw [extChartAt_source]
    exact h_tsupp_sub_source hx
  have h_cont :
      ContinuousOn (extChartAt I α : M → E)
        (tsupport (fun x : M =>
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) :=
    (continuousOn_extChartAt α).mono h_tsupp_sub_extSource
  exact h_tsupp_compact.image_of_continuousOn h_cont

omit [NeZero (Module.finrank ℝ E)] in
theorem chartImage_pouTsupport_subset_target
    [T2Space M] [SigmaCompactSpace M] (α : M) :
    (extChartAt I α) ''
      (tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) ⊆
      (extChartAt I α).target := by
  classical
  rintro y ⟨x, hx, rfl⟩
  have h_tsupp_sub_source :
      tsupport (fun x : M =>
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ⊆
        (chartAt H α).source :=
    (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M) α
  have hx_source : x ∈ (extChartAt I α).source := by
    rw [extChartAt_source]
    exact h_tsupp_sub_source hx
  exact (extChartAt I α).map_source hx_source

omit [NeZero (Module.finrank ℝ E)] in
theorem chartImage_pouTsupport_subset_interior_target
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] (α : M) :
    (extChartAt I α) ''
      (tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) ⊆
      interior ((extChartAt I α).target : Set E) := by
  have h_open : IsOpen ((extChartAt I α).target : Set E) :=
    isOpen_extChartAt_target (I := I) α
  rw [h_open.interior_eq]
  exact chartImage_pouTsupport_subset_target (I := I) (M := M) α

theorem chartChristoffel_bdd_on_compact
    (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set E} (hK_compact : IsCompact K)
    (hK_sub_interior : K ⊆ interior ((extChartAt I α).target : Set E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : E,
      y ∈ K →
        ∀ i j k : Fin (Module.finrank ℝ E),
          |chartChristoffel (I := I) g α i j k y| ≤ C := by
  classical
  have h_cont :
      ∀ i j k : Fin (Module.finrank ℝ E),
        ContinuousOn (fun y : E => |chartChristoffel (I := I) g α i j k y|) K := by
    intro i j k
    have h_smooth :
        ContDiffOn ℝ ∞ (chartChristoffel (I := I) g α i j k)
          (interior ((extChartAt I α).target : Set E)) :=
      chartChristoffel_contDiffOn_interior (I := I) g α i j k
    have h_cont_int :
        ContinuousOn (chartChristoffel (I := I) g α i j k)
          (interior ((extChartAt I α).target : Set E)) :=
      h_smooth.continuousOn
    have h_cont_K :
        ContinuousOn (chartChristoffel (I := I) g α i j k) K :=
      h_cont_int.mono hK_sub_interior
    exact continuous_abs.continuousOn.comp h_cont_K (mapsTo_image _ _)
  have h_bound :
      ∀ i j k : Fin (Module.finrank ℝ E),
        ∃ Cijk : ℝ, 0 ≤ Cijk ∧
          ∀ y ∈ K, |chartChristoffel (I := I) g α i j k y| ≤ Cijk := by
    intro i j k
    by_cases hKne : K.Nonempty
    · obtain ⟨y₀, hy₀_mem, hy₀_max⟩ :=
        hK_compact.exists_isMaxOn hKne (h_cont i j k)
      refine ⟨|chartChristoffel (I := I) g α i j k y₀|, abs_nonneg _, ?_⟩
      intro y hy
      exact hy₀_max hy
    · refine ⟨0, le_refl _, ?_⟩
      intro y hy
      exact absurd hy (by
        rw [Set.not_nonempty_iff_eq_empty] at hKne
        rw [hKne]
        exact Set.notMem_empty y)
  choose Cijk hCijk_nonneg hCijk_bd using h_bound
  set s : Finset (Fin (Module.finrank ℝ E) ×
      Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) :=
    Finset.univ with hs_def
  set C : ℝ :=
    s.sup' (by
      refine Finset.univ_nonempty_iff.mpr ?_
      have : Nonempty (Fin (Module.finrank ℝ E)) :=
        ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
      exact ⟨⟨this.some, this.some, this.some⟩⟩)
      (fun p => Cijk p.1 p.2.1 p.2.2) with hC_def
  refine ⟨C, ?_, ?_⟩
  · have hne : s.Nonempty := by
      refine Finset.univ_nonempty_iff.mpr ?_
      have : Nonempty (Fin (Module.finrank ℝ E)) :=
        ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
      exact ⟨⟨this.some, this.some, this.some⟩⟩
    obtain ⟨p₀, hp₀_mem⟩ := hne
    refine (hCijk_nonneg p₀.1 p₀.2.1 p₀.2.2).trans ?_
    exact Finset.le_sup' (fun p => Cijk p.1 p.2.1 p.2.2) hp₀_mem
  · intro y hy i j k
    refine (hCijk_bd i j k y hy).trans ?_
    have hp_mem : (i, j, k) ∈ s := Finset.mem_univ _
    exact Finset.le_sup' (fun p => Cijk p.1 p.2.1 p.2.2) hp_mem

theorem chartChristoffel_bdd_on_pou_tsupport
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : E,
      y ∈ (extChartAt I α) ''
        (tsupport (fun x : M =>
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) →
        ∀ i j k : Fin (Module.finrank ℝ E),
          |chartChristoffel (I := I) g α i j k y| ≤ C :=
  chartChristoffel_bdd_on_compact (I := I) (M := M) g α
    (chartImage_pouTsupport_isCompact (I := I) (M := M) α)
    (chartImage_pouTsupport_subset_interior_target (I := I) (M := M) α)

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/Estimates/ChristoffelCorrection/ChristoffelBound.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/ChartTensor/Inner/InnerJointCont.lean ======
section



noncomputable section


open Bundle Set IsManifold ContinuousLinearMap
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Tensor
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section Algebra

private lemma chartTensorInnerPointwise_rs_model_basis_expand
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α b : M)
    {ι : Type*} [Fintype ι]
    (basis : Module.Basis ι ℝ (TensorRSModel r s ℝ E))
    (T : TensorRSModel r s ℝ E) :
    chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b T T =
      ∑ i : ι, ∑ j : ι,
        (basis.coord i T) * (basis.coord j T) *
          chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
            (basis i) (basis j) := by
  classical
  set a : ι → ℝ := fun i => basis.coord i T with ha_def
  have hT : T = ∑ i : ι, a i • basis i := by
    have hrepr := basis.linearCombination_repr T
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype] at hrepr
    · exact hrepr.symm
    · intros; rw [zero_smul]
  have hgen_left : ∀ (S : TensorRSModel r s ℝ E),
      chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
        (∑ i : ι, a i • basis i) S =
        ∑ i : ι, (a i) *
          chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
            (basis i) S := by
    intro S
    let LL : TensorRSModel r s ℝ E →ₗ[ℝ] ℝ :=
      { toFun := fun T' =>
          chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b T' S
        map_add' := fun T₁ T₂ =>
          chartTensorInnerPointwise_rs_model_add_left
            (I := I) (M := M) g r s α b T₁ T₂ S
        map_smul' := fun c T' => by
          change chartTensorInnerPointwiseRsModel (I := I) (M := M)
              g r s α b (c • T') S = c • _
          rw [chartTensorInnerPointwise_rs_model_smul_left]
          rfl }
    have hLL_sum : LL (∑ i : ι, a i • basis i) = ∑ i : ι, LL (a i • basis i) :=
      map_sum LL _ _
    change LL _ = _
    rw [hLL_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [LL.map_smul]
    rfl
  have hgen_right : ∀ (i : ι),
      chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
        (basis i) (∑ j : ι, a j • basis j) =
        ∑ j : ι, (a j) *
          chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
            (basis i) (basis j) := by
    intro i
    let RR : TensorRSModel r s ℝ E →ₗ[ℝ] ℝ :=
      { toFun := fun S' =>
          chartTensorInnerPointwiseRsModel (I := I) (M := M)
            g r s α b (basis i) S'
        map_add' := fun S₁ S₂ =>
          chartTensorInnerPointwise_rs_model_add_right
            (I := I) (M := M) g r s α b (basis i) S₁ S₂
        map_smul' := fun c S' => by
          change chartTensorInnerPointwiseRsModel (I := I) (M := M)
              g r s α b (basis i) (c • S') = c • _
          rw [chartTensorInnerPointwise_rs_model_smul_right]
          rfl }
    have hRR_sum : RR (∑ j : ι, a j • basis j) = ∑ j : ι, RR (a j • basis j) :=
      map_sum RR _ _
    change RR _ = _
    rw [hRR_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [RR.map_smul]
    rfl
  calc chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b T T
      = chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
          (∑ i : ι, a i • basis i) (∑ j : ι, a j • basis j) := by rw [← hT]
    _ = ∑ i : ι, (a i) *
          chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
            (basis i) (∑ j : ι, a j • basis j) := hgen_left _
    _ = ∑ i : ι, (a i) *
          ∑ j : ι, (a j) *
            chartTensorInnerPointwiseRsModel (I := I) (M := M)
              g r s α b (basis i) (basis j) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [hgen_right i]
    _ = ∑ i : ι, ∑ j : ι, (a i) * (a j) *
          chartTensorInnerPointwiseRsModel (I := I) (M := M)
            g r s α b (basis i) (basis j) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro j _
          ring

end Algebra

section JointCont

variable [NeZero (Module.finrank ℝ E)]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartTensorInnerPointwise_rs_model_quadratic_continuousOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ContinuousOn
      (fun bT : M × TensorRSModel r s ℝ E =>
          chartTensorInnerPointwiseRsModel (I := I) (M := M)
            g r s α bT.1 bT.2 bT.2)
      ((trivializationAt E (TangentSpace I) α).baseSet ×ˢ Set.univ) := by
  classical
  let ι := Fin (Module.finrank ℝ (TensorRSModel r s ℝ E))
  let basis : Module.Basis ι ℝ (TensorRSModel r s ℝ E) :=
    Module.finBasis ℝ (TensorRSModel r s ℝ E)
  let φ : ι → (TensorRSModel r s ℝ E →ₗ[ℝ] ℝ) := fun i => basis.coord i
  have hφ_cont : ∀ i, Continuous (φ i) := fun i =>
    LinearMap.continuous_of_finiteDimensional (φ i)
  set baseSet : Set M := (trivializationAt E (TangentSpace I) α).baseSet
    with hbaseSet_def
  have hF_cont : ∀ i j : ι,
      ContinuousOn
        (fun b : M => chartTensorInnerPointwiseRsModel
          (I := I) (M := M) g r s α b (basis i) (basis j))
        baseSet := fun i j =>
    (chartTensorInnerPointwise_rs_model_contMDiffOn
        (I := I) (M := M) g r s α (basis i) (basis j)).continuousOn
  have hexpand : ∀ b T,
      chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b T T =
        ∑ i : ι, ∑ j : ι,
          (φ i T) * (φ j T) *
            chartTensorInnerPointwiseRsModel
              (I := I) (M := M) g r s α b (basis i) (basis j) := by
    intro b T
    exact
      chartTensorInnerPointwise_rs_model_basis_expand
        (I := I) (M := M) g r s α b basis T
  have hcontOn :
      ContinuousOn
        (fun bT : M × TensorRSModel r s ℝ E =>
            ∑ i : ι, ∑ j : ι,
              (φ i bT.2) * (φ j bT.2) *
                chartTensorInnerPointwiseRsModel
                  (I := I) (M := M) g r s α bT.1 (basis i) (basis j))
        (baseSet ×ˢ Set.univ) := by
    refine continuousOn_finsetSum _ ?_
    intro i _
    refine continuousOn_finsetSum _ ?_
    intro j _
    have hφi : ContinuousOn
        (fun bT : M × TensorRSModel r s ℝ E => φ i bT.2)
        (baseSet ×ˢ Set.univ) :=
      ((hφ_cont i).comp continuous_snd).continuousOn
    have hφj : ContinuousOn
        (fun bT : M × TensorRSModel r s ℝ E => φ j bT.2)
        (baseSet ×ˢ Set.univ) :=
      ((hφ_cont j).comp continuous_snd).continuousOn
    have hF : ContinuousOn
        (fun bT : M × TensorRSModel r s ℝ E =>
          chartTensorInnerPointwiseRsModel
            (I := I) (M := M) g r s α bT.1 (basis i) (basis j))
        (baseSet ×ˢ Set.univ) :=
      (hF_cont i j).comp continuousOn_fst (fun _ hp => hp.1)
    exact (hφi.mul hφj).mul hF
  refine hcontOn.congr ?_
  intro bT _
  exact (hexpand bT.1 bT.2)

end JointCont

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/ChartTensor/Inner/InnerJointCont.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/ChartTensor/InnerBounds/InnerLowerBound.lean ======
section

open DifferentialGeometry.TensorMetric
  (tensorInnerPointwise
    tensorInnerPointwise_eq_zero_iff
    tensorInnerPointwise_nonneg)
open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Set IsManifold ContinuousLinearMap Metric
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Tensor0SRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section TwistInvertible

noncomputable def chartRSTwistInv
    (α : M) (b : M) (r s : ℕ) (T : TensorRSModel r s ℝ E) :
    TensorRSModel r s ℝ E :=
  (ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin s => chartTrivializationLinearMapSymm (I := I) (M := M) α b)).comp <|
    T.comp
      ((ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b)))

@[simp]
lemma chartRSTwistInv_apply
    (α b : M) (r s : ℕ) (T : TensorRSModel r s ℝ E)
    (α' : Tensor0SModel r ℝ E) :
    chartRSTwistInv (I := I) (M := M) α b r s T α' =
      (T (α'.compContinuousLinearMap
            (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α
              b))).compContinuousLinearMap
        (fun _ : Fin s => chartTrivializationLinearMapSymm (I := I) (M := M) α b) := by
  rfl

lemma chartRSTwistInv_chartRSTwist
    (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (r s : ℕ) (T : TensorRSModel r s ℝ E) :
    chartRSTwistInv (I := I) (M := M) α b r s
        (chartRSTwist (I := I) (M := M) α b r s T) = T := by
  classical
  refine ContinuousLinearMap.ext ?_
  intro α'
  rw [chartRSTwistInv_apply, chartRSTwist_apply]
  refine ContinuousMultilinearMap.ext ?_
  intro w
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hα' :
      (α'.compContinuousLinearMap
          (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α
            b)).compContinuousLinearMap
        (fun _ : Fin r => chartTrivializationLinearMapSymm (I := I) (M := M) α b) = α' := by
    refine ContinuousMultilinearMap.ext ?_
    intro v
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1
    funext k
    exact chartJ_chartJinv (I := I) (M := M) α hb (v k)
  rw [hα']
  congr 1
  funext k
  exact chartJ_chartJinv (I := I) (M := M) α hb (w k)

lemma chartRSTwist_chartRSTwistInv
    (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (r s : ℕ) (T : TensorRSModel r s ℝ E) :
    chartRSTwist (I := I) (M := M) α b r s
        (chartRSTwistInv (I := I) (M := M) α b r s T) = T := by
  classical
  refine ContinuousLinearMap.ext ?_
  intro α'
  rw [chartRSTwist_apply, chartRSTwistInv_apply]
  have hinner :
      (α'.compContinuousLinearMap
          (fun _ : Fin r => chartTrivializationLinearMapSymm (I := I) (M := M) α
            b)).compContinuousLinearMap
        (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b) = α' := by
    refine ContinuousMultilinearMap.ext ?_
    intro v
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1
    funext k
    exact chartJinv_chartJ (I := I) (M := M) α hb (v k)
  rw [hinner]
  refine ContinuousMultilinearMap.ext ?_
  intro w
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext k
  exact chartJinv_chartJ (I := I) (M := M) α hb (w k)

lemma chartRSTwist_injective
    (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (r s : ℕ) :
    Function.Injective
      (chartRSTwist (I := I) (M := M) α b r s) := by
  intro T₀ T₁ h
  have h0 := chartRSTwistInv_chartRSTwist (I := I) (M := M) α hb r s T₀
  have h1 := chartRSTwistInv_chartRSTwist (I := I) (M := M) α hb r s T₁
  rw [← h0, ← h1, h]

lemma chartRSTwist_ne_zero
    (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (r s : ℕ) {T : TensorRSModel r s ℝ E} (hT : T ≠ 0) :
    chartRSTwist (I := I) (M := M) α b r s T ≠ 0 := by
  intro hzero
  have hround : chartRSTwistInv (I := I) (M := M) α b r s
      (chartRSTwist (I := I) (M := M) α b r s T) = T :=
    chartRSTwistInv_chartRSTwist (I := I) (M := M) α hb r s T
  have hzero_inv :
      chartRSTwistInv (I := I) (M := M) α b r s
        (0 : TensorRSModel r s ℝ E) = 0 := by
    classical
    refine ContinuousLinearMap.ext ?_
    intro α'
    rw [chartRSTwistInv_apply]
    change ((0 : TensorRSModel r s ℝ E)
        (α'.compContinuousLinearMap
          (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α
            b))).compContinuousLinearMap
        (fun _ : Fin s => chartTrivializationLinearMapSymm (I := I) (M := M) α b) = 0
    rw [show ((0 : TensorRSModel r s ℝ E)
          (α'.compContinuousLinearMap
            (fun _ : Fin r => chartTrivializationLinearMap (I := I) (M := M) α b))) =
            (0 : Tensor0SModel s ℝ E) from rfl]
    refine ContinuousMultilinearMap.ext ?_
    intro v
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    rfl
  rw [hzero, hzero_inv] at hround
  exact hT hround.symm

end TwistInvertible

section Positivity

lemma chartTensorInnerPointwise_rs_model_pos_of_ne_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    {T : TensorRSModel r s ℝ E} (hT : T ≠ 0) :
    0 < chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b T T := by
  classical
  rw [chartTensorInnerPointwise_rs_model_eq_tensorInnerPointwise
      (I := I) (M := M) g r s α hb T T]
  have hTwist_ne : chartRSTwist (I := I) (M := M) α b r s T ≠ 0 :=
    chartRSTwist_ne_zero (I := I) (M := M) α hb r s hT
  set Q : ℝ :=
    tensorInnerPointwise (I := I) (M := M) g r s b
      (chartRSTwist (I := I) (M := M) α b r s T)
      (chartRSTwist (I := I) (M := M) α b r s T)
  have hQ_nn : 0 ≤ Q :=
    tensorInnerPointwise_nonneg (I := I) (M := M) g r s b _
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have := (tensorInnerPointwise_eq_zero_iff (I := I) (M := M) g r s b
      (chartRSTwist (I := I) (M := M) α b r s T)).mp hQ0
    exact hTwist_ne this
  exact lt_of_le_of_ne hQ_nn (Ne.symm hQ_ne)

end Positivity

section Compactness

variable [CompactSpace M]

lemma pouTsupport_isCompact
    [T2Space M] [SigmaCompactSpace M] (α : M) :
    IsCompact (tsupport (fun x : M =>
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) :=
  (isClosed_tsupport _).isCompact

omit [CompactSpace M] in
lemma pouTsupport_subset_baseSet
    [T2Space M] [SigmaCompactSpace M] (α : M) :
    tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ⊆
      (trivializationAt E (TangentSpace I) α).baseSet := by
  intro x hx
  rw [DifferentialGeometry.Integral.Measure.trivializationAt_baseSet_eq_chartAt_source]
  exact (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M) α hx

end Compactness

section LowerBound

variable [NeZero (Module.finrank ℝ E)]
variable [T2Space M] [CompactSpace M]

omit [T2Space M] [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_chartTensorInnerPointwise_rs_model_lower_bound_on_compact
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {K_M : Set M} (hK_M_compact : IsCompact K_M)
    (hK_M_sub_baseSet :
      K_M ⊆ (trivializationAt E (TangentSpace I) α).baseSet) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ b : M, b ∈ K_M →
        ∀ T : TensorRSModel r s ℝ E, ‖T‖ = 1 →
          ε ≤ chartTensorInnerPointwiseRsModel (I := I) (M := M)
            g r s α b T T := by
  classical
  have : ProperSpace (TensorRSModel r s ℝ E) :=
    FiniteDimensional.proper_real (TensorRSModel r s ℝ E)
  set S_T : Set (TensorRSModel r s ℝ E) := Metric.sphere (0 : TensorRSModel r s ℝ E) 1
    with hS_T_def
  have hS_T_compact : IsCompact S_T :=
    isCompact_sphere (0 : TensorRSModel r s ℝ E) 1
  have hS_T_norm : ∀ T : TensorRSModel r s ℝ E, T ∈ S_T → ‖T‖ = 1 := by
    intro T hT
    rw [hS_T_def, Metric.mem_sphere, dist_zero_right] at hT
    exact hT
  have hS_T_ne_zero : ∀ T : TensorRSModel r s ℝ E, T ∈ S_T → T ≠ 0 := by
    intro T hT hT0
    have : ‖T‖ = 1 := hS_T_norm T hT
    rw [hT0, norm_zero] at this
    exact one_ne_zero this.symm
  set K : Set (M × TensorRSModel r s ℝ E) := K_M ×ˢ S_T with hK_def
  have hK_compact : IsCompact K := hK_M_compact.prod hS_T_compact
  set Q : M × TensorRSModel r s ℝ E → ℝ := fun bT =>
    chartTensorInnerPointwiseRsModel (I := I) (M := M)
      g r s α bT.1 bT.2 bT.2 with hQ_def
  have hQ_contOn_full :
      ContinuousOn Q
        ((trivializationAt E (TangentSpace I) α).baseSet ×ˢ Set.univ) :=
    chartTensorInnerPointwise_rs_model_quadratic_continuousOn
      (I := I) (M := M) g r s α
  have hK_sub_full :
      K ⊆ ((trivializationAt E (TangentSpace I) α).baseSet ×ˢ Set.univ) := by
    intro p hp
    refine ⟨hK_M_sub_baseSet hp.1, ?_⟩
    exact Set.mem_univ _
  have hQ_contOn : ContinuousOn Q K :=
    hQ_contOn_full.mono hK_sub_full
  by_cases hK_ne : K.Nonempty
  · obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
      hK_compact.exists_isMinOn hK_ne hQ_contOn
    have hp₀_M : p₀.1 ∈ K_M := hp₀_mem.1
    have hp₀_S : p₀.2 ∈ S_T := hp₀_mem.2
    have hp₀_base : p₀.1 ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
      hK_M_sub_baseSet hp₀_M
    have hp₀_ne : p₀.2 ≠ 0 := hS_T_ne_zero p₀.2 hp₀_S
    have hp₀_pos : 0 < Q p₀ :=
      chartTensorInnerPointwise_rs_model_pos_of_ne_zero
        (I := I) (M := M) g r s α hp₀_base hp₀_ne
    refine ⟨Q p₀, hp₀_pos, ?_⟩
    intro b hb T hT_norm
    have hT_mem : T ∈ S_T := by
      rw [hS_T_def, Metric.mem_sphere, dist_zero_right]
      exact hT_norm
    have hp_mem : (b, T) ∈ K := ⟨hb, hT_mem⟩
    have := hp₀_min hp_mem
    exact this
  · refine ⟨1, one_pos, ?_⟩
    intro b hb T hT_norm
    have hT_mem : T ∈ S_T := by
      rw [hS_T_def, Metric.mem_sphere, dist_zero_right]
      exact hT_norm
    have hp_mem : (b, T) ∈ K := ⟨hb, hT_mem⟩
    exact absurd ⟨(b, T), hp_mem⟩ hK_ne

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_chartTensorInnerPointwise_rs_model_lower_bound_on_pouTsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ b : M, b ∈ tsupport (fun x : M =>
          ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ∀ T : TensorRSModel r s ℝ E, ‖T‖ = 1 →
          ε ≤ chartTensorInnerPointwiseRsModel (I := I) (M := M)
            g r s α b T T :=
  exists_chartTensorInnerPointwise_rs_model_lower_bound_on_compact
    (I := I) (M := M) g r s α
    (pouTsupport_isCompact (I := I) (M := M) α)
    (pouTsupport_subset_baseSet (I := I) (M := M) α)

end LowerBound

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/ChartTensor/InnerBounds/InnerLowerBound.lean ======
