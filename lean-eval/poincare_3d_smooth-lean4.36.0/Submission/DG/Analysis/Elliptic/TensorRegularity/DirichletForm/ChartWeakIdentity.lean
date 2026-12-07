-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/TensorRegularity/InteriorRegularity/PrincipalForm.lean, DifferentialGeometry/Analysis/Elliptic/TensorRegularity/DirichletForm/CovChartMetricGramInv.lean, DifferentialGeometry/Analysis/Elliptic/TensorRegularity/DirichletForm/RotatedTestSection.lean, DifferentialGeometry/Analysis/Elliptic/TensorRegularity/DirichletForm/ChartWeakIdentity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Elliptic.TensorRegularity.Defs
import Submission.DG.Analysis.Elliptic.Operator.ChartLocalLaplacian
import Submission.DG.Analysis.Elliptic.TensorRegularity.CovDeriv.ChartFormLowerOrder

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/TensorRegularity/InteriorRegularity/PrincipalForm.lean ======
section

open DifferentialGeometry.Geometry.Curvature


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace TensorRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open DifferentialGeometry.Analysis.Laplacian.MetricExtension

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [NeZero (Module.finrank ℝ E)] in
theorem weightedInvGramEuclid_eq_weightedInvGramOnEuclid
    (g : SmoothRiemannianMetric I M) (α : M)
    (k l : Fin (Module.finrank ℝ E)) :
    weightedInvGramEuclid (I := I) g α k l =
      weightedInvGramOnEuclid (I := I) g α k l :=
  rfl

theorem exists_tensorPrincipalForm
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ B : SmoothEllipticBilinearForm (Module.finrank ℝ E) (Set.univ : Set EuclN),
      (∀ y ∈ K, ∀ i j : Fin (Module.finrank ℝ E),
        B.a y i j = weightedInvGramEuclid (I := I) g α i j y) ∧
      B.c = (fun _ : EuclN => (0 : ℝ)) := by
  obtain ⟨_, _, _, _, _, B, hB_agree, hB_c⟩ :=
    exists_smooth_metric_extension (I := I) (M := M) g α hK hK_target
  exact ⟨B, hB_agree, hB_c⟩

def tensorPrincipalForm
    [I.Boundaryless] (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    SmoothEllipticBilinearForm (Module.finrank ℝ E) (Set.univ : Set EuclN) :=
  Classical.choose (exists_tensorPrincipalForm (I := I) (M := M) g α hK hK_target)

theorem tensorPrincipalForm_spec
    [I.Boundaryless] (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    (∀ y ∈ K, ∀ i j : Fin (Module.finrank ℝ E),
        (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).a y i j =
          weightedInvGramEuclid (I := I) g α i j y) ∧
      (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).c =
        (fun _ : EuclN => (0 : ℝ)) :=
  Classical.choose_spec (exists_tensorPrincipalForm (I := I) (M := M) g α hK hK_target)

theorem tensorPrincipalForm_a_eq_weightedInvGramEuclid
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    {y : EuclN} (hy : y ∈ K) (i j : Fin (Module.finrank ℝ E)) :
    (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).a y i j =
      weightedInvGramEuclid (I := I) g α i j y := by
  exact (tensorPrincipalForm_spec (I := I) (M := M) g α hK hK_target).1 y hy i j

theorem tensorPrincipalForm_c
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).c =
      (fun _ : EuclN => (0 : ℝ)) := by
  exact (tensorPrincipalForm_spec (I := I) (M := M) g α hK hK_target).2

theorem tensorPrincipalForm_c_apply
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (y : EuclN) :
    (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).c y = 0 := by
  rw [tensorPrincipalForm_c (I := I) (M := M) g α hK hK_target]

theorem tensorPrincipalForm_eq_scalar_metric_form
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ B : SmoothEllipticBilinearForm (Module.finrank ℝ E) (Set.univ : Set EuclN),
      B = tensorPrincipalForm (I := I) (M := M) g α hK hK_target ∧
      (∀ y ∈ K, ∀ i j : Fin (Module.finrank ℝ E),
        B.a y i j = weightedInvGramEuclid (I := I) g α i j y) ∧
      B.c = (fun _ : EuclN => (0 : ℝ)) := by
  exact ⟨tensorPrincipalForm (I := I) (M := M) g α hK hK_target, rfl,
    tensorPrincipalForm_spec (I := I) (M := M) g α hK hK_target⟩

theorem tensorPrincipalForm_symm
    [I.Boundaryless] (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (y : EuclN) (i j : Fin (Module.finrank ℝ E)) :
    (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).a y i j =
      (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).a y j i :=
  (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).symm y i j

theorem tensorPrincipalForm_lam_pos
    [I.Boundaryless] (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    0 < (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).lam :=
  (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).ellipticity_pos

theorem tensorPrincipalForm_coercive
    [I.Boundaryless] (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (y : EuclN) (ξ : EuclN) :
    (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).lam * ‖ξ‖ ^ 2 ≤
      ⟪ξ, DeGiorgi.matMulE
        ((tensorPrincipalForm (I := I) (M := M) g α hK hK_target).a y) ξ⟫_ℝ :=
  (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).coercive y
    (Set.mem_univ y) ξ

end TensorRegularity
end Laplacian
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/TensorRegularity/InteriorRegularity/PrincipalForm.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/TensorRegularity/DirichletForm/CovChartMetricGramInv.lean ======
section

open DifferentialGeometry.Geometry.Curvature


noncomputable section


open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators Matrix
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace TensorRegularity


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

abbrev CompIdx (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r s : ℕ) : Type _ :=
  (Fin r → Fin (Module.finrank ℝ E)) × (Fin s → Fin (Module.finrank ℝ E))

noncomputable def covChartMetricGramMatrix
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    Matrix (CompIdx E r s) (CompIdx E r s) ℝ :=
  Matrix.of (fun P Q => covChartMetricGram (I := I) (M := M) g r s α P Q y)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma covChartMetricGramMatrix_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (P Q : CompIdx E r s) :
    covChartMetricGramMatrix (I := I) (M := M) g r s α y P Q =
      covChartMetricGram (I := I) (M := M) g r s α P Q y := rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem covChartMetricGramMatrix_isSymm
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    (covChartMetricGramMatrix (I := I) (M := M) g r s α y).IsSymm := by
  refine Matrix.IsSymm.ext (fun P Q => ?_)
  rw [covChartMetricGramMatrix_apply, covChartMetricGramMatrix_apply]
  exact covChartMetricGram_symm (I := I) (M := M) g r s α Q P y

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartInner_eq_gramMatrix_quadratic
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (X Y : TensorRSModel r s ℝ E) :
    chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) X Y =
      ∑ P : CompIdx E r s, ∑ Q : CompIdx E r s,
        covChartMetricGramMatrix (I := I) (M := M) g r s α y P Q *
          (tensorChartComponentProjection (E := E) r s P.1 P.2 X *
            tensorChartComponentProjection (E := E) r s Q.1 Q.2 Y) := by
  classical
  have hX : X = ∑ P : CompIdx E r s,
      tensorChartComponentProjection (E := E) r s P.1 P.2 X •
        tensorChartBasisElement (E := E) r s P.1 P.2 := by
    rw [Fintype.sum_prod_type
      (f := fun P : CompIdx E r s =>
        tensorChartComponentProjection (E := E) r s P.1 P.2 X •
          tensorChartBasisElement (E := E) r s P.1 P.2)]
    exact tensorRSModel_eq_sum_basis (E := E) r s X
  have hY : Y = ∑ Q : CompIdx E r s,
      tensorChartComponentProjection (E := E) r s Q.1 Q.2 Y •
        tensorChartBasisElement (E := E) r s Q.1 Q.2 := by
    rw [Fintype.sum_prod_type
      (f := fun Q : CompIdx E r s =>
        tensorChartComponentProjection (E := E) r s Q.1 Q.2 Y •
          tensorChartBasisElement (E := E) r s Q.1 Q.2)]
    exact tensorRSModel_eq_sum_basis (E := E) r s Y
  conv_lhs => rw [hX]
  rw [show chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
        (∑ P : CompIdx E r s,
          tensorChartComponentProjection (E := E) r s P.1 P.2 X •
            tensorChartBasisElement (E := E) r s P.1 P.2) Y =
      ∑ P : CompIdx E r s,
        tensorChartComponentProjection (E := E) r s P.1 P.2 X *
          chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
            (tensorChartBasisElement (E := E) r s P.1 P.2) Y from ?_]
  · refine Finset.sum_congr rfl (fun P _ => ?_)
    rw [show chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
          (tensorChartBasisElement (E := E) r s P.1 P.2) Y =
        chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
          (tensorChartBasisElement (E := E) r s P.1 P.2)
          (∑ Q : CompIdx E r s,
            tensorChartComponentProjection (E := E) r s Q.1 Q.2 Y •
              tensorChartBasisElement (E := E) r s Q.1 Q.2) from by rw [← hY]]
    rw [show chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
          (tensorChartBasisElement (E := E) r s P.1 P.2)
          (∑ Q : CompIdx E r s,
            tensorChartComponentProjection (E := E) r s Q.1 Q.2 Y •
              tensorChartBasisElement (E := E) r s Q.1 Q.2) =
        ∑ Q : CompIdx E r s,
          tensorChartComponentProjection (E := E) r s Q.1 Q.2 Y *
            chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
              (tensorChartBasisElement (E := E) r s P.1 P.2)
              (tensorChartBasisElement (E := E) r s Q.1 Q.2) from ?_]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun Q _ => ?_)
      rw [covChartMetricGramMatrix_apply, covChartMetricGram_def]
      ring
    · induction (Finset.univ : Finset (CompIdx E r s)) using Finset.induction with
      | empty =>
          rw [Finset.sum_empty, Finset.sum_empty]
          rw [show (0 : TensorRSModel r s ℝ E) =
              (0 : ℝ) • tensorChartBasisElement (E := E) r s P.1 P.2 from
            (zero_smul ℝ _).symm]
          rw [chartTensorInnerPointwise_rs_model_smul_right, zero_mul]
      | insert Q A hQ ih =>
          rw [Finset.sum_insert hQ, Finset.sum_insert hQ]
          rw [chartTensorInnerPointwise_rs_model_add_right,
            chartTensorInnerPointwise_rs_model_smul_right, ih]
  · induction (Finset.univ : Finset (CompIdx E r s)) using Finset.induction with
    | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        rw [show (0 : TensorRSModel r s ℝ E) =
            (0 : ℝ) • (0 : TensorRSModel r s ℝ E) from
          (smul_zero (0 : ℝ)).symm]
        rw [chartTensorInnerPointwise_rs_model_smul_left, zero_mul]
    | insert P A hP ih =>
        rw [Finset.sum_insert hP, Finset.sum_insert hP]
        rw [chartTensorInnerPointwise_rs_model_add_left,
          chartTensorInnerPointwise_rs_model_smul_left, ih]

private noncomputable def gramCoeffTensor (r s : ℕ) (v : CompIdx E r s → ℝ) :
    TensorRSModel r s ℝ E :=
  ∑ P : CompIdx E r s, v P • tensorChartBasisElement (E := E) r s P.1 P.2

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
private lemma tensorChartComponentProjection_gramCoeffTensor (r s : ℕ)
    (v : CompIdx E r s → ℝ) (P₀ : CompIdx E r s) :
    tensorChartComponentProjection (E := E) r s P₀.1 P₀.2
        (gramCoeffTensor (E := E) r s v) = v P₀ := by
  classical
  rw [gramCoeffTensor, map_sum]
  rw [Finset.sum_eq_single P₀]
  · rw [map_smul, smul_eq_mul,
      tensorChartComponentProjection_basisElement (E := E) r s P₀.1 P₀.1 P₀.2 P₀.2]
    simp
  · intro P _ hP
    rw [map_smul, smul_eq_mul,
      tensorChartComponentProjection_basisElement (E := E) r s P₀.1 P.1 P₀.2 P.2]
    by_cases h1 : P₀.1 = P.1
    · by_cases h2 : P.2 = P₀.2
      · have hPP₀ : P = P₀ := Prod.ext h1.symm h2
        exact absurd hPP₀ hP
      · rw [ite_eq_right h2, mul_zero, mul_zero]
    · rw [ite_eq_right h1, zero_mul, mul_zero]
  · intro hP₀
    exact absurd (Finset.mem_univ P₀) hP₀

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma gramCoeffTensor_ne_zero (r s : ℕ) {v : CompIdx E r s → ℝ}
    (hv : v ≠ 0) :
    gramCoeffTensor (E := E) r s v ≠ 0 := by
  intro hzero
  apply hv
  funext P₀
  have hproj := tensorChartComponentProjection_gramCoeffTensor (E := E) r s v P₀
  rw [hzero, map_zero] at hproj
  exact hproj.symm

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma gramMatrix_star_dotProduct_mulVec
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (v : CompIdx E r s → ℝ) :
    star v ⬝ᵥ (covChartMetricGramMatrix (I := I) (M := M) g r s α y *ᵥ v) =
      ∑ P : CompIdx E r s, ∑ Q : CompIdx E r s,
        v P * covChartMetricGramMatrix (I := I) (M := M) g r s α y P Q *
          v Q := by
  classical
  change (∑ P : CompIdx E r s,
      star v P * (covChartMetricGramMatrix (I := I) (M := M) g r s α y *ᵥ v) P) =
    ∑ P : CompIdx E r s, ∑ Q : CompIdx E r s,
      v P * covChartMetricGramMatrix (I := I) (M := M) g r s α y P Q * v Q
  refine Finset.sum_congr rfl (fun P _ => ?_)
  change star (v P) *
      (∑ Q : CompIdx E r s,
        covChartMetricGramMatrix (I := I) (M := M) g r s α y P Q * v Q) =
    ∑ Q : CompIdx E r s,
      v P * covChartMetricGramMatrix (I := I) (M := M) g r s α y P Q * v Q
  rw [Finset.mul_sum, star_trivial]
  refine Finset.sum_congr rfl (fun Q _ => ?_)
  ring

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covChartMetricGramMatrix_posDef
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    (covChartMetricGramMatrix (I := I) (M := M) g r s α y).PosDef := by
  classical
  set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hb_def
  have hb_chart : b ∈ (chartAt H α).source :=
    symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) α hy
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]; exact hb_chart
  have hSymm : (covChartMetricGramMatrix (I := I) (M := M) g r s α y).IsSymm :=
    covChartMetricGramMatrix_isSymm (I := I) (M := M) g r s α y
  have hHerm :
      (covChartMetricGramMatrix (I := I) (M := M) g r s α y).IsHermitian := by
    refine Matrix.IsHermitian.ext (fun P Q => ?_)
    rw [star_trivial]
    exact hSymm.apply P Q
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm (fun v hv => ?_)
  rw [gramMatrix_star_dotProduct_mulVec (I := I) (M := M) g r s α y v]
  have hquad := chartInner_eq_gramMatrix_quadratic (I := I) (M := M) g r s α
    (y := y) (gramCoeffTensor (E := E) r s v) (gramCoeffTensor (E := E) r s v)
  have hsum_eq :
      (∑ P : CompIdx E r s, ∑ Q : CompIdx E r s,
          covChartMetricGramMatrix (I := I) (M := M) g r s α y P Q *
            (tensorChartComponentProjection (E := E) r s P.1 P.2
                (gramCoeffTensor (E := E) r s v) *
              tensorChartComponentProjection (E := E) r s Q.1 Q.2
                (gramCoeffTensor (E := E) r s v))) =
        ∑ P : CompIdx E r s, ∑ Q : CompIdx E r s,
          v P * covChartMetricGramMatrix (I := I) (M := M) g r s α y P Q *
            v Q := by
    refine Finset.sum_congr rfl (fun P _ => ?_)
    refine Finset.sum_congr rfl (fun Q _ => ?_)
    rw [tensorChartComponentProjection_gramCoeffTensor (E := E) r s v P,
      tensorChartComponentProjection_gramCoeffTensor (E := E) r s v Q]
    ring
  rw [hsum_eq] at hquad
  rw [← hquad, ← hb_def]
  exact chartTensorInnerPointwise_rs_model_pos_of_ne_zero (I := I) (M := M)
    g r s α hb_base (gramCoeffTensor_ne_zero (E := E) r s hv)

noncomputable def covChartMetricGramInv
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    Matrix (CompIdx E r s) (CompIdx E r s) ℝ :=
  (covChartMetricGramMatrix (I := I) (M := M) g r s α y)⁻¹

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma covChartMetricGramMatrix_det_pos
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    0 < (covChartMetricGramMatrix (I := I) (M := M) g r s α y).det :=
  (covChartMetricGramMatrix_posDef (I := I) (M := M) g r s α hy).det_pos

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covChartMetricGramInv_mul
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    covChartMetricGramInv (I := I) (M := M) g r s α y *
        covChartMetricGramMatrix (I := I) (M := M) g r s α y = 1 := by
  rw [covChartMetricGramInv]
  exact Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr
      (ne_of_gt (covChartMetricGramMatrix_det_pos (I := I) (M := M) g r s α hy)))

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem mul_covChartMetricGramInv
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    covChartMetricGramMatrix (I := I) (M := M) g r s α y *
        covChartMetricGramInv (I := I) (M := M) g r s α y = 1 := by
  rw [covChartMetricGramInv]
  exact Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr
      (ne_of_gt (covChartMetricGramMatrix_det_pos (I := I) (M := M) g r s α hy)))

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma covChartMetricGramMatrix_entry_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P Q : CompIdx E r s) :
    ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        covChartMetricGramMatrix (I := I) (M := M) g r s α y P Q)
      (chartTargetEuclid (I := I) (M := M) α) :=
  covChartMetricGram_contDiffOn (I := I) (M := M) g r s α P Q

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma covChartMetricGramMatrix_det_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        (covChartMetricGramMatrix (I := I) (M := M) g r s α y).det)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hexp :
      (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
          (covChartMetricGramMatrix (I := I) (M := M) g r s α y).det)
        = fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
            ∑ σ : Equiv.Perm (CompIdx E r s),
              (Equiv.Perm.sign σ : ℝ) *
                ∏ P : CompIdx E r s,
                  covChartMetricGramMatrix (I := I) (M := M) g r s α y (σ P) P := by
    funext y
    rw [Matrix.det_apply]
    simp [Units.smul_def]
  rw [hexp]
  refine ContDiffOn.sum (fun σ _ => ?_)
  refine ContDiffOn.mul contDiffOn_const ?_
  refine contDiffOn_prod (fun P _ => ?_)
  exact covChartMetricGramMatrix_entry_contDiffOn (I := I) (M := M) g r s α
    (σ P) P

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma covChartMetricGramMatrix_adjugate_entry_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P Q : CompIdx E r s) :
    ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        (covChartMetricGramMatrix (I := I) (M := M) g r s α y).adjugate P Q)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hexp :
      (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
          (covChartMetricGramMatrix (I := I) (M := M) g r s α y).adjugate P Q)
        = fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
            ∑ σ : Equiv.Perm (CompIdx E r s),
              (Equiv.Perm.sign σ : ℝ) *
                ∏ K : CompIdx E r s,
                  (covChartMetricGramMatrix (I := I) (M := M) g r s α y).updateRow Q
                    (Pi.single P (1 : ℝ)) (σ K) K := by
    funext y
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    simp [Units.smul_def]
  rw [hexp]
  refine ContDiffOn.sum (fun σ _ => ?_)
  refine ContDiffOn.mul contDiffOn_const ?_
  refine contDiffOn_prod (fun K _ => ?_)
  by_cases hσK : σ K = Q
  · have heq :
        (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
            (covChartMetricGramMatrix (I := I) (M := M) g r s α y).updateRow Q
              (Pi.single P (1 : ℝ)) (σ K) K)
          = fun _ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
              (Pi.single (M := fun _ : CompIdx E r s => ℝ) P (1 : ℝ)) K := by
      funext y
      rw [hσK, Matrix.updateRow_self]
    rw [heq]
    exact contDiffOn_const
  · have heq :
        (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
            (covChartMetricGramMatrix (I := I) (M := M) g r s α y).updateRow Q
              (Pi.single P (1 : ℝ)) (σ K) K)
          = fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
              covChartMetricGramMatrix (I := I) (M := M) g r s α y (σ K) K := by
      funext y
      rw [Matrix.updateRow_ne hσK]
    rw [heq]
    exact covChartMetricGramMatrix_entry_contDiffOn (I := I) (M := M) g r s α
      (σ K) K

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covChartMetricGramInv_entry_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P Q : CompIdx E r s) :
    ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        covChartMetricGramInv (I := I) (M := M) g r s α y P Q)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hcongr : ∀ y ∈ chartTargetEuclid (I := I) (M := M) α,
      covChartMetricGramInv (I := I) (M := M) g r s α y P Q =
        ((covChartMetricGramMatrix (I := I) (M := M) g r s α y).det)⁻¹ *
          (covChartMetricGramMatrix (I := I) (M := M) g r s α y).adjugate P Q := by
    intro y hy
    rw [covChartMetricGramInv, Matrix.inv_def]
    rw [Matrix.smul_apply, smul_eq_mul]
    congr 1
    exact Ring.inverse_eq_inv _
  refine ContDiffOn.congr ?_ hcongr
  refine ContDiffOn.mul ?_
    (covChartMetricGramMatrix_adjugate_entry_contDiffOn (I := I) (M := M)
      g r s α P Q)
  intro y hy
  have hdet_pos := covChartMetricGramMatrix_det_pos (I := I) (M := M) g r s α hy
  have hdet_ne :
      (covChartMetricGramMatrix (I := I) (M := M) g r s α y).det ≠ 0 :=
    ne_of_gt hdet_pos
  have hsmooth_inv : ContDiffAt ℝ ∞ (fun u : ℝ => u⁻¹)
      (covChartMetricGramMatrix (I := I) (M := M) g r s α y).det :=
    contDiffAt_inv _ hdet_ne
  have h_at := covChartMetricGramMatrix_det_contDiffOn (I := I) (M := M)
    g r s α y hy
  exact hsmooth_inv.comp_contDiffWithinAt y h_at

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem covChartMetricGramInv_symm
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (P Q : CompIdx E r s) :
    covChartMetricGramInv (I := I) (M := M) g r s α y P Q =
      covChartMetricGramInv (I := I) (M := M) g r s α y Q P := by
  classical
  have hSymm : (covChartMetricGramMatrix (I := I) (M := M) g r s α y).IsSymm :=
    covChartMetricGramMatrix_isSymm (I := I) (M := M) g r s α y
  have hInvSymm : (covChartMetricGramInv (I := I) (M := M) g r s α y).IsSymm := by
    unfold Matrix.IsSymm
    rw [covChartMetricGramInv, Matrix.transpose_nonsing_inv, hSymm.eq]
  exact hInvSymm.apply Q P

end TensorRegularity
end Laplacian
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/TensorRegularity/DirichletForm/CovChartMetricGramInv.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/TensorRegularity/DirichletForm/RotatedTestSection.lean ======
section

open DifferentialGeometry.Geometry.Curvature


noncomputable section


open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators Matrix
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace TensorRegularity


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private noncomputable abbrev rsTriv (r s : ℕ) (α : M) :
    Bundle.Trivialization (TensorRSModel r s ℝ E)
      (Bundle.TotalSpace.proj :
        Bundle.TotalSpace (TensorRSModel r s ℝ E)
          (fun x : M => TensorRSSpace r s I x) → M) :=
  trivializationAt (TensorRSModel r s ℝ E)
    (fun x : M => TensorRSSpace r s I x) α

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma rsTriv_symmL_sum (r s : ℕ) (α b : M) {ι : Type*} (t : Finset ι)
    (u : ι → TensorRSModel r s ℝ E) :
    (rsTriv (I := I) (M := M) r s α).symmL ℝ b (∑ i ∈ t, u i) =
      ∑ i ∈ t, (rsTriv (I := I) (M := M) r s α).symmL ℝ b (u i) := by
  classical
  induction t using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, ContinuousLinearMap.map_zero]
  | insert i A hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ContinuousLinearMap.map_add, ih]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma rsTriv_baseSet (r s : ℕ) (α : M) :
    (rsTriv (I := I) (M := M) r s α).baseSet = (chartAt H α).source := by
  change ((trivializationAt (Tensor0SModel r ℝ E)
        (fun x : M => Tensor0SSpace r I x) α).baseSet) ∩
      ((trivializationAt (Tensor0SModel s ℝ E)
        (fun x : M => Tensor0SSpace s I x) α).baseSet) =
        (chartAt H α).source
  change (trivializationAt E (TangentSpace I) α).baseSet ∩
        (trivializationAt E (TangentSpace I) α).baseSet = (chartAt H α).source
  rw [Set.inter_self]
  rfl

noncomputable def chartBasisFiberSection (r s : ℕ) (α : M)
    (Q : CompIdx E r s) :
    (b : M) → TensorRSSpace r s I b :=
  fun b => (rsTriv (I := I) (M := M) r s α).symmL ℝ b
    (tensorChartBasisElement (E := E) r s Q.1 Q.2)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma continuousLinearMapAt_chartBasisFiberSection (r s : ℕ) (α : M)
    (Q : CompIdx E r s) {b : M} (hb : b ∈ (chartAt H α).source) :
    (rsTriv (I := I) (M := M) r s α).continuousLinearMapAt ℝ b
        (chartBasisFiberSection (I := I) (M := M) r s α Q b) =
      tensorChartBasisElement (E := E) r s Q.1 Q.2 := by
  have hb' : b ∈ (rsTriv (I := I) (M := M) r s α).baseSet := by
    rw [rsTriv_baseSet (I := I) (M := M) r s α]; exact hb
  exact Bundle.Trivialization.continuousLinearMapAt_symmL
    (rsTriv (I := I) (M := M) r s α) hb'
    (tensorChartBasisElement (E := E) r s Q.1 Q.2)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartBasisFiberSection_contMDiffOn (r s : ℕ) (α : M)
    (Q : CompIdx E r s) :
    ContMDiffOn I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun b : M =>
        Bundle.TotalSpace.mk' (TensorRSModel r s ℝ E) b
          (chartBasisFiberSection (I := I) (M := M) r s α Q b))
      ((chartAt H α).source) := by
  classical
  have hbase := rsTriv_baseSet (I := I) (M := M) r s α
  have hiff := (rsTriv (I := I) (M := M) r s α).contMDiffOn_section_baseSet_iff
    (s := chartBasisFiberSection (I := I) (M := M) r s α Q) (IB := I) (n := ∞)
  rw [hbase] at hiff
  refine hiff.mpr ?_
  refine ContMDiffOn.congr
    (contMDiffOn_const (c := tensorChartBasisElement (E := E) r s Q.1 Q.2)) ?_
  intro b hb
  have hb' : b ∈ (rsTriv (I := I) (M := M) r s α).baseSet := by
    rw [rsTriv_baseSet (I := I) (M := M) r s α]; exact hb
  rw [show ((rsTriv (I := I) (M := M) r s α)
        ⟨b, chartBasisFiberSection (I := I) (M := M) r s α Q b⟩).2 =
      (rsTriv (I := I) (M := M) r s α).continuousLinearMapAt ℝ b
        (chartBasisFiberSection (I := I) (M := M) r s α Q b) from by
    rw [Bundle.Trivialization.continuousLinearMapAt_apply,
      (rsTriv (I := I) (M := M) r s α).coe_linearMapAt_of_mem (R := ℝ) hb']]
  exact continuousLinearMapAt_chartBasisFiberSection
    (I := I) (M := M) r s α Q hb

noncomputable def chartBasisTensorSection
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (χ : M → ℝ)
    (_hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (_hχt : tsupport χ ⊆ (chartAt H α).source)
    (Q : CompIdx E r s) :
    SmoothCcTensor g r s where
  toSection :=
    { toFun := fun b => χ b • chartBasisFiberSection (I := I) (M := M) r s α Q b
      contMDiff_toFun := by
        exact ContMDiffOn.smul_section_of_tsupport
          (s := chartBasisFiberSection (I := I) (M := M) r s α Q)
          (ψ := χ) (n := ∞) (u := (chartAt H α).source)
          _hχs (chartAt H α).open_source _hχt
          (chartBasisFiberSection_contMDiffOn (I := I) (M := M) r s α Q) }
  hasCompactSupport := by
    have htsupp_closed : IsClosed
        (tsupport (fun b : M => TensorRSSpace.toModel
          (((fun b : M => χ b •
            chartBasisFiberSection (I := I) (M := M) r s α Q b) : (b : M) →
              TensorRSSpace r s I b) b))) :=
      isClosed_tsupport _
    exact isCompact_univ.of_isClosed_subset htsupp_closed (fun _ _ => trivial)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma chartBasisTensorSection_toSection_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source)
    (Q : CompIdx E r s) (b : M) :
    (chartBasisTensorSection (I := I) (M := M) g r s α χ hχs hχt Q).toSection b =
      χ b • chartBasisFiberSection (I := I) (M := M) r s α Q b := rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tensorTrivProj_chartBasisTensorSection
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source)
    (Q : CompIdx E r s) {b : M} (hb : b ∈ (chartAt H α).source) :
    tensorTrivProj (I := I) (M := M) g r s
        (chartBasisTensorSection (I := I) (M := M) g r s α χ hχs hχt Q) α b =
      χ b • tensorChartBasisElement (E := E) r s Q.1 Q.2 := by
  classical
  unfold tensorTrivProj
  rw [chartBasisTensorSection_toSection_apply (I := I) (M := M) g r s α hχs hχt
    Q b]
  rw [ContinuousLinearMap.map_smul]
  rw [continuousLinearMapAt_chartBasisFiberSection (I := I) (M := M) r s α Q hb]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tensorChartComponentRaw_chartBasisTensorSection_on_source
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source)
    (Q : CompIdx E r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {b : M} (hb : b ∈ (chartAt H α).source) :
    tensorChartComponentRaw (I := I) (M := M) g r s
        (chartBasisTensorSection (I := I) (M := M) g r s α χ hχs hχt Q)
        α Idx Jdx b =
      χ b * (if (Idx, Jdx) = Q then (1 : ℝ) else 0) := by
  classical
  unfold tensorChartComponentRaw
  rw [tensorTrivProj_chartBasisTensorSection (I := I) (M := M) g r s α hχs hχt
    Q hb]
  rw [ContinuousLinearMap.map_smul, smul_eq_mul]
  congr 1
  rw [tensorChartComponentProjection_basisElement (E := E) r s Idx Q.1 Jdx Q.2]
  by_cases hQ : (Idx, Jdx) = Q
  · have h1 : Idx = Q.1 := congrArg Prod.fst hQ
    have h2 : Q.2 = Jdx := (congrArg Prod.snd hQ).symm
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hQ, mul_one]
  · rw [ite_eq_right hQ]
    by_cases h1 : Idx = Q.1
    · have h2 : Q.2 ≠ Jdx := by
        intro h2
        exact hQ (Prod.ext h1 h2.symm)
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem chartBasisTensorSection_chartComp
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source)
    (Q : CompIdx E r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    tensorChartComponentRaw (I := I) (M := M) g r s
        (chartBasisTensorSection (I := I) (M := M) g r s α χ hχs hχt Q)
        α Idx Jdx ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
      chartPushedRaw I α χ y * (if (Idx, Jdx) = Q then (1 : ℝ) else 0) := by
  classical
  have hb : (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈
      (chartAt H α).source :=
    symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) α hy
  rw [tensorChartComponentRaw_chartBasisTensorSection_on_source
    (I := I) (M := M) g r s α hχs hχt Q Idx Jdx hb]
  rw [chartPushedRaw_apply_of_mem (I := I) (M := M) α χ hy]

noncomputable def gramInvWeight
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : CompIdx E r s) (Q : CompIdx E r s) (b : M) : ℝ :=
  covChartMetricGramInv (I := I) (M := M) g r s α
    (toEuclidean (E := E) ((extChartAt I α) b)) Q P₀

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma toEuclidean_extChartAt_contMDiffOn (α : M) :
    ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞
      (fun b : M => toEuclidean (E := E) ((extChartAt I α) b))
      ((chartAt H α).source) := by
  have hext : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I α)
      ((chartAt H α).source) := contMDiffOn_extChartAt (I := I) (x := α)
  have htoEuc : ContMDiff 𝓘(ℝ, E)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞
      (toEuclidean (E := E)) :=
    (toEuclidean (E := E)).toContinuousLinearMap.contMDiff
  exact htoEuc.comp_contMDiffOn hext

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma toEuclidean_extChartAt_mapsTo (α : M) :
    Set.MapsTo (fun b : M => toEuclidean (E := E) ((extChartAt I α) b))
      ((chartAt H α).source)
      (chartTargetEuclid (I := I) (M := M) α) := by
  intro b hb
  refine ⟨(extChartAt I α) b, ?_, rfl⟩
  rw [← extChartAt_source_eq_chartAt_source (I := I)] at hb
  exact (extChartAt I α).map_source hb

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma gramInvWeight_contMDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ Q : CompIdx E r s) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (gramInvWeight (I := I) (M := M) g r s α P₀ Q)
      ((chartAt H α).source) := by
  have hentry : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      𝓘(ℝ, ℝ) ∞
      (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀)
      (chartTargetEuclid (I := I) (M := M) α) :=
    (contMDiffOn_iff_contDiffOn).mpr
      (covChartMetricGramInv_entry_contDiffOn (I := I) (M := M) g r s α Q P₀)
  exact hentry.comp (toEuclidean_extChartAt_contMDiffOn (I := I) (M := M) α)
    (toEuclidean_extChartAt_mapsTo (I := I) (M := M) α)

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma gramInvWeight_mul_bump_contMDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ Q : CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun b : M => gramInvWeight (I := I) (M := M) g r s α P₀ Q b * χ b)
      ((chartAt H α).source) :=
  (gramInvWeight_contMDiffOn (I := I) (M := M) g r s α P₀ Q).mul hχs

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma gramInvWeight_mul_bump_tsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ Q : CompIdx E r s)
    {χ : M → ℝ} (hχt : tsupport χ ⊆ (chartAt H α).source) :
    tsupport (fun b : M => gramInvWeight (I := I) (M := M) g r s α P₀ Q b * χ b)
      ⊆ (chartAt H α).source := by
  have hsub :
      tsupport (fun b : M => gramInvWeight (I := I) (M := M) g r s α P₀ Q b *
        χ b) ⊆ tsupport χ := by
    have h_eq : (fun b : M => gramInvWeight (I := I) (M := M) g r s α P₀ Q b *
        χ b) =
        (fun b : M => gramInvWeight (I := I) (M := M) g r s α P₀ Q b • χ b) := by
      funext b; rfl
    rw [h_eq]
    exact tsupport_smul_subset_right
      (f := fun b : M => gramInvWeight (I := I) (M := M) g r s α P₀ Q b)
      (g := χ)
  exact hsub.trans hχt

noncomputable def rotatedTestSection
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : CompIdx E r s)
    (χ : M → ℝ)
    (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source) :
    SmoothCcTensor g r s :=
  ∑ Q : CompIdx E r s,
    chartBasisTensorSection (I := I) (M := M) g r s α
      (fun b : M => gramInvWeight (I := I) (M := M) g r s α P₀ Q b * χ b)
      (gramInvWeight_mul_bump_contMDiffOn (I := I) (M := M) g r s α P₀ Q hχs)
      (gramInvWeight_mul_bump_tsupport (I := I) (M := M) g r s α P₀ Q hχt)
      Q

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tensorTrivProj_finsetSum
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {ι : Type*} (t : Finset ι) (S : ι → SmoothCcTensor g r s) (b : M) :
    tensorTrivProj (I := I) (M := M) g r s (∑ i ∈ t, S i) α b =
      ∑ i ∈ t, tensorTrivProj (I := I) (M := M) g r s (S i) α b := by
  classical
  have hadd : ∀ S₁ S₂ : SmoothCcTensor g r s,
      tensorTrivProj (I := I) (M := M) g r s (S₁ + S₂) α b =
        tensorTrivProj (I := I) (M := M) g r s S₁ α b +
          tensorTrivProj (I := I) (M := M) g r s S₂ α b := by
    intro S₁ S₂
    unfold tensorTrivProj
    rw [show (S₁ + S₂).toSection b = S₁.toSection b + S₂.toSection b from by
      rw [SmoothCcTensor.toSection_add]; rfl]
    exact ContinuousLinearMap.map_add _ _ _
  have hzero : tensorTrivProj (I := I) (M := M) g r s
      (0 : SmoothCcTensor g r s) α b = 0 := by
    unfold tensorTrivProj
    rw [show (0 : SmoothCcTensor g r s).toSection b = 0 from by
      rw [SmoothCcTensor.toSection_zero]; rfl]
    exact ContinuousLinearMap.map_zero _
  induction t using Finset.induction with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, hzero]
  | insert i A hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, hadd, ih]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tensorChartComponentRaw_finsetSum
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {ι : Type*} (t : Finset ι) (S : ι → SmoothCcTensor g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) (b : M) :
    tensorChartComponentRaw (I := I) (M := M) g r s (∑ i ∈ t, S i)
        α Idx Jdx b =
      ∑ i ∈ t, tensorChartComponentRaw (I := I) (M := M) g r s (S i)
        α Idx Jdx b := by
  classical
  unfold tensorChartComponentRaw
  rw [tensorTrivProj_finsetSum (I := I) (M := M) g r s α t S b]
  exact map_sum (tensorChartComponentProjection (E := E) r s Idx Jdx) _ _

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem rotatedTestSection_chartComp
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source)
    (Q : CompIdx E r s)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    tensorChartComponentRaw (I := I) (M := M) g r s
        (rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt)
        α Q.1 Q.2 ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
      covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀ *
        chartPushedRaw I α χ y := by
  classical
  rw [rotatedTestSection,
    tensorChartComponentRaw_finsetSum (I := I) (M := M) g r s α
      Finset.univ _ Q.1 Q.2 ((extChartAt I α).symm
        ((toEuclidean (E := E)).symm y))]
  have hterm : ∀ Q' : CompIdx E r s,
      tensorChartComponentRaw (I := I) (M := M) g r s
          (chartBasisTensorSection (I := I) (M := M) g r s α
            (fun b : M => gramInvWeight (I := I) (M := M) g r s α P₀ Q' b * χ b)
            (gramInvWeight_mul_bump_contMDiffOn (I := I) (M := M) g r s α P₀ Q'
              hχs)
            (gramInvWeight_mul_bump_tsupport (I := I) (M := M) g r s α P₀ Q'
              hχt)
            Q')
          α Q.1 Q.2 ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
        chartPushedRaw I α
            (fun b : M => gramInvWeight (I := I) (M := M) g r s α P₀ Q' b * χ b)
            y *
          (if (Q.1, Q.2) = Q' then (1 : ℝ) else 0) :=
    fun Q' => chartBasisTensorSection_chartComp (I := I) (M := M) g r s α
      (gramInvWeight_mul_bump_contMDiffOn (I := I) (M := M) g r s α P₀ Q' hχs)
      (gramInvWeight_mul_bump_tsupport (I := I) (M := M) g r s α P₀ Q' hχt)
      Q' Q.1 Q.2 hy
  rw [Finset.sum_congr rfl (fun Q' _ => hterm Q')]
  rw [Finset.sum_eq_single Q]
  · rw [show ((Q.1, Q.2) : CompIdx E r s) = Q from Prod.ext rfl rfl]
    rw [ite_eq_left rfl, mul_one]
    rw [chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy]
    have hb_eq : (toEuclidean (E := E))
        ((extChartAt I α)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) = y := by
      have hy' : y ∈ (toEuclidean (E := E)).symm ⁻¹' (extChartAt I α).target := by
        rw [← chartTargetEuclid_eq_preimage_symm (I := I) (M := M)]; exact hy
      rw [(extChartAt I α).right_inv hy', ContinuousLinearEquiv.apply_symm_apply]
    rw [show gramInvWeight (I := I) (M := M) g r s α P₀ Q
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
        covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀ from by
      unfold gramInvWeight; rw [hb_eq]]
    rw [chartPushedRaw_apply_of_mem (I := I) (M := M) α χ hy]
  · intro Q' _ hne
    rw [show ((Q.1, Q.2) : CompIdx E r s) = Q from Prod.ext rfl rfl]
    rw [ite_eq_right (fun h => hne h.symm), mul_zero]
  · intro hQ
    exact absurd (Finset.mem_univ Q) hQ

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem toSection_eq_sum_chartBasisFiberSection
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (S : SmoothCcTensor g r s) (α : M)
    {b : M} (hb : b ∈ (chartAt H α).source) :
    S.toSection b = ∑ Q : CompIdx E r s,
      tensorChartComponentRaw (I := I) (M := M) g r s S α Q.1 Q.2 b •
        chartBasisFiberSection (I := I) (M := M) r s α Q b := by
  classical
  have hb' : b ∈ (rsTriv (I := I) (M := M) r s α).baseSet := by
    rw [rsTriv_baseSet (I := I) (M := M) r s α]; exact hb
  have hmodel := tensorRSModel_eq_sum_basis (E := E) r s
    (tensorTrivProj (I := I) (M := M) g r s S α b)
  calc S.toSection b
      = (rsTriv (I := I) (M := M) r s α).symmL ℝ b
          ((rsTriv (I := I) (M := M) r s α).continuousLinearMapAt ℝ b
            (S.toSection b)) :=
        ((rsTriv (I := I) (M := M) r s α).symmL_continuousLinearMapAt
          hb' (S.toSection b)).symm
    _ = (rsTriv (I := I) (M := M) r s α).symmL ℝ b
          (tensorTrivProj (I := I) (M := M) g r s S α b) := rfl
    _ = (rsTriv (I := I) (M := M) r s α).symmL ℝ b
          (∑ Idx, ∑ Jdx,
            tensorChartComponentProjection (E := E) r s Idx Jdx
                (tensorTrivProj (I := I) (M := M) g r s S α b) •
              tensorChartBasisElement (E := E) r s Idx Jdx) := by
        rw [← hmodel]
    _ = ∑ Idx, ∑ Jdx,
          tensorChartComponentProjection (E := E) r s Idx Jdx
              (tensorTrivProj (I := I) (M := M) g r s S α b) •
            (rsTriv (I := I) (M := M) r s α).symmL ℝ b
              (tensorChartBasisElement (E := E) r s Idx Jdx) := by
        rw [rsTriv_symmL_sum (I := I) (M := M) r s α b]
        refine Finset.sum_congr rfl (fun Idx _ => ?_)
        rw [rsTriv_symmL_sum (I := I) (M := M) r s α b]
        refine Finset.sum_congr rfl (fun Jdx _ => ?_)
        rw [ContinuousLinearMap.map_smul]
    _ = ∑ Q : CompIdx E r s,
          tensorChartComponentRaw (I := I) (M := M) g r s S α Q.1 Q.2 b •
            chartBasisFiberSection (I := I) (M := M) r s α Q b := by
        rw [Fintype.sum_prod_type'
          (f := fun Idx Jdx =>
            tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx b •
              chartBasisFiberSection (I := I) (M := M) r s α (Idx, Jdx) b)]
        refine Finset.sum_congr rfl (fun Idx _ => ?_)
        refine Finset.sum_congr rfl (fun Jdx _ => ?_)
        rfl

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covChartMetricGram_mul_inv_collapse
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α)
    (P P₀ : CompIdx E r s) :
    ∑ Q : CompIdx E r s, covChartMetricGram (I := I) (M := M) g r s α P Q y *
        covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀ =
      (if P = P₀ then (1 : ℝ) else 0) := by
  classical
  have hmul := mul_covChartMetricGramInv (I := I) (M := M) g r s α hy
  have hentry :
      (covChartMetricGramMatrix (I := I) (M := M) g r s α y *
          covChartMetricGramInv (I := I) (M := M) g r s α y) P P₀ =
        (1 : Matrix (CompIdx E r s) (CompIdx E r s) ℝ) P P₀ :=
    congrFun (congrFun hmul P) P₀
  rw [Matrix.mul_apply, Matrix.one_apply] at hentry
  rw [← hentry]
  refine Finset.sum_congr rfl (fun Q _ => ?_)
  rw [covChartMetricGramMatrix_apply]

end TensorRegularity
end Laplacian
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/TensorRegularity/DirichletForm/RotatedTestSection.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/TensorRegularity/DirichletForm/ChartWeakIdentity.lean ======
section

open DifferentialGeometry.Geometry.Curvature


noncomputable section


open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace TensorRegularity


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.ChartMeasureEquiv
open DifferentialGeometry.Analysis.Laplacian.MetricExtension hiding chartTargetEuclid
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem tensorCovDerivPointwiseInner_integral_chart_pull
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (α : M)
    (hS_support : tsupport S.toFun ⊆ (chartAt H α).source) :
    ∫ x, tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          (covPrincipalIntegrand (I := I) (M := M) g r s S T α y +
            covLowerOrderIntegrand (I := I) (M := M) g r s S T α y)
        ∂(MeasureTheory.Measure.map (toEuclidean : E →
            EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
            (modelHaar (E := E))) := by
  classical
  have hcont : Continuous
      (tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T) :=
    tensorCovDerivPointwiseInner_continuous (I := I) (M := M) g r s S T
  have hsupp : tsupport
      (tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T) ⊆
      (chartAt H α).source :=
    (tensorCovDerivPointwiseInner_tsupport_subset_left
      (I := I) (M := M) g r s S T).trans hS_support
  rw [integral_riemannianVolumeMeasure_eq_euclidean_chartTarget
    (I := I) (M := M) g α hcont hsupp]
  have hctE_meas : MeasurableSet (chartTargetEuclid (I := I) (M := M) α) :=
    (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M)
      α).measurableSet
  refine setIntegral_congr_fun hctE_meas (fun y hy => ?_)
  rw [tensorCovDerivPointwiseInner_chart_eq (I := I) (M := M) g r s S T α hy]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem chartPushedRaw_bump_contDiffOn
    (α : M) {χ : M → ℝ}
    (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source) :
    ContDiffOn ℝ ∞ (chartPushedRaw I α χ)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hχ_extsrc : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (extChartAt I α).source := by
    rw [extChartAt_source]; exact hχs
  have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I α).symm
      (extChartAt I α).target := contMDiffOn_extChartAt_symm (I := I) α
  have hmaps : Set.MapsTo (extChartAt I α).symm (extChartAt I α).target
      (extChartAt I α).source := fun y hy => (extChartAt I α).map_target hy
  have hcomp_E : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (χ ∘ (extChartAt I α).symm) (extChartAt I α).target :=
    hχ_extsrc.comp hsymm hmaps
  have hcontDiff_E : ContDiffOn ℝ ∞
      (χ ∘ (extChartAt I α).symm) (extChartAt I α).target :=
    hcomp_E.contDiffOn
  have hcomp_eucl : ContDiffOn ℝ ∞
      ((χ ∘ (extChartAt I α).symm) ∘
        (toEuclidean.symm :
          EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → E))
      (chartTargetEuclid (I := I) (M := M) α) := by
    refine hcontDiff_E.comp ?_ ?_
    · exact (toEuclidean (E := E)).symm.contDiff.contDiffOn
    · intro y hy
      rw [chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy
      exact hy
  refine hcomp_eucl.congr (fun z hz => ?_)
  exact chartPushedRaw_apply_of_mem (I := I) (M := M) α χ hz

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
lemma euclidPartial_mul
    (l : Fin (Module.finrank ℝ E))
    {f h : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hf : DifferentiableAt ℝ f y) (hh : DifferentiableAt ℝ h y) :
    euclidPartial (E := E) l (fun z => f z * h z) y =
      euclidPartial (E := E) l f y * h y + f y * euclidPartial (E := E) l h y := by
  rw [euclidPartial_def, euclidPartial_def, euclidPartial_def,
    fderiv_fun_mul hf hh]
  rw [add_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul]
  ring

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma euclidPartial_contDiffOn_chartTarget
    (α : M) (l : Fin (Module.finrank ℝ E))
    {u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    (hu : ContDiffOn ℝ ∞ u (chartTargetEuclid (I := I) (M := M) α)) :
    ContDiffOn ℝ ∞ (euclidPartial (E := E) l u)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hopen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
  have hfderiv : ContDiffOn ℝ ∞ (fun z => fderiv ℝ u z)
      (chartTargetEuclid (I := I) (M := M) α) := by
    have hsucc : ContDiffOn ℝ ((∞ : WithTop ℕ∞) + 1) u
        (chartTargetEuclid (I := I) (M := M) α) := by
      rw [show (∞ : WithTop ℕ∞) + 1 = ∞ from rfl]; exact hu
    have hfw : ContDiffOn ℝ ∞ (fderivWithin ℝ u
        (chartTargetEuclid (I := I) (M := M) α))
        (chartTargetEuclid (I := I) (M := M) α) :=
      ((contDiffOn_succ_iff_fderivWithin hopen.uniqueDiffOn).mp hsucc).2.2
    refine hfw.congr (fun z hz => ?_)
    exact (fderivWithin_of_isOpen (f := u) (𝕜 := ℝ) hopen hz).symm
  have hcomp : ContDiffOn ℝ ∞
      ((fun L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ =>
          L (EuclideanSpace.single l 1)) ∘ (fun z => fderiv ℝ u z))
      (chartTargetEuclid (I := I) (M := M) α) :=
    (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single l 1)).contDiff.comp_contDiffOn hfderiv
  refine hcomp.congr (fun z _ => ?_)
  rfl

noncomputable def gramInvEntry
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Q P₀ : CompIdx E r s) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y => covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma gramInvEntry_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Q P₀ : CompIdx E r s) :
    ContDiffOn ℝ ∞ (gramInvEntry (I := I) (M := M) g r s α Q P₀)
      (chartTargetEuclid (I := I) (M := M) α) :=
  covChartMetricGramInv_entry_contDiffOn (I := I) (M := M) g r s α Q P₀

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma chartPushedRaw_rotatedTestSection_eqOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source)
    (Q : CompIdx E r s) :
    Set.EqOn
      (chartPushedRaw I α
        (tensorChartComponentRaw (I := I) (M := M) g r s
          (rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt)
          α Q.1 Q.2))
      (fun y => gramInvEntry (I := I) (M := M) g r s α Q P₀ y *
        chartPushedRaw I α χ y)
      (chartTargetEuclid (I := I) (M := M) α) := by
  intro y hy
  rw [chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy]
  rw [rotatedTestSection_chartComp (I := I) (M := M) g r s α P₀ hχs hχt Q hy]
  rfl

noncomputable def covPrincipalRotationRemainder
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s)
    (χ : M → ℝ)
    :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y =>
    ∑ P : CompIdx E r s,
      ∑ Q : CompIdx E r s,
        covChartMetricGram (I := I) (M := M) g r s α P Q y *
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              chartInvGramEuclid (I := I) g α k l y *
                  euclidPartial (E := E) k
                    (chartPushedRaw I α
                      (tensorChartComponentRaw (I := I) (M := M)
                        g r s S α P.1 P.2)) y *
                (euclidPartial (E := E) l
                    (gramInvEntry (I := I) (M := M) g r s α Q P₀) y *
                  chartPushedRaw I α χ y)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma covPrincipalRotationRemainder_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s)
    {χ : M → ℝ}
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    covPrincipalRotationRemainder (I := I) (M := M) g r s S α P₀ χ y =
      ∑ P : CompIdx E r s,
        ∑ Q : CompIdx E r s,
          covChartMetricGram (I := I) (M := M) g r s α P Q y *
            ∑ k : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                chartInvGramEuclid (I := I) g α k l y *
                    euclidPartial (E := E) k
                      (chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s S α P.1 P.2)) y *
                  (euclidPartial (E := E) l
                      (gramInvEntry (I := I) (M := M) g r s α Q P₀) y *
                    chartPushedRaw I α χ y) := rfl

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covPrincipalRotationRemainder_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source) :
    ContDiffOn ℝ ∞
      (covPrincipalRotationRemainder (I := I) (M := M) g r s S α P₀ χ)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hbump : ContDiffOn ℝ ∞ (chartPushedRaw I α χ)
      (chartTargetEuclid (I := I) (M := M) α) :=
    chartPushedRaw_bump_contDiffOn (I := I) (M := M) α hχs
  have hsummand : ∀ P Q : CompIdx E r s,
      ContDiffOn ℝ ∞
        (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
          covChartMetricGram (I := I) (M := M) g r s α P Q y *
            ∑ k : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                chartInvGramEuclid (I := I) g α k l y *
                    euclidPartial (E := E) k
                      (chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s S α P.1 P.2)) y *
                  (euclidPartial (E := E) l
                      (gramInvEntry (I := I) (M := M) g r s α Q P₀) y *
                    chartPushedRaw I α χ y))
        (chartTargetEuclid (I := I) (M := M) α) := by
    intro P Q
    have hgram : ContDiffOn ℝ ∞
        (covChartMetricGram (I := I) (M := M) g r s α P Q)
        (chartTargetEuclid (I := I) (M := M) α) :=
      covChartMetricGram_contDiffOn (I := I) (M := M) g r s α P Q
    have hSpartial : ∀ k : Fin (Module.finrank ℝ E),
        ContDiffOn ℝ ∞
          (euclidPartial (E := E) k
            (chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M)
                g r s S α P.1 P.2)))
          (chartTargetEuclid (I := I) (M := M) α) := fun k =>
      euclidPartial_chartPushedRaw_contDiffOn (I := I) (M := M)
        g r s S α k P.1 P.2
    have hGinvPartial : ∀ l : Fin (Module.finrank ℝ E),
        ContDiffOn ℝ ∞
          (euclidPartial (E := E) l
            (gramInvEntry (I := I) (M := M) g r s α Q P₀))
          (chartTargetEuclid (I := I) (M := M) α) := fun l =>
      euclidPartial_contDiffOn_chartTarget (I := I) (M := M) α l
        (gramInvEntry_contDiffOn (I := I) (M := M) g r s α Q P₀)
    have hinner : ∀ k l : Fin (Module.finrank ℝ E),
        ContDiffOn ℝ ∞
          (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
            chartInvGramEuclid (I := I) g α k l y *
                euclidPartial (E := E) k
                  (chartPushedRaw I α
                    (tensorChartComponentRaw (I := I) (M := M)
                      g r s S α P.1 P.2)) y *
              (euclidPartial (E := E) l
                  (gramInvEntry (I := I) (M := M) g r s α Q P₀) y *
                chartPushedRaw I α χ y))
          (chartTargetEuclid (I := I) (M := M) α) := by
      intro k l
      have hGinv : ContDiffOn ℝ ∞ (chartInvGramEuclid (I := I) g α k l)
          (chartTargetEuclid (I := I) (M := M) α) :=
        chartInvGramEuclid_contDiffOn (I := I) (M := M) g α k l
      exact ((hGinv.mul (hSpartial k)).mul
        ((hGinvPartial l).mul hbump))
    have hklsum : ContDiffOn ℝ ∞
        (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              chartInvGramEuclid (I := I) g α k l y *
                  euclidPartial (E := E) k
                    (chartPushedRaw I α
                      (tensorChartComponentRaw (I := I) (M := M)
                        g r s S α P.1 P.2)) y *
                (euclidPartial (E := E) l
                    (gramInvEntry (I := I) (M := M) g r s α Q P₀) y *
                  chartPushedRaw I α χ y))
        (chartTargetEuclid (I := I) (M := M) α) :=
      ContDiffOn.sum (fun k _ => ContDiffOn.sum (fun l _ => hinner k l))
    exact hgram.mul hklsum
  have hsum : ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        ∑ P : CompIdx E r s,
          ∑ Q : CompIdx E r s,
            covChartMetricGram (I := I) (M := M) g r s α P Q y *
              ∑ k : Fin (Module.finrank ℝ E),
                ∑ l : Fin (Module.finrank ℝ E),
                  chartInvGramEuclid (I := I) g α k l y *
                      euclidPartial (E := E) k
                        (chartPushedRaw I α
                          (tensorChartComponentRaw (I := I) (M := M)
                            g r s S α P.1 P.2)) y *
                    (euclidPartial (E := E) l
                        (gramInvEntry (I := I) (M := M) g r s α Q P₀) y *
                      chartPushedRaw I α χ y))
      (chartTargetEuclid (I := I) (M := M) α) :=
    ContDiffOn.sum (fun P _ => ContDiffOn.sum (fun Q _ => hsummand P Q))
  exact hsum

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma euclidPartial_chartPushedRaw_rotatedTestSection_eqOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source)
    (Q : CompIdx E r s) (l : Fin (Module.finrank ℝ E)) :
    Set.EqOn
      (euclidPartial (E := E) l
        (chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s
            (rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt)
            α Q.1 Q.2)))
      (fun y =>
        euclidPartial (E := E) l
            (gramInvEntry (I := I) (M := M) g r s α Q P₀) y *
          chartPushedRaw I α χ y +
        gramInvEntry (I := I) (M := M) g r s α Q P₀ y *
          euclidPartial (E := E) l (chartPushedRaw I α χ) y)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hopen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
  have hGinv : ContDiffOn ℝ ∞ (gramInvEntry (I := I) (M := M) g r s α Q P₀)
      (chartTargetEuclid (I := I) (M := M) α) :=
    gramInvEntry_contDiffOn (I := I) (M := M) g r s α Q P₀
  have hbump : ContDiffOn ℝ ∞ (chartPushedRaw I α χ)
      (chartTargetEuclid (I := I) (M := M) α) :=
    chartPushedRaw_bump_contDiffOn (I := I) (M := M) α hχs
  have heqOn := chartPushedRaw_rotatedTestSection_eqOn (I := I) (M := M)
    g r s α P₀ hχs hχt Q
  intro y hy
  have hpartial_eq : euclidPartial (E := E) l
        (chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s
            (rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt)
            α Q.1 Q.2)) y =
      euclidPartial (E := E) l
        (fun z => gramInvEntry (I := I) (M := M) g r s α Q P₀ z *
          chartPushedRaw I α χ z) y := by
    rw [euclidPartial_def, euclidPartial_def]
    have hfderiv_eq :=
      Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (x := y)
        (Filter.eventuallyEq_of_mem (hopen.mem_nhds hy) heqOn)
    rw [hfderiv_eq]
  rw [hpartial_eq]
  have hGinv_diff : DifferentiableAt ℝ
      (gramInvEntry (I := I) (M := M) g r s α Q P₀) y :=
    (hGinv.differentiableOn (by simp)).differentiableAt
      (hopen.mem_nhds hy)
  have hbump_diff : DifferentiableAt ℝ (chartPushedRaw I α χ) y :=
    (hbump.differentiableOn (by simp)).differentiableAt
      (hopen.mem_nhds hy)
  exact euclidPartial_mul (E := E) l hGinv_diff hbump_diff

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covPrincipalIntegrand_rotated_collapse
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    covPrincipalIntegrand (I := I) (M := M) g r s S
        (rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt) α y =
      (∑ k : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramEuclid (I := I) g α k l y *
              euclidPartial (E := E) k
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M)
                    g r s S α P₀.1 P₀.2)) y *
            euclidPartial (E := E) l (chartPushedRaw I α χ) y) +
        covPrincipalRotationRemainder (I := I) (M := M) g r s S α P₀ χ y := by
  classical
  rw [covPrincipalIntegrand_def, covPrincipalRotationRemainder_def]
  have hleibniz : ∀ Q : CompIdx E r s, ∀ l : Fin (Module.finrank ℝ E),
      euclidPartial (E := E) l
          (chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s
              (rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt)
              α Q.1 Q.2)) y =
        euclidPartial (E := E) l
            (gramInvEntry (I := I) (M := M) g r s α Q P₀) y *
          chartPushedRaw I α χ y +
        gramInvEntry (I := I) (M := M) g r s α Q P₀ y *
          euclidPartial (E := E) l (chartPushedRaw I α χ) y := fun Q l =>
    euclidPartial_chartPushedRaw_rotatedTestSection_eqOn (I := I) (M := M)
      g r s α P₀ hχs hχt Q l hy
  set bumpSum :
      (Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E)) → ℝ :=
    fun P =>
      ∑ k : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramEuclid (I := I) g α k l y *
              euclidPartial (E := E) k
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M)
                    g r s S α P.1 P.2)) y *
            euclidPartial (E := E) l (chartPushedRaw I α χ) y with hbumpSum_def
  set remSum :
      (Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E)) →
      (Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E)) → ℝ :=
    fun P Q =>
      ∑ k : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramEuclid (I := I) g α k l y *
              euclidPartial (E := E) k
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M)
                    g r s S α P.1 P.2)) y *
            (euclidPartial (E := E) l
                (gramInvEntry (I := I) (M := M) g r s α Q P₀) y *
              chartPushedRaw I α χ y) with hremSum_def
  have hLHS :
      (∑ P : CompIdx E r s,
        ∑ Q : CompIdx E r s,
          covChartMetricGram (I := I) (M := M) g r s α P Q y *
            ∑ k : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                chartInvGramEuclid (I := I) g α k l y *
                    euclidPartial (E := E) k
                      (chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s S α P.1 P.2)) y *
                  euclidPartial (E := E) l
                    (chartPushedRaw I α
                      (tensorChartComponentRaw (I := I) (M := M) g r s
                        (rotatedTestSection (I := I) (M := M) g r s α P₀
                          χ hχs hχt)
                        α Q.1 Q.2)) y) =
        (∑ P : CompIdx E r s,
          ∑ Q : CompIdx E r s,
            covChartMetricGram (I := I) (M := M) g r s α P Q y *
              gramInvEntry (I := I) (M := M) g r s α Q P₀ y * bumpSum P) +
        ∑ P : CompIdx E r s,
          ∑ Q : CompIdx E r s,
            covChartMetricGram (I := I) (M := M) g r s α P Q y * remSum P Q := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun Q _ => ?_)
    have hinner :
        (∑ k : Fin (Module.finrank ℝ E),
          ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramEuclid (I := I) g α k l y *
                euclidPartial (E := E) k
                  (chartPushedRaw I α
                    (tensorChartComponentRaw (I := I) (M := M)
                      g r s S α P.1 P.2)) y *
              euclidPartial (E := E) l
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s
                    (rotatedTestSection (I := I) (M := M) g r s α P₀
                      χ hχs hχt)
                    α Q.1 Q.2)) y) =
          gramInvEntry (I := I) (M := M) g r s α Q P₀ y * bumpSum P +
            remSum P Q := by
      rw [hbumpSum_def, hremSum_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [hleibniz Q l]
      ring
    rw [hinner, mul_add]
    ring
  rw [hLHS]
  have hcollapse : ∀ P : CompIdx E r s,
      (∑ Q : CompIdx E r s,
        covChartMetricGram (I := I) (M := M) g r s α P Q y *
          gramInvEntry (I := I) (M := M) g r s α Q P₀ y * bumpSum P) =
        (if P = P₀ then (1 : ℝ) else 0) * bumpSum P := by
    intro P
    rw [← Finset.sum_mul]
    congr 1
    have hrw : ∀ Q : CompIdx E r s,
        covChartMetricGram (I := I) (M := M) g r s α P Q y *
            gramInvEntry (I := I) (M := M) g r s α Q P₀ y =
          covChartMetricGram (I := I) (M := M) g r s α P Q y *
            covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀ := fun Q => rfl
    rw [Finset.sum_congr rfl (fun Q _ => hrw Q)]
    exact covChartMetricGram_mul_inv_collapse (I := I) (M := M) g r s α hy P P₀
  have hbump_collapse :
      (∑ P : CompIdx E r s,
        ∑ Q : CompIdx E r s,
          covChartMetricGram (I := I) (M := M) g r s α P Q y *
            gramInvEntry (I := I) (M := M) g r s α Q P₀ y * bumpSum P) =
        ∑ k : Fin (Module.finrank ℝ E),
          ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramEuclid (I := I) g α k l y *
                euclidPartial (E := E) k
                  (chartPushedRaw I α
                    (tensorChartComponentRaw (I := I) (M := M)
                      g r s S α P₀.1 P₀.2)) y *
              euclidPartial (E := E) l (chartPushedRaw I α χ) y := by
    rw [Finset.sum_congr rfl (fun P _ => hcollapse P)]
    rw [Finset.sum_eq_single P₀]
    · rw [ite_eq_left rfl, one_mul, hbumpSum_def]
    · intro P _ hP
      rw [ite_eq_right hP, zero_mul]
    · intro hP₀
      exact absurd (Finset.mem_univ P₀) hP₀
  rw [hbump_collapse]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma weightedInvGramEuclid_eq_density_mul_invGram
    (g : SmoothRiemannianMetric I M) (α : M)
    (k l : Fin (Module.finrank ℝ E))
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    weightedInvGramEuclid (I := I) g α k l y =
      densityOnEuclid (I := I) g α y *
        chartInvGramEuclid (I := I) g α k l y :=
  rfl

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
theorem weightedInvGram_principalIntegrand_eq
    (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (u φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hy : y ∈ K) :
    densityOnEuclid (I := I) g α y *
        (∑ k : Fin (Module.finrank ℝ E),
          ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramEuclid (I := I) g α k l y *
              euclidPartial (E := E) k u y *
              euclidPartial (E := E) l φ y) =
      (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).principalIntegrand
        u φ y := by
  classical
  rw [SmoothEllipticBilinearForm.principalIntegrand, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [tensorPrincipalForm_a_eq_weightedInvGramEuclid
    (I := I) (M := M) g α hK hK_target hy k l]
  rw [weightedInvGramEuclid_eq_density_mul_invGram (I := I) (M := M) g α k l y,
    euclidPartial_def, euclidPartial_def]
  ring

end TensorRegularity
end Laplacian
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/TensorRegularity/DirichletForm/ChartWeakIdentity.lean ======
