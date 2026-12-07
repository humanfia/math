-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Scalar/Spectrum.lean, DifferentialGeometry/Analysis/Spectral/Scalar/Compactness.lean, DifferentialGeometry/Analysis/Spectral/Scalar/EigenBasis.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Submission.DG.Analysis.Spectral.Scalar.Resolvent
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.Sequences
import Submission.DG.Analysis.Elliptic.Operator.VariationalLaplacian
import Submission.DG.Analysis.Sobolev.Manifold.Rellich.OnManifold
import Submission.DG.Analysis.Sobolev.Intrinsic.Equivalence.IntrinsicToChart.ComponentNormBound
import Submission.DG.Analysis.Sobolev.Intrinsic.Equivalence.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Scalar/Spectrum.lean ======
section



noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

lemma norm_H1ComplToLp_apply_le (g : SmoothRiemannianMetric I M)
    (v : H1Compl g) :
    ‖H1ComplToLp (I := I) (M := M) g v‖ ≤ ‖v‖ := by
  refine UniformSpace.Completion.induction_on (α := SmoothScalar g) v ?_ ?_
  · have h_cont_lhs : Continuous (fun w : H1Compl g =>
        ‖H1ComplToLp (I := I) (M := M) g w‖) :=
      (H1ComplToLp (I := I) (M := M) g).continuous.norm
    have h_cont_rhs : Continuous (fun w : H1Compl g => ‖w‖) := continuous_norm
    exact isClosed_le h_cont_lhs h_cont_rhs
  · intro a
    have h_eq : H1ComplToLp (I := I) (M := M) g
          ((a : H1Compl g)) =
        smoothToLp (I := I) (M := M) g a := by
      have h := H1ComplToLp_smoothToH1Compl (I := I) (M := M) g a
      simpa using h
    have h_norm : ‖((a : H1Compl g) : H1Compl g)‖ = ‖a‖ := by
      change ‖(UniformSpace.Completion.toCompl a : H1Compl g)‖ = ‖a‖
      exact UniformSpace.Completion.norm_coe a
    rw [h_eq, h_norm]
    exact a.norm_smoothToLp_le

noncomputable def resolventEigenspace (g : SmoothRiemannianMetric I M) (μ : ℝ) :
    Submodule ℝ (Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :=
  Module.End.eigenspace
    ((resolventL2 (I := I) (M := M) g).toLinearMap) μ

lemma mem_resolventEigenspace_iff (g : SmoothRiemannianMetric I M) (μ : ℝ)
    (u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    u ∈ resolventEigenspace (I := I) (M := M) g μ ↔
      resolventL2 (I := I) (M := M) g u = μ • u := by
  unfold resolventEigenspace
  rw [Module.End.mem_eigenspace_iff]
  rfl

theorem resolventEigenspace_finiteDim
    (g : SmoothRiemannianMetric I M)
    (hCompact : IsCompactOperator (resolventL2 (I := I) (M := M) g))
    {μ : ℝ} (hμ : μ ≠ 0) :
    FiniteDimensional ℝ (resolventEigenspace (I := I) (M := M) g μ) := by
  exact ContinuousLinearMap.finite_dimensional_eigenspace hCompact μ hμ

theorem resolventEigenspaces_iSup_orthogonal_eq_bot
    (g : SmoothRiemannianMetric I M)
    (hCompact : IsCompactOperator (resolventL2 (I := I) (M := M) g)) :
    (⨆ μ : ℝ, resolventEigenspace (I := I) (M := M) g μ)ᗮ = ⊥ := by
  have hSymm : (resolventL2 (I := I) (M := M) g).IsSymmetric :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mp
      (resolventL2_isSelfAdjoint (I := I) (M := M) g)
  exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
    hCompact hSymm

def laplacianEigenvalueOf (μ : ℝ) : ℝ := (1 - μ) / μ

private lemma mul_norm_sq_eq_h1Norm_resolvent_sq
    (g : SmoothRiemannianMetric I M)
    {μ : ℝ}
    {u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hu : u ∈ resolventEigenspace (I := I) (M := M) g μ) :
    μ * (‖u‖ ^ 2) =
      ‖resolvent (I := I) (M := M) g u‖ ^ 2 := by
  have hRu : resolventL2 (I := I) (M := M) g u = μ • u :=
    (mem_resolventEigenspace_iff (I := I) (M := M) g μ u).mp hu
  have h_h1 : ⟪resolvent (I := I) (M := M) g u,
        resolvent (I := I) (M := M) g u⟫_ℝ =
      ⟪H1ComplToLp (I := I) (M := M) g (resolvent (I := I) (M := M) g u),
        u⟫_ℝ :=
    resolvent_inner_eq_lpFunctional (I := I) (M := M) g u
      (resolvent (I := I) (M := M) g u)
  have h_lhs_to_norm : ⟪resolvent (I := I) (M := M) g u,
        resolvent (I := I) (M := M) g u⟫_ℝ =
      ‖resolvent (I := I) (M := M) g u‖ ^ 2 :=
    real_inner_self_eq_norm_sq _
  have h_replace : H1ComplToLp (I := I) (M := M) g
        (resolvent (I := I) (M := M) g u) =
      resolventL2 (I := I) (M := M) g u := by
    rw [resolventL2_apply]
  rw [h_lhs_to_norm] at h_h1
  rw [h_replace, hRu] at h_h1
  rw [real_inner_smul_left] at h_h1
  rw [real_inner_self_eq_norm_sq] at h_h1
  linarith

theorem resolvent_eigenvalue_nonneg
    (g : SmoothRiemannianMetric I M) {μ : ℝ}
    {u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hu : u ∈ resolventEigenspace (I := I) (M := M) g μ) (hu_ne : u ≠ 0) :
    0 ≤ μ := by
  have h := mul_norm_sq_eq_h1Norm_resolvent_sq (I := I) (M := M) g hu
  have hu_pos : 0 < ‖u‖ ^ 2 := by
    have : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    positivity
  have h_rhs_nn : 0 ≤ ‖resolvent (I := I) (M := M) g u‖ ^ 2 := sq_nonneg _
  have h_prod_nn : 0 ≤ μ * (‖u‖ ^ 2) := h.symm ▸ h_rhs_nn
  exact (mul_nonneg_iff_of_pos_right hu_pos).mp h_prod_nn

theorem resolvent_eigenvalue_le_one
    (g : SmoothRiemannianMetric I M) {μ : ℝ}
    {u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hu : u ∈ resolventEigenspace (I := I) (M := M) g μ) (hu_ne : u ≠ 0) :
    μ ≤ 1 := by
  have h_var := mul_norm_sq_eq_h1Norm_resolvent_sq (I := I) (M := M) g hu
  have h_norm_bound :
      ‖H1ComplToLp (I := I) (M := M) g (resolvent (I := I) (M := M) g u)‖ ≤
        ‖resolvent (I := I) (M := M) g u‖ :=
    norm_H1ComplToLp_apply_le (I := I) (M := M) g
      (resolvent (I := I) (M := M) g u)
  have hRu_eq_smul : H1ComplToLp (I := I) (M := M) g
        (resolvent (I := I) (M := M) g u) = μ • u := by
    rw [show H1ComplToLp (I := I) (M := M) g (resolvent (I := I) (M := M) g u) =
        resolventL2 (I := I) (M := M) g u from by rw [resolventL2_apply]]
    exact (mem_resolventEigenspace_iff (I := I) (M := M) g μ u).mp hu
  have h_norm_smul : ‖H1ComplToLp (I := I) (M := M) g
        (resolvent (I := I) (M := M) g u)‖ = |μ| * ‖u‖ := by
    rw [hRu_eq_smul, norm_smul]
    rfl
  have h_abs_le_norm : |μ| * ‖u‖ ≤ ‖resolvent (I := I) (M := M) g u‖ :=
    h_norm_smul ▸ h_norm_bound
  have h_sq_bound : (|μ| * ‖u‖) ^ 2 ≤
      ‖resolvent (I := I) (M := M) g u‖ ^ 2 := by
    have h_lhs_nn : 0 ≤ |μ| * ‖u‖ := by positivity
    nlinarith [h_abs_le_norm, h_lhs_nn]
  have h_chain : (|μ| * ‖u‖) ^ 2 ≤ μ * ‖u‖ ^ 2 := h_var ▸ h_sq_bound
  have h_expand : (|μ| * ‖u‖) ^ 2 = μ ^ 2 * ‖u‖ ^ 2 := by
    rw [mul_pow]
    have hsq : |μ| ^ 2 = μ ^ 2 := sq_abs μ
    rw [hsq]
  have h_chain' : μ ^ 2 * ‖u‖ ^ 2 ≤ μ * ‖u‖ ^ 2 := h_expand ▸ h_chain
  have hu_pos : 0 < ‖u‖ ^ 2 := by
    have : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    positivity
  have hμ_sq_le : μ ^ 2 ≤ μ := by
    have h1 : μ ^ 2 * ‖u‖ ^ 2 ≤ μ * ‖u‖ ^ 2 := h_chain'
    nlinarith [hu_pos]
  have hμ_nn : 0 ≤ μ :=
    resolvent_eigenvalue_nonneg (I := I) (M := M) g hu hu_ne
  by_contra h_not
  push Not at h_not
  have h_mu_gt_one : 1 < μ := h_not
  have h_mu_pos : 0 < μ := lt_trans zero_lt_one h_mu_gt_one
  have h_lt : μ < μ ^ 2 := by nlinarith
  linarith

theorem resolvent_eigenvalue_mem_unit_interval
    (g : SmoothRiemannianMetric I M) {μ : ℝ}
    {u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hu : u ∈ resolventEigenspace (I := I) (M := M) g μ) (hu_ne : u ≠ 0) :
    0 ≤ μ ∧ μ ≤ 1 :=
  ⟨resolvent_eigenvalue_nonneg (I := I) (M := M) g hu hu_ne,
    resolvent_eigenvalue_le_one (I := I) (M := M) g hu hu_ne⟩

theorem laplacianEigenvalueOf_nonneg_of_resolventEigenvalue
    (g : SmoothRiemannianMetric I M) {μ : ℝ}
    {u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hu : u ∈ resolventEigenspace (I := I) (M := M) g μ) (hu_ne : u ≠ 0)
    (hμ_pos : 0 < μ) :
    0 ≤ laplacianEigenvalueOf μ := by
  unfold laplacianEigenvalueOf
  have h_le_one : μ ≤ 1 :=
    resolvent_eigenvalue_le_one (I := I) (M := M) g hu hu_ne
  have h_num_nn : 0 ≤ 1 - μ := by linarith
  exact div_nonneg h_num_nn hμ_pos.le

theorem resolventEigenvector_lifts_to_laplacianDomain
    (g : SmoothRiemannianMetric I M) {μ : ℝ} (hμ : μ ≠ 0)
    {u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hu : u ∈ resolventEigenspace (I := I) (M := M) g μ) :
    ∃ v : H1Compl g,
      v ∈ laplacianDomain (I := I) (M := M) g ∧
      H1ComplToLp (I := I) (M := M) g v = u := by
  refine ⟨μ⁻¹ • resolvent (I := I) (M := M) g u, ?_, ?_⟩
  · rw [laplacianDomain_mem_iff]
    refine ⟨μ⁻¹ • u, ?_⟩
    rw [(resolvent (I := I) (M := M) g).map_smul]
  · have hRu : resolventL2 (I := I) (M := M) g u = μ • u :=
      (mem_resolventEigenspace_iff (I := I) (M := M) g μ u).mp hu
    have h_replace : H1ComplToLp (I := I) (M := M) g
          (resolvent (I := I) (M := M) g u) =
        resolventL2 (I := I) (M := M) g u := by
      rw [resolventL2_apply]
    rw [(H1ComplToLp (I := I) (M := M) g).map_smul]
    rw [h_replace, hRu, smul_smul, inv_mul_cancel₀ hμ, one_smul]

theorem laplacianOp_of_resolventEigenvector_lift
    (g : SmoothRiemannianMetric I M) {μ : ℝ} (hμ : μ ≠ 0)
    {u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hu : u ∈ resolventEigenspace (I := I) (M := M) g μ) :
    laplacianOp (I := I) (M := M) g
        ⟨μ⁻¹ • resolvent (I := I) (M := M) g u,
          (laplacianDomain_mem_iff (I := I) (M := M) g).mpr
            ⟨μ⁻¹ • u, by
              rw [(resolvent (I := I) (M := M) g).map_smul]⟩⟩ =
      -(laplacianEigenvalueOf μ) • u := by
  have hRu : resolventL2 (I := I) (M := M) g u = μ • u :=
    (mem_resolventEigenspace_iff (I := I) (M := M) g μ u).mp hu
  have h_eq : (μ⁻¹ • resolvent (I := I) (M := M) g u :
        H1Compl (I := I) (M := M) g) =
      resolvent (I := I) (M := M) g (μ⁻¹ • u) := by
    rw [(resolvent (I := I) (M := M) g).map_smul]
  rw [show (⟨μ⁻¹ • resolvent (I := I) (M := M) g u,
        (laplacianDomain_mem_iff (I := I) (M := M) g).mpr
          ⟨μ⁻¹ • u, by
            rw [(resolvent (I := I) (M := M) g).map_smul]⟩⟩ :
        laplacianDomain (I := I) (M := M) g) =
      ⟨resolvent (I := I) (M := M) g (μ⁻¹ • u),
        (laplacianDomain_mem_iff (I := I) (M := M) g).mpr
          ⟨μ⁻¹ • u, rfl⟩⟩ from by
    apply Subtype.ext
    exact h_eq]
  rw [laplacianOp_resolvent]
  have h_HRl : H1ComplToLp (I := I) (M := M) g
        (resolvent (I := I) (M := M) g (μ⁻¹ • u)) =
      u := by
    rw [(resolvent (I := I) (M := M) g).map_smul]
    rw [(H1ComplToLp (I := I) (M := M) g).map_smul]
    have h_replace : H1ComplToLp (I := I) (M := M) g
          (resolvent (I := I) (M := M) g u) =
        resolventL2 (I := I) (M := M) g u := by
      rw [resolventL2_apply]
    rw [h_replace, hRu, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  rw [h_HRl]
  have h_eq_smul : u - (μ⁻¹ • u) = (1 - μ⁻¹) • u := by
    rw [sub_smul, one_smul]
  rw [h_eq_smul]
  unfold laplacianEigenvalueOf
  have h_alg : (1 - μ⁻¹) = -((1 - μ) / μ) := by
    field_simp
    ring
  rw [h_alg, neg_smul]

private lemma exists_unit_eigenvector
    (g : SmoothRiemannianMetric I M) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue
      ((resolventL2 (I := I) (M := M) g).toLinearMap) μ) :
    ∃ u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g),
      u ∈ resolventEigenspace (I := I) (M := M) g μ ∧ ‖u‖ = 1 := by
  obtain ⟨u, hu_mem, hu_ne⟩ := hμ.exists_hasEigenvector
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  refine ⟨‖u‖⁻¹ • u, ?_, ?_⟩
  · rw [mem_resolventEigenspace_iff]
    have hRu : resolventL2 (I := I) (M := M) g u = μ • u := by
      have hu_in : u ∈ resolventEigenspace (I := I) (M := M) g μ := hu_mem
      exact (mem_resolventEigenspace_iff (I := I) (M := M) g μ u).mp hu_in
    rw [(resolventL2 (I := I) (M := M) g).map_smul, hRu, smul_comm]
  · rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (ne_of_gt hu_pos)

private lemma resolvent_eigenvectors_orthogonal
    (g : SmoothRiemannianMetric I M) {μ ν : ℝ} (hμν : μ ≠ ν)
    {u v : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hu : u ∈ resolventEigenspace (I := I) (M := M) g μ)
    (hv : v ∈ resolventEigenspace (I := I) (M := M) g ν) :
    ⟪u, v⟫_ℝ = 0 := by
  have hSymm : ((resolventL2 (I := I) (M := M) g).toLinearMap).IsSymmetric :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mp
      (resolventL2_isSelfAdjoint (I := I) (M := M) g)
  have hortho := hSymm.orthogonalFamily_eigenspaces hμν
  exact hortho ⟨u, hu⟩ ⟨v, hv⟩

private lemma resolventL2_apply_eigenvector
    (g : SmoothRiemannianMetric I M) {μ : ℝ}
    {u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hu : u ∈ resolventEigenspace (I := I) (M := M) g μ) :
    resolventL2 (I := I) (M := M) g u = μ • u :=
  (mem_resolventEigenspace_iff (I := I) (M := M) g μ u).mp hu

private lemma resolventL2_image_separated_of_distinct_eigenvalues
    (g : SmoothRiemannianMetric I M)
    {ε : ℝ} (hε : 0 < ε)
    {f : ℕ → ℝ} (hf_inj : Function.Injective f)
    (hf_size : ∀ n, ε ≤ |f n|)
    (v : ℕ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (hv_mem : ∀ n, v n ∈ resolventEigenspace (I := I) (M := M) g (f n))
    (hv_norm : ∀ n, ‖v n‖ = 1) :
    ∀ n m : ℕ, n ≠ m →
      Real.sqrt 2 * ε ≤ ‖resolventL2 (I := I) (M := M) g (v n) -
                         resolventL2 (I := I) (M := M) g (v m)‖ := by
  intro n m hnm
  have hRn : resolventL2 (I := I) (M := M) g (v n) = f n • v n :=
    resolventL2_apply_eigenvector (I := I) (M := M) g (hv_mem n)
  have hRm : resolventL2 (I := I) (M := M) g (v m) = f m • v m :=
    resolventL2_apply_eigenvector (I := I) (M := M) g (hv_mem m)
  have hfne : f n ≠ f m := fun h => hnm (hf_inj h)
  have hortho : ⟪v n, v m⟫_ℝ = 0 :=
    resolvent_eigenvectors_orthogonal (I := I) (M := M) g hfne
      (hv_mem n) (hv_mem m)
  have h_norm_sq : ‖f n • v n - f m • v m‖ ^ 2 =
      (f n) ^ 2 + (f m) ^ 2 := by
    rw [@norm_sub_sq_real]
    rw [norm_smul, norm_smul, mul_pow, mul_pow]
    rw [hv_norm n, hv_norm m]
    rw [one_pow, mul_one, mul_one]
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    rw [sq_abs, sq_abs]
    rw [real_inner_smul_left, real_inner_smul_right]
    rw [hortho, mul_zero, mul_zero]
    ring
  have h_norm_sq_lb : 2 * ε ^ 2 ≤ ‖f n • v n - f m • v m‖ ^ 2 := by
    rw [h_norm_sq]
    have h1 : ε ^ 2 ≤ (f n) ^ 2 := by
      have h_abs := hf_size n
      have h_abs_sq : ε ^ 2 ≤ |f n| ^ 2 := by
        have : 0 ≤ ε := hε.le
        nlinarith [hf_size n, sq_nonneg (|f n| - ε)]
      have h_sq_abs : |f n| ^ 2 = (f n) ^ 2 := sq_abs _
      linarith
    have h2 : ε ^ 2 ≤ (f m) ^ 2 := by
      have h_abs := hf_size m
      have h_abs_sq : ε ^ 2 ≤ |f m| ^ 2 := by
        have : 0 ≤ ε := hε.le
        nlinarith [hf_size m, sq_nonneg (|f m| - ε)]
      have h_sq_abs : |f m| ^ 2 = (f m) ^ 2 := sq_abs _
      linarith
    linarith
  have h_lhs_nn : 0 ≤ ‖f n • v n - f m • v m‖ := norm_nonneg _
  have h_target : Real.sqrt (2 * ε ^ 2) ≤ ‖f n • v n - f m • v m‖ := by
    rw [show ‖f n • v n - f m • v m‖ =
        Real.sqrt (‖f n • v n - f m • v m‖ ^ 2) from
      (Real.sqrt_sq h_lhs_nn).symm]
    exact Real.sqrt_le_sqrt h_norm_sq_lb
  have h_sqrt_eq : Real.sqrt (2 * ε ^ 2) = Real.sqrt 2 * ε := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show (ε ^ 2 : ℝ) = ε * ε from sq ε]
    rw [Real.sqrt_mul_self hε.le]
  rw [hRn, hRm]
  rw [← h_sqrt_eq]
  exact h_target

theorem resolvent_eigenvalues_finite_above
    (g : SmoothRiemannianMetric I M)
    (hCompact : IsCompactOperator (resolventL2 (I := I) (M := M) g))
    {ε : ℝ} (hε : 0 < ε) :
    Set.Finite { μ : ℝ |
      Module.End.HasEigenvalue
          ((resolventL2 (I := I) (M := M) g).toLinearMap) μ ∧ ε ≤ |μ| } := by
  by_contra h_inf
  rw [Set.not_finite] at h_inf
  let f : ℕ ↪ _ := h_inf.natEmbedding
  set f' : ℕ → ℝ := fun n => (f n : ℝ)
  have hf_eig : ∀ n, Module.End.HasEigenvalue
      ((resolventL2 (I := I) (M := M) g).toLinearMap) (f' n) := fun n =>
    (f n).property.1
  have hf_size : ∀ n, ε ≤ |f' n| := fun n => (f n).property.2
  have hf_inj' : Function.Injective f' := by
    intro n m h
    have h1 : f n = f m := by
      apply Subtype.ext; exact h
    exact Function.Embedding.injective f h1
  choose v hv_mem hv_norm using fun n =>
    exists_unit_eigenvector (I := I) (M := M) g (hf_eig n)
  have h_sep := resolventL2_image_separated_of_distinct_eigenvalues
    (I := I) (M := M) g hε hf_inj' hf_size v hv_mem hv_norm
  have h_v_in_ball : ∀ n, v n ∈ Metric.closedBall
      (0 : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) 1 := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [hv_norm n]
  obtain ⟨K, hK_compact, hK_subset⟩ :=
    hCompact.image_closedBall_subset_compact (1 : ℝ)
  have h_R_v_in_K : ∀ n, resolventL2 (I := I) (M := M) g (v n) ∈ K := by
    intro n
    apply hK_subset
    refine ⟨v n, h_v_in_ball n, ?_⟩
    rfl
  obtain ⟨y, hyK, ψ, hψ_mono, hψy⟩ := hK_compact.tendsto_subseq h_R_v_in_K
  have h_cauchy : CauchySeq (fun n =>
      resolventL2 (I := I) (M := M) g (v (ψ n))) :=
    hψy.cauchySeq
  rw [Metric.cauchySeq_iff'] at h_cauchy
  have h_sep_pos : 0 < Real.sqrt 2 * ε := by
    have h_sqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
    exact mul_pos h_sqrt2_pos hε
  obtain ⟨N, hN⟩ := h_cauchy (Real.sqrt 2 * ε) h_sep_pos
  have h_dist : dist (resolventL2 (I := I) (M := M) g (v (ψ (N + 1))))
        (resolventL2 (I := I) (M := M) g (v (ψ N))) < Real.sqrt 2 * ε := by
    have := hN (N + 1) (Nat.le_succ N)
    exact this
  have h_ne : ψ (N + 1) ≠ ψ N := by
    intro h_eq
    have h_lt : ψ N < ψ (N + 1) := hψ_mono (Nat.lt_succ_self N)
    rw [h_eq] at h_lt
    exact lt_irrefl _ h_lt
  have h_sep_specific := h_sep (ψ (N + 1)) (ψ N) h_ne
  rw [show dist (resolventL2 (I := I) (M := M) g (v (ψ (N + 1))))
        (resolventL2 (I := I) (M := M) g (v (ψ N))) =
      ‖resolventL2 (I := I) (M := M) g (v (ψ (N + 1))) -
        resolventL2 (I := I) (M := M) g (v (ψ N))‖ from
    dist_eq_norm _ _] at h_dist
  linarith [h_sep_specific, h_dist]

end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Scalar/Spectrum.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Scalar/Compactness.lean ======
section

open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Equivalence
open DifferentialGeometry.Analysis.Sobolev.EquivalenceReverse

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]
  [NeZero (Module.finrank ℝ E)]

omit [NeZero (Module.finrank ℝ E)] in
private lemma eLpNorm_smoothScalar_le_norm_smoothScalar
    {g : SmoothRiemannianMetric I M} (s : SmoothScalar g) :
    eLpNorm s.toFun 2 (riemannianVolumeMeasure (I := I) (M := M) g) ≤
      ENNReal.ofReal ‖s‖ := by
  have h_norm_le : ‖smoothToLp (I := I) (M := M) g s‖ ≤ ‖s‖ := s.norm_smoothToLp_le
  have h_lp_norm_def :
      ‖smoothToLp (I := I) (M := M) g s‖ =
        (eLpNorm s.toFun 2 (riemannianVolumeMeasure (I := I) (M := M) g)).toReal := by
    rw [smoothToLp_apply]
    rw [Lp.norm_def]
    congr 1
    exact eLpNorm_congr_ae (MemLp.coeFn_toLp s.memLp_two)
  have h_finite : eLpNorm s.toFun 2
      (riemannianVolumeMeasure (I := I) (M := M) g) ≠ ⊤ :=
    s.memLp_two.eLpNorm_ne_top
  have h_real : (eLpNorm s.toFun 2
      (riemannianVolumeMeasure (I := I) (M := M) g)).toReal ≤ ‖s‖ := by
    rw [← h_lp_norm_def]; exact h_norm_le
  have h_re : eLpNorm s.toFun 2
      (riemannianVolumeMeasure (I := I) (M := M) g) =
      ENNReal.ofReal (eLpNorm s.toFun 2
        (riemannianVolumeMeasure (I := I) (M := M) g)).toReal :=
    (ENNReal.ofReal_toReal h_finite).symm
  rw [h_re]
  exact ENNReal.ofReal_le_ofReal h_real

omit [NeZero (Module.finrank ℝ E)] in
private lemma SmoothScalar.sqrt_g_inner_grad_memLp_two
    {g : SmoothRiemannianMetric I M} (s : SmoothScalar g) :
    MemLp (fun x : M => Real.sqrt
        (g.inner x ((gradG (I := I) g ⟨s.toFun, s.smooth⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
          ((gradG (I := I) g ⟨s.toFun, s.smooth⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)))
      2 (riemannianVolumeMeasure (I := I) (M := M) g) := by
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  have h_cont : Continuous (fun x : M => Real.sqrt
      (g.inner x ((gradG (I := I) g ⟨s.toFun, s.smooth⟩ :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
        ((gradG (I := I) g ⟨s.toFun, s.smooth⟩ :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x))) :=
    Real.continuous_sqrt.comp (s.continuous_inner_grad s)
  exact h_cont.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [NeZero (Module.finrank ℝ E)] in
private lemma eLpNorm_sqrt_g_inner_grad_le_norm_smoothScalar
    {g : SmoothRiemannianMetric I M} (s : SmoothScalar g) :
    eLpNorm (fun x : M => Real.sqrt
        (g.inner x ((gradG (I := I) g ⟨s.toFun, s.smooth⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
          ((gradG (I := I) g ⟨s.toFun, s.smooth⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)))
      2 (riemannianVolumeMeasure (I := I) (M := M) g) ≤
      ENNReal.ofReal ‖s‖ := by
  set f : M → ℝ := fun x : M => Real.sqrt
      (g.inner x ((gradG (I := I) g ⟨s.toFun, s.smooth⟩ :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
        ((gradG (I := I) g ⟨s.toFun, s.smooth⟩ :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)) with hf_def
  have hf_memLp : MemLp f 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
    s.sqrt_g_inner_grad_memLp_two
  set Fp : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
    hf_memLp.toLp f with hFp_def
  have h_norm_sq : ‖Fp‖ ^ 2 = ∫ x, f x * f x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    have h := real_inner_self_eq_norm_sq Fp
    rw [L2.inner_def (𝕜 := ℝ)] at h
    have hae : (fun a : M => @inner ℝ _ _ ((Fp : Lp ℝ 2 _) a) ((Fp : Lp ℝ 2 _) a)) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
        (fun a : M => f a * f a) := by
      have hae_coe : (Fp : Lp ℝ 2 _) =ᵐ[
          riemannianVolumeMeasure (I := I) (M := M) g] f :=
        MemLp.coeFn_toLp hf_memLp
      filter_upwards [hae_coe] with a hae_a
      rw [hae_a]
      rfl
    rw [integral_congr_ae hae] at h
    exact h.symm
  have h_f_sq : ∀ x : M, f x * f x =
      g.inner x ((gradG (I := I) g ⟨s.toFun, s.smooth⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
        ((gradG (I := I) g ⟨s.toFun, s.smooth⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) := by
    intro x
    have hnn : 0 ≤ g.inner x ((gradG (I := I) g ⟨s.toFun, s.smooth⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
        ((gradG (I := I) g ⟨s.toFun, s.smooth⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) :=
      SmoothRiemannianMetric_inner_self_nonneg g x _
    rw [hf_def]
    rw [show Real.sqrt _ * Real.sqrt _ = (Real.sqrt _) ^ 2 from (sq _).symm]
    exact Real.sq_sqrt hnn
  rw [show (fun x : M => f x * f x) = fun x => g.inner x
        ((gradG (I := I) g ⟨s.toFun, s.smooth⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
        ((gradG (I := I) g ⟨s.toFun, s.smooth⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) from
      funext h_f_sq] at h_norm_sq
  have h_decomp : ‖s‖ ^ 2 =
      (∫ x, s.toFun x * s.toFun x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) +
      (∫ x, g.inner x ((gradG (I := I) g ⟨s.toFun, s.smooth⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ((gradG (I := I) g ⟨s.toFun, s.smooth⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) := by
    rw [s.norm_sq_eq_inner_self]
    rfl
  have h_l2_nn : 0 ≤ ∫ x, s.toFun x * s.toFun x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g) :=
    s.integral_mul_self_nonneg
  have h_grad_le : (∫ x, g.inner x ((gradG (I := I) g ⟨s.toFun, s.smooth⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ((gradG (I := I) g ⟨s.toFun, s.smooth⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤ ‖s‖ ^ 2 := by
    linarith
  have h_Fp_norm_sq_le : ‖Fp‖ ^ 2 ≤ ‖s‖ ^ 2 := by
    rw [h_norm_sq]; exact h_grad_le
  have h_Fp_norm_le : ‖Fp‖ ≤ ‖s‖ := by
    have h_rhs_nn : 0 ≤ ‖s‖ := norm_nonneg _
    exact abs_le_of_sq_le_sq' h_Fp_norm_sq_le h_rhs_nn |>.2
  have h_lp_norm_def :
      ‖Fp‖ =
        (eLpNorm f 2 (riemannianVolumeMeasure (I := I) (M := M) g)).toReal := by
    rw [hFp_def]
    rw [Lp.norm_def]
    congr 1
    exact eLpNorm_congr_ae (MemLp.coeFn_toLp hf_memLp)
  have h_finite : eLpNorm f 2 (riemannianVolumeMeasure (I := I) (M := M) g) ≠ ⊤ :=
    hf_memLp.eLpNorm_ne_top
  have h_real : (eLpNorm f 2 (riemannianVolumeMeasure (I := I) (M := M) g)).toReal ≤ ‖s‖ := by
    rw [← h_lp_norm_def]; exact h_Fp_norm_le
  have h_re : eLpNorm f 2 (riemannianVolumeMeasure (I := I) (M := M) g) =
      ENNReal.ofReal (eLpNorm f 2 (riemannianVolumeMeasure (I := I) (M := M) g)).toReal :=
    (ENNReal.ofReal_toReal h_finite).symm
  rw [h_re]
  exact ENNReal.ofReal_le_ofReal h_real

omit [NeZero (Module.finrank ℝ E)] in
private lemma exists_smooth_close_to_H1 (g : SmoothRiemannianMetric I M)
    (v : H1Compl g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : SmoothScalar g, ‖v - smoothToH1Compl (I := I) (M := M) g s‖ < δ := by
  have h_dense : DenseRange (smoothToH1Compl (I := I) (M := M) g) :=
    denseRange_smoothToH1Compl (I := I) (M := M) g
  rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall] at h_dense
  have hv_in : v ∈ closure (Set.range (smoothToH1Compl (I := I) (M := M) g)) :=
    h_dense v
  rw [Metric.mem_closure_iff] at hv_in
  obtain ⟨q, ⟨s, hs_eq⟩, hs_close⟩ := hv_in δ hδ
  refine ⟨s, ?_⟩
  rw [show smoothToH1Compl (I := I) (M := M) g s = q from hs_eq]
  rw [dist_eq_norm] at hs_close
  exact hs_close


theorem H1ComplToLp_isCompactOperator (g : SmoothRiemannianMetric I M) :
    IsCompactOperator (H1ComplToLp (I := I) (M := M) g) := by
  classical
  have h_iff := isCompactOperator_iff_isCompact_closure_image_closedBall
      (H1ComplToLp (I := I) (M := M) g : H1Compl g →ₗ[ℝ]
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) zero_lt_one
  refine h_iff.mpr ?_
  rw [isCompact_iff_isSeqCompact]
  set T : H1Compl g →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
    H1ComplToLp (I := I) (M := M) g with hT_def
  intro y hy_in_closure
  have h_choose_z : ∀ n : ℕ, ∃ z ∈ T '' Metric.closedBall (0 : H1Compl g) 1,
      dist (y n) z < 1 / (n + 1 : ℝ) := by
    intro n
    have h_pos : (0 : ℝ) < 1 / (n + 1) := by positivity
    have hy_n := hy_in_closure n
    rw [Metric.mem_closure_iff] at hy_n
    exact hy_n _ h_pos
  choose z hz_mem hz_close using h_choose_z
  have h_choose_x : ∀ n : ℕ,
      ∃ x ∈ Metric.closedBall (0 : H1Compl g) 1, T x = z n := fun n => hz_mem n
  choose x hx_mem hx_eq using h_choose_x
  have h_choose_s : ∀ n : ℕ, ∃ s : SmoothScalar g,
      ‖x n - smoothToH1Compl (I := I) (M := M) g s‖ < 1 / (n + 1 : ℝ) := by
    intro n
    have h_pos : (0 : ℝ) < 1 / (n + 1) := by positivity
    exact exists_smooth_close_to_H1 (I := I) (M := M) g (x n) h_pos
  choose s hs_close using h_choose_s
  have h_xn_norm : ∀ n : ℕ, ‖x n‖ ≤ 1 := by
    intro n
    have hxn_mem : x n ∈ Metric.closedBall (0 : H1Compl g) 1 := hx_mem n
    rw [Metric.mem_closedBall, dist_zero_right] at hxn_mem
    exact hxn_mem
  have h_s_isometric : ∀ n : ℕ,
      ‖smoothToH1Compl (I := I) (M := M) g (s n)‖ = ‖s n‖ := by
    intro n
    rw [smoothToH1Compl_apply]
    exact UniformSpace.Completion.norm_coe (s n)
  have h_sn_norm_le_two : ∀ n : ℕ, ‖s n‖ ≤ 2 := by
    intro n
    have h_iso := h_s_isometric n
    have h_close : ‖x n - smoothToH1Compl (I := I) (M := M) g (s n)‖ ≤ 1 := by
      have h_lt : ‖x n - smoothToH1Compl (I := I) (M := M) g (s n)‖ < 1 / (n + 1) :=
        hs_close n
      have h_inv_le_one : (1 : ℝ) / (n + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      linarith
    have h_xn_le : ‖x n‖ ≤ 1 := h_xn_norm n
    have h_tri : ‖smoothToH1Compl (I := I) (M := M) g (s n)‖ ≤
        ‖x n‖ + ‖x n - smoothToH1Compl (I := I) (M := M) g (s n)‖ := by
      have h_id : smoothToH1Compl (I := I) (M := M) g (s n) =
          x n - (x n - smoothToH1Compl (I := I) (M := M) g (s n)) := by
        abel
      have h_norm_le : ‖x n - (x n - smoothToH1Compl (I := I) (M := M) g (s n))‖ ≤
          ‖x n‖ + ‖x n - smoothToH1Compl (I := I) (M := M) g (s n)‖ :=
        norm_sub_le (x n) (x n - smoothToH1Compl (I := I) (M := M) g (s n))
      have h_id' : ‖smoothToH1Compl (I := I) (M := M) g (s n)‖ =
          ‖x n - (x n - smoothToH1Compl (I := I) (M := M) g (s n))‖ := by
        rw [← h_id]
      rw [h_id']
      exact h_norm_le
    have h_smooth_le : ‖smoothToH1Compl (I := I) (M := M) g (s n)‖ ≤ 2 := by linarith
    rw [← h_iso]
    exact h_smooth_le
  have h_two_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h_one_le_two : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  obtain ⟨C₀, hC₀_nn, hC₀_bound⟩ :=
    wkpNormChart_le_const_mul_intrinsicLpComponents_smooth_uniform (E := E) (H := H)
      (I := I) (M := M) g (p := 2) h_one_le_two h_two_ne_top
  have h_wkp_bound : ∀ n : ℕ,
      wkpNormChart (I := I) (M := M) 1 2 (s n).toFun ≤
        ENNReal.ofReal (4 * C₀) := by
    intro n
    have h := hC₀_bound (s n).smooth
    have h_eq : (fun x : M => Real.sqrt
            (g.inner x
              (DifferentialGeometry.Geometry.Operator.gradFun
                (I := I) g (s n).toFun x)
              (DifferentialGeometry.Geometry.Operator.gradFun
                (I := I) g (s n).toFun x))) =
          (fun x : M => Real.sqrt
            (g.inner x ((gradG (I := I) g ⟨(s n).toFun, (s n).smooth⟩ :
                Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
              ((gradG (I := I) g ⟨(s n).toFun, (s n).smooth⟩ :
                Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x))) := by
      funext x
      rfl
    rw [h_eq] at h
    have h_l2 := eLpNorm_smoothScalar_le_norm_smoothScalar (I := I) (M := M) (s n)
    have h_grad := eLpNorm_sqrt_g_inner_grad_le_norm_smoothScalar (I := I) (M := M) (s n)
    have h_sum_le :
        eLpNorm (s n).toFun 2
            (riemannianVolumeMeasure (I := I) (M := M) g) +
          eLpNorm (fun x : M => Real.sqrt
            (g.inner x ((gradG (I := I) g ⟨(s n).toFun, (s n).smooth⟩ :
                Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
              ((gradG (I := I) g ⟨(s n).toFun, (s n).smooth⟩ :
                Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x))) 2
              (riemannianVolumeMeasure (I := I) (M := M) g) ≤
          ENNReal.ofReal ‖s n‖ + ENNReal.ofReal ‖s n‖ :=
      add_le_add h_l2 h_grad
    have h_sn_le := h_sn_norm_le_two n
    have h_two_two : ENNReal.ofReal ‖s n‖ + ENNReal.ofReal ‖s n‖ ≤ ENNReal.ofReal (2 + 2) := by
      have h_sum : ENNReal.ofReal ‖s n‖ + ENNReal.ofReal ‖s n‖ =
          ENNReal.ofReal (‖s n‖ + ‖s n‖) :=
        (ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)).symm
      rw [h_sum]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have h_chain := h_sum_le.trans h_two_two
    have h_step :
        wkpNormChart (I := I) (M := M) 1 2 (s n).toFun ≤
          ENNReal.ofReal C₀ * ENNReal.ofReal (2 + 2) := by
      refine h.trans ?_
      gcongr
    have h_mul : ENNReal.ofReal C₀ * ENNReal.ofReal (2 + 2) =
        ENNReal.ofReal (C₀ * (2 + 2)) :=
      (ENNReal.ofReal_mul hC₀_nn).symm
    rw [h_mul] at h_step
    have h_eq_4 : C₀ * (2 + 2) = 4 * C₀ := by ring
    rw [h_eq_4] at h_step
    exact h_step
  have h_sn_meas : ∀ n : ℕ, Measurable (s n).toFun := fun n =>
    (s n).smooth.continuous.measurable
  have h_one_le_ofReal_two : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have h_sn_memWkp : ∀ n : ℕ, MemWkpChart
      (I := I) (M := M) 1 (ENNReal.ofReal 2) (s n).toFun := fun n =>
    MemWkpChart_of_contMDiff
      (I := I) (M := M) h_one_le_ofReal_two (s n).smooth
  have h_two_eq : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        ENNReal.ofReal_natCast]
    norm_num
  have h_wkp_bound' : ∀ n : ℕ,
      wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal 2) (s n).toFun ≤
        ENNReal.ofReal (4 * C₀) := by
    intro n
    rw [h_two_eq]
    exact h_wkp_bound n
  obtain ⟨φ, hφ_mono, u_lim, hu_lim_memLp_pou, hu_lim_tendsto_pou⟩ :=
    rellich_kondrachov_chart_seq
      (I := I) (M := M) g (p := 2) (by norm_num) h_sn_meas h_sn_memWkp h_wkp_bound'
  have h_pou_eq_g :
      DifferentialGeometry.Integral.Measure.riemannianMeasure (I := I) g
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) =
      riemannianVolumeMeasure (I := I) (M := M) g :=
    (riemannianVolumeMeasure_def (I := I) (M := M) g).symm
  rw [h_pou_eq_g] at hu_lim_memLp_pou
  rw [h_pou_eq_g] at hu_lim_tendsto_pou
  rw [h_two_eq] at hu_lim_memLp_pou
  rw [h_two_eq] at hu_lim_tendsto_pou
  set L : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
    hu_lim_memLp_pou.toLp u_lim with hL_def
  have h_smooth_tendsto :
      Tendsto (fun k => smoothToLp (I := I) (M := M) g (s (φ k))) atTop (𝓝 L) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
        (f := fun k => (s (φ k)).toFun)
        (f_ℒp := fun k => (s (φ k)).memLp_two)
        (f_lim := u_lim)
        (f_lim_ℒp := hu_lim_memLp_pou)).mpr hu_lim_tendsto_pou
    rw [hL_def]
    refine h.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
    exact smoothToLp_apply (I := I) (M := M) g (s (φ k))
  have h_y_tendsto : Tendsto (fun k => y (φ k)) atTop (𝓝 L) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (f := fun k : ℕ =>
        dist (y (φ k)) L) (fun k => dist_nonneg)
      (g := fun k : ℕ => 2 * (1 / ((k : ℝ) + 1)) +
              dist (smoothToLp (I := I) (M := M) g (s (φ k))) L)
      (fun k => ?_)
      ?_
    · have h_t1 : dist (y (φ k)) L ≤
          dist (y (φ k)) (z (φ k)) + dist (z (φ k)) L := dist_triangle _ _ _
      have h_t2 : dist (z (φ k)) L ≤
          dist (z (φ k)) (smoothToLp (I := I) (M := M) g (s (φ k))) +
            dist (smoothToLp (I := I) (M := M) g (s (φ k))) L :=
        dist_triangle _ _ _
      have h_yz : dist (y (φ k)) (z (φ k)) < 1 / ((φ k : ℝ) + 1) :=
        hz_close (φ k)
      have hT_s_eq : smoothToLp (I := I) (M := M) g (s (φ k)) =
          T (smoothToH1Compl (I := I) (M := M) g (s (φ k))) := by
        rw [hT_def]
        exact (H1ComplToLp_smoothToH1Compl (I := I) (M := M) g (s (φ k))).symm
      have h_zS_eq : z (φ k) - smoothToLp (I := I) (M := M) g (s (φ k)) =
          T (x (φ k) - smoothToH1Compl (I := I) (M := M) g (s (φ k))) := by
        rw [← hx_eq (φ k), hT_s_eq, ← T.map_sub]
      have h_zS_dist : dist (z (φ k)) (smoothToLp (I := I) (M := M) g (s (φ k))) =
          ‖T (x (φ k) - smoothToH1Compl (I := I) (M := M) g (s (φ k)))‖ := by
        rw [dist_eq_norm]
        rw [h_zS_eq]
      have h_zS_le : dist (z (φ k)) (smoothToLp (I := I) (M := M) g (s (φ k))) ≤
          ‖x (φ k) - smoothToH1Compl (I := I) (M := M) g (s (φ k))‖ := by
        rw [h_zS_dist]
        rw [hT_def]
        exact norm_H1ComplToLp_apply_le (I := I) (M := M) g _
      have h_xs_lt : ‖x (φ k) - smoothToH1Compl (I := I) (M := M) g (s (φ k))‖ <
          1 / ((φ k : ℝ) + 1) :=
        hs_close (φ k)
      have h_phi_ge : (k : ℝ) + 1 ≤ (φ k : ℝ) + 1 := by
        have h_phi_ge_k : k ≤ φ k := hφ_mono.le_apply
        exact_mod_cast Nat.add_le_add_right h_phi_ge_k 1
      have h_phi_pos : (0 : ℝ) < (φ k : ℝ) + 1 := by
        have : (0 : ℝ) ≤ (φ k : ℝ) := Nat.cast_nonneg _
        linarith
      have h_k_pos : (0 : ℝ) < (k : ℝ) + 1 := by
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
        linarith
      have h_inv_le : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le h_k_pos h_phi_ge
      calc
        dist (y (φ k)) L
            ≤ dist (y (φ k)) (z (φ k)) + dist (z (φ k)) L := h_t1
        _ ≤ dist (y (φ k)) (z (φ k)) +
              (dist (z (φ k)) (smoothToLp (I := I) (M := M) g (s (φ k))) +
                dist (smoothToLp (I := I) (M := M) g (s (φ k))) L) :=
              add_le_add le_rfl h_t2
        _ ≤ 1 / ((φ k : ℝ) + 1) + 1 / ((φ k : ℝ) + 1) +
              dist (smoothToLp (I := I) (M := M) g (s (φ k))) L := by
              have hzS_lt : dist (z (φ k)) (smoothToLp (I := I) (M := M) g (s (φ k))) <
                  1 / ((φ k : ℝ) + 1) := lt_of_le_of_lt h_zS_le h_xs_lt
              linarith [le_of_lt h_yz, le_of_lt hzS_lt]
        _ ≤ 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) +
              dist (smoothToLp (I := I) (M := M) g (s (φ k))) L := by
              linarith
        _ = 2 * (1 / ((k : ℝ) + 1)) +
              dist (smoothToLp (I := I) (M := M) g (s (φ k))) L := by ring
    · have h1 : Tendsto (fun k : ℕ => 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        rw [show (0 : ℝ) = 2 * 0 by ring]
        exact (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun k : ℕ =>
          dist (smoothToLp (I := I) (M := M) g (s (φ k))) L) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp h_smooth_tendsto
      rw [show (0 : ℝ) = 0 + 0 by ring]
      exact h1.add h2
  refine ⟨L, ?_, φ, hφ_mono, h_y_tendsto⟩
  · exact IsClosed.mem_of_tendsto isClosed_closure h_y_tendsto
      (Filter.Eventually.of_forall (fun k => hy_in_closure (φ k)))

theorem resolventL2_isCompactOperator (g : SmoothRiemannianMetric I M) :
    IsCompactOperator (resolventL2 (I := I) (M := M) g) := by
  have h_eq : (resolventL2 (I := I) (M := M) g : _ → _) =
      (H1ComplToLp (I := I) (M := M) g) ∘ (resolvent (I := I) (M := M) g) := by
    funext f
    rw [resolventL2_apply]
    rfl
  rw [show (resolventL2 (I := I) (M := M) g : _ → _) =
        (fun v => (H1ComplToLp (I := I) (M := M) g) v) ∘
          (fun f => (resolvent (I := I) (M := M) g) f) from h_eq]
  exact (H1ComplToLp_isCompactOperator (I := I) (M := M) g).comp_clm
    (resolvent (I := I) (M := M) g)

theorem resolventEigenspace_finiteDim_of_eigenvalue_ne_zero
    (g : SmoothRiemannianMetric I M)
    {μ : ℝ} (hμ : μ ≠ 0) :
    FiniteDimensional ℝ (resolventEigenspace (I := I) (M := M) g μ) :=
  resolventEigenspace_finiteDim (I := I) (M := M) g
    (resolventL2_isCompactOperator (I := I) (M := M) g) hμ

theorem resolventEigenspaces_iSup_orthogonal_eq_bot_on_closed
    (g : SmoothRiemannianMetric I M) :
    (⨆ μ : ℝ, resolventEigenspace (I := I) (M := M) g μ)ᗮ = ⊥ :=
  resolventEigenspaces_iSup_orthogonal_eq_bot (I := I) (M := M) g
    (resolventL2_isCompactOperator (I := I) (M := M) g)

theorem resolvent_eigenvalues_finite_above_on_closed
    (g : SmoothRiemannianMetric I M) {ε : ℝ} (hε : 0 < ε) :
    Set.Finite { μ : ℝ |
      Module.End.HasEigenvalue
          ((resolventL2 (I := I) (M := M) g).toLinearMap) μ ∧ ε ≤ |μ| } :=
  resolvent_eigenvalues_finite_above (I := I) (M := M) g
    (resolventL2_isCompactOperator (I := I) (M := M) g) hε

end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Scalar/Compactness.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Scalar/EigenBasis.lean ======
section



noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

omit [NeZero (Module.finrank ℝ E)] in
theorem resolventL2_injective (g : SmoothRiemannianMetric I M) :
    Function.Injective (resolventL2 (I := I) (M := M) g) := by
  rw [injective_iff_map_eq_zero]
  intro u hRu
  have h_var := resolvent_inner_eq_lpFunctional (I := I) (M := M) g u
    (resolvent (I := I) (M := M) g u)
  have h_self_norm : ⟪resolvent (I := I) (M := M) g u,
        resolvent (I := I) (M := M) g u⟫_ℝ =
      ‖resolvent (I := I) (M := M) g u‖ ^ 2 :=
    real_inner_self_eq_norm_sq _
  have h_replace : H1ComplToLp (I := I) (M := M) g
        (resolvent (I := I) (M := M) g u) =
      resolventL2 (I := I) (M := M) g u := by
    rw [resolventL2_apply]
  rw [h_self_norm] at h_var
  rw [h_replace, hRu, inner_zero_left] at h_var
  have h_resolvent_zero : resolvent (I := I) (M := M) g u = 0 := by
    have h_norm_sq_zero : ‖resolvent (I := I) (M := M) g u‖ ^ 2 = 0 := h_var
    have h_norm_zero : ‖resolvent (I := I) (M := M) g u‖ = 0 :=
      pow_eq_zero_iff (two_ne_zero) |>.mp h_norm_sq_zero
    exact norm_eq_zero.mp h_norm_zero
  apply resolvent_injective (I := I) (M := M) g
  rw [(resolvent (I := I) (M := M) g).map_zero]
  exact h_resolvent_zero

omit [NeZero (Module.finrank ℝ E)] in
theorem H1ComplToLp_injective_on_laplacianDomain
    (g : SmoothRiemannianMetric I M)
    {u v : laplacianDomain (I := I) (M := M) g}
    (h_eq : H1ComplToLp (I := I) (M := M) g (u : H1Compl g) =
            H1ComplToLp (I := I) (M := M) g (v : H1Compl g)) :
    (u : H1Compl g) = (v : H1Compl g) := by
  set wu : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
    laplacianDomain.preimage (I := I) (M := M) g u with hwu_def
  set wv : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
    laplacianDomain.preimage (I := I) (M := M) g v with hwv_def
  have h_u_res : (u : H1Compl g) =
      resolvent (I := I) (M := M) g wu :=
    (resolvent_laplacianDomain_preimage_eq (I := I) (M := M) g u).symm
  have h_v_res : (v : H1Compl g) =
      resolvent (I := I) (M := M) g wv :=
    (resolvent_laplacianDomain_preimage_eq (I := I) (M := M) g v).symm
  have hLHS : resolventL2 (I := I) (M := M) g wu =
      H1ComplToLp (I := I) (M := M) g
        (resolvent (I := I) (M := M) g wu) :=
    resolventL2_apply (I := I) (M := M) g _
  have hRHS : resolventL2 (I := I) (M := M) g wv =
      H1ComplToLp (I := I) (M := M) g
        (resolvent (I := I) (M := M) g wv) :=
    resolventL2_apply (I := I) (M := M) g _
  have h_eq_L2 :
      resolventL2 (I := I) (M := M) g wu =
      resolventL2 (I := I) (M := M) g wv := by
    rw [hLHS, hRHS, ← h_u_res, ← h_v_res]
    exact h_eq
  have h_pre_eq : wu = wv := by
    have h_inj := resolventL2_injective (I := I) (M := M) g
    exact h_inj h_eq_L2
  rw [h_u_res, h_v_res, h_pre_eq]

omit [NeZero (Module.finrank ℝ E)] in
theorem resolventEigenspace_zero_eq_bot (g : SmoothRiemannianMetric I M) :
    resolventEigenspace (I := I) (M := M) g 0 = ⊥ := by
  unfold resolventEigenspace
  rw [Module.End.eigenspace_zero]
  rw [LinearMap.ker_eq_bot]
  exact resolventL2_injective (I := I) (M := M) g

def NonzeroResolventEigenvalue (g : SmoothRiemannianMetric I M) : Type _ :=
  { μ : ℝ // μ ≠ 0 ∧
    Module.End.HasEigenvalue ((resolventL2 (I := I) (M := M) g).toLinearMap) μ }

namespace NonzeroResolventEigenvalue

variable {g : SmoothRiemannianMetric I M}

def val (μ : NonzeroResolventEigenvalue (I := I) (M := M) g) : ℝ := μ.1

omit [NeZero (Module.finrank ℝ E)] in
lemma val_ne_zero (μ : NonzeroResolventEigenvalue (I := I) (M := M) g) :
    μ.val ≠ 0 := μ.2.1

omit [NeZero (Module.finrank ℝ E)] in
lemma hasEigenvalue (μ : NonzeroResolventEigenvalue (I := I) (M := M) g) :
    Module.End.HasEigenvalue
      ((resolventL2 (I := I) (M := M) g).toLinearMap) μ.val :=
  μ.2.2

omit [NeZero (Module.finrank ℝ E)] in
@[ext] lemma ext (μ ν : NonzeroResolventEigenvalue (I := I) (M := M) g)
    (h : μ.val = ν.val) : μ = ν := Subtype.ext h

end NonzeroResolventEigenvalue

omit [NeZero (Module.finrank ℝ E)] in
private lemma nonzero_resolvent_eigenvalues_set_eq_iUnion
    (g : SmoothRiemannianMetric I M) :
    { μ : ℝ | μ ≠ 0 ∧
        Module.End.HasEigenvalue
          ((resolventL2 (I := I) (M := M) g).toLinearMap) μ } =
      ⋃ n : ℕ, { μ : ℝ |
        Module.End.HasEigenvalue
          ((resolventL2 (I := I) (M := M) g).toLinearMap) μ ∧
        (1 : ℝ) / (n + 1) ≤ |μ| } := by
  ext μ
  constructor
  · rintro ⟨hμ_ne, hμ_eig⟩
    have h_abs_pos : 0 < |μ| := abs_pos.mpr hμ_ne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt h_abs_pos
    refine Set.mem_iUnion.mpr ⟨n, hμ_eig, ?_⟩
    exact le_of_lt hn
  · rintro hμ_in_union
    obtain ⟨n, hμ_in_n⟩ := Set.mem_iUnion.mp hμ_in_union
    obtain ⟨hμ_eig, hμ_size⟩ := hμ_in_n
    refine ⟨?_, hμ_eig⟩
    have h_pos : (0 : ℝ) < 1 / (n + 1) := by positivity
    have h_abs_pos : 0 < |μ| := lt_of_lt_of_le h_pos hμ_size
    exact abs_pos.mp h_abs_pos

theorem nonzero_resolvent_eigenvalues_set_countable
    (g : SmoothRiemannianMetric I M) :
    Set.Countable
      { μ : ℝ | μ ≠ 0 ∧
        Module.End.HasEigenvalue
          ((resolventL2 (I := I) (M := M) g).toLinearMap) μ } := by
  rw [nonzero_resolvent_eigenvalues_set_eq_iUnion]
  apply Set.countable_iUnion
  intro n
  have h_pos : (0 : ℝ) < 1 / (n + 1) := by positivity
  exact (resolvent_eigenvalues_finite_above_on_closed
    (I := I) (M := M) g h_pos).countable

instance NonzeroResolventEigenvalue.instCountable
    (g : SmoothRiemannianMetric I M) :
    Countable (NonzeroResolventEigenvalue (I := I) (M := M) g) := by
  unfold NonzeroResolventEigenvalue
  exact (nonzero_resolvent_eigenvalues_set_countable
    (I := I) (M := M) g).to_subtype

noncomputable instance NonzeroResolventEigenvalue.instEncodable
    (g : SmoothRiemannianMetric I M) :
    Encodable (NonzeroResolventEigenvalue (I := I) (M := M) g) :=
  Encodable.ofCountable _

omit [NeZero (Module.finrank ℝ E)] in
theorem nonzeroResolventEigenvalue_pos
    {g : SmoothRiemannianMetric I M}
    (μ : NonzeroResolventEigenvalue (I := I) (M := M) g) :
    0 < μ.val := by
  obtain ⟨u, hu_mem, hu_ne⟩ := μ.hasEigenvalue.exists_hasEigenvector
  have hu_in : u ∈ resolventEigenspace (I := I) (M := M) g μ.val := hu_mem
  have h_nn : 0 ≤ μ.val :=
    resolvent_eigenvalue_nonneg (I := I) (M := M) g hu_in hu_ne
  have h_ne : μ.val ≠ 0 := μ.val_ne_zero
  exact lt_of_le_of_ne h_nn (Ne.symm h_ne)

omit [NeZero (Module.finrank ℝ E)] in
theorem nonzeroResolventEigenvalue_le_one
    {g : SmoothRiemannianMetric I M}
    (μ : NonzeroResolventEigenvalue (I := I) (M := M) g) :
    μ.val ≤ 1 := by
  obtain ⟨u, hu_mem, hu_ne⟩ := μ.hasEigenvalue.exists_hasEigenvector
  have hu_in : u ∈ resolventEigenspace (I := I) (M := M) g μ.val := hu_mem
  exact resolvent_eigenvalue_le_one (I := I) (M := M) g hu_in hu_ne

omit [NeZero (Module.finrank ℝ E)] in
theorem laplacianEigenvalueOf_nonneg
    {g : SmoothRiemannianMetric I M}
    (μ : NonzeroResolventEigenvalue (I := I) (M := M) g) :
    0 ≤ laplacianEigenvalueOf μ.val := by
  unfold laplacianEigenvalueOf
  have h_pos : 0 < μ.val := nonzeroResolventEigenvalue_pos μ
  have h_le_one : μ.val ≤ 1 := nonzeroResolventEigenvalue_le_one μ
  have h_num_nn : 0 ≤ 1 - μ.val := by linarith
  exact div_nonneg h_num_nn h_pos.le

instance NonzeroResolventEigenvalue.instFiniteDimensional
    {g : SmoothRiemannianMetric I M}
    (μ : NonzeroResolventEigenvalue (I := I) (M := M) g) :
    FiniteDimensional ℝ
      (resolventEigenspace (I := I) (M := M) g μ.val) :=
  resolventEigenspace_finiteDim_of_eigenvalue_ne_zero (I := I) (M := M) g μ.val_ne_zero

noncomputable def resolventEigenspaceONB
    {g : SmoothRiemannianMetric I M}
    (μ : NonzeroResolventEigenvalue (I := I) (M := M) g) :
    OrthonormalBasis
      (Fin (Module.finrank ℝ
        (resolventEigenspace (I := I) (M := M) g μ.val)))
      ℝ (resolventEigenspace (I := I) (M := M) g μ.val) :=
  stdOrthonormalBasis ℝ (resolventEigenspace (I := I) (M := M) g μ.val)

omit [NeZero (Module.finrank ℝ E)] in
theorem resolventEigenspace_orthogonalFamily_nonzero
    (g : SmoothRiemannianMetric I M) :
    OrthogonalFamily ℝ
      (fun μ : NonzeroResolventEigenvalue (I := I) (M := M) g =>
        ↥(resolventEigenspace (I := I) (M := M) g μ.val))
      (fun μ => (resolventEigenspace (I := I) (M := M) g μ.val).subtypeₗᵢ) := by
  have hSymm :
      ((resolventL2 (I := I) (M := M) g).toLinearMap).IsSymmetric :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mp
      (resolventL2_isSelfAdjoint (I := I) (M := M) g)
  have h_full : OrthogonalFamily ℝ
      (fun μ : ℝ =>
        ↥(resolventEigenspace (I := I) (M := M) g μ))
      (fun μ => (resolventEigenspace (I := I) (M := M) g μ).subtypeₗᵢ) := by
    exact hSymm.orthogonalFamily_eigenspaces
  have h_inj : Function.Injective
      (fun μ : NonzeroResolventEigenvalue (I := I) (M := M) g => μ.val) :=
    fun μ ν h => Subtype.ext h
  exact h_full.comp h_inj

noncomputable def resolventEigenbasisVec
    (g : SmoothRiemannianMetric I M)
    (i : Σ μ : NonzeroResolventEigenvalue (I := I) (M := M) g,
      Fin (Module.finrank ℝ
        (resolventEigenspace (I := I) (M := M) g μ.val))) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  ((resolventEigenspaceONB i.1 i.2 :
    resolventEigenspace (I := I) (M := M) g i.1.val) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))

theorem resolventEigenbasisVec_mem
    (g : SmoothRiemannianMetric I M)
    (i : Σ μ : NonzeroResolventEigenvalue (I := I) (M := M) g,
      Fin (Module.finrank ℝ
        (resolventEigenspace (I := I) (M := M) g μ.val))) :
    resolventEigenbasisVec (I := I) (M := M) g i ∈
      resolventEigenspace (I := I) (M := M) g i.1.val := by
  unfold resolventEigenbasisVec
  exact (resolventEigenspaceONB (I := I) (M := M) i.1 i.2).property

theorem resolventEigenbasisVec_orthonormal (g : SmoothRiemannianMetric I M) :
    Orthonormal ℝ
      (resolventEigenbasisVec (I := I) (M := M) g) := by
  have h_fam := resolventEigenspace_orthogonalFamily_nonzero (I := I) (M := M) g
  have h_each : ∀ μ : NonzeroResolventEigenvalue (I := I) (M := M) g,
      Orthonormal ℝ (resolventEigenspaceONB (I := I) (M := M) μ) :=
    fun μ => (resolventEigenspaceONB (I := I) (M := M) μ).orthonormal
  have h_sig := h_fam.orthonormal_sigma_orthonormal h_each
  convert h_sig using 1
  funext a
  rfl

private lemma span_resolventEigenbasisVec_le_iSup_eigenspace
    (g : SmoothRiemannianMetric I M) :
    Submodule.span ℝ (Set.range
        (resolventEigenbasisVec (I := I) (M := M) g)) ≤
      ⨆ μ : NonzeroResolventEigenvalue (I := I) (M := M) g,
        resolventEigenspace (I := I) (M := M) g μ.val := by
  rw [Submodule.span_le]
  rintro v ⟨i, rfl⟩
  refine SetLike.mem_coe.mpr ?_
  refine Submodule.mem_iSup_of_mem i.1 ?_
  exact resolventEigenbasisVec_mem (I := I) (M := M) g i

private lemma resolventEigenspace_le_span_resolventEigenbasisVec
    (g : SmoothRiemannianMetric I M)
    (μ : NonzeroResolventEigenvalue (I := I) (M := M) g) :
    resolventEigenspace (I := I) (M := M) g μ.val ≤
      Submodule.span ℝ (Set.range
        (resolventEigenbasisVec (I := I) (M := M) g)) := by
  intro x hx
  set b := resolventEigenspaceONB (I := I) (M := M) μ
  have h_basis_span : Submodule.span ℝ
      (Set.range (b.toBasis :
        Fin (Module.finrank ℝ
          (resolventEigenspace (I := I) (M := M) g μ.val)) →
        resolventEigenspace (I := I) (M := M) g μ.val)) = ⊤ :=
    b.toBasis.span_eq
  have h_subtype_apply : ((resolventEigenspace (I := I) (M := M) g μ.val).subtype '' Set.range b) =
      Set.range (fun k =>
        ((b k : resolventEigenspace (I := I) (M := M) g μ.val) :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))) := by
    ext y
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨z, ⟨k, hk⟩, hzy⟩
      exact ⟨k, by rw [← hzy, ← hk]; rfl⟩
    · rintro ⟨k, hk⟩
      exact ⟨b k, ⟨k, rfl⟩, hk⟩
  have h_in_basis_set : ∀ k : Fin (Module.finrank ℝ
        (resolventEigenspace (I := I) (M := M) g μ.val)),
      ((b k : resolventEigenspace (I := I) (M := M) g μ.val) :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) ∈
      Set.range (resolventEigenbasisVec (I := I) (M := M) g) := by
    intro k
    refine ⟨⟨μ, k⟩, ?_⟩
    rfl
  have h_subtype_subset : Set.range (fun k =>
      ((b k : resolventEigenspace (I := I) (M := M) g μ.val) :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))) ⊆
      Set.range (resolventEigenbasisVec (I := I) (M := M) g) := by
    rintro y ⟨k, rfl⟩
    exact h_in_basis_set k
  have hx_subtype : x = (resolventEigenspace (I := I) (M := M) g μ.val).subtype ⟨x, hx⟩ := rfl
  have h_top_mem : (⟨x, hx⟩ : resolventEigenspace (I := I) (M := M) g μ.val) ∈
      Submodule.span ℝ (Set.range (b.toBasis :
        Fin (Module.finrank ℝ
          (resolventEigenspace (I := I) (M := M) g μ.val)) →
        resolventEigenspace (I := I) (M := M) g μ.val)) := by
    rw [h_basis_span]; trivial
  have h_after_map : x ∈ Submodule.map
        (resolventEigenspace (I := I) (M := M) g μ.val).subtype
        (Submodule.span ℝ (Set.range (b.toBasis :
          Fin (Module.finrank ℝ
            (resolventEigenspace (I := I) (M := M) g μ.val)) →
          resolventEigenspace (I := I) (M := M) g μ.val))) := by
    refine ⟨⟨x, hx⟩, h_top_mem, rfl⟩
  rw [Submodule.map_span] at h_after_map
  have h_eq_basis : ((b.toBasis :
        Fin (Module.finrank ℝ
          (resolventEigenspace (I := I) (M := M) g μ.val)) →
        resolventEigenspace (I := I) (M := M) g μ.val)) = (b : _ → _) := by
    funext k
    have := OrthonormalBasis.coe_toBasis b
    exact congr_fun this k
  rw [h_eq_basis] at h_after_map
  rw [h_subtype_apply] at h_after_map
  exact Submodule.span_mono h_subtype_subset h_after_map

theorem span_resolventEigenbasisVec_eq_iSup_eigenspace
    (g : SmoothRiemannianMetric I M) :
    Submodule.span ℝ (Set.range
        (resolventEigenbasisVec (I := I) (M := M) g)) =
      ⨆ μ : NonzeroResolventEigenvalue (I := I) (M := M) g,
        resolventEigenspace (I := I) (M := M) g μ.val := by
  refine le_antisymm
    (span_resolventEigenbasisVec_le_iSup_eigenspace (I := I) (M := M) g) ?_
  exact iSup_le (resolventEigenspace_le_span_resolventEigenbasisVec
    (I := I) (M := M) g)

theorem nonzero_iSup_resolventEigenspace_orthogonal_eq_bot
    (g : SmoothRiemannianMetric I M) :
    (⨆ μ : NonzeroResolventEigenvalue (I := I) (M := M) g,
        resolventEigenspace (I := I) (M := M) g μ.val)ᗮ = ⊥ := by
  suffices h_iSup_eq :
      (⨆ μ : NonzeroResolventEigenvalue (I := I) (M := M) g,
        resolventEigenspace (I := I) (M := M) g μ.val) =
      (⨆ μ : ℝ, resolventEigenspace (I := I) (M := M) g μ) by
    rw [h_iSup_eq]
    exact resolventEigenspaces_iSup_orthogonal_eq_bot_on_closed
      (I := I) (M := M) g
  refine le_antisymm ?_ ?_
  · refine iSup_le (fun μ => ?_)
    exact le_iSup (fun ν : ℝ => resolventEigenspace (I := I) (M := M) g ν) μ.val
  · refine iSup_le (fun ν => ?_)
    by_cases hν : ν = 0
    · rw [hν, resolventEigenspace_zero_eq_bot (I := I) (M := M) g]
      exact bot_le
    · by_cases h_eig_bot : resolventEigenspace (I := I) (M := M) g ν = ⊥
      · rw [h_eig_bot]; exact bot_le
      · have h_ev : Module.End.HasEigenvalue
            ((resolventL2 (I := I) (M := M) g).toLinearMap) ν := by
          unfold resolventEigenspace at h_eig_bot
          exact h_eig_bot
        let hν_in_subtype : NonzeroResolventEigenvalue (I := I) (M := M) g :=
          ⟨ν, hν, h_ev⟩
        have hval : hν_in_subtype.val = ν := rfl
        calc resolventEigenspace (I := I) (M := M) g ν
            = resolventEigenspace (I := I) (M := M) g hν_in_subtype.val := by rw [hval]
          _ ≤ ⨆ μ : NonzeroResolventEigenvalue (I := I) (M := M) g,
                resolventEigenspace (I := I) (M := M) g μ.val :=
              le_iSup
                (fun μ : NonzeroResolventEigenvalue (I := I) (M := M) g =>
                  resolventEigenspace (I := I) (M := M) g μ.val) hν_in_subtype

theorem span_resolventEigenbasisVec_orthogonal_eq_bot
    (g : SmoothRiemannianMetric I M) :
    (Submodule.span ℝ (Set.range
        (resolventEigenbasisVec (I := I) (M := M) g)))ᗮ = ⊥ := by
  rw [span_resolventEigenbasisVec_eq_iSup_eigenspace]
  exact nonzero_iSup_resolventEigenspace_orthogonal_eq_bot (I := I) (M := M) g

noncomputable def resolventHilbertEigenbasisSigma
    (g : SmoothRiemannianMetric I M) :
    HilbertBasis
      (Σ μ : NonzeroResolventEigenvalue (I := I) (M := M) g,
        Fin (Module.finrank ℝ
          (resolventEigenspace (I := I) (M := M) g μ.val)))
      ℝ (Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (resolventEigenbasisVec_orthonormal (I := I) (M := M) g)
    (span_resolventEigenbasisVec_orthogonal_eq_bot (I := I) (M := M) g)

@[simp] lemma resolventHilbertEigenbasisSigma_apply
    (g : SmoothRiemannianMetric I M)
    (i : Σ μ : NonzeroResolventEigenvalue (I := I) (M := M) g,
      Fin (Module.finrank ℝ
        (resolventEigenspace (I := I) (M := M) g μ.val))) :
    resolventHilbertEigenbasisSigma (I := I) (M := M) g i =
      resolventEigenbasisVec (I := I) (M := M) g i := by
  unfold resolventHilbertEigenbasisSigma
  exact congr_fun
    (HilbertBasis.coe_mkOfOrthogonalEqBot
      (resolventEigenbasisVec_orthonormal (I := I) (M := M) g)
      (span_resolventEigenbasisVec_orthogonal_eq_bot (I := I) (M := M) g))
    i

noncomputable def resolventEigenbasisSigma
    (g : SmoothRiemannianMetric I M)
    (i : Σ μ : NonzeroResolventEigenvalue (I := I) (M := M) g,
      Fin (Module.finrank ℝ
        (resolventEigenspace (I := I) (M := M) g μ.val))) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  resolventHilbertEigenbasisSigma (I := I) (M := M) g i

@[simp] lemma resolventEigenbasisSigma_eq_resolventEigenbasisVec
    (g : SmoothRiemannianMetric I M)
    (i : Σ μ : NonzeroResolventEigenvalue (I := I) (M := M) g,
      Fin (Module.finrank ℝ
        (resolventEigenspace (I := I) (M := M) g μ.val))) :
    resolventEigenbasisSigma (I := I) (M := M) g i =
      resolventEigenbasisVec (I := I) (M := M) g i := by
  unfold resolventEigenbasisSigma
  exact resolventHilbertEigenbasisSigma_apply (I := I) (M := M) g i

theorem resolventL2_apply_resolventEigenbasisSigma
    (g : SmoothRiemannianMetric I M)
    (i : Σ μ : NonzeroResolventEigenvalue (I := I) (M := M) g,
      Fin (Module.finrank ℝ
        (resolventEigenspace (I := I) (M := M) g μ.val))) :
    resolventL2 (I := I) (M := M) g
        (resolventEigenbasisSigma (I := I) (M := M) g i) =
      i.1.val • resolventEigenbasisSigma (I := I) (M := M) g i := by
  rw [resolventEigenbasisSigma_eq_resolventEigenbasisVec]
  have h_mem : resolventEigenbasisVec (I := I) (M := M) g i ∈
      resolventEigenspace (I := I) (M := M) g i.1.val :=
    resolventEigenbasisVec_mem (I := I) (M := M) g i
  exact (mem_resolventEigenspace_iff (I := I) (M := M) g i.1.val
    (resolventEigenbasisVec (I := I) (M := M) g i)).mp h_mem

private lemma laplacianEigenfunction_mem
    (g : SmoothRiemannianMetric I M)
    (i : Σ μ : NonzeroResolventEigenvalue (I := I) (M := M) g,
      Fin (Module.finrank ℝ
        (resolventEigenspace (I := I) (M := M) g μ.val))) :
    (i.1.val)⁻¹ • resolvent (I := I) (M := M) g
        (resolventEigenbasisSigma (I := I) (M := M) g i) ∈
      laplacianDomain (I := I) (M := M) g := by
  rw [laplacianDomain_mem_iff]
  refine ⟨(i.1.val)⁻¹ • resolventEigenbasisSigma (I := I) (M := M) g i, ?_⟩
  rw [(resolvent (I := I) (M := M) g).map_smul]

noncomputable def laplacianEigenfunction
    (g : SmoothRiemannianMetric I M)
    (i : Σ μ : NonzeroResolventEigenvalue (I := I) (M := M) g,
      Fin (Module.finrank ℝ
        (resolventEigenspace (I := I) (M := M) g μ.val))) :
    laplacianDomain (I := I) (M := M) g :=
  ⟨(i.1.val)⁻¹ • resolvent (I := I) (M := M) g
      (resolventEigenbasisSigma (I := I) (M := M) g i),
    laplacianEigenfunction_mem (I := I) (M := M) g i⟩

theorem H1ComplToLp_laplacianEigenfunction
    (g : SmoothRiemannianMetric I M)
    (i : Σ μ : NonzeroResolventEigenvalue (I := I) (M := M) g,
      Fin (Module.finrank ℝ
        (resolventEigenspace (I := I) (M := M) g μ.val))) :
    H1ComplToLp (I := I) (M := M) g
        (laplacianEigenfunction (I := I) (M := M) g i :
          H1Compl (I := I) (M := M) g) =
      resolventEigenbasisSigma (I := I) (M := M) g i := by
  have hRb : resolventL2 (I := I) (M := M) g
        (resolventEigenbasisSigma (I := I) (M := M) g i) =
      i.1.val • resolventEigenbasisSigma (I := I) (M := M) g i :=
    resolventL2_apply_resolventEigenbasisSigma (I := I) (M := M) g i
  have h_replace : H1ComplToLp (I := I) (M := M) g
        (resolvent (I := I) (M := M) g
          (resolventEigenbasisSigma (I := I) (M := M) g i)) =
      resolventL2 (I := I) (M := M) g
        (resolventEigenbasisSigma (I := I) (M := M) g i) := by
    rw [resolventL2_apply]
  change H1ComplToLp (I := I) (M := M) g
      ((i.1.val)⁻¹ • resolvent (I := I) (M := M) g
        (resolventEigenbasisSigma (I := I) (M := M) g i)) =
    resolventEigenbasisSigma (I := I) (M := M) g i
  rw [(H1ComplToLp (I := I) (M := M) g).map_smul]
  rw [h_replace, hRb, smul_smul, inv_mul_cancel₀ i.1.val_ne_zero, one_smul]

theorem laplacianOp_laplacianEigenfunction
    (g : SmoothRiemannianMetric I M)
    (i : Σ μ : NonzeroResolventEigenvalue (I := I) (M := M) g,
      Fin (Module.finrank ℝ
        (resolventEigenspace (I := I) (M := M) g μ.val))) :
    laplacianOp (I := I) (M := M) g
        (laplacianEigenfunction (I := I) (M := M) g i) =
      -(laplacianEigenvalueOf i.1.val) •
        resolventEigenbasisSigma (I := I) (M := M) g i := by
  have h_mem : resolventEigenbasisSigma (I := I) (M := M) g i ∈
      resolventEigenspace (I := I) (M := M) g i.1.val := by
    rw [resolventEigenbasisSigma_eq_resolventEigenbasisVec]
    exact resolventEigenbasisVec_mem (I := I) (M := M) g i
  have h := laplacianOp_of_resolventEigenvector_lift (I := I) (M := M) g
    i.1.val_ne_zero h_mem
  have h_subtype_eq :
      (laplacianEigenfunction (I := I) (M := M) g i :
        laplacianDomain (I := I) (M := M) g) =
      ⟨(i.1.val)⁻¹ • resolvent (I := I) (M := M) g
          (resolventEigenbasisSigma (I := I) (M := M) g i),
        (laplacianDomain_mem_iff (I := I) (M := M) g).mpr
          ⟨(i.1.val)⁻¹ • resolventEigenbasisSigma (I := I) (M := M) g i, by
            rw [(resolvent (I := I) (M := M) g).map_smul]⟩⟩ := by
    apply Subtype.ext
    rfl
  rw [h_subtype_eq]
  exact h

theorem laplacianOp_inner_eigenbasis
    (g : SmoothRiemannianMetric I M)
    (u_h : laplacianDomain (I := I) (M := M) g)
    (i : Σ μ : NonzeroResolventEigenvalue (I := I) (M := M) g,
      Fin (Module.finrank ℝ
        (resolventEigenspace (I := I) (M := M) g μ.val))) :
    ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
      laplacianOp (I := I) (M := M) g u_h⟫_ℝ =
      -(laplacianEigenvalueOf i.1.val) *
        ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i,
          H1ComplToLp (I := I) (M := M) g (u_h : H1Compl g)⟫_ℝ := by
  have h := laplacianOp_symmetric (I := I) (M := M) g
    (laplacianEigenfunction (I := I) (M := M) g i) u_h
  rw [H1ComplToLp_laplacianEigenfunction,
    laplacianOp_laplacianEigenfunction, real_inner_smul_left] at h
  exact h

theorem exists_laplacianDomain_lift_iff_inner_eigenbasis
    {g : SmoothRiemannianMetric I M}
    {u w : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)} :
    (∃ u_h : laplacianDomain (I := I) (M := M) g,
      H1ComplToLp (I := I) (M := M) g (u_h : H1Compl g) = u ∧
        laplacianOp (I := I) (M := M) g u_h = w) ↔
      ∀ i : Σ μ : NonzeroResolventEigenvalue (I := I) (M := M) g,
        Fin (Module.finrank ℝ
          (resolventEigenspace (I := I) (M := M) g μ.val)),
        ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i, w⟫_ℝ =
          -(laplacianEigenvalueOf i.1.val) *
            ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i, u⟫_ℝ := by
  constructor
  · rintro ⟨u_h, hu_h, hw⟩ i
    rw [← hu_h, ← hw]
    exact laplacianOp_inner_eigenbasis (I := I) (M := M) g u_h i
  · intro hcoeff
    let z := u - w
    let u_h : laplacianDomain (I := I) (M := M) g :=
      ⟨resolvent (I := I) (M := M) g z,
        (laplacianDomain_mem_iff (I := I) (M := M) g).mpr ⟨z, rfl⟩⟩
    have hu_h : H1ComplToLp (I := I) (M := M) g (u_h : H1Compl g) = u := by
      set b := resolventHilbertEigenbasisSigma (I := I) (M := M) g
      apply b.repr.injective
      ext i
      rw [b.repr_apply_apply, b.repr_apply_apply]
      change ⟪b i, H1ComplToLp (I := I) (M := M) g
        (resolvent (I := I) (M := M) g z)⟫_ℝ = ⟪b i, u⟫_ℝ
      rw [← resolventL2_apply]
      have hself := resolventL2_isSelfAdjoint (I := I) (M := M) g
      have hsym : (resolventL2 (I := I) (M := M) g).IsSymmetric :=
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mp hself
      have hswap : ⟪b i, resolventL2 (I := I) (M := M) g z⟫_ℝ =
          ⟪resolventL2 (I := I) (M := M) g (b i), z⟫_ℝ :=
        (hsym.apply_clm (b i) z).symm
      rw [hswap]
      change ⟪resolventL2 (I := I) (M := M) g
        (resolventEigenbasisSigma (I := I) (M := M) g i), z⟫_ℝ = ⟪b i, u⟫_ℝ
      rw [resolventL2_apply_resolventEigenbasisSigma,
        real_inner_smul_left]
      change i.1.val * ⟪b i, u - w⟫_ℝ = ⟪b i, u⟫_ℝ
      rw [inner_sub_right, hcoeff]
      have hmul : i.1.val * (1 + laplacianEigenvalueOf i.1.val) = 1 := by
        unfold laplacianEigenvalueOf
        field_simp [i.1.val_ne_zero]
        ring
      calc
        i.1.val * (⟪b i, u⟫_ℝ -
            (-(laplacianEigenvalueOf i.1.val) * ⟪b i, u⟫_ℝ)) =
            (i.1.val * (1 + laplacianEigenvalueOf i.1.val)) * ⟪b i, u⟫_ℝ := by ring
        _ = ⟪b i, u⟫_ℝ := by rw [hmul, one_mul]
    refine ⟨u_h, hu_h, ?_⟩
    change laplacianOp (I := I) (M := M) g
      ⟨resolvent (I := I) (M := M) g z,
        (laplacianDomain_mem_iff (I := I) (M := M) g).mpr ⟨z, rfl⟩⟩ = w
    rw [laplacianOp_resolvent, hu_h]
    change u - (u - w) = w
    abel

end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Scalar/EigenBasis.lean ======
