-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Tensor/Spectrum/Defs.lean, DifferentialGeometry/Analysis/Spectral/Tensor/Spectrum/EigenBasis.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Submission.DG.Analysis.Spectral.Tensor.ChartTensor.Components.Defs
import Submission.DG.Analysis.Spectral.Tensor.Spectrum.CompactInclusion
import Submission.DG.Analysis.Integration.L2.Hilbert.DenseSubset
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/Spectrum/Defs.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

noncomputable def tensorResolventEigenspace
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (μ : ℝ) :
    Submodule ℝ (TensorL2 r s g) :=
  Module.End.eigenspace
    ((tensorResolventL2 (I := I) (M := M) g r s).toLinearMap) μ

omit [NeZero (Module.finrank ℝ E)] in
lemma mem_tensorResolventEigenspace_iff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (μ : ℝ)
    (u : TensorL2 r s g) :
    u ∈ tensorResolventEigenspace (I := I) (M := M) g r s μ ↔
      tensorResolventL2 (I := I) (M := M) g r s u = μ • u := by
  unfold tensorResolventEigenspace
  rw [Module.End.mem_eigenspace_iff]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorResolventEigenspace_finiteDim
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    {μ : ℝ} (hμ : μ ≠ 0) :
    FiniteDimensional ℝ (tensorResolventEigenspace
      (I := I) (M := M) g r s μ) :=
  ContinuousLinearMap.finite_dimensional_eigenspace h_compact μ hμ

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorResolventEigenspaces_iSup_orthogonal_eq_bot
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s)) :
    (⨆ μ : ℝ, tensorResolventEigenspace
      (I := I) (M := M) g r s μ)ᗮ = ⊥ := by
  have hSymm : (tensorResolventL2 (I := I) (M := M) g r s).IsSymmetric :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mp
      (tensorResolventL2_isSelfAdjoint (I := I) (M := M) g r s)
  exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
    h_compact hSymm

omit [NeZero (Module.finrank ℝ E)] in
private lemma tensor_exists_unit_eigenvector
    (g : SmoothRiemannianMetric I M) (r s : ℕ) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue
      ((tensorResolventL2 (I := I) (M := M) g r s).toLinearMap) μ) :
    ∃ u : TensorL2 r s g,
      u ∈ tensorResolventEigenspace (I := I) (M := M) g r s μ ∧ ‖u‖ = 1 := by
  obtain ⟨u, hu_mem, hu_ne⟩ := hμ.exists_hasEigenvector
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  refine ⟨‖u‖⁻¹ • u, ?_, ?_⟩
  · rw [mem_tensorResolventEigenspace_iff]
    have hRu : tensorResolventL2 (I := I) (M := M) g r s u = μ • u := by
      have hu_in : u ∈ tensorResolventEigenspace
          (I := I) (M := M) g r s μ := hu_mem
      exact (mem_tensorResolventEigenspace_iff
        (I := I) (M := M) g r s μ u).mp hu_in
    rw [(tensorResolventL2 (I := I) (M := M) g r s).map_smul, hRu, smul_comm]
  · rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (ne_of_gt hu_pos)

omit [NeZero (Module.finrank ℝ E)] in
private lemma tensorResolvent_eigenvectors_orthogonal
    (g : SmoothRiemannianMetric I M) (r s : ℕ) {μ ν : ℝ} (hμν : μ ≠ ν)
    {u v : TensorL2 r s g}
    (hu : u ∈ tensorResolventEigenspace (I := I) (M := M) g r s μ)
    (hv : v ∈ tensorResolventEigenspace (I := I) (M := M) g r s ν) :
    ⟪u, v⟫_ℝ = 0 := by
  have hSymm : ((tensorResolventL2
      (I := I) (M := M) g r s).toLinearMap).IsSymmetric :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mp
      (tensorResolventL2_isSelfAdjoint (I := I) (M := M) g r s)
  have hortho := hSymm.orthogonalFamily_eigenspaces hμν
  exact hortho ⟨u, hu⟩ ⟨v, hv⟩

omit [NeZero (Module.finrank ℝ E)] in
private lemma tensorResolventL2_apply_eigenvector
    (g : SmoothRiemannianMetric I M) (r s : ℕ) {μ : ℝ}
    {u : TensorL2 r s g}
    (hu : u ∈ tensorResolventEigenspace (I := I) (M := M) g r s μ) :
    tensorResolventL2 (I := I) (M := M) g r s u = μ • u :=
  (mem_tensorResolventEigenspace_iff (I := I) (M := M) g r s μ u).mp hu

omit [NeZero (Module.finrank ℝ E)] in
private lemma tensorResolventL2_image_separated_of_distinct_eigenvalues
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {ε : ℝ} (hε : 0 < ε)
    {f : ℕ → ℝ} (hf_inj : Function.Injective f)
    (hf_size : ∀ n, ε ≤ |f n|)
    (v : ℕ → TensorL2 r s g)
    (hv_mem : ∀ n, v n ∈ tensorResolventEigenspace
      (I := I) (M := M) g r s (f n))
    (hv_norm : ∀ n, ‖v n‖ = 1) :
    ∀ n m : ℕ, n ≠ m →
      Real.sqrt 2 * ε ≤ ‖tensorResolventL2 (I := I) (M := M) g r s (v n) -
                         tensorResolventL2 (I := I) (M := M) g r s (v m)‖ := by
  intro n m hnm
  have hRn : tensorResolventL2 (I := I) (M := M) g r s (v n) = f n • v n :=
    tensorResolventL2_apply_eigenvector
      (I := I) (M := M) g r s (hv_mem n)
  have hRm : tensorResolventL2 (I := I) (M := M) g r s (v m) = f m • v m :=
    tensorResolventL2_apply_eigenvector
      (I := I) (M := M) g r s (hv_mem m)
  have hfne : f n ≠ f m := fun h => hnm (hf_inj h)
  have hortho : ⟪v n, v m⟫_ℝ = 0 :=
    tensorResolvent_eigenvectors_orthogonal
      (I := I) (M := M) g r s hfne (hv_mem n) (hv_mem m)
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
      have h_abs_sq : ε ^ 2 ≤ |f n| ^ 2 := by
        have : 0 ≤ ε := hε.le
        nlinarith [hf_size n, sq_nonneg (|f n| - ε)]
      have h_sq_abs : |f n| ^ 2 = (f n) ^ 2 := sq_abs _
      linarith
    have h2 : ε ^ 2 ≤ (f m) ^ 2 := by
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

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorResolvent_eigenvalues_finite_above
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    {ε : ℝ} (hε : 0 < ε) :
    Set.Finite { μ : ℝ |
      Module.End.HasEigenvalue
          ((tensorResolventL2 (I := I) (M := M) g r s).toLinearMap) μ ∧
        ε ≤ |μ| } := by
  by_contra h_inf
  rw [Set.not_finite] at h_inf
  let f : ℕ ↪ _ := h_inf.natEmbedding
  set f' : ℕ → ℝ := fun n => (f n : ℝ)
  have hf_eig : ∀ n, Module.End.HasEigenvalue
      ((tensorResolventL2 (I := I) (M := M) g r s).toLinearMap) (f' n) :=
    fun n => (f n).property.1
  have hf_size : ∀ n, ε ≤ |f' n| := fun n => (f n).property.2
  have hf_inj' : Function.Injective f' := by
    intro n m h
    have h1 : f n = f m := by
      apply Subtype.ext; exact h
    exact Function.Embedding.injective f h1
  choose v hv_mem hv_norm using fun n =>
    tensor_exists_unit_eigenvector (I := I) (M := M) g r s (hf_eig n)
  have h_sep := tensorResolventL2_image_separated_of_distinct_eigenvalues
    (I := I) (M := M) g r s hε hf_inj' hf_size v hv_mem hv_norm
  have h_v_in_ball : ∀ n, v n ∈ Metric.closedBall
      (0 : TensorL2 r s g) 1 := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [hv_norm n]
  obtain ⟨K, hK_compact, hK_subset⟩ :=
    h_compact.image_closedBall_subset_compact (1 : ℝ)
  have h_R_v_in_K : ∀ n, tensorResolventL2
      (I := I) (M := M) g r s (v n) ∈ K := by
    intro n
    apply hK_subset
    refine ⟨v n, h_v_in_ball n, ?_⟩
    rfl
  obtain ⟨y, _hyK, ψ, hψ_mono, hψy⟩ := hK_compact.tendsto_subseq h_R_v_in_K
  have h_cauchy : CauchySeq (fun n =>
      tensorResolventL2 (I := I) (M := M) g r s (v (ψ n))) :=
    hψy.cauchySeq
  rw [Metric.cauchySeq_iff'] at h_cauchy
  have h_sep_pos : 0 < Real.sqrt 2 * ε := by
    have h_sqrt2_pos : 0 < Real.sqrt 2 :=
      Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
    exact mul_pos h_sqrt2_pos hε
  obtain ⟨N, hN⟩ := h_cauchy (Real.sqrt 2 * ε) h_sep_pos
  have h_dist : dist (tensorResolventL2 (I := I) (M := M) g r s (v (ψ (N + 1))))
        (tensorResolventL2 (I := I) (M := M) g r s (v (ψ N))) <
      Real.sqrt 2 * ε := by
    have := hN (N + 1) (Nat.le_succ N)
    exact this
  have h_ne : ψ (N + 1) ≠ ψ N := by
    intro h_eq
    have h_lt : ψ N < ψ (N + 1) := hψ_mono (Nat.lt_succ_self N)
    rw [h_eq] at h_lt
    exact lt_irrefl _ h_lt
  have h_sep_specific := h_sep (ψ (N + 1)) (ψ N) h_ne
  rw [show dist (tensorResolventL2 (I := I) (M := M) g r s (v (ψ (N + 1))))
        (tensorResolventL2 (I := I) (M := M) g r s (v (ψ N))) =
      ‖tensorResolventL2 (I := I) (M := M) g r s (v (ψ (N + 1))) -
        tensorResolventL2 (I := I) (M := M) g r s (v (ψ N))‖ from
    dist_eq_norm _ _] at h_dist
  linarith [h_sep_specific, h_dist]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma denseRange_TensorH1ComplToTensorL2
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    DenseRange (TensorH1ComplToTensorL2 (I := I) (M := M) g r s) := by
  have h_dense_toL2 :
      DenseRange (DifferentialGeometry.Integral.L2.SmoothCcTensor.toL2
        (g := g) (r := r) (s := s)) :=
    DifferentialGeometry.Integral.L2.SmoothCcTensor.denseRange_toL2
      (g := g) (r := r) (s := s)
  have h_subset :
      Set.range (DifferentialGeometry.Integral.L2.SmoothCcTensor.toL2
        (g := g) (r := r) (s := s)) ⊆
        Set.range (TensorH1ComplToTensorL2 (I := I) (M := M) g r s) := by
    rintro y ⟨S, hS⟩
    have h_toL2 : DifferentialGeometry.Integral.L2.SmoothCcTensor.toL2
        (g := g) (r := r) (s := s) S = (S : TensorL2 r s g) := by
      exact DifferentialGeometry.Integral.L2.SmoothCcTensor.toL2_apply
        (g := g) (r := r) (s := s) S
    refine ⟨smoothToTensorH1Compl (I := I) (M := M) g r s ⟨S⟩, ?_⟩
    have h_coe := TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe
      (I := I) (M := M) g r s ⟨S⟩
    rw [h_coe]
    change (S : TensorL2 r s g) = y
    rw [← h_toL2, hS]
  exact h_dense_toL2.mono h_subset

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorResolvent_injective
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    Function.Injective (tensorResolvent (I := I) (M := M) g r s) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have h_orth : ∀ v : TensorH1Compl g r s,
      ⟪TensorH1ComplToTensorL2 (I := I) (M := M) g r s v, u⟫_ℝ = 0 := by
    intro v
    have h := tensorResolvent_inner_eq_lpFunctional
      (I := I) (M := M) g r s u v
    rw [hu] at h
    rw [inner_zero_left] at h
    linarith
  have h_dense : DenseRange (TensorH1ComplToTensorL2 (I := I) (M := M) g r s) :=
    denseRange_TensorH1ComplToTensorL2 (I := I) (M := M) g r s
  have h_inner_zero : ∀ w : TensorL2 r s g, (innerSL ℝ u) w = 0 := by
    intro w
    have h_eq_on_range :
        (fun y : TensorL2 r s g => (innerSL ℝ u) y) ∘
          (TensorH1ComplToTensorL2 (I := I) (M := M) g r s) =
        (fun _ : TensorH1Compl g r s => (0 : ℝ)) := by
      funext v
      change ⟪u, TensorH1ComplToTensorL2 (I := I) (M := M) g r s v⟫_ℝ = 0
      rw [real_inner_comm]
      exact h_orth v
    have h_func_eq :
        (fun y : TensorL2 r s g => (innerSL ℝ u) y) =
        (fun _ : TensorL2 r s g => (0 : ℝ)) :=
      h_dense.equalizer (innerSL ℝ u).continuous continuous_const h_eq_on_range
    have := congrFun h_func_eq w
    exact this
  have h_self : ⟪u, u⟫_ℝ = 0 := by
    have := h_inner_zero u
    rwa [innerSL_apply_apply] at this
  rw [real_inner_self_eq_norm_sq] at h_self
  have h_norm_zero : ‖u‖ = 0 := by
    have h_pow_zero : ‖u‖ ^ 2 = 0 := h_self
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h_pow_zero
  exact norm_eq_zero.mp h_norm_zero

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorResolventL2_injective
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    Function.Injective (tensorResolventL2 (I := I) (M := M) g r s) := by
  rw [injective_iff_map_eq_zero]
  intro u hRu
  have h_var := tensorResolvent_inner_eq_lpFunctional
    (I := I) (M := M) g r s u (tensorResolvent (I := I) (M := M) g r s u)
  have h_self_norm : ⟪tensorResolvent (I := I) (M := M) g r s u,
        tensorResolvent (I := I) (M := M) g r s u⟫_ℝ =
      ‖tensorResolvent (I := I) (M := M) g r s u‖ ^ 2 :=
    real_inner_self_eq_norm_sq _
  have h_replace : TensorH1ComplToTensorL2 (I := I) (M := M) g r s
        (tensorResolvent (I := I) (M := M) g r s u) =
      tensorResolventL2 (I := I) (M := M) g r s u := by
    rw [tensorResolventL2_apply]
  rw [h_self_norm] at h_var
  rw [h_replace, hRu, inner_zero_left] at h_var
  have h_resolvent_zero : tensorResolvent (I := I) (M := M) g r s u = 0 := by
    have h_norm_sq_zero : ‖tensorResolvent (I := I) (M := M) g r s u‖ ^ 2 = 0 :=
      h_var
    have h_norm_zero : ‖tensorResolvent (I := I) (M := M) g r s u‖ = 0 :=
      pow_eq_zero_iff (two_ne_zero) |>.mp h_norm_sq_zero
    exact norm_eq_zero.mp h_norm_zero
  apply tensorResolvent_injective (I := I) (M := M) g r s
  rw [(tensorResolvent (I := I) (M := M) g r s).map_zero]
  exact h_resolvent_zero

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorResolventEigenspace_zero_eq_bot
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    tensorResolventEigenspace (I := I) (M := M) g r s 0 = ⊥ := by
  unfold tensorResolventEigenspace
  rw [Module.End.eigenspace_zero]
  rw [LinearMap.ker_eq_bot]
  exact tensorResolventL2_injective (I := I) (M := M) g r s

omit [NeZero (Module.finrank ℝ E)] in
private lemma mul_norm_sq_eq_h1Norm_tensorResolvent_sq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) {μ : ℝ}
    {u : TensorL2 r s g}
    (hu : u ∈ tensorResolventEigenspace (I := I) (M := M) g r s μ) :
    μ * (‖u‖ ^ 2) =
      ‖tensorResolvent (I := I) (M := M) g r s u‖ ^ 2 := by
  have hRu : tensorResolventL2 (I := I) (M := M) g r s u = μ • u :=
    (mem_tensorResolventEigenspace_iff
      (I := I) (M := M) g r s μ u).mp hu
  have h_h1 : ⟪tensorResolvent (I := I) (M := M) g r s u,
        tensorResolvent (I := I) (M := M) g r s u⟫_ℝ =
      ⟪TensorH1ComplToTensorL2 (I := I) (M := M) g r s
          (tensorResolvent (I := I) (M := M) g r s u), u⟫_ℝ :=
    tensorResolvent_inner_eq_lpFunctional (I := I) (M := M) g r s u
      (tensorResolvent (I := I) (M := M) g r s u)
  have h_lhs_to_norm : ⟪tensorResolvent (I := I) (M := M) g r s u,
        tensorResolvent (I := I) (M := M) g r s u⟫_ℝ =
      ‖tensorResolvent (I := I) (M := M) g r s u‖ ^ 2 :=
    real_inner_self_eq_norm_sq _
  have h_replace : TensorH1ComplToTensorL2 (I := I) (M := M) g r s
        (tensorResolvent (I := I) (M := M) g r s u) =
      tensorResolventL2 (I := I) (M := M) g r s u := by
    rw [tensorResolventL2_apply]
  rw [h_lhs_to_norm] at h_h1
  rw [h_replace, hRu] at h_h1
  rw [real_inner_smul_left] at h_h1
  rw [real_inner_self_eq_norm_sq] at h_h1
  linarith

omit [NeZero (Module.finrank ℝ E)] in
private lemma tensorResolvent_eigenvalue_nonneg
    (g : SmoothRiemannianMetric I M) (r s : ℕ) {μ : ℝ}
    {u : TensorL2 r s g}
    (hu : u ∈ tensorResolventEigenspace (I := I) (M := M) g r s μ)
    (hu_ne : u ≠ 0) :
    0 ≤ μ := by
  have h := mul_norm_sq_eq_h1Norm_tensorResolvent_sq
    (I := I) (M := M) g r s hu
  have hu_pos : 0 < ‖u‖ ^ 2 := by
    have : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    positivity
  have h_rhs_nn : 0 ≤ ‖tensorResolvent (I := I) (M := M) g r s u‖ ^ 2 :=
    sq_nonneg _
  have h_prod_nn : 0 ≤ μ * (‖u‖ ^ 2) := h.symm ▸ h_rhs_nn
  exact (mul_nonneg_iff_of_pos_right hu_pos).mp h_prod_nn

omit [NeZero (Module.finrank ℝ E)] in
private lemma tensorResolvent_eigenvalue_le_one
    (g : SmoothRiemannianMetric I M) (r s : ℕ) {μ : ℝ}
    {u : TensorL2 r s g}
    (hu : u ∈ tensorResolventEigenspace (I := I) (M := M) g r s μ)
    (hu_ne : u ≠ 0) :
    μ ≤ 1 := by
  have h_var := mul_norm_sq_eq_h1Norm_tensorResolvent_sq
    (I := I) (M := M) g r s hu
  have h_norm_bound :
      ‖TensorH1ComplToTensorL2 (I := I) (M := M) g r s
          (tensorResolvent (I := I) (M := M) g r s u)‖ ≤
        ‖tensorResolvent (I := I) (M := M) g r s u‖ :=
    norm_TensorH1ComplToTensorL2_apply_le
      (I := I) (M := M) g r s
      (tensorResolvent (I := I) (M := M) g r s u)
  have hRu_eq_smul : TensorH1ComplToTensorL2 (I := I) (M := M) g r s
        (tensorResolvent (I := I) (M := M) g r s u) = μ • u := by
    rw [show TensorH1ComplToTensorL2 (I := I) (M := M) g r s
          (tensorResolvent (I := I) (M := M) g r s u) =
        tensorResolventL2 (I := I) (M := M) g r s u from by
      rw [tensorResolventL2_apply]]
    exact (mem_tensorResolventEigenspace_iff
      (I := I) (M := M) g r s μ u).mp hu
  have h_norm_smul : ‖TensorH1ComplToTensorL2 (I := I) (M := M) g r s
        (tensorResolvent (I := I) (M := M) g r s u)‖ = |μ| * ‖u‖ := by
    rw [hRu_eq_smul, norm_smul]
    rfl
  have h_abs_le_norm : |μ| * ‖u‖ ≤
      ‖tensorResolvent (I := I) (M := M) g r s u‖ :=
    h_norm_smul ▸ h_norm_bound
  have h_sq_bound : (|μ| * ‖u‖) ^ 2 ≤
      ‖tensorResolvent (I := I) (M := M) g r s u‖ ^ 2 := by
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
    tensorResolvent_eigenvalue_nonneg (I := I) (M := M) g r s hu hu_ne
  by_contra h_not
  push Not at h_not
  have h_mu_gt_one : 1 < μ := h_not
  have h_mu_pos : 0 < μ := lt_trans zero_lt_one h_mu_gt_one
  have h_lt : μ < μ ^ 2 := by nlinarith
  linarith

omit [NeZero (Module.finrank ℝ E)] in
private lemma tensorResolvent_eigenvalue_pos
    (g : SmoothRiemannianMetric I M) (r s : ℕ) {μ : ℝ}
    {u : TensorL2 r s g}
    (hu : u ∈ tensorResolventEigenspace (I := I) (M := M) g r s μ)
    (hu_ne : u ≠ 0) :
    0 < μ := by
  have hμ_nn : 0 ≤ μ :=
    tensorResolvent_eigenvalue_nonneg (I := I) (M := M) g r s hu hu_ne
  rcases lt_or_eq_of_le hμ_nn with h_pos | h_zero
  · exact h_pos
  · exfalso
    have hμ_eq : μ = 0 := h_zero.symm
    have hRu : tensorResolventL2 (I := I) (M := M) g r s u = μ • u :=
      (mem_tensorResolventEigenspace_iff
        (I := I) (M := M) g r s μ u).mp hu
    rw [hμ_eq, zero_smul] at hRu
    have hu_zero : u = 0 :=
      tensorResolventL2_injective (I := I) (M := M) g r s
        (by rw [hRu, (tensorResolventL2 (I := I) (M := M) g r s).map_zero])
    exact hu_ne hu_zero

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorResolvent_eigenvalue_mem_unit_interval
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {μ : ℝ} {u : TensorL2 r s g}
    (hu : u ∈ tensorResolventEigenspace (I := I) (M := M) g r s μ)
    (hu_ne : u ≠ 0) :
    μ ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨tensorResolvent_eigenvalue_pos (I := I) (M := M) g r s hu hu_ne,
    tensorResolvent_eigenvalue_le_one (I := I) (M := M) g r s hu hu_ne⟩

def tensorLaplacianEigenvalueOf (μ : ℝ) : ℝ := (1 - μ) / μ

theorem tensorLaplacianEigenvalueOf_nonneg_of_resolventEigenvalue
    {μ : ℝ} (hμ : μ ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ tensorLaplacianEigenvalueOf μ := by
  unfold tensorLaplacianEigenvalueOf
  obtain ⟨hμ_pos, hμ_le_one⟩ := hμ
  have h_num_nn : 0 ≤ 1 - μ := by linarith
  exact div_nonneg h_num_nn hμ_pos.le

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/Spectrum/Defs.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/Spectrum/EigenBasis.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def TensorNonzeroResolventEigenvalue
    (g : SmoothRiemannianMetric I M) (r s : ℕ) : Type _ :=
  { μ : ℝ //
    tensorResolventEigenspace (I := I) (M := M) g r s μ ≠ ⊥ ∧ μ ≠ 0 }

namespace TensorNonzeroResolventEigenvalue

variable {g : SmoothRiemannianMetric I M} {r s : ℕ}

def val (μ : TensorNonzeroResolventEigenvalue (I := I) (M := M) g r s) : ℝ :=
  μ.1

omit [NeZero (Module.finrank ℝ E)] in
lemma eigenspace_ne_bot
    (μ : TensorNonzeroResolventEigenvalue (I := I) (M := M) g r s) :
    tensorResolventEigenspace (I := I) (M := M) g r s μ.val ≠ ⊥ :=
  μ.2.1

omit [NeZero (Module.finrank ℝ E)] in
lemma val_ne_zero
    (μ : TensorNonzeroResolventEigenvalue (I := I) (M := M) g r s) :
    μ.val ≠ 0 := μ.2.2

omit [NeZero (Module.finrank ℝ E)] in
lemma hasEigenvalue
    (μ : TensorNonzeroResolventEigenvalue (I := I) (M := M) g r s) :
    Module.End.HasEigenvalue
      ((tensorResolventL2 (I := I) (M := M) g r s).toLinearMap) μ.val := by
  have h : tensorResolventEigenspace (I := I) (M := M) g r s μ.val ≠ ⊥ :=
    μ.eigenspace_ne_bot
  unfold tensorResolventEigenspace at h
  exact h

omit [NeZero (Module.finrank ℝ E)] in
@[ext] lemma ext
    (μ ν : TensorNonzeroResolventEigenvalue (I := I) (M := M) g r s)
    (h : μ.val = ν.val) : μ = ν := Subtype.ext h

end TensorNonzeroResolventEigenvalue

omit [NeZero (Module.finrank ℝ E)] in
private lemma nonzero_tensor_resolvent_eigenvalues_set_eq_iUnion
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    { μ : ℝ |
      tensorResolventEigenspace (I := I) (M := M) g r s μ ≠ ⊥ ∧ μ ≠ 0 } =
      ⋃ n : ℕ, { μ : ℝ |
        Module.End.HasEigenvalue
          ((tensorResolventL2 (I := I) (M := M) g r s).toLinearMap) μ ∧
        (1 : ℝ) / (n + 1) ≤ |μ| } := by
  ext μ
  constructor
  · rintro ⟨hμ_eig_ne, hμ_ne⟩
    have hμ_has : Module.End.HasEigenvalue
        ((tensorResolventL2 (I := I) (M := M) g r s).toLinearMap) μ := by
      unfold tensorResolventEigenspace at hμ_eig_ne
      exact hμ_eig_ne
    have h_abs_pos : 0 < |μ| := abs_pos.mpr hμ_ne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt h_abs_pos
    refine Set.mem_iUnion.mpr ⟨n, hμ_has, ?_⟩
    exact le_of_lt hn
  · rintro hμ_in_union
    obtain ⟨n, hμ_in_n⟩ := Set.mem_iUnion.mp hμ_in_union
    obtain ⟨hμ_eig, hμ_size⟩ := hμ_in_n
    have h_pos : (0 : ℝ) < 1 / (n + 1) := by positivity
    have h_abs_pos : 0 < |μ| := lt_of_lt_of_le h_pos hμ_size
    have hμ_ne : μ ≠ 0 := abs_pos.mp h_abs_pos
    have hμ_eig_ne : tensorResolventEigenspace
        (I := I) (M := M) g r s μ ≠ ⊥ := by
      unfold tensorResolventEigenspace
      exact hμ_eig
    exact ⟨hμ_eig_ne, hμ_ne⟩

omit [NeZero (Module.finrank ℝ E)] in
theorem nonzero_tensor_resolvent_eigenvalues_set_countable
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s)) :
    Set.Countable
      { μ : ℝ |
        tensorResolventEigenspace (I := I) (M := M) g r s μ ≠ ⊥ ∧
          μ ≠ 0 } := by
  rw [nonzero_tensor_resolvent_eigenvalues_set_eq_iUnion]
  apply Set.countable_iUnion
  intro n
  have h_pos : (0 : ℝ) < 1 / (n + 1) := by positivity
  exact (tensorResolvent_eigenvalues_finite_above
    (I := I) (M := M) g r s h_compact h_pos).countable

omit [NeZero (Module.finrank ℝ E)] in
theorem TensorNonzeroResolventEigenvalue.countable_ofCompact
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s)) :
    Countable (TensorNonzeroResolventEigenvalue (I := I) (M := M) g r s) := by
  unfold TensorNonzeroResolventEigenvalue
  exact (nonzero_tensor_resolvent_eigenvalues_set_countable
    (I := I) (M := M) g r s h_compact).to_subtype

omit [NeZero (Module.finrank ℝ E)] in
theorem TensorNonzeroResolventEigenvalue.finiteDimensional_ofCompact
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (μ : TensorNonzeroResolventEigenvalue (I := I) (M := M) g r s) :
    FiniteDimensional ℝ
      (tensorResolventEigenspace (I := I) (M := M) g r s μ.val) :=
  tensorResolventEigenspace_finiteDim
    (I := I) (M := M) g r s h_compact μ.val_ne_zero

noncomputable def tensorResolventEigenspaceONB
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (μ : TensorNonzeroResolventEigenvalue (I := I) (M := M) g r s) :
    OrthonormalBasis
      (Fin (Module.finrank ℝ
        (tensorResolventEigenspace (I := I) (M := M) g r s μ.val)))
      ℝ (tensorResolventEigenspace (I := I) (M := M) g r s μ.val) :=
  letI : FiniteDimensional ℝ
      (tensorResolventEigenspace (I := I) (M := M) g r s μ.val) :=
    μ.finiteDimensional_ofCompact h_compact
  stdOrthonormalBasis ℝ
    (tensorResolventEigenspace (I := I) (M := M) g r s μ.val)

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorResolventEigenspace_orthogonalFamily_nonzero
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    OrthogonalFamily ℝ
      (fun μ : TensorNonzeroResolventEigenvalue
          (I := I) (M := M) g r s =>
        ↥(tensorResolventEigenspace (I := I) (M := M) g r s μ.val))
      (fun μ =>
        (tensorResolventEigenspace
          (I := I) (M := M) g r s μ.val).subtypeₗᵢ) := by
  have hSymm :
      ((tensorResolventL2
        (I := I) (M := M) g r s).toLinearMap).IsSymmetric :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mp
      (tensorResolventL2_isSelfAdjoint (I := I) (M := M) g r s)
  have h_full : OrthogonalFamily ℝ
      (fun μ : ℝ =>
        ↥(tensorResolventEigenspace (I := I) (M := M) g r s μ))
      (fun μ =>
        (tensorResolventEigenspace
          (I := I) (M := M) g r s μ).subtypeₗᵢ) :=
    hSymm.orthogonalFamily_eigenspaces
  have h_inj : Function.Injective
      (fun μ : TensorNonzeroResolventEigenvalue
          (I := I) (M := M) g r s => μ.val) :=
    fun μ ν h => Subtype.ext h
  exact h_full.comp h_inj

noncomputable def tensorResolventEigenbasisVec
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (i : Σ μ : TensorNonzeroResolventEigenvalue
            (I := I) (M := M) g r s,
          Fin (Module.finrank ℝ
            (tensorResolventEigenspace
              (I := I) (M := M) g r s μ.val))) :
    TensorL2 r s g :=
  ((tensorResolventEigenspaceONB
        (I := I) (M := M) h_compact i.1 i.2 :
      tensorResolventEigenspace (I := I) (M := M) g r s i.1.val) :
    TensorL2 r s g)

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorResolventEigenbasisVec_mem
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (i : Σ μ : TensorNonzeroResolventEigenvalue
            (I := I) (M := M) g r s,
          Fin (Module.finrank ℝ
            (tensorResolventEigenspace
              (I := I) (M := M) g r s μ.val))) :
    tensorResolventEigenbasisVec (I := I) (M := M) h_compact i ∈
      tensorResolventEigenspace (I := I) (M := M) g r s i.1.val := by
  unfold tensorResolventEigenbasisVec
  exact (tensorResolventEigenspaceONB
    (I := I) (M := M) h_compact i.1 i.2).property

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorResolventEigenbasisVec_orthonormal
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s)) :
    Orthonormal ℝ
      (tensorResolventEigenbasisVec (I := I) (M := M) (g := g)
        (r := r) (s := s) h_compact) := by
  have h_fam :=
    tensorResolventEigenspace_orthogonalFamily_nonzero
      (I := I) (M := M) g r s
  have h_each : ∀ μ : TensorNonzeroResolventEigenvalue
        (I := I) (M := M) g r s,
      Orthonormal ℝ
        (tensorResolventEigenspaceONB
          (I := I) (M := M) h_compact μ) :=
    fun μ =>
      (tensorResolventEigenspaceONB
        (I := I) (M := M) h_compact μ).orthonormal
  have h_sig := h_fam.orthonormal_sigma_orthonormal h_each
  convert h_sig using 1
  rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma span_tensorResolventEigenbasisVec_le_iSup_eigenspace
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s)) :
    Submodule.span ℝ (Set.range
        (tensorResolventEigenbasisVec
          (I := I) (M := M) (g := g) (r := r) (s := s) h_compact)) ≤
      ⨆ μ : TensorNonzeroResolventEigenvalue
              (I := I) (M := M) g r s,
        tensorResolventEigenspace (I := I) (M := M) g r s μ.val := by
  rw [Submodule.span_le]
  rintro v ⟨i, rfl⟩
  refine SetLike.mem_coe.mpr ?_
  refine Submodule.mem_iSup_of_mem i.1 ?_
  exact tensorResolventEigenbasisVec_mem
    (I := I) (M := M) h_compact i

omit [NeZero (Module.finrank ℝ E)] in
private lemma tensorResolventEigenspace_le_span_tensorResolventEigenbasisVec
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (μ : TensorNonzeroResolventEigenvalue (I := I) (M := M) g r s) :
    tensorResolventEigenspace (I := I) (M := M) g r s μ.val ≤
      Submodule.span ℝ (Set.range
        (tensorResolventEigenbasisVec
          (I := I) (M := M) (g := g) (r := r) (s := s) h_compact)) := by
  intro x hx
  let : FiniteDimensional ℝ
      (tensorResolventEigenspace (I := I) (M := M) g r s μ.val) :=
    μ.finiteDimensional_ofCompact h_compact
  set b := tensorResolventEigenspaceONB
    (I := I) (M := M) h_compact μ
  have h_basis_span : Submodule.span ℝ
      (Set.range (b.toBasis :
        Fin (Module.finrank ℝ
          (tensorResolventEigenspace (I := I) (M := M) g r s μ.val)) →
        tensorResolventEigenspace (I := I) (M := M) g r s μ.val)) = ⊤ :=
    b.toBasis.span_eq
  have h_subtype_apply :
      ((tensorResolventEigenspace
          (I := I) (M := M) g r s μ.val).subtype '' Set.range b) =
      Set.range (fun k =>
        ((b k : tensorResolventEigenspace (I := I) (M := M) g r s μ.val) :
          TensorL2 r s g)) := by
    ext y
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨z, ⟨k, hk⟩, hzy⟩
      exact ⟨k, by rw [← hzy, ← hk]; rfl⟩
    · rintro ⟨k, hk⟩
      exact ⟨b k, ⟨k, rfl⟩, hk⟩
  have h_in_basis_set : ∀ k : Fin (Module.finrank ℝ
        (tensorResolventEigenspace (I := I) (M := M) g r s μ.val)),
      ((b k :
          tensorResolventEigenspace (I := I) (M := M) g r s μ.val) :
            TensorL2 r s g) ∈
      Set.range
        (tensorResolventEigenbasisVec
          (I := I) (M := M) (g := g) (r := r) (s := s) h_compact) := by
    intro k
    refine ⟨⟨μ, k⟩, ?_⟩
    rfl
  have h_subtype_subset : Set.range (fun k =>
      ((b k :
          tensorResolventEigenspace (I := I) (M := M) g r s μ.val) :
            TensorL2 r s g)) ⊆
      Set.range
        (tensorResolventEigenbasisVec
          (I := I) (M := M) (g := g) (r := r) (s := s) h_compact) := by
    rintro y ⟨k, rfl⟩
    exact h_in_basis_set k
  have hx_subtype : x =
      (tensorResolventEigenspace
        (I := I) (M := M) g r s μ.val).subtype ⟨x, hx⟩ := rfl
  have h_top_mem :
      (⟨x, hx⟩ :
        tensorResolventEigenspace (I := I) (M := M) g r s μ.val) ∈
      Submodule.span ℝ (Set.range (b.toBasis :
        Fin (Module.finrank ℝ
          (tensorResolventEigenspace (I := I) (M := M) g r s μ.val)) →
        tensorResolventEigenspace (I := I) (M := M) g r s μ.val)) := by
    rw [h_basis_span]; trivial
  have h_after_map : x ∈ Submodule.map
        (tensorResolventEigenspace
          (I := I) (M := M) g r s μ.val).subtype
        (Submodule.span ℝ (Set.range (b.toBasis :
          Fin (Module.finrank ℝ
            (tensorResolventEigenspace
              (I := I) (M := M) g r s μ.val)) →
          tensorResolventEigenspace
            (I := I) (M := M) g r s μ.val))) := by
    refine ⟨⟨x, hx⟩, h_top_mem, rfl⟩
  rw [Submodule.map_span] at h_after_map
  have h_eq_basis : ((b.toBasis :
        Fin (Module.finrank ℝ
          (tensorResolventEigenspace
            (I := I) (M := M) g r s μ.val)) →
        tensorResolventEigenspace
          (I := I) (M := M) g r s μ.val)) = (b : _ → _) := by
    funext k
    have := OrthonormalBasis.coe_toBasis b
    exact congr_fun this k
  rw [h_eq_basis] at h_after_map
  rw [h_subtype_apply] at h_after_map
  exact Submodule.span_mono h_subtype_subset h_after_map

omit [NeZero (Module.finrank ℝ E)] in
theorem span_tensorResolventEigenbasisVec_eq_iSup_eigenspace
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s)) :
    Submodule.span ℝ (Set.range
        (tensorResolventEigenbasisVec
          (I := I) (M := M) (g := g) (r := r) (s := s) h_compact)) =
      ⨆ μ : TensorNonzeroResolventEigenvalue
              (I := I) (M := M) g r s,
        tensorResolventEigenspace (I := I) (M := M) g r s μ.val := by
  refine le_antisymm
    (span_tensorResolventEigenbasisVec_le_iSup_eigenspace
      (I := I) (M := M) h_compact) ?_
  exact iSup_le
    (tensorResolventEigenspace_le_span_tensorResolventEigenbasisVec
      (I := I) (M := M) h_compact)

omit [NeZero (Module.finrank ℝ E)] in
theorem nonzero_iSup_tensorResolventEigenspace_orthogonal_eq_bot
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s)) :
    (⨆ μ : TensorNonzeroResolventEigenvalue
              (I := I) (M := M) g r s,
        tensorResolventEigenspace (I := I) (M := M) g r s μ.val)ᗮ = ⊥ := by
  suffices h_iSup_eq :
      (⨆ μ : TensorNonzeroResolventEigenvalue
                (I := I) (M := M) g r s,
        tensorResolventEigenspace (I := I) (M := M) g r s μ.val) =
      (⨆ μ : ℝ, tensorResolventEigenspace
                  (I := I) (M := M) g r s μ) by
    rw [h_iSup_eq]
    exact tensorResolventEigenspaces_iSup_orthogonal_eq_bot
      (I := I) (M := M) g r s h_compact
  refine le_antisymm ?_ ?_
  · refine iSup_le (fun μ => ?_)
    exact le_iSup
      (fun ν : ℝ =>
        tensorResolventEigenspace (I := I) (M := M) g r s ν) μ.val
  · refine iSup_le (fun ν => ?_)
    by_cases hν : ν = 0
    · rw [hν,
          tensorResolventEigenspace_zero_eq_bot
            (I := I) (M := M) g r s]
      exact bot_le
    · by_cases h_eig_bot :
          tensorResolventEigenspace (I := I) (M := M) g r s ν = ⊥
      · rw [h_eig_bot]; exact bot_le
      · let hν_in_subtype :
            TensorNonzeroResolventEigenvalue
              (I := I) (M := M) g r s :=
          ⟨ν, h_eig_bot, hν⟩
        have hval : hν_in_subtype.val = ν := rfl
        calc tensorResolventEigenspace
              (I := I) (M := M) g r s ν
            = tensorResolventEigenspace
                (I := I) (M := M) g r s hν_in_subtype.val := by rw [hval]
          _ ≤ ⨆ μ : TensorNonzeroResolventEigenvalue
                      (I := I) (M := M) g r s,
                  tensorResolventEigenspace
                    (I := I) (M := M) g r s μ.val :=
              le_iSup
                (fun μ : TensorNonzeroResolventEigenvalue
                          (I := I) (M := M) g r s =>
                  tensorResolventEigenspace
                    (I := I) (M := M) g r s μ.val) hν_in_subtype

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorResolventEigenbasisVec_span_orthogonal_eq_bot
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s)) :
    (Submodule.span ℝ (Set.range
        (tensorResolventEigenbasisVec
          (I := I) (M := M) (g := g) (r := r) (s := s) h_compact)))ᗮ =
      ⊥ := by
  rw [span_tensorResolventEigenbasisVec_eq_iSup_eigenspace]
  exact nonzero_iSup_tensorResolventEigenspace_orthogonal_eq_bot
    (I := I) (M := M) h_compact

noncomputable def tensorResolventHilbertEigenbasisSigma
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s)) :
    HilbertBasis
      (Σ μ : TensorNonzeroResolventEigenvalue
              (I := I) (M := M) g r s,
        Fin (Module.finrank ℝ
          (tensorResolventEigenspace
            (I := I) (M := M) g r s μ.val)))
      ℝ (TensorL2 r s g) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (tensorResolventEigenbasisVec_orthonormal
      (I := I) (M := M) h_compact)
    (tensorResolventEigenbasisVec_span_orthogonal_eq_bot
      (I := I) (M := M) h_compact)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma tensorResolventHilbertEigenbasisSigma_apply
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (i : Σ μ : TensorNonzeroResolventEigenvalue
              (I := I) (M := M) g r s,
          Fin (Module.finrank ℝ
            (tensorResolventEigenspace
              (I := I) (M := M) g r s μ.val))) :
    tensorResolventHilbertEigenbasisSigma
        (I := I) (M := M) h_compact i =
      tensorResolventEigenbasisVec
        (I := I) (M := M) h_compact i := by
  unfold tensorResolventHilbertEigenbasisSigma
  exact congr_fun
    (HilbertBasis.coe_mkOfOrthogonalEqBot
      (tensorResolventEigenbasisVec_orthonormal
        (I := I) (M := M) h_compact)
      (tensorResolventEigenbasisVec_span_orthogonal_eq_bot
        (I := I) (M := M) h_compact))
    i

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorResolventHilbertEigenbasisSigma_ofCompact_isEigenvector
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (i : Σ μ : TensorNonzeroResolventEigenvalue
              (I := I) (M := M) g r s,
          Fin (Module.finrank ℝ
            (tensorResolventEigenspace
              (I := I) (M := M) g r s μ.val))) :
    tensorResolventL2 (I := I) (M := M) g r s
        (tensorResolventHilbertEigenbasisSigma
          (I := I) (M := M) h_compact i) =
      i.1.val •
        tensorResolventHilbertEigenbasisSigma
          (I := I) (M := M) h_compact i := by
  rw [tensorResolventHilbertEigenbasisSigma_apply
    (I := I) (M := M) h_compact i]
  have h_mem := tensorResolventEigenbasisVec_mem
    (I := I) (M := M) h_compact i
  exact (mem_tensorResolventEigenspace_iff
    (I := I) (M := M) g r s i.1.val _).mp h_mem

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/Spectrum/EigenBasis.lean ======
