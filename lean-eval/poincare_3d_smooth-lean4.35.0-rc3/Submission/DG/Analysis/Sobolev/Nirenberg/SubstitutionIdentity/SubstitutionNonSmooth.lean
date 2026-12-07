-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Nirenberg/CrossTermBoundsNonSmooth/ForcingTerm.lean, DifferentialGeometry/Analysis/Sobolev/Nirenberg/CrossTermBoundsNonSmooth/CrossBoundsNonSmoothCTerm.lean, DifferentialGeometry/Analysis/Sobolev/Nirenberg/CrossTermBoundsNonSmooth/CoefficientCutoffGradient.lean, DifferentialGeometry/Analysis/Sobolev/Nirenberg/MasterInequality/MasterInequalityNonSmooth.lean, DifferentialGeometry/Analysis/Sobolev/Nirenberg/SubstitutionIdentity/SubstitutionNonSmooth.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Sobolev.Nirenberg.MasterInequality.CrossBounds
import Submission.DG.Analysis.Sobolev.Nirenberg.CrossTermBoundsNonSmooth.CrossBoundsNonSmooth
import Submission.DG.Analysis.Sobolev.Nirenberg.CrossTermBoundsNonSmooth.CoefficientDifferenceQuotient
import Submission.DG.Analysis.Sobolev.Nirenberg.TestFunction.WeakRegularity
import Submission.DG.Analysis.Sobolev.Solutions.WeakSolution

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Nirenberg/CrossTermBoundsNonSmooth/ForcingTerm.lean ======
section



noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBounds
open DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBoundsNonSmooth
open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace

namespace DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBoundsNonSmooth

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

private lemma two_abs_mul_le_eps_mul_sq_add_inv_eps_mul_sq (a b ε : ℝ) (hε : 0 < ε) :
    2 * |a| * |b| ≤ ε * a^2 + (1/ε) * b^2 := by
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hsqrt_ne : Real.sqrt ε ≠ 0 := ne_of_gt hsqrt_pos
  set u : ℝ := Real.sqrt ε * |a|
  set v : ℝ := |b| / Real.sqrt ε
  have huv : 2 * u * v = 2 * |a| * |b| := by
    change 2 * (Real.sqrt ε * |a|) * (|b| / Real.sqrt ε) = 2 * |a| * |b|
    field_simp
  have hu_sq : u^2 = ε * a^2 := by
    change (Real.sqrt ε * |a|) ^ 2 = ε * a^2
    rw [mul_pow, Real.sq_sqrt hε.le, sq_abs]
  have hv_sq : v^2 = (1/ε) * b^2 := by
    change (|b| / Real.sqrt ε) ^ 2 = (1/ε) * b^2
    rw [div_pow, Real.sq_sqrt hε.le, sq_abs]
    field_simp
  calc 2 * |a| * |b| = 2 * u * v := huv.symm
    _ ≤ u^2 + v^2 := two_mul_le_add_sq u v
    _ = ε * a^2 + (1/ε) * b^2 := by rw [hu_sq, hv_sq]

omit [NeZero d] in
private lemma nirenbergTestFunction_tsupport_subset_of_thickening_nonsmooth_fterm
    {u : E → ℝ}
    {η : E → ℝ}
    {Ω' : Set E}
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d) {h : ℝ} (hh_le : |h| ≤ R₀) :
    tsupport
      (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
        k h η u) ⊆ Ω' :=
  (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.tsupport_nirenbergTestFunction_subset
    (d := d) η u k h).trans (hh_support_in_Ω' hh_le)

omit [NeZero d] in
private lemma hasCompactSupport_v_test_nonsmooth_fterm
    {η : E → ℝ} (hη_support : HasCompactSupport η)
    {u : E → ℝ} (k : Fin d) (h : ℝ) :
    HasCompactSupport
      (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
        k h η u) :=
  NirenbergTestFunction.hasCompactSupport_nirenbergTestFunction
    hη_support k h

omit [NeZero d] in
private lemma memLp_eta_sq_diffQuot_u_fterm
    {u : E → ℝ} (hu_l2 : MemLp u 2 (volume : Measure E))
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (k : Fin d) (h : ℝ) :
    MemLp (fun x : E => (η x) ^ 2 * diffQuot k h u x) 2
      (volume : Measure E) := by
  classical
  have hη_sq_cont : Continuous (fun x : E => (η x) ^ 2) := hη.continuous.pow 2
  have hη_sq_support : HasCompactSupport (fun x : E => (η x) ^ 2) := by
    have heq : (fun y : E => η y ^ 2) = (fun y : E => η y * η y) := by
      funext y; ring
    rw [heq]; exact hη_support.mul_right
  obtain ⟨M, _, hM⟩ :=
    exists_bound_of_continuous_compactSupport hη_sq_cont hη_sq_support
  have h_dq_l2 : MemLp (diffQuot k h u) 2 (volume : Measure E) :=
    memLp_diffQuot_two k h hu_l2
  exact memLp_bounded_mul hη_sq_cont.aestronglyMeasurable hM h_dq_l2

omit [NeZero d] in
private lemma memLp_v_test_nonsmooth_fterm
    {u : E → ℝ} (hu_l2 : MemLp u 2 (volume : Measure E))
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (k : Fin d) (h : ℝ) :
    MemLp
      (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
        k h η u) 2 (volume : Measure E) := by
  classical
  have h_inner : MemLp (fun x : E => (η x) ^ 2 * diffQuot k h u x) 2
      (volume : Measure E) :=
    memLp_eta_sq_diffQuot_u_fterm (d := d) hu_l2 hη hη_support k h
  have h_eq :
      DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
        k h η u =
      diffQuot k (-h) (fun x : E => (η x) ^ 2 * diffQuot k h u x) := rfl
  rw [h_eq]
  exact memLp_diffQuot_two k (-h) h_inner

omit [NeZero d] in
private lemma pointwise_young_f_v_test
    (f : E → ℝ) (v_test : E → ℝ) {ε : ℝ} (hε : 0 < ε) (x : E) :
    |f x * v_test x| ≤ (ε/2) * (v_test x) ^ 2 + (1/(2*ε)) * (f x) ^ 2 := by
  have h_y := two_abs_mul_le_eps_mul_sq_add_inv_eps_mul_sq (v_test x) (f x) ε hε
  have h_abs_eq : |f x * v_test x| = |v_test x| * |f x| := by
    rw [show (f x * v_test x) = v_test x * f x from by ring, abs_mul]
  rw [h_abs_eq]
  have h_div_eq : (1 / ε) * (f x) ^ 2 = 2 * ((1 / (2 * ε)) * (f x) ^ 2) := by
    have hε_ne : ε ≠ 0 := ne_of_gt hε
    field_simp
  have h_ε_eq : ε * (v_test x) ^ 2 = 2 * ((ε / 2) * (v_test x) ^ 2) := by ring
  linarith [h_y, h_div_eq, h_ε_eq]

omit [NeZero d] in
private lemma pointwise_half_sum_f_v_test
    (f v_test : E → ℝ) (x : E) :
    |f x * v_test x| ≤ (1/2) * ((f x) ^ 2 + (v_test x) ^ 2) := by
  have h_y := two_abs_mul_le_eps_mul_sq_add_inv_eps_mul_sq (f x) (v_test x) 1 zero_lt_one
  simp only [one_mul, div_one] at h_y
  have h_abs : |f x * v_test x| = |f x| * |v_test x| := abs_mul _ _
  linarith


omit [NeZero d] in
theorem forcing_term_bound_nonsmooth_quantitative
    {Ω : Set E}
    {f : E → ℝ} (hf_l2_local : ∀ {Ω' : Set E}, IsCompact (closure Ω') →
      MemLp f 2 (volume.restrict Ω'))
    {u : E → ℝ}
    (hu_l2 : MemLp u 2 (volume : Measure E))
    {g : Fin d → E → ℝ}
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    {N : ℝ}
    {Ω' : Set E} (hΩ'_closure : closure Ω' ⊆ Ω)
    (hΩ'_compact : IsCompact (closure Ω'))
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d)
    (h_FK_diffQuot_u_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x) ^ 2
        ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E))
    (h_v_test_l2_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x, (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u x) ^ 2 ∂(volume : Measure E) ≤
        8 * N ^ 2 *
          ∫ x in tsupport η,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x) ^ 2
            ∂(volume : Measure E) +
        2 * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x) ^ 2
          ∂(volume : Measure E))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ ⦃h : ℝ⦄, h ≠ 0 → |h| ≤ R₀ →
      |∫ x in Ω, f x *
          DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u x| ≤
        ε * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
          ∂(volume : Measure E) +
        (max (4 * ε * N ^ 2) (1 / (2 * ε))) * (∫ x in Ω',
              ∑ i : Fin d, ((g i) x) ^ 2
            ∂(volume : Measure E) +
          ∫ x in Ω', (f x) ^ 2 ∂(volume : Measure E)) := by
  classical
  set C : ℝ := max (4 * ε * N ^ 2) (1 / (2 * ε)) with hC_def
  have hC_nn : 0 ≤ C := by
    rw [hC_def]
    refine le_max_of_le_left ?_
    refine mul_nonneg ?_ (sq_nonneg _)
    exact mul_nonneg (by linarith) hε.le
  intro h hh hh_le
  have h_thick_in_Ω' : Metric.cthickening |h| (tsupport η) ⊆ Ω' := hh_support_in_Ω' hh_le
  set v_test : E → ℝ :=
    DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
      k h η u with hv_test_def
  have h_v_test_support : tsupport v_test ⊆ Ω' :=
    nirenbergTestFunction_tsupport_subset_of_thickening_nonsmooth_fterm (d := d) hh_support_in_Ω' k hh_le
  have h_v_test_support_cmp : HasCompactSupport v_test :=
    hasCompactSupport_v_test_nonsmooth_fterm (d := d) hη_support k h
  have h_v_test_memLp : MemLp v_test 2 (volume : Measure E) :=
    memLp_v_test_nonsmooth_fterm (d := d) hu_l2 hη hη_support k h
  have h_v_test_zero_outside : ∀ x ∉ Ω, v_test x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport
      (fun hy => hx (hΩ'_closure (subset_closure (h_v_test_support hy))))
  have h_v_test_zero_outside_Ω' : ∀ x ∉ Ω', v_test x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun hy => hx (h_v_test_support hy))
  have hf_memLp : MemLp f 2 (volume.restrict Ω') := hf_l2_local hΩ'_compact
  have hf_sq_int_Ω' : IntegrableOn (fun x : E => (f x) ^ 2) Ω' volume :=
    hf_memLp.integrable_sq
  have h_int_E : ∫ x in Ω, f x * v_test x ∂(volume : Measure E) =
      ∫ x in Ω', f x * v_test x ∂(volume : Measure E) := by
    have h_eq_zero_Ω : ∀ x, x ∉ Ω → f x * v_test x = 0 := by
      intro x hx; rw [h_v_test_zero_outside x hx]; ring
    have h_eq_zero_Ω' : ∀ x, x ∉ Ω' → f x * v_test x = 0 := by
      intro x hx; rw [h_v_test_zero_outside_Ω' x hx]; ring
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero h_eq_zero_Ω,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero h_eq_zero_Ω']
  rw [h_int_E]
  have h_pointwise : ∀ x : E,
      |f x * v_test x| ≤ (ε/2) * (v_test x) ^ 2 + (1/(2*ε)) * (f x) ^ 2 :=
    pointwise_young_f_v_test (d := d) f v_test hε
  have h_v_test_sq_int_E : Integrable (fun x : E => (v_test x) ^ 2)
      (volume : Measure E) := by
    have h_norm_sq_int : Integrable
        (fun x : E => ‖v_test x‖ ^ (2 : ℕ)) (volume : Measure E) := by
      have hh' := h_v_test_memLp.integrable_norm_rpow
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      have h_pow_eq : (2 : ℝ≥0∞).toReal = 2 := by
        show ENNReal.toReal 2 = 2; rfl
      rw [h_pow_eq] at hh'
      have heq : (fun x : E => ‖v_test x‖ ^ (2 : ℝ)) =
          (fun x : E => ‖v_test x‖ ^ (2 : ℕ)) := by
        funext x
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_cast, Real.rpow_natCast]
      rw [heq] at hh'
      exact hh'
    have heq2 : (fun x : E => (v_test x) ^ 2) =
        (fun x : E => ‖v_test x‖ ^ (2 : ℕ)) := by
      funext x
      rw [Real.norm_eq_abs, sq_abs]
    rw [heq2]
    exact h_norm_sq_int
  have h_v_test_sq_int_Ω' : IntegrableOn (fun x : E => (v_test x) ^ 2) Ω' volume :=
    h_v_test_sq_int_E.integrableOn
  have h_f_v_int_Ω' : IntegrableOn (fun x : E => f x * v_test x) Ω' volume := by
    have h_pointwise_abs : ∀ x : E,
        |f x * v_test x| ≤ (1/2) * ((f x) ^ 2 + (v_test x) ^ 2) :=
      pointwise_half_sum_f_v_test (d := d) f v_test
    have h_rhs_int : IntegrableOn (fun x : E => (1/2) * ((f x) ^ 2 + (v_test x) ^ 2)) Ω' volume :=
      (hf_sq_int_Ω'.add h_v_test_sq_int_Ω').const_mul (1/2)
    have h_f_AEStrong : AEStronglyMeasurable f (volume.restrict Ω') :=
      hf_memLp.aestronglyMeasurable
    have h_v_AEStrong : AEStronglyMeasurable v_test (volume.restrict Ω') :=
      h_v_test_memLp.aestronglyMeasurable.restrict
    have h_prod_AEStrong : AEStronglyMeasurable (fun x : E => f x * v_test x)
        (volume.restrict Ω') := h_f_AEStrong.mul h_v_AEStrong
    refine ⟨h_prod_AEStrong, ?_⟩
    refine HasFiniteIntegral.mono' h_rhs_int.hasFiniteIntegral ?_
    refine Filter.Eventually.of_forall ?_
    intro x
    rw [Real.norm_eq_abs]
    exact h_pointwise_abs x
  have h_rhs_int_Ω' : IntegrableOn (fun x : E =>
      (ε/2) * (v_test x) ^ 2 + (1/(2*ε)) * (f x) ^ 2) Ω' volume := by
    refine (h_v_test_sq_int_Ω'.const_mul (ε/2)).add (hf_sq_int_Ω'.const_mul (1/(2*ε)))
  have h_step1 : |∫ x in Ω', f x * v_test x ∂(volume : Measure E)| ≤
      ∫ x in Ω', |f x * v_test x| ∂(volume : Measure E) :=
    abs_integral_le_integral_abs (μ := (volume : Measure E).restrict Ω')
  have h_step2 : ∫ x in Ω', |f x * v_test x| ∂(volume : Measure E) ≤
      ∫ x in Ω', ((ε/2) * (v_test x) ^ 2 + (1/(2*ε)) * (f x) ^ 2) ∂(volume : Measure E) := by
    refine integral_mono_ae h_f_v_int_Ω'.abs h_rhs_int_Ω' ?_
    refine Filter.Eventually.of_forall ?_
    intro x; exact h_pointwise x
  refine (h_step1.trans h_step2).trans ?_
  rw [integral_add (h_v_test_sq_int_Ω'.const_mul (ε/2)) (hf_sq_int_Ω'.const_mul (1/(2*ε)))]
  rw [integral_const_mul, integral_const_mul]
  have h_v_test_sq_Ω'_le_E :
      ∫ x in Ω', (v_test x) ^ 2 ∂(volume : Measure E) ≤
      ∫ x, (v_test x) ^ 2 ∂(volume : Measure E) := by
    have h_v_test_sq_eq : ∫ x, (v_test x) ^ 2 ∂(volume : Measure E) =
        ∫ x in Ω', (v_test x) ^ 2 ∂(volume : Measure E) := by
      have h_eq_zero : ∀ x, x ∉ Ω' → (v_test x) ^ 2 = 0 := by
        intro x hx
        rw [h_v_test_zero_outside_Ω' x hx]; ring
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero h_eq_zero).symm
    rw [h_v_test_sq_eq]
  have h_v_test_bound := h_v_test_l2_bound hh hh_le
  have h_v_sq_le_8N_2I :
      ∫ x in Ω', (v_test x) ^ 2 ∂(volume : Measure E) ≤
        8 * N ^ 2 *
          ∫ x in tsupport η, (diffQuot k h u x) ^ 2 ∂(volume : Measure E) +
        2 * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d, (diffQuot k h (g i) x) ^ 2
          ∂(volume : Measure E) :=
    h_v_test_sq_Ω'_le_E.trans h_v_test_bound
  have h_diff_bound :
      ∫ x in tsupport η, (diffQuot k h u x) ^ 2 ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
          ∂(volume : Measure E) :=
    h_FK_diffQuot_u_bound hh hh_le
  have h_gradL2_nn : 0 ≤ ∫ x in Ω',
        ∑ i : Fin d, ((g i) x) ^ 2
          ∂(volume : Measure E) :=
    integral_nonneg (fun x => Finset.sum_nonneg (fun i _ => sq_nonneg _))
  have h_fL2_nn : 0 ≤ ∫ x in Ω', (f x) ^ 2 ∂(volume : Measure E) :=
    integral_nonneg (fun x => sq_nonneg _)
  have h_v_full_bound :
      (ε/2) * ∫ x in Ω', (v_test x) ^ 2 ∂(volume : Measure E) ≤
      4 * ε * N ^ 2 *
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
          ∂(volume : Measure E) +
      ε * ∫ x, (η x) ^ 2 *
          ∑ i : Fin d, (diffQuot k h (g i) x) ^ 2
        ∂(volume : Measure E) := by
    have h_step_a := mul_le_mul_of_nonneg_left h_v_sq_le_8N_2I (by linarith : 0 ≤ ε/2)
    have h_step_b : (ε/2) * (8 * N ^ 2 *
            ∫ x in tsupport η, (diffQuot k h u x) ^ 2 ∂(volume : Measure E) +
          2 * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d, (diffQuot k h (g i) x) ^ 2
            ∂(volume : Measure E)) ≤
        4 * ε * N ^ 2 *
            ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
              ∂(volume : Measure E) +
        ε * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d, (diffQuot k h (g i) x) ^ 2
            ∂(volume : Measure E) := by
      have h1 : (ε/2) * (8 * N ^ 2 *
            ∫ x in tsupport η, (diffQuot k h u x) ^ 2 ∂(volume : Measure E)) =
          4 * ε * N ^ 2 *
            ∫ x in tsupport η, (diffQuot k h u x) ^ 2 ∂(volume : Measure E) := by ring
      have h2 : (ε/2) * (2 * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d, (diffQuot k h (g i) x) ^ 2
            ∂(volume : Measure E)) =
          ε * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d, (diffQuot k h (g i) x) ^ 2
            ∂(volume : Measure E) := by ring
      have h_diff_pos : 0 ≤ 4 * ε * N ^ 2 := by
        refine mul_nonneg ?_ (sq_nonneg _)
        exact mul_nonneg (by linarith) hε.le
      have h_step_c : 4 * ε * N ^ 2 *
            ∫ x in tsupport η, (diffQuot k h u x) ^ 2 ∂(volume : Measure E) ≤
          4 * ε * N ^ 2 *
            ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
              ∂(volume : Measure E) :=
        mul_le_mul_of_nonneg_left h_diff_bound h_diff_pos
      linarith [h1, h2]
    linarith
  have h_C_grad_le : 4 * ε * N ^ 2 ≤ C := le_max_left _ _
  have h_C_fL2_le : 1 / (2 * ε) ≤ C := le_max_right _ _
  have h_combine :
      4 * ε * N ^ 2 *
          ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
            ∂(volume : Measure E) +
      (1 / (2 * ε)) * ∫ x in Ω', (f x) ^ 2 ∂(volume : Measure E) ≤
      C * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
              ∂(volume : Measure E) +
          ∫ x in Ω', (f x) ^ 2 ∂(volume : Measure E)) := by
    have h_left_le := mul_le_mul_of_nonneg_right h_C_grad_le h_gradL2_nn
    have h_right_le := mul_le_mul_of_nonneg_right h_C_fL2_le h_fL2_nn
    have h_C_dist : C * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
              ∂(volume : Measure E) +
          ∫ x in Ω', (f x) ^ 2 ∂(volume : Measure E)) =
        C * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
              ∂(volume : Measure E)) +
        C * ∫ x in Ω', (f x) ^ 2 ∂(volume : Measure E) := by ring
    linarith
  linarith


omit [NeZero d] in
theorem forcing_term_bound_nonsmooth
    {Ω : Set E}
    {f : E → ℝ} (hf_l2_local : ∀ {Ω' : Set E}, IsCompact (closure Ω') →
      MemLp f 2 (volume.restrict Ω'))
    {u : E → ℝ}
    (hu_l2 : MemLp u 2 (volume : Measure E))
    {g : Fin d → E → ℝ}
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    {N : ℝ}
    {Ω' : Set E} (hΩ'_closure : closure Ω' ⊆ Ω)
    (hΩ'_compact : IsCompact (closure Ω'))
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d)
    (h_FK_diffQuot_u_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x) ^ 2
        ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E))
    (h_v_test_l2_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x, (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u x) ^ 2 ∂(volume : Measure E) ≤
        8 * N ^ 2 *
          ∫ x in tsupport η,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x) ^ 2
            ∂(volume : Measure E) +
        2 * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x) ^ 2
          ∂(volume : Measure E))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      |∫ x in Ω, f x *
          DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u x| ≤
        ε * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
          ∂(volume : Measure E) +
        C * (∫ x in Ω',
              ∑ i : Fin d, ((g i) x) ^ 2
            ∂(volume : Measure E) +
          ∫ x in Ω', (f x) ^ 2 ∂(volume : Measure E)) := by
  classical
  refine ⟨max (4 * ε * N ^ 2) (1 / (2 * ε)), ?_, ?_⟩
  · refine le_max_of_le_left ?_
    refine mul_nonneg ?_ (sq_nonneg _)
    exact mul_nonneg (by linarith) hε.le
  · intro h hh hh_le
    exact forcing_term_bound_nonsmooth_quantitative (d := d) hf_l2_local hu_l2
      hη hη_support hΩ'_closure hΩ'_compact hh_support_in_Ω' k h_FK_diffQuot_u_bound
      h_v_test_l2_bound ε hε hh hh_le

end DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBoundsNonSmooth
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Nirenberg/CrossTermBoundsNonSmooth/ForcingTerm.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Nirenberg/CrossTermBoundsNonSmooth/CrossBoundsNonSmoothCTerm.lean ======
section



noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBounds
open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace

namespace DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBoundsNonSmooth

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

private lemma two_abs_mul_le_eps_sq_add_cterm (a b ε : ℝ) (hε : 0 < ε) :
    2 * |a| * |b| ≤ ε * a^2 + (1/ε) * b^2 := by
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hsqrt_ne : Real.sqrt ε ≠ 0 := ne_of_gt hsqrt_pos
  set u : ℝ := Real.sqrt ε * |a|
  set v : ℝ := |b| / Real.sqrt ε
  have huv : 2 * u * v = 2 * |a| * |b| := by
    change 2 * (Real.sqrt ε * |a|) * (|b| / Real.sqrt ε) = 2 * |a| * |b|
    field_simp
  have hu_sq : u^2 = ε * a^2 := by
    change (Real.sqrt ε * |a|) ^ 2 = ε * a^2
    rw [mul_pow, Real.sq_sqrt hε.le, sq_abs]
  have hv_sq : v^2 = (1/ε) * b^2 := by
    change (|b| / Real.sqrt ε) ^ 2 = (1/ε) * b^2
    rw [div_pow, Real.sq_sqrt hε.le, sq_abs]
    field_simp
  calc 2 * |a| * |b| = 2 * u * v := huv.symm
    _ ≤ u^2 + v^2 := two_mul_le_add_sq u v
    _ = ε * a^2 + (1/ε) * b^2 := by rw [hu_sq, hv_sq]

omit [NeZero d] in
private lemma memLp_two_v_test
    {u : E → ℝ} (hu_l2 : MemLp u 2 (volume : Measure E))
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (k : Fin d) (h : ℝ) :
    MemLp (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
        k h η u) 2 (volume : Measure E) := by
  classical
  set gFun : E → ℝ := fun y : E => (η y) ^ 2 *
    DifferentialGeometry.Analysis.Sobolev.diffQuot k h u y with hgFun_def
  have hη_sq_cont : Continuous (fun x : E => (η x) ^ 2) := hη.continuous.pow 2
  have hη_sq_support : HasCompactSupport (fun x : E => (η x) ^ 2) := by
    have heq : (fun y : E => η y ^ 2) = (fun y : E => η y * η y) := by
      funext y; ring
    rw [heq]; exact hη_support.mul_right
  obtain ⟨Mη, hMη_nn, hMη⟩ :=
    exists_bound_of_continuous_compactSupport hη_sq_cont hη_sq_support
  have h_dqu_l2 : MemLp (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u) 2
      (volume : Measure E) := memLp_diffQuot_two k h hu_l2
  have h_gFun_l2 : MemLp gFun 2 (volume : Measure E) :=
    memLp_bounded_mul hη_sq_cont.aestronglyMeasurable hMη h_dqu_l2
  have h_v_eq : DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
      k h η u =
      DifferentialGeometry.Analysis.Sobolev.diffQuot k (-h) gFun := rfl
  rw [h_v_eq]
  exact memLp_diffQuot_two k (-h) h_gFun_l2

omit [NeZero d] in
private lemma aestronglyMeasurable_v_test
    {u : E → ℝ} (hu_l2 : MemLp u 2 (volume : Measure E))
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (k : Fin d) (h : ℝ) :
    AEStronglyMeasurable
      (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
        k h η u) (volume : Measure E) := by
  have hη_sq_cont : Continuous (fun x : E => (η x) ^ 2) := hη.continuous.pow 2
  have h_dqu_aesm : AEStronglyMeasurable
      (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u)
      (volume : Measure E) :=
    aestronglyMeasurable_diffQuot (d := d) k h hu_l2.aestronglyMeasurable
  have h_g_aesm : AEStronglyMeasurable
      (fun y : E => (η y) ^ 2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h u y)
      (volume : Measure E) :=
    hη_sq_cont.aestronglyMeasurable.mul h_dqu_aesm
  exact aestronglyMeasurable_diffQuot (d := d) k (-h) h_g_aesm


theorem c_term_bound_nonsmooth_quantitative
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u : E → ℝ}
    (hu_l2 : MemLp u 2 (volume : Measure E))
    {g : Fin d → E → ℝ}
    (hg_l2 : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    {N : ℝ}
    {Ω' : Set E} (hΩ' : IsOpen Ω') (hΩ'_closure : closure Ω' ⊆ Ω)
    (hΩ'_compact : IsCompact (closure Ω'))
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d) (ε : ℝ) (hε : 0 < ε)
    (h_v_test_sq_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x, (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
          k h η u x) ^ 2 ∂(volume : Measure E) ≤
        8 * N ^ 2 *
          ∫ x in tsupport η, (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x) ^ 2
            ∂(volume : Measure E) +
        2 * ∫ x, (η x) ^ 2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x) ^ 2
          ∂(volume : Measure E))
    (h_FK_diffQuot_u_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η, (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x) ^ 2
          ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E)) :
    ∀ ⦃h : ℝ⦄, h ≠ 0 → |h| ≤ R₀ →
      |∫ x in Ω, B.c x * u x *
          DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u x ∂(volume : Measure E)| ≤
        ε * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
          ∂(volume : Measure E) +
        (max (4 * ε * N ^ 2)
            ((Classical.choose
                (SmoothEllipticBilinearForm.bounded_c_on_compact
                  (d := d) B hΩ'_compact)) ^ 2 / (2 * ε)))
          * (∫ x in Ω',
              ∑ i : Fin d, ((g i) x) ^ 2
            ∂(volume : Measure E) +
          ∫ x in Ω', (u x) ^ 2 ∂(volume : Measure E)) := by
  classical
  set Mc : ℝ := Classical.choose
    (SmoothEllipticBilinearForm.bounded_c_on_compact (d := d) B hΩ'_compact)
    with hMc_eq
  have hMc_nn : 0 ≤ Mc :=
    (Classical.choose_spec
      (SmoothEllipticBilinearForm.bounded_c_on_compact (d := d) B hΩ'_compact)).1
  have h_Mc : ∀ x ∈ closure Ω', |B.c x| ≤ Mc :=
    (Classical.choose_spec
      (SmoothEllipticBilinearForm.bounded_c_on_compact (d := d) B hΩ'_compact)).2
  set C : ℝ := max (4 * ε * N ^ 2) (Mc^2 / (2 * ε)) with hC_def
  have hC_nn : 0 ≤ C := by
    rw [hC_def]
    refine le_max_of_le_left ?_
    refine mul_nonneg ?_ (sq_nonneg _)
    exact mul_nonneg (by linarith) hε.le
  intro h hh hh_le
  have h_thick_in_Ω' : Metric.cthickening |h| (tsupport η) ⊆ Ω' := hh_support_in_Ω' hh_le
  set v_test : E → ℝ :=
    DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
      k h η u with hv_test_def
  have h_v_test_support : tsupport v_test ⊆ Ω' :=
    (NirenbergTestFunction.tsupport_nirenbergTestFunction_subset
      (d := d) η u k h).trans h_thick_in_Ω'
  have h_v_test_in_Ω : tsupport v_test ⊆ Ω := fun x hx =>
    hΩ'_closure (subset_closure (h_v_test_support hx))
  have h_c_cont : Continuous B.c := B.continuous_c
  have h_v_test_aesm : AEStronglyMeasurable v_test (volume : Measure E) :=
    aestronglyMeasurable_v_test (d := d) hu_l2 hη k h
  have h_v_test_l2 : MemLp v_test 2 (volume : Measure E) :=
    memLp_two_v_test (d := d) hu_l2 hη hη_support k h
  have h_v_test_zero_outside : ∀ x ∉ Ω, v_test x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun hy => hx (h_v_test_in_Ω hy))
  have h_v_test_zero_outside_Ω' : ∀ x ∉ Ω', v_test x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun hy => hx (h_v_test_support hy))
  have h_uv_l1 : Integrable (fun x : E => u x * v_test x) (volume : Measure E) :=
    MemLp.integrable_mul (p := 2) (q := 2) hu_l2 h_v_test_l2
  have h_pointwise_cuv :
      ∀ x : E, |B.c x * u x * v_test x| ≤ Mc * |u x * v_test x| := by
    intro x
    by_cases hx : x ∈ Ω'
    · have hx_cl : x ∈ closure Ω' := subset_closure hx
      have h_c_le : |B.c x| ≤ Mc := h_Mc x hx_cl
      have h_uv_nn : 0 ≤ |u x * v_test x| := abs_nonneg _
      calc |B.c x * u x * v_test x|
          = |B.c x| * |u x * v_test x| := by
            rw [show B.c x * u x * v_test x = B.c x * (u x * v_test x) from by ring,
              abs_mul]
        _ ≤ Mc * |u x * v_test x| :=
              mul_le_mul_of_nonneg_right h_c_le h_uv_nn
    · have h_v_zero : v_test x = 0 := h_v_test_zero_outside_Ω' x hx
      have h_lhs_zero : B.c x * u x * v_test x = 0 := by rw [h_v_zero]; ring
      rw [h_lhs_zero, abs_zero]
      have h_rhs_nn : 0 ≤ Mc * |u x * v_test x| :=
        mul_nonneg hMc_nn (abs_nonneg _)
      exact h_rhs_nn
  have h_cuv_aesm : AEStronglyMeasurable (fun x : E => B.c x * u x * v_test x)
      (volume : Measure E) := by
    have h1 : AEStronglyMeasurable B.c (volume : Measure E) :=
      h_c_cont.aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun x : E => B.c x * u x) (volume : Measure E) :=
      h1.mul hu_l2.aestronglyMeasurable
    exact h2.mul h_v_test_aesm
  have h_cuv_int : Integrable (fun x : E => B.c x * u x * v_test x)
      (volume : Measure E) := by
    have h_uv_abs_l1 : Integrable (fun x : E => |u x * v_test x|)
        (volume : Measure E) := h_uv_l1.abs
    refine (h_uv_abs_l1.const_mul Mc).mono' h_cuv_aesm ?_
    refine Filter.Eventually.of_forall ?_
    intro x
    rw [Real.norm_eq_abs]
    exact h_pointwise_cuv x
  have h_int_E : ∫ x in Ω, B.c x * u x * v_test x ∂(volume : Measure E) =
      ∫ x, B.c x * u x * v_test x ∂(volume : Measure E) := by
    have h_eq_zero : ∀ x, x ∉ Ω → B.c x * u x * v_test x = 0 := by
      intro x hx
      rw [h_v_test_zero_outside x hx]; ring
    exact setIntegral_eq_integral_of_forall_compl_eq_zero h_eq_zero
  rw [h_int_E]
  have h_int_Ω' : ∫ x, B.c x * u x * v_test x ∂(volume : Measure E) =
      ∫ x in Ω', B.c x * u x * v_test x ∂(volume : Measure E) := by
    have h_eq_zero : ∀ x, x ∉ Ω' → B.c x * u x * v_test x = 0 := by
      intro x hx
      rw [h_v_test_zero_outside_Ω' x hx]; ring
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero h_eq_zero).symm
  rw [h_int_Ω']
  have h_pointwise_cu_v : ∀ x : E,
      |B.c x * u x * v_test x| ≤ (ε/2) * (v_test x) ^ 2 + (1/(2*ε)) * (B.c x * u x) ^ 2 := by
    intro x
    have h_y := two_abs_mul_le_eps_sq_add_cterm (v_test x) (B.c x * u x) ε hε
    have h_abs_eq : |B.c x * u x * v_test x| = |v_test x| * |B.c x * u x| := by
      rw [show (B.c x * u x * v_test x) = v_test x * (B.c x * u x) from by ring,
        abs_mul]
    rw [h_abs_eq]
    have h_div_eq : (1 / ε) * (B.c x * u x) ^ 2 = 2 * ((1 / (2 * ε)) * (B.c x * u x) ^ 2) := by
      have hε_ne : ε ≠ 0 := ne_of_gt hε
      field_simp
    have h_ε_eq : ε * (v_test x) ^ 2 = 2 * ((ε / 2) * (v_test x) ^ 2) := by ring
    linarith [h_y, h_div_eq, h_ε_eq]
  have h_v_test_sq_int : Integrable (fun x : E => (v_test x) ^ 2)
      (volume : Measure E) := h_v_test_l2.integrable_sq
  have h_v_test_sq_int_Ω' : IntegrableOn (fun x : E => (v_test x) ^ 2) Ω' volume :=
    h_v_test_sq_int.integrableOn
  have h_u_sq_int_Ω' : IntegrableOn (fun x : E => (u x) ^ 2) Ω' volume := by
    have h_u_sq_int_E : Integrable (fun x : E => (u x) ^ 2) (volume : Measure E) :=
      hu_l2.integrable_sq
    exact h_u_sq_int_E.integrableOn
  have h_cu_sq_bound : ∀ x ∈ Ω', (B.c x * u x) ^ 2 ≤ Mc^2 * (u x) ^ 2 := by
    intro x hx
    have h_x_in_clΩ' : x ∈ closure Ω' := subset_closure hx
    have h_c_le : |B.c x| ≤ Mc := h_Mc x h_x_in_clΩ'
    have h_c_sq_le : (B.c x) ^ 2 ≤ Mc^2 := by
      rw [← sq_abs (B.c x)]; exact pow_le_pow_left₀ (abs_nonneg _) h_c_le 2
    have h_u_sq_nn : 0 ≤ (u x) ^ 2 := sq_nonneg _
    calc (B.c x * u x) ^ 2 = (B.c x) ^ 2 * (u x) ^ 2 := by ring
      _ ≤ Mc^2 * (u x) ^ 2 := mul_le_mul_of_nonneg_right h_c_sq_le h_u_sq_nn
  have h_cu_sq_int_Ω' : IntegrableOn (fun x : E => (B.c x * u x) ^ 2) Ω' volume := by
    have h_cu_sq_aesm : AEStronglyMeasurable
        (fun x : E => (B.c x * u x) ^ 2) ((volume : Measure E).restrict Ω') :=
      ((h_c_cont.aestronglyMeasurable.mul hu_l2.aestronglyMeasurable).pow 2).restrict
    have h_const_int : IntegrableOn (fun x : E => Mc^2 * (u x) ^ 2) Ω' volume :=
      h_u_sq_int_Ω'.const_mul (Mc^2)
    refine ⟨h_cu_sq_aesm, ?_⟩
    refine HasFiniteIntegral.mono' h_const_int.hasFiniteIntegral ?_
    refine (ae_restrict_iff' hΩ'.measurableSet).mpr ?_
    refine Filter.Eventually.of_forall ?_
    intro x hx
    rw [Real.norm_eq_abs]
    have h_cu_sq_nn : 0 ≤ (B.c x * u x) ^ 2 := sq_nonneg _
    rw [abs_of_nonneg h_cu_sq_nn]
    exact h_cu_sq_bound x hx
  have h_cu_v_int_Ω' : IntegrableOn (fun x : E => B.c x * u x * v_test x) Ω' volume :=
    h_cuv_int.integrableOn
  have h_rhs_int_Ω' : IntegrableOn (fun x : E =>
      (ε/2) * (v_test x) ^ 2 + (1/(2*ε)) * (B.c x * u x) ^ 2) Ω' volume := by
    refine (h_v_test_sq_int_Ω'.const_mul (ε/2)).add (h_cu_sq_int_Ω'.const_mul (1/(2*ε)))
  have h_step1 : |∫ x in Ω', B.c x * u x * v_test x ∂(volume : Measure E)| ≤
      ∫ x in Ω', |B.c x * u x * v_test x| ∂(volume : Measure E) :=
    abs_integral_le_integral_abs (μ := (volume : Measure E).restrict Ω')
  have h_step2 : ∫ x in Ω', |B.c x * u x * v_test x| ∂(volume : Measure E) ≤
      ∫ x in Ω',
        ((ε/2) * (v_test x) ^ 2 + (1/(2*ε)) * (B.c x * u x) ^ 2)
        ∂(volume : Measure E) := by
    refine integral_mono_ae h_cu_v_int_Ω'.abs h_rhs_int_Ω' ?_
    refine Filter.Eventually.of_forall ?_
    intro x; exact h_pointwise_cu_v x
  refine (h_step1.trans h_step2).trans ?_
  rw [integral_add (h_v_test_sq_int_Ω'.const_mul (ε/2))
      (h_cu_sq_int_Ω'.const_mul (1/(2*ε)))]
  rw [integral_const_mul, integral_const_mul]
  have h_v_test_sq_Ω'_le_E :
      ∫ x in Ω', (v_test x) ^ 2 ∂(volume : Measure E) ≤
      ∫ x, (v_test x) ^ 2 ∂(volume : Measure E) := by
    have h_eq : ∫ x, (v_test x) ^ 2 ∂(volume : Measure E) =
        ∫ x in Ω', (v_test x) ^ 2 ∂(volume : Measure E) := by
      have h_eq_zero : ∀ x, x ∉ Ω' → (v_test x) ^ 2 = 0 := by
        intro x hx; rw [h_v_test_zero_outside_Ω' x hx]; ring
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero h_eq_zero).symm
    rw [h_eq]
  have h_v_test_bound := h_v_test_sq_bound hh hh_le
  have h_cu_sq_int_Ω'_le : ∫ x in Ω', (B.c x * u x) ^ 2 ∂(volume : Measure E) ≤
      Mc^2 * ∫ x in Ω', (u x) ^ 2 ∂(volume : Measure E) := by
    have h_const_int : IntegrableOn (fun x : E => Mc^2 * (u x) ^ 2) Ω' volume :=
      h_u_sq_int_Ω'.const_mul (Mc^2)
    have h_step :
        ∫ x in Ω', (B.c x * u x) ^ 2 ∂(volume : Measure E) ≤
        ∫ x in Ω', Mc^2 * (u x) ^ 2 ∂(volume : Measure E) :=
      setIntegral_mono_on h_cu_sq_int_Ω' h_const_int hΩ'.measurableSet h_cu_sq_bound
    rw [integral_const_mul] at h_step
    exact h_step
  have h_v_sq_le_8N_2I :
      ∫ x in Ω', (v_test x) ^ 2 ∂(volume : Measure E) ≤
        8 * N ^ 2 *
          ∫ x in tsupport η, (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x) ^ 2
            ∂(volume : Measure E) +
        2 * ∫ x, (η x) ^ 2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x) ^ 2
          ∂(volume : Measure E) :=
    h_v_test_sq_Ω'_le_E.trans h_v_test_bound
  have h_diff_bound :
      ∫ x in tsupport η, (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x) ^ 2
          ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E) :=
    h_FK_diffQuot_u_bound hh hh_le
  have h_partial_le_sum : ∀ x : E,
      (η x) ^ 2 *
        (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x) ^ 2 ≤
      (η x) ^ 2 *
        ∑ i : Fin d,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x) ^ 2 := by
    intro x
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact Finset.single_le_sum
      (f := fun i => (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ k)
  have h_eta_sq_partial_int : Integrable (fun x : E =>
      (η x) ^ 2 *
        (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x) ^ 2) volume := by
    have hint := integrable_const_eta_sq_diffQuot_g_sq (d := d) hg_l2 hη hη_support k k h 1
    have h_eq : (fun x : E => (η x) ^ 2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x) ^ 2) =
        fun x : E => 1 * (η x) ^ 2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x) ^ 2 := by
      funext x; ring
    rw [h_eq]; exact hint
  have h_eta_sq_sum_int : Integrable (fun x : E =>
      (η x) ^ 2 *
        ∑ i : Fin d,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x) ^ 2) volume := by
    have h_per_i : ∀ i : Fin d, Integrable (fun x : E =>
        (η x) ^ 2 *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x) ^ 2) volume := by
      intro i
      have hint := integrable_const_eta_sq_diffQuot_g_sq (d := d) hg_l2 hη hη_support i k h 1
      have h_eq : (fun x : E => (η x) ^ 2 *
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x) ^ 2) =
          fun x : E => 1 * (η x) ^ 2 *
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x) ^ 2 := by
        funext x; ring
      rw [h_eq]; exact hint
    have h_sum_int : Integrable (fun x : E =>
        ∑ i : Fin d, (η x) ^ 2 *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x) ^ 2) volume :=
      integrable_finsetSum (Finset.univ : Finset (Fin d)) (fun i _ => h_per_i i)
    have h_eq : (fun x : E => ∑ i : Fin d, (η x) ^ 2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x) ^ 2) =
        (fun x : E => (η x) ^ 2 *
            ∑ i : Fin d,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x) ^ 2) := by
      funext x; rw [Finset.mul_sum]
    rw [h_eq] at h_sum_int; exact h_sum_int
  have h_partial_int_le :
      ∫ x, (η x) ^ 2 *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x) ^ 2
        ∂(volume : Measure E) ≤
      ∫ x, (η x) ^ 2 *
          ∑ i : Fin d,
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x) ^ 2
        ∂(volume : Measure E) :=
    integral_mono h_eta_sq_partial_int h_eta_sq_sum_int h_partial_le_sum
  have h_gradL2_nn : 0 ≤ ∫ x in Ω',
        ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E) :=
    integral_nonneg (fun x => Finset.sum_nonneg (fun i _ => sq_nonneg _))
  have h_uL2_nn : 0 ≤ ∫ x in Ω', (u x) ^ 2 ∂(volume : Measure E) :=
    integral_nonneg (fun x => sq_nonneg _)
  have h_v_full_bound :
      (ε/2) * ∫ x in Ω', (v_test x) ^ 2 ∂(volume : Measure E) ≤
      4 * ε * N ^ 2 *
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E) +
      ε * ∫ x, (η x) ^ 2 *
          ∑ i : Fin d,
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x) ^ 2
        ∂(volume : Measure E) := by
    have h_step_a := mul_le_mul_of_nonneg_left h_v_sq_le_8N_2I (by linarith : 0 ≤ ε/2)
    have h_step_b : (ε/2) * (8 * N ^ 2 *
            ∫ x in tsupport η, (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x) ^ 2
              ∂(volume : Measure E) +
          2 * ∫ x, (η x) ^ 2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x) ^ 2
            ∂(volume : Measure E)) ≤
        4 * ε * N ^ 2 *
            ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E) +
        ε * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x) ^ 2
            ∂(volume : Measure E) := by
      have h1 : (ε/2) * (8 * N ^ 2 *
            ∫ x in tsupport η, (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x) ^ 2
              ∂(volume : Measure E)) =
          4 * ε * N ^ 2 *
            ∫ x in tsupport η, (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x) ^ 2
              ∂(volume : Measure E) := by ring
      have h2 : (ε/2) * (2 * ∫ x, (η x) ^ 2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x) ^ 2
            ∂(volume : Measure E)) =
          ε * ∫ x, (η x) ^ 2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x) ^ 2
            ∂(volume : Measure E) := by ring
      have h_diff_pos : 0 ≤ 4 * ε * N ^ 2 := by
        refine mul_nonneg ?_ (sq_nonneg _)
        exact mul_nonneg (by linarith) hε.le
      have h_step_c : 4 * ε * N ^ 2 *
            ∫ x in tsupport η, (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x) ^ 2
              ∂(volume : Measure E) ≤
          4 * ε * N ^ 2 *
            ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E) :=
        mul_le_mul_of_nonneg_left h_diff_bound h_diff_pos
      have h_step_d : ε * ∫ x, (η x) ^ 2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x) ^ 2
            ∂(volume : Measure E) ≤
          ε * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x) ^ 2
            ∂(volume : Measure E) :=
        mul_le_mul_of_nonneg_left h_partial_int_le hε.le
      linarith
    linarith
  have h_cu_full_bound :
      (1/(2*ε)) * ∫ x in Ω', (B.c x * u x) ^ 2 ∂(volume : Measure E) ≤
      (Mc^2 / (2 * ε)) * ∫ x in Ω', (u x) ^ 2 ∂(volume : Measure E) := by
    have h_div_pos : 0 < 1/(2*ε) := by
      refine one_div_pos.mpr ?_; linarith
    have h_step := mul_le_mul_of_nonneg_left h_cu_sq_int_Ω'_le h_div_pos.le
    have h_eq : (1 / (2 * ε)) * (Mc ^ 2 * ∫ x in Ω', u x ^ 2 ∂(volume : Measure E)) =
        Mc^2 / (2*ε) * ∫ x in Ω', (u x) ^ 2 ∂(volume : Measure E) := by ring
    linarith [h_step, h_eq]
  have h_C_grad_le : 4 * ε * N ^ 2 ≤ C := le_max_left _ _
  have h_C_uL2_le : Mc^2 / (2*ε) ≤ C := le_max_right _ _
  have h_combine :
      4 * ε * N ^ 2 *
          ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E) +
      (Mc^2 / (2 * ε)) * ∫ x in Ω', (u x) ^ 2 ∂(volume : Measure E) ≤
      C * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E) +
          ∫ x in Ω', (u x) ^ 2 ∂(volume : Measure E)) := by
    have h_left_le := mul_le_mul_of_nonneg_right h_C_grad_le h_gradL2_nn
    have h_right_le := mul_le_mul_of_nonneg_right h_C_uL2_le h_uL2_nn
    have h_C_dist : C * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E) +
          ∫ x in Ω', (u x) ^ 2 ∂(volume : Measure E)) =
        C * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E)) +
        C * ∫ x in Ω', (u x) ^ 2 ∂(volume : Measure E) := by ring
    linarith
  linarith


theorem c_term_bound_nonsmooth
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u : E → ℝ}
    (hu_l2 : MemLp u 2 (volume : Measure E))
    {g : Fin d → E → ℝ}
    (hg_l2 : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    {N : ℝ}
    {Ω' : Set E} (hΩ' : IsOpen Ω') (hΩ'_closure : closure Ω' ⊆ Ω)
    (hΩ'_compact : IsCompact (closure Ω'))
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d) (ε : ℝ) (hε : 0 < ε)
    (h_v_test_sq_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x, (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
          k h η u x) ^ 2 ∂(volume : Measure E) ≤
        8 * N ^ 2 *
          ∫ x in tsupport η, (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x) ^ 2
            ∂(volume : Measure E) +
        2 * ∫ x, (η x) ^ 2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x) ^ 2
          ∂(volume : Measure E))
    (h_FK_diffQuot_u_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η, (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x) ^ 2
          ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      |∫ x in Ω, B.c x * u x *
          DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u x ∂(volume : Measure E)| ≤
        ε * ∫ x, (η x) ^ 2 *
            ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
          ∂(volume : Measure E) +
        C * (∫ x in Ω',
              ∑ i : Fin d, ((g i) x) ^ 2
            ∂(volume : Measure E) +
          ∫ x in Ω', (u x) ^ 2 ∂(volume : Measure E)) := by
  classical
  refine ⟨max (4 * ε * N ^ 2)
      ((Classical.choose
          (SmoothEllipticBilinearForm.bounded_c_on_compact
            (d := d) B hΩ'_compact)) ^ 2 / (2 * ε)), ?_, ?_⟩
  · refine le_max_of_le_left ?_
    refine mul_nonneg ?_ (sq_nonneg _)
    exact mul_nonneg (by linarith) hε.le
  · intro h hh hh_le
    exact c_term_bound_nonsmooth_quantitative (d := d) B hu_l2 hg_l2
      hη hη_support hΩ' hΩ'_closure hΩ'_compact hh_support_in_Ω' k ε hε h_v_test_sq_bound
      h_FK_diffQuot_u_bound hh hh_le

end DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBoundsNonSmooth
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Nirenberg/CrossTermBoundsNonSmooth/CrossBoundsNonSmoothCTerm.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Nirenberg/CrossTermBoundsNonSmooth/CoefficientCutoffGradient.lean ======
section


noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBounds
open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace

namespace DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBoundsNonSmooth

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)


private theorem diffQuot_coeff_cutoff_gradient_pointwise_bound_nonsmooth
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    (u : E → ℝ) (g : Fin d → E → ℝ)
    {η : E → ℝ} (hη_range : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (h_fderiv_eta : ∀ x : E, ‖fderiv ℝ η x‖ ≤ N)
    (i j k : Fin d)
    {Ω' : Set E} {M : ℝ} (hM_nn : 0 ≤ M)
    (h_M : ∀ i j : Fin d, ∀ x ∈ closure Ω',
      |(fderiv ℝ (fun y : E => B.a y i j) x) (EuclideanSpace.single k 1)| ≤ M)
    {h : ℝ}
    (hh_support_in_Ω' : Metric.cthickening |h| (tsupport η) ⊆ Ω') (x : E) :
    |2 * diffQuot k h (fun y => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        ((g i) x) *
        diffQuot k h u x| ≤
      M * N *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        ((g i) x)^2 +
      M * N *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        (diffQuot k h u x)^2 := by
  classical
  by_cases hx : x ∈ tsupport η
  · have h_dq_a_bound : |diffQuot k h (fun y => B.a y i j) x| ≤ M := by
      have hCD : ContDiff ℝ 1 (fun y : E => B.a y i j) :=
        (B.contDiff_a i j).of_le (by norm_cast)
      exact abs_diffQuot_a_le_of_bound_on_set (d := d) hCD k h
        (h_M i j) ((singleton_cthick_subset (d := d) η hh_support_in_Ω' (le_refl _) hx).trans
          subset_closure)
    have h_dη_bound : |(fderiv ℝ η x) (EuclideanSpace.single j 1)| ≤ N := by
      have hsing_norm :
          ‖(EuclideanSpace.single j (1 : ℝ) : E)‖ = 1 := by simp
      have h_apply :
          ‖(fderiv ℝ η x) (EuclideanSpace.single j 1)‖ ≤
            ‖fderiv ℝ η x‖ * ‖(EuclideanSpace.single j (1 : ℝ) : E)‖ :=
        (fderiv ℝ η x).le_opNorm _
      rw [hsing_norm, mul_one] at h_apply
      have h2 := h_apply.trans (h_fderiv_eta x)
      rw [Real.norm_eq_abs] at h2
      exact h2
    have h_η_in : η x ∈ Set.Icc (0 : ℝ) 1 := hη_range ⟨x, rfl⟩
    have h_η_nn : 0 ≤ η x := h_η_in.1
    have h_η_le : η x ≤ 1 := h_η_in.2
    have hN_nn : 0 ≤ N := le_trans (norm_nonneg _) (h_fderiv_eta x)
    have h_lhs_eq :
        |2 * diffQuot k h (fun y => B.a y i j) x * (η x) *
            ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
            ((g i) x) *
            diffQuot k h u x| =
          2 * |diffQuot k h (fun y => B.a y i j) x| * (η x) *
            |(fderiv ℝ η x) (EuclideanSpace.single j 1)| *
            |(g i) x| *
            |diffQuot k h u x| := by
      rw [show (2 * diffQuot k h (fun y => B.a y i j) x * (η x) *
            ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
            ((g i) x) *
            diffQuot k h u x) =
          2 * (diffQuot k h (fun y => B.a y i j) x *
            ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
            ((g i) x) *
            diffQuot k h u x * η x) from by ring]
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      rw [abs_mul, abs_mul, abs_mul, abs_mul]
      rw [abs_of_nonneg h_η_nn]
      ring
    rw [h_lhs_eq]
    have h_step1 :
        2 * |diffQuot k h (fun y => B.a y i j) x| * (η x) *
            |(fderiv ℝ η x) (EuclideanSpace.single j 1)| *
            |(g i) x| *
            |diffQuot k h u x| ≤
          2 * M * (η x) * N *
            |(g i) x| *
            |diffQuot k h u x| := by
      have h_step1a :
          2 * |diffQuot k h (fun y => B.a y i j) x| ≤ 2 * M := by
        linarith
      have h_step1b :
          2 * |diffQuot k h (fun y => B.a y i j) x| * (η x) ≤ 2 * M * (η x) :=
        mul_le_mul_of_nonneg_right h_step1a h_η_nn
      have h_step1c :
          2 * |diffQuot k h (fun y => B.a y i j) x| * (η x) *
              |(fderiv ℝ η x) (EuclideanSpace.single j 1)| ≤
            2 * M * (η x) * N := by
        have h_step1c1 : 0 ≤ 2 * M * (η x) :=
          mul_nonneg (mul_nonneg (by linarith) hM_nn) h_η_nn
        calc 2 * |diffQuot k h (fun y => B.a y i j) x| * (η x) *
              |(fderiv ℝ η x) (EuclideanSpace.single j 1)| ≤
            2 * M * (η x) *
              |(fderiv ℝ η x) (EuclideanSpace.single j 1)| := by
              exact mul_le_mul_of_nonneg_right h_step1b (abs_nonneg _)
          _ ≤ 2 * M * (η x) * N :=
              mul_le_mul_of_nonneg_left h_dη_bound h_step1c1
      have h_step1c1 : 0 ≤ 2 * M * (η x) * N :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hM_nn) h_η_nn) hN_nn
      have h_intermediate : 2 * |diffQuot k h (fun y => B.a y i j) x| * (η x) *
              |(fderiv ℝ η x) (EuclideanSpace.single j 1)| *
              |(g i) x| ≤
            2 * M * (η x) * N *
              |(g i) x| :=
        mul_le_mul_of_nonneg_right h_step1c (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right h_intermediate (abs_nonneg _)
    refine h_step1.trans ?_
    have h_young2 : 2 *
        |(g i) x| *
        |diffQuot k h u x| ≤
        ((g i) x)^2 + (diffQuot k h u x)^2 := by
      have h_sq_diff : 0 ≤ (|(g i) x| - |diffQuot k h u x|)^2 := sq_nonneg _
      have h_g_sq : |(g i) x|^2 = ((g i) x)^2 := sq_abs _
      have h_dq_sq : |diffQuot k h u x|^2 = (diffQuot k h u x)^2 := sq_abs _
      nlinarith [h_sq_diff, h_g_sq, h_dq_sq]
    have h_MN_η_nn : 0 ≤ M * (η x) * N :=
      mul_nonneg (mul_nonneg hM_nn h_η_nn) hN_nn
    have h_step2 :
        2 * M * (η x) * N *
          |(g i) x| *
          |diffQuot k h u x| ≤
        M * (η x) * N *
          (((g i) x)^2 + (diffQuot k h u x)^2) := by
      have h_eq : 2 * M * (η x) * N *
          |(g i) x| *
          |diffQuot k h u x| =
          M * (η x) * N *
          (2 * |(g i) x| *
            |diffQuot k h u x|) := by ring
      rw [h_eq]
      exact mul_le_mul_of_nonneg_left h_young2 h_MN_η_nn
    refine h_step2.trans ?_
    have h_step3 :
        M * (η x) * N *
          (((g i) x)^2 + (diffQuot k h u x)^2) ≤
        M * N *
          (((g i) x)^2 + (diffQuot k h u x)^2) := by
      have h_M_η_N_le : M * (η x) * N ≤ M * 1 * N := by
        refine mul_le_mul_of_nonneg_right ?_ hN_nn
        exact mul_le_mul_of_nonneg_left h_η_le hM_nn
      have h_M_N_eq : M * 1 * N = M * N := by ring
      have h_fact_nn : 0 ≤ ((g i) x)^2 +
          (diffQuot k h u x)^2 := by
        exact add_nonneg (sq_nonneg _) (sq_nonneg _)
      calc M * (η x) * N *
              (((g i) x)^2 + (diffQuot k h u x)^2) ≤
          M * 1 * N *
            (((g i) x)^2 + (diffQuot k h u x)^2) :=
            mul_le_mul_of_nonneg_right h_M_η_N_le h_fact_nn
        _ = M * N *
            (((g i) x)^2 + (diffQuot k h u x)^2) := by
            rw [h_M_N_eq]
    refine h_step3.trans ?_
    have h_indicator : Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x = 1 := by
      rw [Set.indicator_of_mem hx]
    rw [h_indicator]
    ring_nf
    rfl
  · have h_η_zero : η x = 0 := image_eq_zero_of_notMem_tsupport hx
    have h_indicator : Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x = 0 :=
      Set.indicator_of_notMem hx _
    have h_lhs_zero : 2 * diffQuot k h (fun y => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        ((g i) x) *
        diffQuot k h u x = 0 := by
      rw [h_η_zero]; ring
    rw [h_lhs_zero, abs_zero, h_indicator]
    have h_t1 : M * N * 0 *
        ((g i) x)^2 = 0 := by ring
    have h_t2 : M * N * 0 * (diffQuot k h u x)^2 = 0 := by ring
    linarith

private lemma diffQuot_a_continuous
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    (i j k : Fin d) {h : ℝ} (hh : h ≠ 0) :
    Continuous (fun x : E =>
      DifferentialGeometry.Analysis.Sobolev.diffQuot k h
        (fun y : E => B.a y i j) x) :=
  continuous_diffQuot_smooth (d := d) (B.contDiff_a i j) k hh

private lemma integrable_cross_3_summand_nonsmooth
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u : E → ℝ} (hu_l2 : MemLp u 2 (volume : Measure E))
    {g : Fin d → E → ℝ}
    (hg_l2 : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (i j k : Fin d) {h : ℝ} (hh : h ≠ 0) :
    Integrable (fun x : E =>
      2 * diffQuot k h (fun y => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        ((g i) x) *
        diffQuot k h u x) volume := by
  classical
  have h_dq_a : Continuous (DifferentialGeometry.Analysis.Sobolev.diffQuot k h
      (fun y : E => B.a y i j)) :=
    diffQuot_a_continuous (d := d) B i j k hh
  have hη_C1 : ContDiff ℝ 1 η := hη.of_le (by norm_cast)
  have h_partial_η : Continuous
      (fun x : E => (fderiv ℝ η x) (EuclideanSpace.single j 1)) :=
    ((hη_C1.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  set f₃ : E → ℝ := fun x =>
    2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
      (fun y : E => B.a y i j) x * (η x) *
      ((fderiv ℝ η x) (EuclideanSpace.single j 1)) with hf₃_def
  have hf₃_cont : Continuous f₃ :=
    ((continuous_const.mul h_dq_a).mul hη.continuous).mul h_partial_η
  have hf₃_support : HasCompactSupport f₃ := by
    have h_step1 : HasCompactSupport (fun x : E =>
        2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : E => B.a y i j) x * (η x)) := by
      exact hη_support.mul_left
    exact h_step1.mul_right
  obtain ⟨M, hM_nn, hM⟩ :=
    exists_bound_of_continuous_compactSupport hf₃_cont hf₃_support
  have h_dq_u_l2 : MemLp (diffQuot k h u) 2 (volume : Measure E) :=
    memLp_diffQuot_two k h hu_l2
  have hf₃_gi_l2 : MemLp (fun x => f₃ x * (g i) x) 2
      (volume : Measure E) :=
    memLp_bounded_mul hf₃_cont.aestronglyMeasurable hM (hg_l2 i)
  have h_target_eq :
      (fun x : E =>
        2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : E => B.a y i j) x * (η x) *
          ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          ((g i) x) *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x) =
      (fun x => f₃ x * (g i) x) *
        (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u) := by
    funext x
    change 2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
        (fun y : E => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        ((g i) x) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x =
      (f₃ x * (g i) x) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
    simp only [hf₃_def]
  rw [h_target_eq]
  exact MemLp.integrable_mul (p := 2) (q := 2) hf₃_gi_l2 h_dq_u_l2

omit [NeZero d] in
private lemma integrable_const_indicator_g_sq
    {g : Fin d → E → ℝ}
    (hg_l2 : ∀ i, MemLp (g i) 2 (volume : Measure E))
    (η : E → ℝ)
    (i : Fin d) (c : ℝ) :
    Integrable (fun x : E => c *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        ((g i) x)^2)
      (volume : Measure E) := by
  classical
  have h_tsupp_meas : MeasurableSet (tsupport η) :=
    isClosed_tsupport η |>.measurableSet
  have h_g_sq_int : Integrable (fun x : E => ((g i) x)^2)
      (volume : Measure E) := by
    have h_g_norm_sq_int : Integrable
        (fun x : E => ‖(g i) x‖ ^ (2 : ℕ)) (volume : Measure E) := by
      have hh := (hg_l2 i).integrable_norm_rpow
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      have h_pow_eq : (2 : ℝ≥0∞).toReal = 2 := by
        show ENNReal.toReal 2 = 2; rfl
      rw [h_pow_eq] at hh
      have heq : (fun x : E => ‖(g i) x‖ ^ (2 : ℝ)) =
          (fun x : E => ‖(g i) x‖ ^ (2 : ℕ)) := by
        funext x
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_cast,
          Real.rpow_natCast]
      rw [heq] at hh
      exact hh
    have heq2 : (fun x : E => ((g i) x)^2) =
        (fun x : E => ‖(g i) x‖ ^ (2 : ℕ)) := by
      funext x
      rw [Real.norm_eq_abs, sq_abs]
    rw [heq2]
    exact h_g_norm_sq_int
  have h_aesm : AEStronglyMeasurable
      (fun x : E => c *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        ((g i) x)^2) (volume : Measure E) := by
    have h_ind_aesm :
        AEStronglyMeasurable (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)))
          (volume : Measure E) := by
      refine (aestronglyMeasurable_indicator_iff h_tsupp_meas).mpr ?_
      exact aestronglyMeasurable_const
    have h_g_aesm : AEStronglyMeasurable (g i) (volume : Measure E) :=
      (hg_l2 i).aestronglyMeasurable
    have h_g_sq_aesm : AEStronglyMeasurable
        (fun x : E => ((g i) x)^2) (volume : Measure E) :=
      h_g_aesm.pow 2
    exact ((aestronglyMeasurable_const.mul h_ind_aesm).mul h_g_sq_aesm)
  refine (h_g_sq_int.const_mul |c|).mono' h_aesm ?_
  refine Filter.Eventually.of_forall ?_
  intro x
  rw [Real.norm_eq_abs]
  by_cases hx : x ∈ tsupport η
  · rw [Set.indicator_of_mem hx, mul_one]
    have h_g_sq_nn : 0 ≤ ((g i) x)^2 := sq_nonneg _
    rw [abs_mul, abs_of_nonneg h_g_sq_nn]
  · rw [Set.indicator_of_notMem hx, mul_zero, zero_mul]
    rw [abs_zero]
    have h_g_sq_nn : 0 ≤ ((g i) x)^2 := sq_nonneg _
    refine mul_nonneg (abs_nonneg _) h_g_sq_nn

omit [NeZero d] in
private lemma integral_const_indicator_g_sq_eq
    {g : Fin d → E → ℝ} (η : E → ℝ) (i : Fin d) (c : ℝ) :
    ∫ x, c * (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        ((g i) x)^2 ∂(volume : Measure E) =
      c * ∫ x in tsupport η, ((g i) x)^2 ∂(volume : Measure E) := by
  have h_eq : (fun x : E => c *
      (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
      ((g i) x)^2) =
      (fun x : E => c * ((Set.indicator (tsupport η)
        (fun _ : E => (1 : ℝ)) x) * ((g i) x)^2)) := by
    funext x; ring
  rw [h_eq, integral_const_mul]
  congr 1
  rw [show (fun x : E => (Set.indicator (tsupport η)
        (fun _ : E => (1 : ℝ)) x) * ((g i) x)^2) =
      (fun x : E => Set.indicator (tsupport η)
        (fun y : E => ((g i) y)^2) x) from by
    funext x
    by_cases hx : x ∈ tsupport η
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; ring
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; ring]
  rw [MeasureTheory.integral_indicator (isClosed_tsupport η).measurableSet]


theorem diffQuot_coeff_cutoff_gradient_bound_nonsmooth_quantitative
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u : E → ℝ}
    (hu_l2 : MemLp u 2 (volume : Measure E))
    {g : Fin d → E → ℝ}
    (hg_l2 : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_range : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 ≤ N) (h_fderiv_eta : ∀ x : E, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' : Set E}
    (hΩ'_compact : IsCompact (closure Ω'))
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d)
    (h_FK_diffQuot_u_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η, (diffQuot k h u x)^2 ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E)) :
    ∀ ⦃h : ℝ⦄, h ≠ 0 → |h| ≤ R₀ →
      |- ∑ i : Fin d, ∑ j : Fin d, ∫ x, 2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h
              (fun y : E => B.a y i j)) x *
            (η x) *
            ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
            ((g i) x) *
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
          ∂(volume : Measure E)| ≤
        (2 * (Classical.choose
              (SmoothEllipticBilinearForm.bounded_fderiv_a_on_compact
                (d := d) B k hΩ'_compact))
            * N * (Fintype.card (Fin d) : ℝ)^2) * ∫ x in Ω',
            ∑ i : Fin d, ((g i) x) ^ 2
          ∂(volume : Measure E) := by
  classical
  set M : ℝ := Classical.choose
    (SmoothEllipticBilinearForm.bounded_fderiv_a_on_compact (d := d) B k hΩ'_compact)
    with hM_eq
  have hM_nn : 0 ≤ M :=
    (Classical.choose_spec
      (SmoothEllipticBilinearForm.bounded_fderiv_a_on_compact
        (d := d) B k hΩ'_compact)).1
  have h_M : ∀ i j : Fin d, ∀ x ∈ closure Ω',
      |(fderiv ℝ (fun x : E => B.a x i j) x) (EuclideanSpace.single k 1)| ≤ M :=
    (Classical.choose_spec
      (SmoothEllipticBilinearForm.bounded_fderiv_a_on_compact
        (d := d) B k hΩ'_compact)).2
  set d_real : ℝ := (Fintype.card (Fin d) : ℝ) with hd_real
  have hd_pos : 0 < d_real := by
    rw [hd_real]; exact_mod_cast Fintype.card_pos
  have hd_ge_one : 1 ≤ d_real := by
    rw [hd_real]; exact_mod_cast Fintype.card_pos
  have hd_nn : 0 ≤ d_real := hd_pos.le
  set C : ℝ := 2 * M * N * d_real^2 with hC_def
  have hC_nn : 0 ≤ C := by
    rw [hC_def]
    refine mul_nonneg ?_ (sq_nonneg _)
    refine mul_nonneg ?_ hN
    exact mul_nonneg (by linarith) hM_nn
  intro h hh hh_le
  have h_thick_in_Ω' : Metric.cthickening |h| (tsupport η) ⊆ Ω' := hh_support_in_Ω' hh_le
  have h_each_pointwise := fun (i j : Fin d) (x : E) =>
    diffQuot_coeff_cutoff_gradient_pointwise_bound_nonsmooth (d := d) B u g hη_range h_fderiv_eta i
      j k hM_nn h_M
      h_thick_in_Ω' x
  set S : ℝ := ∑ i : Fin d, ∑ j : Fin d, ∫ x, 2 *
        diffQuot k h (fun y : E => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        ((g i) x) *
        diffQuot k h u x
      ∂(volume : Measure E) with hS_def
  rw [abs_neg]
  have h_abs_sum : |S| ≤
      ∑ i : Fin d, ∑ j : Fin d, |∫ x, 2 *
          diffQuot k h (fun y : E => B.a y i j) x * (η x) *
          ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          ((g i) x) *
          diffQuot k h u x ∂(volume : Measure E)| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _))
  refine h_abs_sum.trans ?_
  have h_integrand_int : ∀ i j : Fin d, Integrable (fun x : E =>
      2 * diffQuot k h (fun y => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        ((g i) x) *
        diffQuot k h u x) volume :=
    fun i j => integrable_cross_3_summand_nonsmooth (d := d) B hu_l2 hg_l2 hη hη_support
      i j k hh
  have h_pt_bound1_int : ∀ i : Fin d, Integrable (fun x : E =>
      M * N *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        ((g i) x)^2) volume :=
    fun i => integrable_const_indicator_g_sq (d := d) hg_l2 η i (M * N)
  have h_pt_bound2_int : Integrable (fun x : E =>
      M * N *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        (diffQuot k h u x)^2) volume :=
    integrable_const_indicator_diffQuot_u_sq (d := d) hu_l2 hη_support k h (M * N)
  have h_pt_bound_int : ∀ i j : Fin d, Integrable (fun x : E =>
      M * N *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        ((g i) x)^2 +
      M * N *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        (diffQuot k h u x)^2) volume :=
    fun i j => (h_pt_bound1_int i).add h_pt_bound2_int
  have h_per_pair_bound : ∀ i j : Fin d,
      |∫ x, 2 * diffQuot k h (fun y => B.a y i j) x * (η x) *
          ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          ((g i) x) *
          diffQuot k h u x ∂(volume : Measure E)| ≤
      ∫ x, (M * N *
          (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
          ((g i) x)^2 +
        M * N *
          (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
          (diffQuot k h u x)^2) ∂(volume : Measure E) := by
    intro i j
    have h_tri := abs_integral_le_integral_abs (μ := (volume : Measure E))
      (f := fun x : E => 2 * diffQuot k h (fun y => B.a y i j) x * (η x) *
          ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          ((g i) x) *
          diffQuot k h u x)
    refine h_tri.trans ?_
    refine integral_mono_ae ((h_integrand_int i j).abs) (h_pt_bound_int i j) ?_
    refine Filter.Eventually.of_forall ?_
    intro x
    exact h_each_pointwise i j x
  have h_outer_sum :
      ∑ i : Fin d, ∑ j : Fin d, |∫ x, 2 *
          diffQuot k h (fun y => B.a y i j) x * (η x) *
          ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          ((g i) x) *
          diffQuot k h u x ∂(volume : Measure E)| ≤
      ∑ i : Fin d, ∑ j : Fin d,
        ∫ x, (M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            ((g i) x)^2 +
          M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            (diffQuot k h u x)^2) ∂(volume : Measure E) :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => h_per_pair_bound i j))
  refine h_outer_sum.trans ?_
  have h_total_bound :
      ∑ i : Fin d, ∑ j : Fin d,
        ∫ x, (M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            ((g i) x)^2 +
          M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            (diffQuot k h u x)^2) ∂(volume : Measure E) ≤
      C * ∫ x in Ω',
          ∑ i : Fin d, ((g i) x) ^ 2
        ∂(volume : Measure E) := by
    have h_split_integral : ∀ i j : Fin d,
        ∫ x, (M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            ((g i) x)^2 +
          M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            (diffQuot k h u x)^2) ∂(volume : Measure E) =
        ∫ x, M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            ((g i) x)^2 ∂(volume : Measure E) +
        ∫ x, M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            (diffQuot k h u x)^2 ∂(volume : Measure E) := by
      intro i j
      rw [integral_add (h_pt_bound1_int i) h_pt_bound2_int]
    have h_A_factor : ∀ i : Fin d,
        ∫ x, M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            ((g i) x)^2 ∂(volume : Measure E) =
        M * N * ∫ x in tsupport η,
          ((g i) x)^2 ∂(volume : Measure E) := by
      intro i
      exact integral_const_indicator_g_sq_eq (d := d) η i (M * N)
    have h_B_factor :
        ∫ x, M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            (diffQuot k h u x)^2 ∂(volume : Measure E) =
        M * N * ∫ x in tsupport η,
          (diffQuot k h u x)^2 ∂(volume : Measure E) :=
      integral_const_indicator_eq (d := d) k h η (M * N) (u := u)
    rw [show (∑ i : Fin d, ∑ j : Fin d, ∫ x, (M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            ((g i) x)^2 +
          M * N *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            (diffQuot k h u x)^2) ∂(volume : Measure E)) =
        ∑ i : Fin d, ∑ j : Fin d,
          (∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E) +
          ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              (diffQuot k h u x)^2 ∂(volume : Measure E)) from
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => h_split_integral i j))]
    rw [show (∑ i : Fin d, ∑ j : Fin d,
          (∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E) +
          ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              (diffQuot k h u x)^2 ∂(volume : Measure E))) =
        ∑ i : Fin d, (∑ j : Fin d, ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E)) +
        ∑ i : Fin d, (∑ j : Fin d, ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              (diffQuot k h u x)^2 ∂(volume : Measure E)) from by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [Finset.sum_add_distrib]]
    have h_step1 : (∑ i : Fin d, (∑ _j : Fin d, ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E))) =
        d_real * ∑ i : Fin d, ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E) := by
      rw [show (∑ i : Fin d, (∑ _j : Fin d, ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E))) =
          ∑ i : Fin d, d_real * ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E) from
            Finset.sum_congr rfl (fun i _ => by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])]
      rw [← Finset.mul_sum]
    have h_step2 : (∑ _i : Fin d, (∑ _j : Fin d, ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              (diffQuot k h u x)^2 ∂(volume : Measure E))) =
        d_real^2 * ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              (diffQuot k h u x)^2 ∂(volume : Measure E) := by
      have h_inner : ∀ _i : Fin d, (∑ _j : Fin d, ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              (diffQuot k h u x)^2 ∂(volume : Measure E)) =
            d_real * ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              (diffQuot k h u x)^2 ∂(volume : Measure E) := by
        intro _i
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [show (∑ _i : Fin d, (∑ _j : Fin d, ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              (diffQuot k h u x)^2 ∂(volume : Measure E))) =
          ∑ _i : Fin d, d_real * ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              (diffQuot k h u x)^2 ∂(volume : Measure E) from
            Finset.sum_congr rfl (fun i _ => h_inner i)]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, ← hd_real]
      ring
    rw [h_step1, h_step2]
    rw [show (∑ i : Fin d, ∫ x, M * N *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              ((g i) x)^2 ∂(volume : Measure E)) =
        ∑ i : Fin d, M * N * ∫ x in tsupport η,
          ((g i) x)^2 ∂(volume : Measure E) from
        Finset.sum_congr rfl (fun i _ => h_A_factor i)]
    rw [h_B_factor]
    have h_MN_nn : 0 ≤ M * N := mul_nonneg hM_nn hN
    have h_d_le_d_sq : d_real ≤ d_real^2 := by nlinarith
    have h_J_nn : 0 ≤ ∫ x in Ω',
        ∑ i : Fin d, ((g i) x)^2
          ∂(volume : Measure E) :=
      integral_nonneg (fun x => Finset.sum_nonneg (fun i _ => sq_nonneg _))
    have h_g_sq_int : ∀ i : Fin d, Integrable (fun x : E => ((g i) x)^2)
        (volume : Measure E) := by
      intro i
      have h_g_norm_sq_int : Integrable
          (fun x : E => ‖(g i) x‖ ^ (2 : ℕ)) (volume : Measure E) := by
        have hh' := (hg_l2 i).integrable_norm_rpow
          (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
        have h_pow_eq : (2 : ℝ≥0∞).toReal = 2 := by
          show ENNReal.toReal 2 = 2; rfl
        rw [h_pow_eq] at hh'
        have heq : (fun x : E => ‖(g i) x‖ ^ (2 : ℝ)) =
            (fun x : E => ‖(g i) x‖ ^ (2 : ℕ)) := by
          funext x
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_cast,
            Real.rpow_natCast]
        rw [heq] at hh'
        exact hh'
      have heq2 : (fun x : E => ((g i) x)^2) =
          (fun x : E => ‖(g i) x‖ ^ (2 : ℕ)) := by
        funext x
        rw [Real.norm_eq_abs, sq_abs]
      rw [heq2]
      exact h_g_norm_sq_int
    have h_int_Ω' : ∀ i : Fin d, IntegrableOn
        (fun x : E => ((g i) x)^2) Ω' (volume : Measure E) :=
      fun i => (h_g_sq_int i).integrableOn
    have h_tsupp_subset_Ω' : tsupport η ⊆ Ω' :=
      fun x hx => h_thick_in_Ω' (self_subset_cthickening _ hx)
    have h_part_bound : ∀ i : Fin d,
        ∫ x in tsupport η, ((g i) x)^2 ∂(volume : Measure E) ≤
        ∫ x in Ω', ((g i) x)^2 ∂(volume : Measure E) := by
      intro i
      refine setIntegral_mono_set (h_int_Ω' i) ?_ ?_
      · exact Filter.Eventually.of_forall (fun x => sq_nonneg _)
      · exact Filter.Eventually.of_forall h_tsupp_subset_Ω'
    have h_sum_part_bound :
        ∑ i : Fin d, ∫ x in tsupport η,
          ((g i) x)^2 ∂(volume : Measure E) ≤
        ∫ x in Ω',
          ∑ i : Fin d, ((g i) x)^2 ∂(volume : Measure E) := by
      have h_sum_eq :
          ∫ x in Ω',
              ∑ i : Fin d, ((g i) x)^2
            ∂(volume : Measure E) =
          ∑ i : Fin d, ∫ x in Ω',
              ((g i) x)^2 ∂(volume : Measure E) := by
        exact integral_finsetSum (Finset.univ : Finset (Fin d))
          (fun i _ => h_int_Ω' i)
      rw [h_sum_eq]
      exact Finset.sum_le_sum (fun i _ => h_part_bound i)
    have h_diff_bound :
        ∫ x in tsupport η, (diffQuot k h u x)^2 ∂(volume : Measure E) ≤
        ∫ x in Ω',
          ∑ i : Fin d, ((g i) x)^2 ∂(volume : Measure E) :=
      h_FK_diffQuot_u_bound hh hh_le
    have h_term1 :
        d_real * ∑ i : Fin d, M * N *
            ∫ x in tsupport η,
              ((g i) x)^2 ∂(volume : Measure E) ≤
        d_real^2 * (M * N * ∫ x in Ω',
              ∑ i : Fin d, ((g i) x)^2
            ∂(volume : Measure E)) := by
      rw [show (d_real * ∑ i : Fin d, M * N *
            ∫ x in tsupport η,
              ((g i) x)^2 ∂(volume : Measure E)) =
          (d_real * (M * N)) * (∑ i : Fin d, ∫ x in tsupport η,
              ((g i) x)^2 ∂(volume : Measure E)) from by
        rw [← Finset.mul_sum]; ring]
      have h_step_a : (d_real * (M * N)) * (∑ i : Fin d, ∫ x in tsupport η,
              ((g i) x)^2 ∂(volume : Measure E)) ≤
          (d_real * (M * N)) * (∫ x in Ω',
              ∑ i : Fin d, ((g i) x)^2
            ∂(volume : Measure E)) := by
        refine mul_le_mul_of_nonneg_left h_sum_part_bound ?_
        exact mul_nonneg hd_nn h_MN_nn
      refine h_step_a.trans ?_
      rw [show d_real^2 * (M * N * ∫ x in Ω',
              ∑ i : Fin d, ((g i) x)^2
            ∂(volume : Measure E)) =
          (d_real^2 * (M * N)) * (∫ x in Ω',
              ∑ i : Fin d, ((g i) x)^2
            ∂(volume : Measure E)) from by ring]
      refine mul_le_mul_of_nonneg_right ?_ h_J_nn
      exact mul_le_mul_of_nonneg_right h_d_le_d_sq h_MN_nn
    have h_term2 :
        d_real^2 * (M * N * ∫ x in tsupport η, (diffQuot k h u x)^2 ∂(volume : Measure E)) ≤
        d_real^2 * (M * N * ∫ x in Ω',
              ∑ i : Fin d, ((g i) x)^2
            ∂(volume : Measure E)) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left h_diff_bound h_MN_nn
    have h_sum_le : d_real * ∑ i : Fin d, M * N *
            ∫ x in tsupport η,
              ((g i) x)^2 ∂(volume : Measure E) +
        d_real^2 * (M * N * ∫ x in tsupport η, (diffQuot k h u x)^2 ∂(volume : Measure E)) ≤
        2 * (d_real^2 * (M * N * ∫ x in Ω',
              ∑ i : Fin d, ((g i) x)^2
            ∂(volume : Measure E))) := by linarith
    refine h_sum_le.trans ?_
    have h_C_eq : C = 2 * d_real^2 * M * N := by
      rw [hC_def]; ring
    rw [show 2 * (d_real^2 * (M * N * ∫ x in Ω',
              ∑ i : Fin d, ((g i) x)^2
            ∂(volume : Measure E))) =
        (2 * d_real^2 * M * N) *
          ∫ x in Ω',
              ∑ i : Fin d, ((g i) x)^2
            ∂(volume : Measure E) from by ring]
    rw [← h_C_eq]
  exact h_total_bound


theorem diffQuot_coeff_cutoff_gradient_bound_nonsmooth
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u : E → ℝ}
    (hu_l2 : MemLp u 2 (volume : Measure E))
    {g : Fin d → E → ℝ}
    (hg_l2 : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_range : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 ≤ N) (h_fderiv_eta : ∀ x : E, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' : Set E}
    (hΩ'_compact : IsCompact (closure Ω'))
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d)
    (h_FK_diffQuot_u_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η, (diffQuot k h u x)^2 ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      |- ∑ i : Fin d, ∑ j : Fin d, ∫ x, 2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h
              (fun y : E => B.a y i j)) x *
            (η x) *
            ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
            ((g i) x) *
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
          ∂(volume : Measure E)| ≤
        C * ∫ x in Ω',
            ∑ i : Fin d, ((g i) x) ^ 2
          ∂(volume : Measure E) := by
  classical
  refine ⟨2 * (Classical.choose
        (SmoothEllipticBilinearForm.bounded_fderiv_a_on_compact
          (d := d) B k hΩ'_compact))
      * N * (Fintype.card (Fin d) : ℝ)^2, ?_, ?_⟩
  · have hM_nn : 0 ≤ Classical.choose
        (SmoothEllipticBilinearForm.bounded_fderiv_a_on_compact
          (d := d) B k hΩ'_compact) :=
      (Classical.choose_spec
        (SmoothEllipticBilinearForm.bounded_fderiv_a_on_compact
          (d := d) B k hΩ'_compact)).1
    refine mul_nonneg ?_ (sq_nonneg _)
    refine mul_nonneg ?_ hN
    exact mul_nonneg (by linarith) hM_nn
  · intro h hh hh_le
    exact diffQuot_coeff_cutoff_gradient_bound_nonsmooth_quantitative (d := d) B hu_l2 hg_l2
      hη hη_support hη_range hN h_fderiv_eta hΩ'_compact hh_support_in_Ω' k
      h_FK_diffQuot_u_bound hh hh_le

end DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBoundsNonSmooth
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Nirenberg/CrossTermBoundsNonSmooth/CoefficientCutoffGradient.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Nirenberg/MasterInequality/MasterInequalityNonSmooth.lean ======
section


noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBounds
open DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBoundsNonSmooth
open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace

namespace DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBoundsNonSmooth

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

noncomputable def nirenbergMasterYoungConstant
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    (N : ℝ) {Ω' : Set E} (hΩ'_compact : IsCompact (closure Ω'))
    (k : Fin d) : ℝ :=
  max
    (((1 / ((B.lam / 8) / (Fintype.card (Fin d) : ℝ)))
          * (Classical.choose
              (SmoothEllipticBilinearForm.bounded_a_on_compact
                (d := d) B hΩ'_compact))^2
          * N^2 * (Fintype.card (Fin d) : ℝ)^2)
      + (((Classical.choose
              (SmoothEllipticBilinearForm.bounded_fderiv_a_on_compact
                (d := d) B k hΩ'_compact))^2
            / (4 * ((B.lam / 8) / (Fintype.card (Fin d) : ℝ))))
          * (Fintype.card (Fin d) : ℝ)^2)
      + (2 * (Classical.choose
              (SmoothEllipticBilinearForm.bounded_fderiv_a_on_compact
                (d := d) B k hΩ'_compact))
          * N * (Fintype.card (Fin d) : ℝ)^2)
      + max (4 * (B.lam / 8) * N^2)
          ((Classical.choose
              (SmoothEllipticBilinearForm.bounded_c_on_compact
                (d := d) B hΩ'_compact))^2 / (2 * (B.lam / 8)))
      + max (4 * (B.lam / 8) * N^2) (1 / (2 * (B.lam / 8))))
    (max
      (max (4 * (B.lam / 8) * N^2)
        ((Classical.choose
            (SmoothEllipticBilinearForm.bounded_c_on_compact
              (d := d) B hΩ'_compact))^2 / (2 * (B.lam / 8))))
      (max (4 * (B.lam / 8) * N^2) (1 / (2 * (B.lam / 8)))))

theorem nirenbergMasterYoungConstant_nonneg
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {N : ℝ} (hN : 0 ≤ N) {Ω' : Set E}
    (hΩ'_compact : IsCompact (closure Ω')) (k : Fin d) :
    0 ≤ nirenbergMasterYoungConstant (d := d) B N hΩ'_compact k := by
  classical
  have hε₀ : (0 : ℝ) < B.lam / 8 := div_pos B.ellipticity_pos (by norm_num)
  have hd_pos : (0 : ℝ) < (Fintype.card (Fin d) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hε'_pos : 0 < (B.lam / 8) / (Fintype.card (Fin d) : ℝ) := div_pos hε₀ hd_pos
  rw [nirenbergMasterYoungConstant]
  refine le_max_of_le_left ?_
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_
  · refine mul_nonneg (mul_nonneg (mul_nonneg ?_ (sq_nonneg _)) (sq_nonneg _))
      (sq_nonneg _)
    exact (one_div_pos.mpr hε'_pos).le
  · refine mul_nonneg ?_ (sq_nonneg _)
    refine mul_nonneg (sq_nonneg _) ?_
    refine inv_nonneg.mpr (by linarith [hε'_pos])
  · refine mul_nonneg ?_ (sq_nonneg _)
    refine mul_nonneg ?_ hN
    refine mul_nonneg (by linarith) ?_
    exact (Classical.choose_spec
      (SmoothEllipticBilinearForm.bounded_fderiv_a_on_compact
        (d := d) B k hΩ'_compact)).1
  · refine le_max_of_le_left ?_
    refine mul_nonneg ?_ (sq_nonneg _)
    exact mul_nonneg (by linarith) hε₀.le
  · refine le_max_of_le_left ?_
    refine mul_nonneg ?_ (sq_nonneg _)
    exact mul_nonneg (by linarith) hε₀.le


theorem nirenberg_master_inequality_after_young_nonsmooth_quantitative
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u f : E → ℝ}
    (hu_l2 : MemLp u 2 (volume : Measure E))
    (hf_l2_local : ∀ {Ω' : Set E}, IsCompact (closure Ω') →
      MemLp f 2 (volume.restrict Ω'))
    {g : Fin d → E → ℝ}
    (hg_l2 : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_range : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 ≤ N) (h_fderiv_eta : ∀ x : E, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' : Set E} (hΩ' : IsOpen Ω') (hΩ'_closure : closure Ω' ⊆ Ω)
    (hΩ'_compact : IsCompact (closure Ω'))
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d)
    (h_FK_diffQuot_u_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x)^2
        ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E))
    (h_v_test_sq_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x, (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u x)^2 ∂(volume : Measure E) ≤
        8 * N^2 *
          ∫ x in tsupport η,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x)^2
            ∂(volume : Measure E) +
        2 * ∫ x, (η x)^2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x)^2
          ∂(volume : Measure E))
    (h_master_nonsmooth : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      B.lam * ∫ x, (η x)^2 *
          ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
        ∂(volume : Measure E) ≤
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.translate k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : E => B.a y i j) x * (η x)^2 *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure E)| +
        |∫ x in Ω, f x *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u x| +
        |∫ x in Ω, B.c x * u x *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u x ∂(volume : Measure E)|) :
    ∀ ⦃h : ℝ⦄, h ≠ 0 → |h| ≤ R₀ →
      B.lam * ∫ x, (η x)^2 *
          ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
        ∂(volume : Measure E) ≤
        (B.lam / 2) * ∫ x, (η x)^2 *
            ∑ i : Fin d,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
          ∂(volume : Measure E) +
        nirenbergMasterYoungConstant (d := d) B N hΩ'_compact k
          * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
              ∂(volume : Measure E) +
          ∫ x in Ω', (u x)^2 ∂(volume : Measure E) +
          ∫ x in Ω', (f x)^2 ∂(volume : Measure E)) := by
  classical
  have hε_effective_pos₀ : (0 : ℝ) < B.lam / 8 := div_pos B.ellipticity_pos (by norm_num)
  have hC1 := cross_1_bound_nonsmooth_quantitative (d := d) B hu_l2 hg_l2
    hη hη_support hη_range h_fderiv_eta hΩ'_compact
    hh_support_in_Ω' k h_FK_diffQuot_u_bound (B.lam / 8) hε_effective_pos₀
  have hC2 := coefficient_difference_quotient_mixed_term_bound_nonsmooth_quantitative (d := d) B hg_l2
    hη hη_support hη_range hΩ' hΩ'_compact
    hh_support_in_Ω' k (B.lam / 8) hε_effective_pos₀
  have hC3 := diffQuot_coeff_cutoff_gradient_bound_nonsmooth_quantitative (d := d) B hu_l2 hg_l2
    hη hη_support hη_range hN h_fderiv_eta hΩ'_compact
    hh_support_in_Ω' k h_FK_diffQuot_u_bound
  have hCc := c_term_bound_nonsmooth_quantitative (d := d) B hu_l2 hg_l2
    hη hη_support hΩ' hΩ'_closure hΩ'_compact hh_support_in_Ω' k
    (B.lam / 8) hε_effective_pos₀ h_v_test_sq_bound
    h_FK_diffQuot_u_bound
  have h_v_test_sq_bound_sum : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x, (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u x)^2 ∂(volume : Measure E) ≤
        8 * N^2 *
          ∫ x in tsupport η,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x)^2
            ∂(volume : Measure E) +
        2 * ∫ x, (η x)^2 *
            ∑ i : Fin d,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2
          ∂(volume : Measure E) := by
    intro h hh hh_le
    have h_single := h_v_test_sq_bound hh hh_le
    have h_pointwise : ∀ x : E,
        (η x)^2 * (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x)^2 ≤
          (η x)^2 * ∑ i : Fin d,
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2 := by
      intro x
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have h_kmem : k ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ k
      have h_term_le_sum :
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x)^2 ≤
            ∑ i : Fin d,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2 :=
        Finset.single_le_sum
          (f := fun i => (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2)
          (fun i _ => sq_nonneg _) h_kmem
      exact h_term_le_sum
    have h_integrable_single : Integrable (fun x : E =>
        (η x)^2 * (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x)^2)
        (volume : Measure E) := by
      have hint := integrable_const_eta_sq_diffQuot_g_sq (d := d) hg_l2 hη hη_support
        k k h 1
      have h_eq : (fun x : E => (η x)^2 *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x)^2) =
          (fun x : E => 1 * (η x)^2 *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x)^2) := by
        funext x; ring
      rw [h_eq]
      exact hint
    have h_integrable_sum : Integrable (fun x : E =>
        (η x)^2 * ∑ i : Fin d,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2)
        (volume : Measure E) := by
      have h_per_i : ∀ i : Fin d, Integrable (fun x : E =>
          (η x)^2 * (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2)
          (volume : Measure E) := by
        intro i
        have hint := integrable_const_eta_sq_diffQuot_g_sq (d := d) hg_l2 hη hη_support
          i k h 1
        have h_eq : (fun x : E => (η x)^2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2) =
            (fun x : E => 1 * (η x)^2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2) := by
          funext x; ring
        rw [h_eq]
        exact hint
      have h_sum_int := integrable_finsetSum (Finset.univ : Finset (Fin d))
        (fun i _ => h_per_i i)
      have h_eq : (fun x : E =>
          (η x)^2 * ∑ i : Fin d,
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2) =
          (fun x : E => ∑ i : Fin d,
            (η x)^2 * (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2) := by
        funext x
        rw [Finset.mul_sum]
      rw [h_eq]
      exact h_sum_int
    have h_int_le :
        ∫ x, (η x)^2 * (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x)^2
            ∂(volume : Measure E) ≤
          ∫ x, (η x)^2 * ∑ i : Fin d,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2
            ∂(volume : Measure E) :=
      integral_mono h_integrable_single h_integrable_sum h_pointwise
    have h_two_int_le :
        2 * ∫ x, (η x)^2 * (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x)^2
            ∂(volume : Measure E) ≤
          2 * ∫ x, (η x)^2 * ∑ i : Fin d,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2
            ∂(volume : Measure E) :=
      mul_le_mul_of_nonneg_left h_int_le (by linarith)
    linarith
  have hCf := forcing_term_bound_nonsmooth_quantitative (d := d) hf_l2_local hu_l2
    hη hη_support hΩ'_closure hΩ'_compact hh_support_in_Ω' k
    h_FK_diffQuot_u_bound h_v_test_sq_bound_sum
    (B.lam / 8) hε_effective_pos₀
  set ε_effective : ℝ := B.lam / 8 with hε_effective_def
  set Λ : ℝ := Classical.choose
    (SmoothEllipticBilinearForm.bounded_a_on_compact (d := d) B hΩ'_compact)
    with hΛ_eq
  set M : ℝ := Classical.choose
    (SmoothEllipticBilinearForm.bounded_fderiv_a_on_compact (d := d) B k hΩ'_compact)
    with hM_eq
  set Mc : ℝ := Classical.choose
    (SmoothEllipticBilinearForm.bounded_c_on_compact (d := d) B hΩ'_compact)
    with hMc_eq
  set d_real : ℝ := (Fintype.card (Fin d) : ℝ) with hd_real
  have hd_pos : 0 < d_real := by
    rw [hd_real]; exact_mod_cast Fintype.card_pos
  have hε_effective_pos : 0 < ε_effective := hε_effective_pos₀
  have hε'_pos : 0 < ε_effective / d_real := div_pos hε_effective_pos hd_pos
  set C1 : ℝ := (1 / (ε_effective / d_real)) * Λ^2 * N^2 * d_real^2 with hC1_def
  set C2 : ℝ := (M^2 / (4 * (ε_effective / d_real))) * d_real^2 with hC2_def
  set C3 : ℝ := 2 * M * N * d_real^2 with hC3_def
  set Cc : ℝ := max (4 * ε_effective * N^2) (Mc^2 / (2 * ε_effective)) with hCc_def
  set Cf : ℝ := max (4 * ε_effective * N^2) (1 / (2 * ε_effective)) with hCf_def
  have hΛ_nn : 0 ≤ Λ :=
    (Classical.choose_spec
      (SmoothEllipticBilinearForm.bounded_a_on_compact (d := d) B hΩ'_compact)).1
  have hM_nn : 0 ≤ M :=
    (Classical.choose_spec
      (SmoothEllipticBilinearForm.bounded_fderiv_a_on_compact
        (d := d) B k hΩ'_compact)).1
  have hMc_nn : 0 ≤ Mc :=
    (Classical.choose_spec
      (SmoothEllipticBilinearForm.bounded_c_on_compact (d := d) B hΩ'_compact)).1
  have hC1_nn : 0 ≤ C1 := by
    rw [hC1_def]
    refine mul_nonneg (mul_nonneg (mul_nonneg ?_ (sq_nonneg _)) (sq_nonneg _))
      (sq_nonneg _)
    exact (one_div_pos.mpr hε'_pos).le
  have hC2_nn : 0 ≤ C2 := by
    rw [hC2_def]
    refine mul_nonneg ?_ (sq_nonneg _)
    refine mul_nonneg (sq_nonneg _) ?_
    refine inv_nonneg.mpr (by linarith [hε'_pos])
  have hC3_nn : 0 ≤ C3 := by
    rw [hC3_def]
    refine mul_nonneg ?_ (sq_nonneg _)
    refine mul_nonneg ?_ hN
    exact mul_nonneg (by linarith) hM_nn
  have hCc_nn : 0 ≤ Cc := by
    rw [hCc_def]
    refine le_max_of_le_left ?_
    refine mul_nonneg ?_ (sq_nonneg _)
    exact mul_nonneg (by linarith) hε_effective_pos.le
  have hCf_nn : 0 ≤ Cf := by
    rw [hCf_def]
    refine le_max_of_le_left ?_
    refine mul_nonneg ?_ (sq_nonneg _)
    exact mul_nonneg (by linarith) hε_effective_pos.le
  set C : ℝ := max (C1 + C2 + C3 + Cc + Cf) (max Cc Cf) with hC_def
  have hC_nn : 0 ≤ C := by
    rw [hC_def]
    refine le_max_of_le_left ?_
    refine add_nonneg (add_nonneg (add_nonneg (add_nonneg hC1_nn hC2_nn) hC3_nn) hCc_nn) hCf_nn
  intro h hh hh_le
  set I : ℝ := ∫ x, (η x)^2 *
      ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
    ∂(volume : Measure E) with hI_def
  set G : ℝ := ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
    ∂(volume : Measure E) with hG_def
  set U : ℝ := ∫ x in Ω', (u x)^2 ∂(volume : Measure E) with hU_def
  set F : ℝ := ∫ x in Ω', (f x)^2 ∂(volume : Measure E) with hF_def
  have hI_nn : 0 ≤ I := by
    refine integral_nonneg ?_
    intro x
    refine mul_nonneg (sq_nonneg _) ?_
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hG_nn : 0 ≤ G := integral_nonneg
    (fun x => Finset.sum_nonneg (fun i _ => sq_nonneg _))
  have hU_nn : 0 ≤ U := integral_nonneg (fun x => sq_nonneg _)
  have hF_nn : 0 ≤ F := integral_nonneg (fun x => sq_nonneg _)
  have h_master := h_master_nonsmooth hh hh_le
  have hC1_h := hC1 hh hh_le
  have hC2_h := hC2 hh hh_le
  have hC3_h := hC3 hh hh_le
  have hCc_h := hCc hh hh_le
  have hCf_h := hCf hh hh_le
  have h_4ε_eq : 4 * ε_effective = B.lam / 2 := by
    rw [hε_effective_def]; ring
  have h_combine : B.lam * I ≤
      4 * ε_effective * I + (C1 + C2 + C3 + Cc + Cf) * G + Cc * U + Cf * F := by
    have h_sum_bound :
        |∑ i : Fin d, ∑ j : Fin d, ∫ x, 2 *
              DifferentialGeometry.Analysis.Sobolev.translate k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure E)| +
          |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : E => B.a y i j) x * (η x)^2 *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x
            ∂(volume : Measure E)| +
          |∑ i : Fin d, ∑ j : Fin d, ∫ x, 2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure E)| +
          |∫ x in Ω, f x *
              DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
                k h η u x| +
          |∫ x in Ω, B.c x * u x *
              DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
                k h η u x ∂(volume : Measure E)| ≤
        (ε_effective * I + C1 * G) + (ε_effective * I + C2 * G) + (C3 * G) +
          (ε_effective * I + Cf * (G + F)) + (ε_effective * I + Cc * (G + U)) := by
      have h1 : |- ∑ i : Fin d, ∑ j : Fin d, ∫ x, 2 *
              DifferentialGeometry.Analysis.Sobolev.translate k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure E)| ≤ ε_effective * I + C1 * G := hC1_h
      have h1' :
        |∑ i : Fin d, ∑ j : Fin d, ∫ x, 2 *
              DifferentialGeometry.Analysis.Sobolev.translate k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure E)| ≤ ε_effective * I + C1 * G := by
        rw [← abs_neg]; exact h1
      have h2 : |- ∑ i : Fin d, ∑ j : Fin d, ∫ x,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : E => B.a y i j) x * (η x)^2 *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x
            ∂(volume : Measure E)| ≤ ε_effective * I + C2 * G := hC2_h
      have h2' :
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : E => B.a y i j) x * (η x)^2 *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x
            ∂(volume : Measure E)| ≤ ε_effective * I + C2 * G := by
        rw [← abs_neg]; exact h2
      have h3 : |- ∑ i : Fin d, ∑ j : Fin d, ∫ x, 2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure E)| ≤ C3 * G := hC3_h
      have h3' :
        |∑ i : Fin d, ∑ j : Fin d, ∫ x, 2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure E)| ≤ C3 * G := by
        rw [← abs_neg]; exact h3
      linarith
    refine h_master.trans (h_sum_bound.trans ?_)
    have hCc_distrib : Cc * (G + U) = Cc * G + Cc * U := by ring
    have hCf_distrib : Cf * (G + F) = Cf * G + Cf * F := by ring
    linarith [hCc_distrib, hCf_distrib]
  rw [show (4 * ε_effective * I) = (B.lam / 2) * I from by rw [h_4ε_eq]] at h_combine
  have hC_grad_le : C1 + C2 + C3 + Cc + Cf ≤ C := le_max_left _ _
  have hC_Cc_le : Cc ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC_Cf_le : Cf ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have h_step1 : (C1 + C2 + C3 + Cc + Cf) * G ≤ C * G :=
    mul_le_mul_of_nonneg_right hC_grad_le hG_nn
  have h_step2 : Cc * U ≤ C * U :=
    mul_le_mul_of_nonneg_right hC_Cc_le hU_nn
  have h_step3 : Cf * F ≤ C * F :=
    mul_le_mul_of_nonneg_right hC_Cf_le hF_nn
  have h_C_dist : C * (G + U + F) = C * G + C * U + C * F := by ring
  have h_const_eq : nirenbergMasterYoungConstant (d := d) B N hΩ'_compact k = C :=
    rfl
  rw [h_const_eq]
  linarith


theorem nirenberg_master_inequality_absorbed_nonsmooth_quantitative
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u f : E → ℝ}
    (hu_l2 : MemLp u 2 (volume : Measure E))
    (hf_l2_local : ∀ {Ω' : Set E}, IsCompact (closure Ω') →
      MemLp f 2 (volume.restrict Ω'))
    {g : Fin d → E → ℝ}
    (hg_l2 : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_range : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 ≤ N) (h_fderiv_eta : ∀ x : E, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' : Set E} (hΩ' : IsOpen Ω') (hΩ'_closure : closure Ω' ⊆ Ω)
    (hΩ'_compact : IsCompact (closure Ω'))
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d)
    (h_FK_diffQuot_u_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x)^2
        ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E))
    (h_v_test_sq_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x, (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u x)^2 ∂(volume : Measure E) ≤
        8 * N^2 *
          ∫ x in tsupport η,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x)^2
            ∂(volume : Measure E) +
        2 * ∫ x, (η x)^2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x)^2
          ∂(volume : Measure E))
    (h_master_nonsmooth : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      B.lam * ∫ x, (η x)^2 *
          ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
        ∂(volume : Measure E) ≤
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.translate k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : E => B.a y i j) x * (η x)^2 *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure E)| +
        |∫ x in Ω, f x *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u x| +
        |∫ x in Ω, B.c x * u x *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u x ∂(volume : Measure E)|) :
    ∀ ⦃h : ℝ⦄, h ≠ 0 → |h| ≤ R₀ →
      (B.lam / 2) * ∫ x, (η x)^2 *
          ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
        ∂(volume : Measure E) ≤
        nirenbergMasterYoungConstant (d := d) B N hΩ'_compact k
          * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
              ∂(volume : Measure E) +
          ∫ x in Ω', (u x)^2 ∂(volume : Measure E) +
          ∫ x in Ω', (f x)^2 ∂(volume : Measure E)) := by
  classical
  have hC := nirenberg_master_inequality_after_young_nonsmooth_quantitative
    (d := d) B hu_l2 hf_l2_local hg_l2 hη hη_support hη_range hN
    h_fderiv_eta hΩ' hΩ'_closure hΩ'_compact hh_support_in_Ω' k
    h_FK_diffQuot_u_bound h_v_test_sq_bound
    h_master_nonsmooth
  intro h hh hh_le
  have h_main := hC hh hh_le
  set I : ℝ := ∫ x, (η x)^2 *
      ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
    ∂(volume : Measure E) with hI_def
  have h_lam_split : B.lam * I - (B.lam / 2) * I = (B.lam / 2) * I := by ring
  linarith [h_main]


theorem nirenberg_diffQuot_g_localL2_bound_quantitative
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u f : E → ℝ}
    (hu_l2 : MemLp u 2 (volume : Measure E))
    (hf_l2_local : ∀ {Ω' : Set E}, IsCompact (closure Ω') →
      MemLp f 2 (volume.restrict Ω'))
    {g : Fin d → E → ℝ}
    (hg_l2 : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_range : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 ≤ N) (h_fderiv_eta : ∀ x : E, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' Ω'' : Set E} (hΩ' : IsOpen Ω') (hΩ'_closure : closure Ω' ⊆ Ω)
    (hΩ'_compact : IsCompact (closure Ω'))
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (hη_one_on_Ω'' : ∀ x ∈ Ω'', η x = 1)
    (hΩ''_meas : MeasurableSet Ω'')
    (k : Fin d)
    (h_FK_diffQuot_u_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x)^2
        ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E))
    (h_v_test_sq_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x, (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u x)^2 ∂(volume : Measure E) ≤
        8 * N^2 *
          ∫ x in tsupport η,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x)^2
            ∂(volume : Measure E) +
        2 * ∫ x, (η x)^2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x)^2
          ∂(volume : Measure E))
    (h_master_nonsmooth : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      B.lam * ∫ x, (η x)^2 *
          ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
        ∂(volume : Measure E) ≤
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.translate k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : E => B.a y i j) x * (η x)^2 *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure E)| +
        |∫ x in Ω, f x *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u x| +
        |∫ x in Ω, B.c x * u x *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u x ∂(volume : Measure E)|) :
    ∀ ⦃h : ℝ⦄, h ≠ 0 → |h| ≤ R₀ →
      (B.lam / 2) * ∫ x in Ω'',
          ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
        ∂(volume : Measure E) ≤
        nirenbergMasterYoungConstant (d := d) B N hΩ'_compact k
          * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
              ∂(volume : Measure E) +
          ∫ x in Ω', (u x)^2 ∂(volume : Measure E) +
          ∫ x in Ω', (f x)^2 ∂(volume : Measure E)) := by
  classical
  have hC := nirenberg_master_inequality_absorbed_nonsmooth_quantitative
    (d := d) B hu_l2 hf_l2_local hg_l2 hη hη_support hη_range hN
    h_fderiv_eta hΩ' hΩ'_closure hΩ'_compact hh_support_in_Ω' k
    h_FK_diffQuot_u_bound h_v_test_sq_bound
    h_master_nonsmooth
  intro h hh hh_le
  have h_main := hC hh hh_le
  set sumSq : E → ℝ := fun x : E => ∑ i : Fin d,
    DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
    with hsumSq_def
  have h_sumSq_nn : ∀ x : E, 0 ≤ sumSq x := by
    intro x; exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have h_pointwise : ∀ x : E,
      Ω''.indicator sumSq x ≤ (η x)^2 * sumSq x := by
    intro x
    by_cases hx : x ∈ Ω''
    · rw [Set.indicator_of_mem hx]
      rw [hη_one_on_Ω'' x hx, one_pow, one_mul]
    · rw [Set.indicator_of_notMem hx]
      exact mul_nonneg (sq_nonneg _) (h_sumSq_nn x)
  have h_eta_sq_sumSq_int : Integrable (fun x : E => (η x)^2 * sumSq x)
      (volume : Measure E) := by
    have h_per_i : ∀ i : Fin d, Integrable (fun x : E =>
        (η x)^2 * (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2)
        (volume : Measure E) := by
      intro i
      have hint := integrable_const_eta_sq_diffQuot_g_sq (d := d) hg_l2 hη hη_support
        i k h 1
      have h_eq : (fun x : E => (η x)^2 *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2) =
          (fun x : E => 1 * (η x)^2 *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2) := by
        funext x; ring
      rw [h_eq]
      exact hint
    have h_sum_int := integrable_finsetSum (Finset.univ : Finset (Fin d))
      (fun i _ => h_per_i i)
    have h_eq : (fun x : E => (η x)^2 * sumSq x) =
        (fun x : E => ∑ i : Fin d,
          (η x)^2 * (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2) := by
      funext x
      simp only [hsumSq_def, Finset.mul_sum]
    rw [h_eq]
    exact h_sum_int
  have h_indicator_int : Integrable (fun x : E => Ω''.indicator sumSq x)
      (volume : Measure E) := by
    refine h_eta_sq_sumSq_int.mono' ?_ ?_
    · refine AEStronglyMeasurable.indicator ?_ hΩ''_meas
      have h_per_i_aesm : ∀ i : Fin d, AEStronglyMeasurable
          (fun x : E => (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2)
          (volume : Measure E) := by
        intro i
        exact (aestronglyMeasurable_diffQuot (d := d) k h
          (hg_l2 i).aestronglyMeasurable).pow 2
      have h_sum_aesm : AEStronglyMeasurable
          (fun x : E => ∑ i : Fin d,
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2)
          (volume : Measure E) := by
        have h_aux := Finset.aestronglyMeasurable_sum
          (Finset.univ : Finset (Fin d)) (fun i _ => h_per_i_aesm i)
        have h_eq : (∑ i ∈ (Finset.univ : Finset (Fin d)),
              fun x : E => (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2) =
            (fun x : E => ∑ i : Fin d,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2) := by
          funext x
          rw [Finset.sum_apply]
        rw [h_eq] at h_aux
        exact h_aux
      exact h_sum_aesm
    · refine Filter.Eventually.of_forall ?_
      intro x
      rw [Real.norm_eq_abs]
      have h_indicator_nn : 0 ≤ Ω''.indicator sumSq x :=
        Set.indicator_nonneg (fun y _ => h_sumSq_nn y) x
      rw [abs_of_nonneg h_indicator_nn]
      exact h_pointwise x
  have h_int_le : ∫ x, Ω''.indicator sumSq x ∂(volume : Measure E) ≤
      ∫ x, (η x)^2 * sumSq x ∂(volume : Measure E) :=
    integral_mono h_indicator_int h_eta_sq_sumSq_int h_pointwise
  have h_indicator_eq : ∫ x, Ω''.indicator sumSq x ∂(volume : Measure E) =
      ∫ x in Ω'', sumSq x ∂(volume : Measure E) :=
    MeasureTheory.integral_indicator hΩ''_meas
  rw [h_indicator_eq] at h_int_le
  have h_lam_half_nn : 0 ≤ B.lam / 2 := by linarith [B.ellipticity_pos]
  have h_step1 : (B.lam / 2) * ∫ x in Ω'', sumSq x ∂(volume : Measure E) ≤
      (B.lam / 2) * ∫ x, (η x)^2 * sumSq x ∂(volume : Measure E) :=
    mul_le_mul_of_nonneg_left h_int_le h_lam_half_nn
  exact h_step1.trans h_main


theorem nirenberg_master_inequality_after_young_nonsmooth
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u f : E → ℝ}
    (hu_l2 : MemLp u 2 (volume : Measure E))
    (hf_l2_local : ∀ {Ω' : Set E}, IsCompact (closure Ω') →
      MemLp f 2 (volume.restrict Ω'))
    {g : Fin d → E → ℝ}
    (hg_l2 : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_range : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 ≤ N) (h_fderiv_eta : ∀ x : E, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' : Set E} (hΩ' : IsOpen Ω') (hΩ'_closure : closure Ω' ⊆ Ω)
    (hΩ'_compact : IsCompact (closure Ω'))
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d)
    (h_FK_diffQuot_u_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x)^2
        ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E))
    (h_v_test_sq_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x, (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u x)^2 ∂(volume : Measure E) ≤
        8 * N^2 *
          ∫ x in tsupport η,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x)^2
            ∂(volume : Measure E) +
        2 * ∫ x, (η x)^2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x)^2
          ∂(volume : Measure E))
    (h_master_nonsmooth : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      B.lam * ∫ x, (η x)^2 *
          ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
        ∂(volume : Measure E) ≤
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.translate k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : E => B.a y i j) x * (η x)^2 *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure E)| +
        |∫ x in Ω, f x *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u x| +
        |∫ x in Ω, B.c x * u x *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u x ∂(volume : Measure E)|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      B.lam * ∫ x, (η x)^2 *
          ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
        ∂(volume : Measure E) ≤
        (B.lam / 2) * ∫ x, (η x)^2 *
            ∑ i : Fin d,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
          ∂(volume : Measure E) +
        C * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
              ∂(volume : Measure E) +
          ∫ x in Ω', (u x)^2 ∂(volume : Measure E) +
          ∫ x in Ω', (f x)^2 ∂(volume : Measure E)) := by
  refine ⟨nirenbergMasterYoungConstant (d := d) B N hΩ'_compact k,
    nirenbergMasterYoungConstant_nonneg (d := d) B hN hΩ'_compact k, ?_⟩
  intro h hh hh_le
  exact nirenberg_master_inequality_after_young_nonsmooth_quantitative
    (d := d) B hu_l2 hf_l2_local hg_l2 hη hη_support hη_range hN
    h_fderiv_eta hΩ' hΩ'_closure hΩ'_compact hh_support_in_Ω' k
    h_FK_diffQuot_u_bound h_v_test_sq_bound h_master_nonsmooth hh hh_le


theorem nirenberg_master_inequality_absorbed_nonsmooth
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u f : E → ℝ}
    (hu_l2 : MemLp u 2 (volume : Measure E))
    (hf_l2_local : ∀ {Ω' : Set E}, IsCompact (closure Ω') →
      MemLp f 2 (volume.restrict Ω'))
    {g : Fin d → E → ℝ}
    (hg_l2 : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_range : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 ≤ N) (h_fderiv_eta : ∀ x : E, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' : Set E} (hΩ' : IsOpen Ω') (hΩ'_closure : closure Ω' ⊆ Ω)
    (hΩ'_compact : IsCompact (closure Ω'))
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d)
    (h_FK_diffQuot_u_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x)^2
        ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E))
    (h_v_test_sq_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x, (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u x)^2 ∂(volume : Measure E) ≤
        8 * N^2 *
          ∫ x in tsupport η,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x)^2
            ∂(volume : Measure E) +
        2 * ∫ x, (η x)^2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x)^2
          ∂(volume : Measure E))
    (h_master_nonsmooth : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      B.lam * ∫ x, (η x)^2 *
          ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
        ∂(volume : Measure E) ≤
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.translate k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : E => B.a y i j) x * (η x)^2 *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure E)| +
        |∫ x in Ω, f x *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u x| +
        |∫ x in Ω, B.c x * u x *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u x ∂(volume : Measure E)|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      (B.lam / 2) * ∫ x, (η x)^2 *
          ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
        ∂(volume : Measure E) ≤
        C * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
              ∂(volume : Measure E) +
          ∫ x in Ω', (u x)^2 ∂(volume : Measure E) +
          ∫ x in Ω', (f x)^2 ∂(volume : Measure E)) := by
  refine ⟨nirenbergMasterYoungConstant (d := d) B N hΩ'_compact k,
    nirenbergMasterYoungConstant_nonneg (d := d) B hN hΩ'_compact k, ?_⟩
  intro h hh hh_le
  exact nirenberg_master_inequality_absorbed_nonsmooth_quantitative
    (d := d) B hu_l2 hf_l2_local hg_l2 hη hη_support hη_range hN
    h_fderiv_eta hΩ' hΩ'_closure hΩ'_compact hh_support_in_Ω' k
    h_FK_diffQuot_u_bound h_v_test_sq_bound h_master_nonsmooth hh hh_le


theorem nirenberg_diffQuot_g_localL2_bound
    {Ω : Set E} (B : SmoothEllipticBilinearForm d Ω)
    {u f : E → ℝ}
    (hu_l2 : MemLp u 2 (volume : Measure E))
    (hf_l2_local : ∀ {Ω' : Set E}, IsCompact (closure Ω') →
      MemLp f 2 (volume.restrict Ω'))
    {g : Fin d → E → ℝ}
    (hg_l2 : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_range : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 ≤ N) (h_fderiv_eta : ∀ x : E, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' Ω'' : Set E} (hΩ' : IsOpen Ω') (hΩ'_closure : closure Ω' ⊆ Ω)
    (hΩ'_compact : IsCompact (closure Ω'))
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (hη_one_on_Ω'' : ∀ x ∈ Ω'', η x = 1)
    (hΩ''_meas : MeasurableSet Ω'')
    (k : Fin d)
    (h_FK_diffQuot_u_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x)^2
        ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E))
    (h_v_test_sq_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x, (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u x)^2 ∂(volume : Measure E) ≤
        8 * N^2 *
          ∫ x in tsupport η,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x)^2
            ∂(volume : Measure E) +
        2 * ∫ x, (η x)^2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x)^2
          ∂(volume : Measure E))
    (h_master_nonsmooth : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      B.lam * ∫ x, (η x)^2 *
          ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
        ∂(volume : Measure E) ≤
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.translate k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : E => B.a y i j) x * (η x)^2 *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x
            ∂(volume : Measure E)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : E => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure E)| +
        |∫ x in Ω, f x *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u x| +
        |∫ x in Ω, B.c x * u x *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u x ∂(volume : Measure E)|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      (B.lam / 2) * ∫ x in Ω'',
          ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
        ∂(volume : Measure E) ≤
        C * (∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2
              ∂(volume : Measure E) +
          ∫ x in Ω', (u x)^2 ∂(volume : Measure E) +
          ∫ x in Ω', (f x)^2 ∂(volume : Measure E)) := by
  refine ⟨nirenbergMasterYoungConstant (d := d) B N hΩ'_compact k,
    nirenbergMasterYoungConstant_nonneg (d := d) B hN hΩ'_compact k, ?_⟩
  intro h hh hh_le
  exact nirenberg_diffQuot_g_localL2_bound_quantitative
    (d := d) B hu_l2 hf_l2_local hg_l2 hη hη_support hη_range hN
    h_fderiv_eta hΩ' hΩ'_closure hΩ'_compact hh_support_in_Ω'
    hη_one_on_Ω'' hΩ''_meas k
    h_FK_diffQuot_u_bound h_v_test_sq_bound h_master_nonsmooth hh hh_le

end DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBoundsNonSmooth
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Nirenberg/MasterInequality/MasterInequalityNonSmooth.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Nirenberg/SubstitutionIdentity/SubstitutionNonSmooth.lean ======
section


noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBounds
open DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBoundsNonSmooth
open DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction
open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace
  RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Sobolev.NirenbergSubstitutionNonSmooth

variable {d : ℕ} [NeZero d]

local notation "EuclN" => EuclideanSpace ℝ (Fin d)

private lemma shiftedEllipticity_pointwise
    {Ω : Set EuclN} (B : SmoothEllipticBilinearForm d Ω)
    (V : Fin d → ℝ) (k : Fin d) (h : ℝ) {x : EuclN}
    (hx_translate : x + h • EuclideanSpace.single k 1 ∈ Ω) :
    B.lam * ∑ i : Fin d, (V i)^2 ≤
      ∑ i : Fin d, ∑ j : Fin d,
        B.a (x + h • EuclideanSpace.single k 1) i j * V i * V j := by
  classical
  set y : EuclN := x + h • EuclideanSpace.single k 1 with hy_def
  set ξ : EuclN := WithLp.toLp 2 V with hξ_def
  have hξ_ofLp : ξ.ofLp = V := by
    change (WithLp.toLp 2 V : EuclN).ofLp = V
    rfl
  have hξ_norm_sq : ‖ξ‖ ^ 2 = ∑ i : Fin d, (V i)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl ?_
    intro i _
    change ‖(WithLp.toLp 2 V : EuclN) i‖ ^ 2 = _
    have : (WithLp.toLp 2 V : EuclN) i = V i := by rfl
    rw [this, Real.norm_eq_abs, sq_abs]
  have hcoer : B.lam * ‖ξ‖ ^ 2 ≤ ⟪ξ, DeGiorgi.matMulE (B.a y) ξ⟫_ℝ :=
    B.coercive y hx_translate ξ
  have h_inner :
      ⟪ξ, DeGiorgi.matMulE (B.a y) ξ⟫_ℝ =
        ∑ i : Fin d, ∑ j : Fin d, B.a y i j * V i * V j := by
    have hmat_ofLp : (DeGiorgi.matMulE (B.a y) ξ).ofLp = (B.a y).mulVec V := by
      rw [DeGiorgi.matMulE_ofLp, hξ_ofLp]
    change (DeGiorgi.matMulE (B.a y) ξ).ofLp ⬝ᵥ star ξ.ofLp = _
    rw [hmat_ofLp, hξ_ofLp]
    have hstarV : (star V : Fin d → ℝ) = V := by funext i; simp
    rw [hstarV]
    change ∑ i : Fin d, (B.a y).mulVec V i * V i = _
    refine Finset.sum_congr rfl ?_
    intro i _
    change (∑ j : Fin d, B.a y i j * V j) * V i = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  rw [h_inner] at hcoer
  rw [← hξ_norm_sq]
  exact hcoer

theorem principal_term_ge_lambda_norm_sq_nonsmooth
    {Ω : Set EuclN} (B : SmoothEllipticBilinearForm d Ω)
    {g : Fin d → EuclN → ℝ}
    (hg_l2 : ∀ i, MemLp (g i) 2 (volume : Measure EuclN))
    {η : EuclN → ℝ} (hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_support : HasCompactSupport η)
    {Ω' : Set EuclN}
    (hΩ'_in_Ω : closure Ω' ⊆ Ω)
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d) {h : ℝ} (hh_le : |h| ≤ R₀) :
    B.lam *
      ∫ x, (η x)^2 *
        ∑ i : Fin d, (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2
        ∂(volume : Measure EuclN)
    ≤ ∫ x, ∑ i : Fin d, ∑ j : Fin d,
        (DifferentialGeometry.Analysis.Sobolev.translate k h
          (fun y : EuclN => B.a y i j)) x *
        (η x)^2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x
      ∂(volume : Measure EuclN) := by
  classical
  have h_thick_in_Ω : Metric.cthickening |h| (tsupport η) ⊆ Ω :=
    (hh_support_in_Ω' hh_le).trans (subset_closure.trans hΩ'_in_Ω)
  have h_pointwise : ∀ x : EuclN,
      B.lam * ((η x)^2 *
          ∑ i : Fin d, (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2) ≤
        ∑ i : Fin d, ∑ j : Fin d,
          (DifferentialGeometry.Analysis.Sobolev.translate k h
            (fun y : EuclN => B.a y i j)) x *
          (η x)^2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x := by
    intro x
    by_cases hx : x ∈ tsupport η
    · have hx_translate : x + h • EuclideanSpace.single k 1 ∈ Ω := by
        apply h_thick_in_Ω
        refine Metric.mem_cthickening_of_dist_le _ x |h| (tsupport η) hx ?_
        have hsing_norm :
            ‖(EuclideanSpace.single k (1 : ℝ) : EuclN)‖ = 1 := by simp
        have hdist_eq :
            dist (x + h • EuclideanSpace.single k 1) x = |h| := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hsing_norm, mul_one,
            Real.norm_eq_abs]
        rw [hdist_eq]
      set V : Fin d → ℝ := fun i =>
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x with hV_def
      have h_ellip := shiftedEllipticity_pointwise (d := d) B V k h hx_translate
      have h_eta_nn : 0 ≤ (η x)^2 := sq_nonneg _
      have h_mul := mul_le_mul_of_nonneg_left h_ellip h_eta_nn
      have h_translate_eq : ∀ i j : Fin d,
          DifferentialGeometry.Analysis.Sobolev.translate k h
            (fun y : EuclN => B.a y i j) x =
          B.a (x + h • EuclideanSpace.single k 1) i j := by
        intro i j; rfl
      have h_lhs_eq :
          B.lam * ((η x)^2 * ∑ i : Fin d, (V i)^2) =
            (η x)^2 * (B.lam * ∑ i : Fin d, (V i)^2) := by ring
      rw [h_lhs_eq]
      refine h_mul.trans ?_
      apply le_of_eq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [h_translate_eq i j]
      ring
    · have hη_zero : η x = 0 := image_eq_zero_of_notMem_tsupport hx
      have h_lhs : B.lam * ((η x)^2 *
          ∑ i : Fin d, (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2) = 0 := by
        rw [hη_zero]; ring
      rw [h_lhs]
      have h_rhs_eq : ∑ i : Fin d, ∑ j : Fin d,
          (DifferentialGeometry.Analysis.Sobolev.translate k h
            (fun y : EuclN => B.a y i j)) x *
          (η x)^2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i _
        refine Finset.sum_eq_zero ?_
        intro j _
        rw [hη_zero]; ring
      rw [h_rhs_eq]
  have h_lhs_factor :
      B.lam *
        ∫ x, (η x)^2 *
          ∑ i : Fin d, (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2
        ∂(volume : Measure EuclN) =
      ∫ x, B.lam * ((η x)^2 *
          ∑ i : Fin d, (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2)
        ∂(volume : Measure EuclN) := by
    rw [integral_const_mul]
  rw [h_lhs_factor]
  have hη_smooth_top : ContDiff ℝ (⊤ : ℕ∞) η := hη_smooth
  have h_lhs_int : Integrable (fun x : EuclN => B.lam * ((η x)^2 *
      ∑ i : Fin d, (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2))
      (volume : Measure EuclN) := by
    have h_per_i : ∀ i : Fin d, Integrable (fun x : EuclN =>
        (η x)^2 * (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2)
        (volume : Measure EuclN) := by
      intro i
      have hint := integrable_const_eta_sq_diffQuot_g_sq (d := d) hg_l2 hη_smooth_top
        hη_support i k h 1
      have h_eq : (fun x : EuclN => (η x)^2 *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2) =
          (fun x : EuclN => 1 * (η x)^2 *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2) := by
        funext x; ring
      rw [h_eq]
      exact hint
    have h_sum_int := integrable_finsetSum (Finset.univ : Finset (Fin d))
      (fun i _ => h_per_i i)
    have h_eq_outer : (fun x : EuclN => B.lam * ((η x)^2 *
        ∑ i : Fin d, (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2)) =
        (fun x : EuclN => B.lam * ∑ i : Fin d,
          (η x)^2 * (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2) := by
      funext x
      rw [Finset.mul_sum]
    rw [h_eq_outer]
    exact h_sum_int.const_mul B.lam
  have h_rhs_per_ij_int : ∀ i j : Fin d, Integrable (fun x : EuclN =>
      (DifferentialGeometry.Analysis.Sobolev.translate k h
        (fun y : EuclN => B.a y i j)) x *
      (η x)^2 *
      DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
      DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x)
      (volume : Measure EuclN) := by
    intro i j
    classical
    have hη_sq_cont : Continuous (fun x : EuclN => η x ^ 2) := hη_smooth.continuous.pow 2
    have hη_sq_support : HasCompactSupport (fun x : EuclN => η x ^ 2) := by
      have heq : (fun y : EuclN => η y ^ 2) = (fun y : EuclN => η y * η y) := by
        funext y; ring
      rw [heq]; exact hη_support.mul_right
    obtain ⟨Mη2, _, hMη2⟩ :=
      exists_bound_of_continuous_compactSupport hη_sq_cont hη_sq_support
    have h_translate_a_cont : Continuous
        (DifferentialGeometry.Analysis.Sobolev.translate k h
          (fun y : EuclN => B.a y i j)) := by
      unfold DifferentialGeometry.Analysis.Sobolev.translate
      exact (B.continuous_a i j).comp (continuous_id.add continuous_const)
    have h_prod_cont : Continuous
        (fun x : EuclN => (η x)^2 *
          (DifferentialGeometry.Analysis.Sobolev.translate k h
            (fun y : EuclN => B.a y i j)) x) :=
      hη_sq_cont.mul h_translate_a_cont
    have h_prod_support : HasCompactSupport
        (fun x : EuclN => (η x)^2 *
          (DifferentialGeometry.Analysis.Sobolev.translate k h
            (fun y : EuclN => B.a y i j)) x) :=
      hη_sq_support.mul_right
    obtain ⟨Mprod, hMprod_nn, hMprod⟩ :=
      exists_bound_of_continuous_compactSupport h_prod_cont h_prod_support
    have h_dq_g_l2 : ∀ i', MemLp
        (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i')) 2
        (volume : Measure EuclN) :=
      fun i' => memLp_diffQuot_two k h (hg_l2 i')
    have h_dq_g_sq_int : ∀ i', Integrable (fun x : EuclN =>
        (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i') x)^2)
        (volume : Measure EuclN) := by
      intro i'
      have h_dq_norm_sq_int : Integrable (fun x : EuclN =>
          ‖DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i') x‖ ^ (2 : ℕ))
          (volume : Measure EuclN) := by
        have hh := (h_dq_g_l2 i').integrable_norm_rpow
          (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
        have h_pow_eq : (2 : ℝ≥0∞).toReal = 2 := by show ENNReal.toReal 2 = 2; rfl
        rw [h_pow_eq] at hh
        have heq : (fun x : EuclN =>
            ‖DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i') x‖ ^ (2 : ℝ)) =
            (fun x : EuclN =>
            ‖DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i') x‖ ^ (2 : ℕ)) := by
          funext x
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_cast, Real.rpow_natCast]
        rw [heq] at hh
        exact hh
      have heq2 : (fun x : EuclN =>
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i') x)^2) =
          (fun x : EuclN =>
          ‖DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i') x‖ ^ (2 : ℕ)) := by
        funext x
        rw [Real.norm_eq_abs, sq_abs]
      rw [heq2]
      exact h_dq_norm_sq_int
    have h_upper_int : Integrable (fun x : EuclN => (Mprod / 2) *
        ((DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2 +
         (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x)^2))
        (volume : Measure EuclN) :=
      ((h_dq_g_sq_int i).add (h_dq_g_sq_int j)).const_mul (Mprod / 2)
    have h_lhs_aesm : AEStronglyMeasurable
        (fun x : EuclN =>
          (DifferentialGeometry.Analysis.Sobolev.translate k h
            (fun y : EuclN => B.a y i j)) x *
          (η x)^2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x)
        (volume : Measure EuclN) := by
      have h_ta_aesm : AEStronglyMeasurable
          (DifferentialGeometry.Analysis.Sobolev.translate k h
            (fun y : EuclN => B.a y i j))
          (volume : Measure EuclN) := h_translate_a_cont.aestronglyMeasurable
      have h_eta_aesm : AEStronglyMeasurable (fun x : EuclN => (η x)^2)
          (volume : Measure EuclN) := hη_sq_cont.aestronglyMeasurable
      have h_dq_aesm_i : AEStronglyMeasurable
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i))
          (volume : Measure EuclN) :=
        aestronglyMeasurable_diffQuot (d := d) k h (hg_l2 i).aestronglyMeasurable
      have h_dq_aesm_j : AEStronglyMeasurable
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j))
          (volume : Measure EuclN) :=
        aestronglyMeasurable_diffQuot (d := d) k h (hg_l2 j).aestronglyMeasurable
      exact ((h_ta_aesm.mul h_eta_aesm).mul h_dq_aesm_i).mul h_dq_aesm_j
    refine h_upper_int.mono' h_lhs_aesm ?_
    refine Filter.Eventually.of_forall ?_
    intro x
    set X : ℝ := DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x with hX_def
    set Y : ℝ := DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x with hY_def
    set τaη2 : ℝ := (DifferentialGeometry.Analysis.Sobolev.translate k h
        (fun y : EuclN => B.a y i j)) x * (η x)^2 with hτaη2_def
    have h_τaη2_eq_swap : (DifferentialGeometry.Analysis.Sobolev.translate k h
        (fun y : EuclN => B.a y i j)) x * (η x)^2 =
        (η x)^2 * (DifferentialGeometry.Analysis.Sobolev.translate k h
          (fun y : EuclN => B.a y i j)) x := by ring
    have h_τaη2_bound : |τaη2| ≤ Mprod := by
      rw [hτaη2_def]
      have hb := hMprod x
      have h_swap_eq :
          (DifferentialGeometry.Analysis.Sobolev.translate k h
            (fun y : EuclN => B.a y i j)) x * (η x) ^ 2 =
          (η x) ^ 2 * (DifferentialGeometry.Analysis.Sobolev.translate k h
            (fun y : EuclN => B.a y i j)) x := by ring
      rw [h_swap_eq]
      exact hb
    have h_lhs_eq : (DifferentialGeometry.Analysis.Sobolev.translate k h
        (fun y : EuclN => B.a y i j)) x * (η x)^2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x =
        τaη2 * X * Y := by
      change (DifferentialGeometry.Analysis.Sobolev.translate k h
        (fun y : EuclN => B.a y i j)) x * (η x)^2 * X * Y =
        (DifferentialGeometry.Analysis.Sobolev.translate k h
        (fun y : EuclN => B.a y i j)) x * (η x)^2 * X * Y
      rfl
    rw [h_lhs_eq]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h_iX_nn : 0 ≤ |X| := abs_nonneg _
    have h_iY_nn : 0 ≤ |Y| := abs_nonneg _
    have h_step1 : |τaη2| * |X| ≤ Mprod * |X| :=
      mul_le_mul_of_nonneg_right h_τaη2_bound h_iX_nn
    have h_step2 : |τaη2| * |X| * |Y| ≤ Mprod * |X| * |Y| :=
      mul_le_mul_of_nonneg_right h_step1 h_iY_nn
    have h_amgm : 2 * |X| * |Y| ≤ X^2 + Y^2 := by
      have h := two_mul_le_add_sq |X| |Y|
      rw [sq_abs, sq_abs] at h
      exact h
    have h_amgm_half : |X| * |Y| ≤ (1/2) * (X^2 + Y^2) := by linarith
    have h_step3 : Mprod * |X| * |Y| ≤ Mprod * ((1/2) * (X^2 + Y^2)) := by
      have h_swap : Mprod * |X| * |Y| = Mprod * (|X| * |Y|) := by ring
      rw [h_swap]
      exact mul_le_mul_of_nonneg_left h_amgm_half hMprod_nn
    have h_final : Mprod * ((1/2) * (X^2 + Y^2)) = (Mprod / 2) * (X^2 + Y^2) := by ring
    rw [← h_final]
    exact h_step2.trans h_step3
  have h_rhs_int : Integrable (fun x : EuclN => ∑ i : Fin d, ∑ j : Fin d,
      (DifferentialGeometry.Analysis.Sobolev.translate k h
        (fun y : EuclN => B.a y i j)) x *
      (η x)^2 *
      DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
      DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x)
      (volume : Measure EuclN) := by
    have h_inner : ∀ i : Fin d, Integrable (fun x : EuclN =>
        ∑ j : Fin d,
        (DifferentialGeometry.Analysis.Sobolev.translate k h
          (fun y : EuclN => B.a y i j)) x *
        (η x)^2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x)
        (volume : Measure EuclN) :=
      fun i => integrable_finsetSum _ (fun j _ => h_rhs_per_ij_int i j)
    exact integrable_finsetSum _ (fun i _ => h_inner i)
  exact integral_mono h_lhs_int h_rhs_int h_pointwise


theorem nirenberg_master_inequality_nonsmooth
    {Ω : Set EuclN} (B : SmoothEllipticBilinearForm d Ω)
    {u f : EuclN → ℝ}
    (hu_l2 : MemLp u 2 (volume : Measure EuclN))
    (hf_l2_local : ∀ {Ω' : Set EuclN}, IsCompact (closure Ω') →
      MemLp f 2 (volume.restrict Ω'))
    {g : Fin d → EuclN → ℝ}
    (hg_l2 : ∀ i, MemLp (g i) 2 (volume : Measure EuclN))
    {η : EuclN → ℝ} (hη : ContDiff ℝ ⊤ η) (hη_support : HasCompactSupport η)
    (hη_range : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 ≤ N) (h_fderiv_eta : ∀ x : EuclN, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' : Set EuclN} (hΩ' : IsOpen Ω') (hΩ'_compact : IsCompact (closure Ω'))
    (hΩ'_closure : closure Ω' ⊆ Ω)
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d)
    (h_FK_diffQuot_u_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x)^2
        ∂(volume : Measure EuclN) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure EuclN))
    (h_v_test_sq_bound : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x, (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u x)^2 ∂(volume : Measure EuclN) ≤
        8 * N^2 *
          ∫ x in tsupport η,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x)^2
            ∂(volume : Measure EuclN) +
        2 * ∫ x, (η x)^2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g k) x)^2
          ∂(volume : Measure EuclN))
    (h_substitution_identity : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω →
      ∫ x, (∑ i : Fin d, ∑ j : Fin d,
          (DifferentialGeometry.Analysis.Sobolev.translate k h
            (fun y : EuclN => B.a y i j)) x *
          (η x)^2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x)
        ∂(volume : Measure EuclN)
      + ∑ i : Fin d, ∑ j : Fin d, ∫ x, 2 *
          (DifferentialGeometry.Analysis.Sobolev.translate k h
            (fun y : EuclN => B.a y i j)) x *
          (η x) * ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
        ∂(volume : Measure EuclN)
      + ∑ i : Fin d, ∑ j : Fin d, ∫ x,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h
            (fun y : EuclN => B.a y i j)) x *
          (η x)^2 * (g i x) *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x
        ∂(volume : Measure EuclN)
      + ∑ i : Fin d, ∑ j : Fin d, ∫ x, 2 *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h
            (fun y : EuclN => B.a y i j)) x *
          (η x) * ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          (g i x) *
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
        ∂(volume : Measure EuclN)
      + ∫ x, B.c x * u x *
          (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u) x
        ∂(volume : Measure EuclN)
      = ∫ x, f x *
          (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u) x
        ∂(volume : Measure EuclN)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      B.lam * ∫ x, (η x)^2 * ∑ i : Fin d,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2
          ∂(volume : Measure EuclN)
      ≤ B.lam / 2 * ∫ x, (η x)^2 * ∑ i : Fin d,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x)^2
          ∂(volume : Measure EuclN)
      + C * (∫ x in Ω', ∑ i : Fin d, (g i x)^2 ∂(volume : Measure EuclN)
            + ∫ x in Ω', (u x)^2 ∂(volume : Measure EuclN)
            + ∫ x in Ω', (f x)^2 ∂(volume : Measure EuclN)) := by
  classical
  have hη_top : ContDiff ℝ (⊤ : ℕ∞) η := hη.of_le (by exact_mod_cast le_top)
  have h_master_nonsmooth : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      B.lam * ∫ x, (η x)^2 *
          ∑ i : Fin d,
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
        ∂(volume : Measure EuclN) ≤
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.translate k h
                (fun y : EuclN => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure EuclN)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : EuclN => B.a y i j) x * (η x)^2 *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x
            ∂(volume : Measure EuclN)| +
        |∑ i : Fin d, ∑ j : Fin d, ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : EuclN => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              ((g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
            ∂(volume : Measure EuclN)| +
        |∫ x in Ω, f x *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u x| +
        |∫ x in Ω, B.c x * u x *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u x ∂(volume : Measure EuclN)| := by
    intro h hh hh_le
    have h_thick : Metric.cthickening |h| (tsupport η) ⊆ Ω :=
      (hh_support_in_Ω' hh_le).trans (subset_closure.trans hΩ'_closure)
    have h_sub := h_substitution_identity hh hh_le h_thick
    have h_principal := principal_term_ge_lambda_norm_sq_nonsmooth (d := d)
      B hg_l2 hη_top hη_support hΩ'_closure hh_support_in_Ω' k hh_le
    set I : ℝ := ∫ x, (η x)^2 *
        ∑ i : Fin d, DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
        ∂(volume : Measure EuclN) with hI_def
    set P : ℝ := ∫ x, (∑ i : Fin d, ∑ j : Fin d,
        (DifferentialGeometry.Analysis.Sobolev.translate k h
          (fun y : EuclN => B.a y i j)) x *
        (η x)^2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x)
      ∂(volume : Measure EuclN) with hP_def
    set C1 : ℝ := ∑ i : Fin d, ∑ j : Fin d, ∫ x, 2 *
        (DifferentialGeometry.Analysis.Sobolev.translate k h
          (fun y : EuclN => B.a y i j)) x *
        (η x) * ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
      ∂(volume : Measure EuclN) with hC1_def
    set C2 : ℝ := ∑ i : Fin d, ∑ j : Fin d, ∫ x,
        (DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : EuclN => B.a y i j)) x *
        (η x)^2 * (g i x) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g j) x
      ∂(volume : Measure EuclN) with hC2_def
    set C3 : ℝ := ∑ i : Fin d, ∑ j : Fin d, ∫ x, 2 *
        (DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun y : EuclN => B.a y i j)) x *
        (η x) * ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        (g i x) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h u x
      ∂(volume : Measure EuclN) with hC3_def
    set Q : ℝ := ∫ x, B.c x * u x *
        (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
          k h η u) x
      ∂(volume : Measure EuclN) with hQ_def
    set R : ℝ := ∫ x, f x *
        (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
          k h η u) x
      ∂(volume : Measure EuclN) with hR_def
    have h_sub_eq : P + C1 + C2 + C3 + Q = R := h_sub
    have h_principal_le : B.lam * I ≤ P := h_principal
    have hP_alt : P = R - C1 - C2 - C3 - Q := by linarith
    rw [hP_alt] at h_principal_le
    have h_v_support : tsupport
        (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
          k h η u) ⊆ Ω :=
      ((tsupport_nirenbergTestFunction_subset
        (d := d) η u k h)).trans h_thick
    have h_Q_to_Ω :
        ∫ x, B.c x * u x *
          (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u) x ∂(volume : Measure EuclN) =
          ∫ x in Ω, B.c x * u x *
            (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u) x ∂(volume : Measure EuclN) := by
      have h_zero_compl : ∀ x ∉ Ω,
          B.c x * u x *
            (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u) x = 0 := by
        intro x hx
        have hx_not :
            x ∉ tsupport
              (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
                k h η u) := fun hin => hx (h_v_support hin)
        have h_zero :
          (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u) x = 0 := image_eq_zero_of_notMem_tsupport hx_not
        rw [h_zero]; ring
      have h_eq_int :
          ∫ x in Ω, B.c x * u x *
              (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
                k h η u) x ∂(volume : Measure EuclN) =
            ∫ x, B.c x * u x *
              (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
                k h η u) x ∂(volume : Measure EuclN) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (μ := (volume : Measure EuclN)) (s := Ω)
          (f := fun x => B.c x * u x *
            (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u) x) h_zero_compl
      exact h_eq_int.symm
    have h_R_to_Ω :
        ∫ x, f x *
          (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u) x ∂(volume : Measure EuclN) =
          ∫ x in Ω, f x *
            (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u) x ∂(volume : Measure EuclN) := by
      have h_zero_compl : ∀ x ∉ Ω,
          f x *
            (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u) x = 0 := by
        intro x hx
        have hx_not :
            x ∉ tsupport
              (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
                k h η u) := fun hin => hx (h_v_support hin)
        have h_zero :
          (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u) x = 0 := image_eq_zero_of_notMem_tsupport hx_not
        rw [h_zero]; ring
      have h_eq_int :
          ∫ x in Ω, f x *
              (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
                k h η u) x ∂(volume : Measure EuclN) =
            ∫ x, f x *
              (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
                k h η u) x ∂(volume : Measure EuclN) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (μ := (volume : Measure EuclN)) (s := Ω)
          (f := fun x => f x *
            (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u) x) h_zero_compl
      exact h_eq_int.symm
    have h_triangle : R - C1 - C2 - C3 - Q ≤ |R| + |C1| + |C2| + |C3| + |Q| := by
      have h1 : R ≤ |R| := le_abs_self R
      have h2 : -C1 ≤ |C1| := by
        have h := neg_abs_le C1
        linarith [abs_nonneg C1]
      have h3 : -C2 ≤ |C2| := by
        have h := neg_abs_le C2
        linarith [abs_nonneg C2]
      have h4 : -C3 ≤ |C3| := by
        have h := neg_abs_le C3
        linarith [abs_nonneg C3]
      have h5 : -Q ≤ |Q| := by
        have h := neg_abs_le Q
        linarith [abs_nonneg Q]
      linarith
    have h_Q_abs_eq : |Q| = |∫ x in Ω, B.c x * u x *
        (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
          k h η u) x ∂(volume : Measure EuclN)| := by
      rw [hQ_def, h_Q_to_Ω]
    have h_R_abs_eq : |R| = |∫ x in Ω, f x *
        (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
          k h η u) x| := by
      rw [hR_def, h_R_to_Ω]
    have h_combine : B.lam * I ≤ |C1| + |C2| + |C3| + |R| + |Q| := by
      have h_step := h_principal_le.trans h_triangle
      linarith
    rw [hI_def] at h_combine
    have h_combine_final : B.lam * ∫ x, (η x)^2 *
        ∑ i : Fin d,
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g i) x ^ 2
        ∂(volume : Measure EuclN) ≤
        |C1| + |C2| + |C3| +
        |∫ x in Ω, f x *
          DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u x| +
        |∫ x in Ω, B.c x * u x *
          DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            k h η u x ∂(volume : Measure EuclN)| := by
      rw [← h_R_abs_eq, ← h_Q_abs_eq]
      exact h_combine
    exact h_combine_final
  exact nirenberg_master_inequality_after_young_nonsmooth (d := d) B hu_l2
    hf_l2_local hg_l2 hη_top hη_support hη_range hN h_fderiv_eta
    hΩ' hΩ'_closure hΩ'_compact hh_support_in_Ω' k
    h_FK_diffQuot_u_bound h_v_test_sq_bound
    h_master_nonsmooth



end DifferentialGeometry.Analysis.Sobolev.NirenbergSubstitutionNonSmooth
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Nirenberg/SubstitutionIdentity/SubstitutionNonSmooth.lean ======
