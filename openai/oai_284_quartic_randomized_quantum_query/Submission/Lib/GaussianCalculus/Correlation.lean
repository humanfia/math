/-
Gaussian calculus and covariance estimates.
Adapted from: here:o011 (original proofs written by session x0040).
-/
import Submission.Lib.GaussianCalculus.Basic

namespace Submission.Lib.GaussianCalculus

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

/-- Gaussian integration by parts in the first coordinate of a product. -/
theorem gaussian_prod_fst_integration_by_parts (F D : ℝ × ℝ → ℝ) (B C : ℝ)
    (hF : Measurable F) (hD : Measurable D)
    (hd : ∀ x z, HasDerivAt (fun y => F (y, z)) (D (x, z)) x)
    (hb : ∀ p, |F p| ≤ B) (hc : ∀ p, |D p| ≤ C) :
    (∫ p : ℝ × ℝ, p.1 * F p ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) =
      ∫ p : ℝ × ℝ, D p ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hi : Integrable (fun p : ℝ × ℝ => p.1 * F p)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num)
    exact (h.comp_fst _).mul_bdd hF.aestronglyMeasurable
      (ae_of_all _ (fun p => by simpa only [Real.norm_eq_abs] using hb p))
  have hDi : Integrable D ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    Integrable.of_bound hD.aestronglyMeasurable C
      (ae_of_all _ (fun p => by simpa only [Real.norm_eq_abs] using hc p))
  rw [integral_prod_symm _ hi, integral_prod_symm _ hDi]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  exact gaussian_integration_by_parts B C (fun x => hd x z)
    (hD.comp (measurable_id.prodMk measurable_const))
    (fun x => hb (x, z)) (fun x => hc (x, z))

/-- Gaussian integration by parts in the second coordinate of a product. -/
theorem gaussian_prod_snd_integration_by_parts (F D : ℝ × ℝ → ℝ) (B C : ℝ)
    (hF : Measurable F) (hD : Measurable D)
    (hd : ∀ x z, HasDerivAt (fun y => F (x, y)) (D (x, z)) z)
    (hb : ∀ p, |F p| ≤ B) (hc : ∀ p, |D p| ≤ C) :
    (∫ p : ℝ × ℝ, p.2 * F p ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) =
      ∫ p : ℝ × ℝ, D p ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hi : Integrable (fun p : ℝ × ℝ => p.2 * F p)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num)
    exact (h.comp_snd _).mul_bdd hF.aestronglyMeasurable
      (ae_of_all _ (fun p => by simpa only [Real.norm_eq_abs] using hb p))
  have hDi : Integrable D ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    Integrable.of_bound hD.aestronglyMeasurable C
      (ae_of_all _ (fun p => by simpa only [Real.norm_eq_abs] using hc p))
  rw [integral_prod _ hi, integral_prod _ hDi]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  exact gaussian_integration_by_parts B C (fun z => hd x z)
    (hD.comp (measurable_const.prodMk measurable_id))
    (fun z => hb (x, z)) (fun z => hc (x, z))

/-- Differentiate a bounded covariance along a trigonometric Gaussian rotation.
The derivative is dominated by the sum of the two absolute coordinates. -/
theorem trig_covariance_hasDerivAt_integral (f g g' : ℝ → ℝ)
    (hf : Measurable f) (hg : ∀ x, HasDerivAt g (g' x) x) (hg'm : Measurable g')
    (hfb : ∀ x, |f x| ≤ 1) (hgb : ∀ x, |g x| ≤ 1) (hg'b : ∀ x, |g' x| ≤ 1)
    (θ : ℝ) :
    Integrable (fun p : ℝ × ℝ => f p.1 * g' (Real.sin θ * p.1 + Real.cos θ * p.2) *
      (Real.cos θ * p.1 - Real.sin θ * p.2))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) ∧
    HasDerivAt (fun s : ℝ => ∫ p : ℝ × ℝ,
      f p.1 * g (Real.sin s * p.1 + Real.cos s * p.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)))
      (∫ p : ℝ × ℝ, f p.1 * g' (Real.sin θ * p.1 + Real.cos θ * p.2) *
        (Real.cos θ * p.1 - Real.sin θ * p.2)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) θ := by
  have hgc : Continuous g := continuous_iff_continuousAt.mpr (fun x => (hg x).continuousAt)
  have hi : Integrable (fun p : ℝ × ℝ => |p.1| + |p.2|)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num)
    exact (h.abs.comp_fst _).add (h.abs.comp_snd _)
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ)
    (bound := fun p : ℝ × ℝ => |p.1| + |p.2|) (F' := fun s p =>
      f p.1 * g' (Real.sin s * p.1 + Real.cos s * p.2) *
        (Real.cos s * p.1 - Real.sin s * p.2))
  · exact Filter.univ_mem
  · apply Filter.Eventually.of_forall
    intro s
    exact ((hf.comp measurable_fst).mul (hgc.measurable.comp
      ((measurable_const.mul measurable_fst).add
        (measurable_const.mul measurable_snd)))).aestronglyMeasurable
  · refine Integrable.of_bound ?_ 1 ?_
    · exact ((hf.comp measurable_fst).mul (hgc.measurable.comp
        ((measurable_const.mul measurable_fst).add
          (measurable_const.mul measurable_snd)))).aestronglyMeasurable
    · apply ae_of_all
      intro p
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_one₀ (hfb _) (abs_nonneg _) (hgb _)
  · exact (((hf.comp measurable_fst).mul (hg'm.comp
      ((measurable_const.mul measurable_fst).add
        (measurable_const.mul measurable_snd)))).mul
          ((measurable_const.mul measurable_fst).sub
            (measurable_const.mul measurable_snd))).aestronglyMeasurable
  · apply ae_of_all
    intro p s _
    rw [Real.norm_eq_abs, abs_mul]
    have hfg : |f p.1 * g' (Real.sin s * p.1 + Real.cos s * p.2)| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ (hfb _) (abs_nonneg _) (hg'b _)
    calc
      _ ≤ |Real.cos s * p.1 - Real.sin s * p.2| :=
        mul_le_of_le_one_left (abs_nonneg _) hfg
      _ ≤ |Real.cos s * p.1| + |Real.sin s * p.2| := abs_sub _ _
      _ ≤ |p.1| + |p.2| := by
        rw [abs_mul, abs_mul]
        exact add_le_add
          (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
          (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _))
  · exact hi
  · apply ae_of_all
    intro p s _
    have hrot : HasDerivAt (fun s => Real.sin s * p.1 + Real.cos s * p.2)
        (Real.cos s * p.1 - Real.sin s * p.2) s := by
      convert! ((Real.hasDerivAt_sin s).mul_const p.1).add
        ((Real.hasDerivAt_cos s).mul_const p.2) using 1 <;> ring
    convert! ((hg _).comp s hrot).const_mul (f p.1) using 1 <;> ring

/-- The Gaussian covariance differentiation identity. Trigonometric
parametrization gives an integrable bound valid even at perfect correlation. -/
theorem trig_covariance_hasDerivAt (f f' g g' g'' : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf'm : Measurable f')
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : ∀ x, HasDerivAt g' (g'' x) x)
    (hg''m : Measurable g'')
    (hfb : ∀ x, |f x| ≤ 1) (hf'b : ∀ x, |f' x| ≤ 1)
    (hgb : ∀ x, |g x| ≤ 1) (hg'b : ∀ x, |g' x| ≤ 1)
    (hg''b : ∀ x, |g'' x| ≤ 1) (θ : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ p : ℝ × ℝ,
      f p.1 * g (Real.sin s * p.1 + Real.cos s * p.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)))
      (Real.cos θ * ∫ p : ℝ × ℝ,
        f' p.1 * g' (Real.sin θ * p.1 + Real.cos θ * p.2)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) θ := by
  let γ := gaussianReal 0 1
  let R : ℝ × ℝ → ℝ := fun p => Real.sin θ * p.1 + Real.cos θ * p.2
  let A : ℝ × ℝ → ℝ := fun p => f' p.1 * g' (R p)
  let B : ℝ × ℝ → ℝ := fun p => f p.1 * g'' (R p)
  let Q : ℝ × ℝ → ℝ := fun p => f p.1 * g' (R p)
  have hfm : Measurable f :=
    (continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)).measurable
  have hg'm : Measurable g' :=
    (continuous_iff_continuousAt.mpr (fun x => (hg' x).continuousAt)).measurable
  have hRm : Measurable R := by dsimp [R]; fun_prop
  have hAm : Measurable A := (hf'm.comp measurable_fst).mul (hg'm.comp hRm)
  have hBm : Measurable B := (hfm.comp measurable_fst).mul (hg''m.comp hRm)
  have hQm : Measurable Q := (hfm.comp measurable_fst).mul (hg'm.comp hRm)
  have hAb : ∀ p, |A p| ≤ 1 := by
    intro p
    dsimp [A]
    rw [abs_mul]
    exact mul_le_one₀ (hf'b _) (abs_nonneg _) (hg'b _)
  have hBb : ∀ p, |B p| ≤ 1 := by
    intro p
    dsimp [B]
    rw [abs_mul]
    exact mul_le_one₀ (hfb _) (abs_nonneg _) (hg''b _)
  have hQb : ∀ p, |Q p| ≤ 1 := by
    intro p
    dsimp [Q]
    rw [abs_mul]
    exact mul_le_one₀ (hfb _) (abs_nonneg _) (hg'b _)
  have hAi : Integrable A (γ.prod γ) := Integrable.of_bound hAm.aestronglyMeasurable 1
    (ae_of_all _ (fun p => by simpa only [Real.norm_eq_abs] using hAb p))
  have hBi : Integrable B (γ.prod γ) := Integrable.of_bound hBm.aestronglyMeasurable 1
    (ae_of_all _ (fun p => by simpa only [Real.norm_eq_abs] using hBb p))
  have hx := gaussian_prod_fst_integration_by_parts Q
    (fun p => A p + Real.sin θ * B p) 1 2 hQm (hAm.add (measurable_const.mul hBm))
    (by
      intro x z
      have hr : HasDerivAt (fun y => Real.sin θ * y + Real.cos θ * z) (Real.sin θ) x := by
        convert! ((hasDerivAt_id x).const_mul (Real.sin θ)).add_const
          (Real.cos θ * z) using 1 <;> simp
      convert! (hf x).mul ((hg' _).comp x hr) using 1 <;> dsimp [Q, A, B, R] <;> ring)
    hQb (by
      intro p
      calc
        _ ≤ |A p| + |Real.sin θ * B p| := abs_add_le _ _
        _ ≤ 1 + 1 := add_le_add (hAb p) (by
          rw [abs_mul]
          exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (hBb p))
        _ = 2 := by norm_num)
  have hz := gaussian_prod_snd_integration_by_parts Q
    (fun p => Real.cos θ * B p) 1 1 hQm (measurable_const.mul hBm)
    (by
      intro x z
      have hr : HasDerivAt (fun y => Real.sin θ * x + Real.cos θ * y) (Real.cos θ) z := by
        convert! ((hasDerivAt_id z).const_mul (Real.cos θ)).const_add
          (Real.sin θ * x) using 1 <;> simp
      convert! (((hg' _).comp z hr).const_mul (f x)) using 1 <;> dsimp [Q, B, R] <;> ring)
    hQb (by
      intro p
      rw [abs_mul]
      exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (hBb p))
  have hcoord := (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num)
  have hxQi := (hcoord.comp_fst γ).mul_bdd hQm.aestronglyMeasurable
    (ae_of_all _ (fun p => by simpa only [Real.norm_eq_abs] using hQb p))
  have hzQi := (hcoord.comp_snd γ).mul_bdd hQm.aestronglyMeasurable
    (ae_of_all _ (fun p => by simpa only [Real.norm_eq_abs] using hQb p))
  change Integrable (fun p : ℝ × ℝ => p.1 * Q p) (γ.prod γ) at hxQi
  change Integrable (fun p : ℝ × ℝ => p.2 * Q p) (γ.prod γ) at hzQi
  have heq : (∫ p : ℝ × ℝ, f p.1 * g' (R p) *
      (Real.cos θ * p.1 - Real.sin θ * p.2) ∂γ.prod γ) = Real.cos θ * ∫ p, A p ∂γ.prod γ := by
    calc
      _ = ∫ p, Real.cos θ * (p.1 * Q p) - Real.sin θ * (p.2 * Q p) ∂γ.prod γ := by
        apply integral_congr_ae
        apply ae_of_all
        intro p
        dsimp [Q]
        ring
      _ = Real.cos θ * (∫ p, p.1 * Q p ∂γ.prod γ) -
          Real.sin θ * (∫ p, p.2 * Q p ∂γ.prod γ) := by
        rw [integral_sub (hxQi.const_mul (Real.cos θ)) (hzQi.const_mul (Real.sin θ)),
          integral_const_mul, integral_const_mul]
      _ = _ := by
        rw [hx, hz, integral_add hAi (hBi.const_mul _), integral_const_mul, integral_const_mul]
        ring
  have hd := (trig_covariance_hasDerivAt_integral f g g' hfm hg hg'm hfb hgb hg'b θ).2
  change HasDerivAt _ (Real.cos θ * ∫ p, A p ∂γ.prod γ) θ
  convert! hd using 1
  exact heq.symm

/-- Covariance differentiation for the precise centered CDF in the rounding law. -/
theorem centered_cdf_trig_covariance_hasDerivAt (θ : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ p : ℝ × ℝ,
      (cdf (gaussianReal 0 1) p.1 - 1 / 2) *
        (cdf (gaussianReal 0 1) (Real.sin s * p.1 + Real.cos s * p.2) - 1 / 2)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)))
      (Real.cos θ * ∫ p : ℝ × ℝ, gaussianPDFReal 0 1 p.1 *
        gaussianPDFReal 0 1 (Real.sin θ * p.1 + Real.cos θ * p.2)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) θ := by
  have hb : ∀ x : ℝ, |cdf (gaussianReal 0 1) x - 1 / 2| ≤ 1 := by
    intro x
    rw [abs_le]
    have h0 := cdf_nonneg (gaussianReal 0 1) x
    have h1 := cdf_le_one (gaussianReal 0 1) x
    constructor <;> linarith
  have hpb : ∀ x : ℝ, |gaussianPDFReal 0 1 x| ≤ 1 := by
    intro x
    rw [abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    exact standard_gaussian_pdf_le_one x
  exact trig_covariance_hasDerivAt _ _ _ _ (fun x => -x * gaussianPDFReal 0 1 x)
    hasDerivAt_centered_gaussian_cdf (measurable_gaussianPDFReal 0 1)
    hasDerivAt_centered_gaussian_cdf hasDerivAt_standard_gaussian_pdf
    (measurable_id.neg.mul (measurable_gaussianPDFReal 0 1)) hb hpb hb hpb
    (fun x => by simpa only [neg_mul, abs_neg] using abs_mul_standard_gaussian_pdf_le_one x) θ

/-- The second moment of a linear combination of two independent standard normals. -/
theorem gaussian_pair_linear_second_moment (a b : ℝ) :
    Integrable (fun p : ℝ × ℝ => (a * p.1 + b * p.2) ^ 2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) ∧
    (∫ p : ℝ × ℝ, (a * p.1 + b * p.2) ^ 2
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) = a ^ 2 + b ^ 2 := by
  let γ := gaussianReal 0 1
  have hm : MemLp id 2 γ := memLp_id_gaussianReal 2
  have hx : MemLp (fun p : ℝ × ℝ => p.1) 2 (γ.prod γ) := hm.comp_fst γ
  have hz : MemLp (fun p : ℝ × ℝ => p.2) 2 (γ.prod γ) := hm.comp_snd γ
  have hlin := (hx.const_mul a).add (hz.const_mul b)
  refine ⟨hlin.integrable_sq, ?_⟩
  have h2 : (∫ x : ℝ, x ^ 2 ∂γ) = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    change variance (id : ℝ → ℝ) (gaussianReal 0 1) = (1 : ℝ) at h
    rw [variance_eq_integral measurable_id.aemeasurable] at h
    simpa only [id_eq, integral_id_gaussianReal, sub_zero, NNReal.coe_one] using h
  have hcross : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (γ.prod γ) :=
    hx.integrable_mul hz
  have hsum : Integrable (fun p : ℝ × ℝ => a ^ 2 * p.1 ^ 2 + b ^ 2 * p.2 ^ 2)
      (γ.prod γ) := (hx.integrable_sq.const_mul (a ^ 2)).add
        (hz.integrable_sq.const_mul (b ^ 2))
  calc
    _ = ∫ p : ℝ × ℝ, a ^ 2 * p.1 ^ 2 + b ^ 2 * p.2 ^ 2 +
        (2 * a * b) * (p.1 * p.2) ∂γ.prod γ := by
      apply integral_congr_ae
      apply ae_of_all
      intro p
      ring
    _ = _ := by
      rw [integral_add hsum (hcross.const_mul (2 * a * b)),
        integral_add (hx.integrable_sq.const_mul (a ^ 2)) (hz.integrable_sq.const_mul (b ^ 2)),
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_fun_fst (fun x : ℝ => x ^ 2), integral_fun_snd (fun x : ℝ => x ^ 2),
        integral_prod_mul (fun x : ℝ => x) (fun x : ℝ => x)]
      simp [h2, γ]

/-- A rotation of independent standard normals has the density-product signal
needed for covariance differentiation. -/
theorem gaussian_pair_pdf_product_lower_bound (θ : ℝ) :
    (1 / 32 : ℝ) ≤ ∫ p : ℝ × ℝ, gaussianPDFReal 0 1 p.1 *
      gaussianPDFReal 0 1 (Real.sin θ * p.1 + Real.cos θ * p.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hx := gaussian_pair_linear_second_moment 1 0
  have hy := gaussian_pair_linear_second_moment (Real.sin θ) (Real.cos θ)
  apply integral_standard_gaussian_pdf_mul_lower_bound _ (fun p : ℝ × ℝ => p.1)
    (fun p : ℝ × ℝ => Real.sin θ * p.1 + Real.cos θ * p.2) measurable_fst
    (by fun_prop)
  · simpa only [one_mul, zero_mul, add_zero] using hx.1
  · exact hy.1
  · simpa using hx.2
  · simpa only [Real.sin_sq_add_cos_sq] using hy.2

/-- Signed CDF covariance is at least the squared correlation divided by32.
This weaker bound suffices for the frozen promise, without an arcsine formula. -/
theorem centered_cdf_trig_covariance_signed_lower_bound (θ : ℝ)
    (hθ : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.sin θ ^ 2 / 32 ≤ Real.sin θ * (∫ p : ℝ × ℝ,
      (cdf (gaussianReal 0 1) p.1 - 1 / 2) *
        (cdf (gaussianReal 0 1) (Real.sin θ * p.1 + Real.cos θ * p.2) - 1 / 2)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) := by
  let F : ℝ → ℝ := fun s => ∫ p : ℝ × ℝ,
      (cdf (gaussianReal 0 1) p.1 - 1 / 2) *
        (cdf (gaussianReal 0 1) (Real.sin s * p.1 + Real.cos s * p.2) - 1 / 2)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1))
  let D : ℝ → ℝ := fun s => Real.cos s * ∫ p : ℝ × ℝ, gaussianPDFReal 0 1 p.1 *
      gaussianPDFReal 0 1 (Real.sin s * p.1 + Real.cos s * p.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1))
  have hd : ∀ s, HasDerivAt (fun s => F s - Real.sin s / 32)
      (D s - Real.cos s / 32) s := fun s =>
    (centered_cdf_trig_covariance_hasDerivAt s).sub ((Real.hasDerivAt_sin s).div_const 32)
  have hm : MonotoneOn (fun s => F s - Real.sin s / 32)
      (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr (fun s => (hd s).continuousAt)).continuousOn
      (fun s _ => (hd s).hasDerivWithinAt)
    intro s hs
    have hl := gaussian_pair_pdf_product_lower_bound s
    have hc := Real.cos_nonneg_of_mem_Icc (interior_subset hs)
    dsimp [D]
    nlinarith
  have hzero : F 0 = 0 := by
    dsimp [F]
    simp only [Real.sin_zero, Real.cos_zero, zero_mul, one_mul, zero_add]
    rw [integral_prod_mul (fun x : ℝ => cdf (gaussianReal 0 1) x - 1 / 2)
      (fun x : ℝ => cdf (gaussianReal 0 1) x - 1 / 2),
      integral_centered_gaussian_cdf_eq_zero]
    simp
  have hzmem : (0 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  change Real.sin θ ^ 2 / 32 ≤ Real.sin θ * F θ
  by_cases ht : 0 ≤ θ
  · have h := hm hzmem hθ ht
    simp only [hzero, Real.sin_zero, zero_div, sub_zero] at h
    have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi ht
      (by linarith [hθ.2, Real.pi_pos])
    have hmul := mul_nonneg hs h
    nlinarith
  · have h := hm hθ hzmem (le_of_not_ge ht)
    simp only [hzero, Real.sin_zero, zero_div, sub_zero] at h
    have hs : Real.sin θ ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le
      (le_of_not_ge ht) (by linarith [hθ.1, Real.pi_pos])
    have hmul := mul_nonneg (neg_nonneg.mpr hs) (neg_nonneg.mpr h)
    nlinarith

/-- The scalar Gaussian-CDF signal bound, expressed using the usual correlation
parameter and an independent Gaussian residual. -/
theorem centered_cdf_correlation_signed_lower_bound (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1) 1) :
    ρ ^ 2 / 32 ≤ ρ * (∫ p : ℝ × ℝ,
      (cdf (gaussianReal 0 1) p.1 - 1 / 2) *
        (cdf (gaussianReal 0 1) (ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2) - 1 / 2)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) := by
  have h := centered_cdf_trig_covariance_signed_lower_bound (Real.arcsin ρ)
    (Real.arcsin_mem_Icc ρ)
  simpa only [Real.sin_arcsin hρ.1 hρ.2, Real.cos_arcsin] using h

end Submission.Lib.GaussianCalculus
