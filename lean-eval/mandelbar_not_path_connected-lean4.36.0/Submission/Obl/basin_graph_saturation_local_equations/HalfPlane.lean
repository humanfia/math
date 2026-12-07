import Submission.Port.RealIrreducible
import Mathlib
-- v4.36 port: heartbeats
set_option maxHeartbeats 4000000

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Rigidity of homogeneous holomorphic maps of the right half-plane

If `W` is holomorphic on `Re Z > 0`, satisfies `W (D Z) = D W Z` for a real `D > 1`, and
`a Re Z ≤ Re W Z ≤ b Re Z`, then `W` is a real multiple of the identity.

This is the half-plane rigidity step of the Böttcher route to the local-to-global extension:
in logarithmic Böttcher coordinates at a fixed boundary point, a conjugacy of polynomial dynamics
becomes such a `W`, and the two-sided Green function bound is the hypothesis on `Re W`.

Proof: `χ ζ = W (exp ζ) exp (-ζ)` is `log D`-periodic on the strip `|Im ζ| < π / 2`.
Its Fourier coefficients along horizontal lines are `A k exp (-2π k y / log D)` (Cauchy's theorem
on rectangles). The bounds force the coefficients of `Re (e^{iy} χ)` to vanish at `y = ± π / 2`,
which kills every `A k` with `k ≠ 0`. Fourier uniqueness then makes `χ` constant.
-/

namespace Submission.Obl.basin_graph_saturation_local_equations

open Complex Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

/-- The open strip `|Im ζ| < π / 2`, mapped by `exp` onto the right half-plane. -/
def halfStrip : Set ℂ := {ζ : ℂ | |ζ.im| < Real.pi / 2}

lemma isOpen_halfStrip : IsOpen halfStrip :=
  isOpen_lt (continuous_abs.comp continuous_im) continuous_const

lemma exp_re_pos_of_mem_halfStrip {ζ : ℂ} (h : ζ ∈ halfStrip) : 0 < (exp ζ).re := by
  rw [exp_re]
  have h' := abs_lt.mp (show |ζ.im| < Real.pi / 2 from h)
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨h'.1, h'.2⟩)

/-- The normalized function `W (exp ζ) / exp ζ`. -/
def homChi (W : ℂ → ℂ) (ζ : ℂ) : ℂ := W (exp ζ) * exp (-ζ)

lemma homChi_differentiableOn {W : ℂ → ℂ} (hW : DifferentiableOn ℂ W {Z : ℂ | 0 < Z.re}) :
    DifferentiableOn ℂ (homChi W) halfStrip := by
  intro ζ hζ
  have h1 : DifferentiableWithinAt ℂ (fun ζ => W (exp ζ)) halfStrip ζ :=
    (hW.differentiableAt (isOpen_lt continuous_const continuous_re |>.mem_nhds
      (exp_re_pos_of_mem_halfStrip hζ))).comp_differentiableWithinAt ζ
      differentiableAt_exp.differentiableWithinAt
  exact h1.mul ((differentiableAt_exp.comp ζ (differentiableAt_id.neg)).differentiableWithinAt)

lemma homChi_add_log {W : ℂ → ℂ} {D : ℝ} (hD : 1 < D)
    (hhom : ∀ Z : ℂ, 0 < Z.re → W ((D : ℂ) * Z) = (D : ℂ) * W Z)
    {ζ : ℂ} (hζ : ζ ∈ halfStrip) :
    homChi W (ζ + (Real.log D : ℂ)) = homChi W ζ := by
  have hD0 : (0 : ℝ) < D := by linarith
  have hexpL : exp ((Real.log D : ℝ) : ℂ) = (D : ℂ) := by
    rw [← ofReal_exp, Real.exp_log hD0]
  have hDne : (D : ℂ) ≠ 0 := by exact_mod_cast hD0.ne'
  unfold homChi
  rw [exp_add, hexpL, mul_comm (exp ζ) (D : ℂ), hhom _ (exp_re_pos_of_mem_halfStrip hζ),
    neg_add, exp_add, ← ofReal_neg, ← ofReal_exp, Real.exp_neg, Real.exp_log hD0]
  push_cast
  field_simp

/-- The integrand whose integrals over horizontal periods are the Fourier coefficients. -/
def homInt (W : ℂ → ℂ) (L : ℝ) (k : ℤ) (ζ : ℂ) : ℂ :=
  homChi W ζ * exp (2 * Real.pi * I * ((-k : ℤ) : ℂ) * ζ / L)

lemma homInt_differentiableOn {W : ℂ → ℂ} (hW : DifferentiableOn ℂ W {Z : ℂ | 0 < Z.re})
    (L : ℝ) (k : ℤ) : DifferentiableOn ℂ (homInt W L k) halfStrip :=
  (homChi_differentiableOn hW).mul (fun ζ _ => (differentiableAt_exp.comp ζ
    ((differentiableAt_id.const_mul _).div_const _)).differentiableWithinAt)

lemma homInt_add_log {W : ℂ → ℂ} {D : ℝ} (hD : 1 < D)
    (hhom : ∀ Z : ℂ, 0 < Z.re → W ((D : ℂ) * Z) = (D : ℂ) * W Z) (k : ℤ)
    {ζ : ℂ} (hζ : ζ ∈ halfStrip) :
    homInt W (Real.log D) k (ζ + (Real.log D : ℂ)) = homInt W (Real.log D) k ζ := by
  have hL : (Real.log D : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos hD).ne'
  unfold homInt
  rw [homChi_add_log hD hhom hζ]
  congr 1
  have : 2 * Real.pi * I * ((-k : ℤ) : ℂ) * (ζ + (Real.log D : ℂ)) / (Real.log D : ℂ) =
      2 * Real.pi * I * ((-k : ℤ) : ℂ) * ζ / (Real.log D : ℂ) + ((-k : ℤ) : ℂ) * (2 * Real.pi * I) := by
    field_simp
  rw [this, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

lemma reProdIm_subset_halfStrip {L y : ℝ} (hy : |y| < Real.pi / 2) :
    (Set.uIcc 0 L ×ℂ Set.uIcc 0 y) ⊆ halfStrip := by
  intro ζ hζ
  have him : ζ.im ∈ Set.uIcc 0 y := hζ.2
  show |ζ.im| < Real.pi / 2
  refine lt_of_le_of_lt ?_ hy
  rcases le_total 0 y with h0 | h0
  · rw [Set.uIcc_of_le h0] at him
    rw [abs_of_nonneg him.1, abs_of_nonneg h0]
    exact him.2
  · rw [Set.uIcc_of_ge h0] at him
    rw [abs_of_nonpos him.2, abs_of_nonpos h0]
    linarith [him.1]

/-- Cauchy's theorem on a rectangle and periodicity: horizontal period integrals of the
weighted integrand do not depend on the height. -/
lemma homInt_horizontal {W : ℂ → ℂ} {D : ℝ} (hD : 1 < D)
    (hW : DifferentiableOn ℂ W {Z : ℂ | 0 < Z.re})
    (hhom : ∀ Z : ℂ, 0 < Z.re → W ((D : ℂ) * Z) = (D : ℂ) * W Z) (k : ℤ)
    {y : ℝ} (hy : |y| < Real.pi / 2) :
    ∫ x in (0:ℝ)..Real.log D, homInt W (Real.log D) k (x + y * I) =
      ∫ x in (0:ℝ)..Real.log D, homInt W (Real.log D) k x := by
  set L := Real.log D with hLdef
  have hrect := integral_boundary_rect_eq_zero_of_differentiableOn (homInt W L k) 0
    ((L : ℂ) + y * I) (by
      apply (homInt_differentiableOn hW L k).mono
      have h1 : ((L : ℂ) + y * I).re = L := by simp
      have h2 : ((L : ℂ) + y * I).im = y := by simp
      simp only [zero_re, zero_im, h1, h2]
      exact reProdIm_subset_halfStrip hy)
  have h1 : ((L : ℂ) + y * I).re = L := by simp
  have h2 : ((L : ℂ) + y * I).im = y := by simp
  simp only [zero_re, zero_im, h1, h2, ofReal_zero, zero_mul, add_zero, zero_add] at hrect
  have hvert : (∫ t in (0:ℝ)..y, homInt W L k ((L : ℂ) + t * I)) =
      ∫ t in (0:ℝ)..y, homInt W L k (t * I) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have hmem : (t : ℂ) * I ∈ halfStrip := by
      show |((t : ℂ) * I).im| < Real.pi / 2
      simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
      refine lt_of_le_of_lt ?_ hy
      rcases le_total 0 y with h0 | h0
      · rw [Set.uIcc_of_le h0] at ht
        rw [abs_of_nonneg ht.1, abs_of_nonneg h0]; exact ht.2
      · rw [Set.uIcc_of_ge h0] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos h0]; linarith [ht.1]
    show homInt W L k ((L : ℂ) + t * I) = homInt W L k (t * I)
    rw [add_comm]
    exact homInt_add_log hD hhom k hmem
  rw [hvert] at hrect
  have : (∫ x in (0:ℝ)..L, homInt W L k x) - ∫ x in (0:ℝ)..L, homInt W L k (x + y * I) = 0 := by
    simpa using hrect
  exact (sub_eq_zero.mp this).symm

/-- Unnormalized Fourier coefficients along the real axis. -/
def homCoeff (W : ℂ → ℂ) (L : ℝ) (k : ℤ) : ℂ := ∫ x in (0:ℝ)..L, homInt W L k x

/-- The exponential weight `exp (- 2 π i k x / L)`. -/
def homWeight (L : ℝ) (k : ℤ) (x : ℝ) : ℂ := exp (2 * Real.pi * I * ((-k : ℤ) : ℂ) * x / L)

lemma homInt_line (W : ℂ → ℂ) {L : ℝ} (hL : L ≠ 0) (k : ℤ) (x y : ℝ) :
    homInt W L k (x + y * I) =
      homChi W (x + y * I) * homWeight L k x * exp ((2 * Real.pi * k * y / L : ℝ)) := by
  unfold homInt homWeight
  conv_rhs => rw [mul_assoc, ← exp_add]
  congr 2
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

lemma integral_homChi_line {W : ℂ → ℂ} {D : ℝ} (hD : 1 < D)
    (hW : DifferentiableOn ℂ W {Z : ℂ | 0 < Z.re})
    (hhom : ∀ Z : ℂ, 0 < Z.re → W ((D : ℂ) * Z) = (D : ℂ) * W Z) (k : ℤ)
    {y : ℝ} (hy : |y| < Real.pi / 2) :
    ∫ x in (0:ℝ)..Real.log D, homChi W (x + y * I) * homWeight (Real.log D) k x =
      exp ((-(2 * Real.pi * k * y / Real.log D) : ℝ)) * homCoeff W (Real.log D) k := by
  have hL : Real.log D ≠ 0 := (Real.log_pos hD).ne'
  have h := homInt_horizontal hD hW hhom k hy
  unfold homCoeff
  rw [← h]
  simp_rw [homInt_line W hL k]
  rw [intervalIntegral.integral_mul_const, ← mul_assoc, mul_comm (cexp _) _, mul_assoc,
    ← exp_add]
  push_cast
  rw [neg_add_cancel, exp_zero, mul_one]

/-- The Green-type two-sided bound in the logarithmic coordinate. -/
lemma homChi_rot_re_bounds {W : ℂ → ℂ} {a b : ℝ}
    (hbd : ∀ Z : ℂ, 0 < Z.re → a * Z.re ≤ (W Z).re ∧ (W Z).re ≤ b * Z.re)
    (x : ℝ) {y : ℝ} (hy : |y| < Real.pi / 2) :
    a * Real.cos y ≤ (exp (y * I) * homChi W (x + y * I)).re ∧
      (exp (y * I) * homChi W (x + y * I)).re ≤ b * Real.cos y := by
  have hmem : ((x : ℂ) + y * I) ∈ halfStrip := by
    show |((x : ℂ) + y * I).im| < Real.pi / 2
    simpa using hy
  have hpos := exp_re_pos_of_mem_halfStrip hmem
  have hrot : exp (y * I) * homChi W (x + y * I) =
      W (exp (x + y * I)) * ((Real.exp (-x) : ℝ) : ℂ) := by
    unfold homChi
    rw [mul_comm, mul_assoc, ← exp_add, ofReal_exp]
    congr 2
    push_cast
    ring
  have hre : (exp ((x : ℂ) + y * I)).re = Real.exp x * Real.cos y := by
    rw [exp_re]; simp
  rw [hrot, re_mul_ofReal]
  obtain ⟨h1, h2⟩ := hbd _ hpos
  rw [hre] at h1 h2
  have he : 0 < Real.exp (-x) := Real.exp_pos _
  have hx : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  constructor
  · have := mul_le_mul_of_nonneg_right h1 he.le
    calc a * Real.cos y = a * (Real.exp x * Real.cos y) * Real.exp (-x) := by
          rw [show a * (Real.exp x * Real.cos y) * Real.exp (-x) =
            a * Real.cos y * (Real.exp x * Real.exp (-x)) by ring, hx, mul_one]
      _ ≤ _ := this
  · have := mul_le_mul_of_nonneg_right h2 he.le
    calc (W (exp (↑x + ↑y * I))).re * Real.exp (-x) ≤ b * (Real.exp x * Real.cos y) * Real.exp (-x) :=
          this
      _ = b * Real.cos y := by
          rw [show b * (Real.exp x * Real.cos y) * Real.exp (-x) =
            b * Real.cos y * (Real.exp x * Real.exp (-x)) by ring, hx, mul_one]

lemma continuous_homWeight (L : ℝ) (k : ℤ) : Continuous (homWeight L k) := by
  unfold homWeight
  fun_prop

lemma norm_homWeight (L : ℝ) (k : ℤ) (x : ℝ) : ‖homWeight L k x‖ = 1 := by
  unfold homWeight
  rw [norm_exp]
  have : (2 * Real.pi * I * ((-k : ℤ) : ℂ) * (x : ℂ) / (L : ℂ)).re = 0 := by
    have h : 2 * Real.pi * I * ((-k : ℤ) : ℂ) * (x : ℂ) / (L : ℂ) =
        ((2 * Real.pi * (-k : ℤ) * x / L : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [h, re_ofReal_mul, I_re, mul_zero]
  rw [this, Real.exp_zero]

lemma conj_homWeight (L : ℝ) (k : ℤ) (x : ℝ) :
    (starRingEnd ℂ) (homWeight L k x) = homWeight L (-k) x := by
  unfold homWeight
  rw [← exp_conj]
  congr 1
  simp only [map_div₀, map_mul, conj_ofReal, conj_I, map_intCast, map_ofNat]
  push_cast
  ring

lemma integral_homWeight_eq_zero {L : ℝ} (hL : L ≠ 0) {k : ℤ} (hk : k ≠ 0) :
    ∫ x in (0:ℝ)..L, homWeight L k x = 0 := by
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL
  set c : ℂ := 2 * Real.pi * I * ((-k : ℤ) : ℂ) / L with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    have hk' : ((-k : ℤ) : ℂ) ≠ 0 := by exact_mod_cast neg_ne_zero.mpr hk
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) I_ne_zero) hk') hL'
  have hfun : ∀ x : ℝ, homWeight L k x = exp (c * x) := by
    intro x; unfold homWeight; rw [hc]; congr 1; ring
  simp_rw [hfun]
  rw [integral_exp_mul_complex hc0]
  have : c * (L : ℂ) = ((-k : ℤ) : ℂ) * (2 * Real.pi * I) := by
    rw [hc]; field_simp
  rw [this, exp_int_mul_two_pi_mul_I, ofReal_zero, mul_zero, exp_zero, sub_self, zero_div]

lemma continuous_homChi_line {W : ℂ → ℂ} (hW : DifferentiableOn ℂ W {Z : ℂ | 0 < Z.re})
    {y : ℝ} (hy : |y| < Real.pi / 2) : Continuous (fun x : ℝ => homChi W (x + y * I)) := by
  have hc : ContinuousOn (homChi W) halfStrip := (homChi_differentiableOn hW).continuousOn
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hmem : ((x : ℂ) + y * I) ∈ halfStrip := by
    show |((x : ℂ) + y * I).im| < Real.pi / 2
    simpa using hy
  exact ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) + y * I)
    (hc.continuousAt (isOpen_halfStrip.mem_nhds hmem)) (by fun_prop)

/-- Fourier coefficients of the real part along a horizontal line. -/
lemma integral_re_rot_weight {W : ℂ → ℂ} {D : ℝ} (hD : 1 < D)
    (hW : DifferentiableOn ℂ W {Z : ℂ | 0 < Z.re})
    (hhom : ∀ Z : ℂ, 0 < Z.re → W ((D : ℂ) * Z) = (D : ℂ) * W Z) (k : ℤ)
    {y : ℝ} (hy : |y| < Real.pi / 2) :
    ∫ x in (0:ℝ)..Real.log D,
        (((exp (y * I) * homChi W (x + y * I)).re : ℝ) : ℂ) * homWeight (Real.log D) k x =
      (1 / 2) * (exp (y * I) * exp ((-(2 * Real.pi * k * y / Real.log D) : ℝ)) *
          homCoeff W (Real.log D) k +
        exp (-(y * I)) * exp ((2 * Real.pi * k * y / Real.log D : ℝ)) *
          (starRingEnd ℂ) (homCoeff W (Real.log D) (-k))) := by
  set L := Real.log D with hLdef
  have hcont := continuous_homChi_line hW hy
  have hsplit : ∀ x : ℝ,
      (((exp (y * I) * homChi W (x + y * I)).re : ℝ) : ℂ) * homWeight L k x =
        (1 / 2) * (exp (y * I) * (homChi W (x + y * I) * homWeight L k x)) +
          (1 / 2) * (starRingEnd ℂ) (exp (y * I) * (homChi W (x + y * I) * homWeight L (-k) x)) := by
    intro x
    rw [re_eq_add_conj]
    simp only [map_mul, conj_homWeight, neg_neg]
    ring
  simp_rw [hsplit]
  have hc1 : Continuous fun x : ℝ =>
      (1 / 2 : ℂ) * (exp (y * I) * (homChi W (x + y * I) * homWeight L k x)) :=
    continuous_const.mul (continuous_const.mul (hcont.mul (continuous_homWeight L k)))
  have hc2 : Continuous fun x : ℝ =>
      (1 / 2 : ℂ) * (starRingEnd ℂ) (exp (y * I) * (homChi W (x + y * I) * homWeight L (-k) x)) :=
    continuous_const.mul (Complex.continuous_conj.comp
      (continuous_const.mul (hcont.mul (continuous_homWeight L (-k)))))
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral_conj, intervalIntegral.integral_const_mul,
    integral_homChi_line hD hW hhom k hy, integral_homChi_line hD hW hhom (-k) hy]
  simp only [map_mul, ← exp_conj, conj_ofReal, conj_I]
  push_cast
  ring_nf
  rfl

lemma continuous_re_rot_line {W : ℂ → ℂ} (hW : DifferentiableOn ℂ W {Z : ℂ | 0 < Z.re})
    {y : ℝ} (hy : |y| < Real.pi / 2) :
    Continuous (fun x : ℝ => (exp (y * I) * homChi W (x + y * I)).re) :=
  continuous_re.comp (continuous_const.mul (continuous_homChi_line hW hy))

/-- For `k ≠ 0` the boundary expression is controlled by `cos y`. -/
lemma norm_coeff_expr_le {W : ℂ → ℂ} {D a b : ℝ} (hD : 1 < D)
    (hW : DifferentiableOn ℂ W {Z : ℂ | 0 < Z.re})
    (hhom : ∀ Z : ℂ, 0 < Z.re → W ((D : ℂ) * Z) = (D : ℂ) * W Z)
    (hbd : ∀ Z : ℂ, 0 < Z.re → a * Z.re ≤ (W Z).re ∧ (W Z).re ≤ b * Z.re)
    {k : ℤ} (hk : k ≠ 0) {y : ℝ} (hy : |y| < Real.pi / 2) :
    ‖(1 / 2) * (exp (y * I) * exp ((-(2 * Real.pi * k * y / Real.log D) : ℝ)) *
          homCoeff W (Real.log D) k +
        exp (-(y * I)) * exp ((2 * Real.pi * k * y / Real.log D : ℝ)) *
          (starRingEnd ℂ) (homCoeff W (Real.log D) (-k)))‖ ≤
      (b - a) / 2 * Real.cos y * Real.log D := by
  have hLpos : 0 < Real.log D := Real.log_pos hD
  set L := Real.log D with hLdef
  rw [← integral_re_rot_weight hD hW hhom k hy]
  have hre := continuous_re_rot_line hW hy
  have hw := continuous_homWeight L k
  set m : ℝ := (a + b) / 2 * Real.cos y with hm
  have hzero : ∫ x in (0:ℝ)..L, ((m : ℝ) : ℂ) * homWeight L k x = 0 := by
    rw [intervalIntegral.integral_const_mul, integral_homWeight_eq_zero hLpos.ne' hk, mul_zero]
  have hsub : ∫ x in (0:ℝ)..L, (((exp (y * I) * homChi W (x + y * I)).re : ℝ) : ℂ) * homWeight L k x
      = ∫ x in (0:ℝ)..L,
          ((((exp (y * I) * homChi W (x + y * I)).re - m : ℝ)) : ℂ) * homWeight L k x := by
    have hfun : (fun x : ℝ => ((((exp (y * I) * homChi W (x + y * I)).re - m : ℝ)) : ℂ) *
        homWeight L k x) = fun x : ℝ =>
          (((exp (y * I) * homChi W (x + y * I)).re : ℝ) : ℂ) * homWeight L k x -
            ((m : ℝ) : ℂ) * homWeight L k x := by
      ext x; push_cast; ring
    have hi1 : IntervalIntegrable (fun x : ℝ =>
        (((exp (y * I) * homChi W (x + y * I)).re : ℝ) : ℂ) * homWeight L k x) volume 0 L :=
      ((continuous_ofReal.comp hre).mul hw).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x : ℝ => ((m : ℝ) : ℂ) * homWeight L k x) volume 0 L :=
      (continuous_const.mul hw).intervalIntegrable _ _
    rw [hfun, intervalIntegral.integral_sub hi1 hi2, hzero, sub_zero]
  rw [hsub]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (b - a) / 2 * Real.cos y)
    ?_).trans ?_
  · intro x _
    rw [norm_mul, norm_homWeight, mul_one, Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨h1, h2⟩ := homChi_rot_re_bounds hbd x hy
    rw [abs_le]
    constructor <;> nlinarith
  · rw [sub_zero, abs_of_pos hLpos]

lemma norm_le_endpoints_of_Ioo {f : ℝ → ℂ} {g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {a b : ℝ} (hab : a < b) (h : ∀ y ∈ Ioo a b, ‖f y‖ ≤ g y) : ‖f a‖ ≤ g a ∧ ‖f b‖ ≤ g b := by
  have hcl : IsClosed {y | ‖f y‖ ≤ g y} := isClosed_le (continuous_norm.comp hf) hg
  have hsub : closure (Ioo a b) ⊆ {y | ‖f y‖ ≤ g y} := closure_minimal h hcl
  rw [closure_Ioo hab.ne] at hsub
  exact ⟨hsub ⟨le_rfl, hab.le⟩, hsub ⟨hab.le, le_rfl⟩⟩

lemma exp_neg_pi_div_two_mul_I : exp (-((Real.pi / 2 : ℝ) * I)) = -I := by
  rw [exp_neg]
  push_cast
  rw [exp_pi_div_two_mul_I, inv_I]

/-- The algebra at the two boundary lines. -/
lemma eq_zero_of_boundary_values {A B : ℂ} {α : ℝ} (hα : α ≠ 0)
    (h1 : exp (((Real.pi / 2 : ℝ) : ℂ) * I) * exp ((-(α * (Real.pi / 2))) : ℝ) * A +
        exp (-(((Real.pi / 2 : ℝ) : ℂ) * I)) * exp ((α * (Real.pi / 2) : ℝ)) * B = 0)
    (h2 : exp (((-(Real.pi / 2) : ℝ) : ℂ) * I) * exp ((-(α * (-(Real.pi / 2)))) : ℝ) * A +
        exp (-(((-(Real.pi / 2) : ℝ) : ℂ) * I)) * exp ((α * (-(Real.pi / 2)) : ℝ)) * B = 0) :
    A = 0 := by
  set p : ℝ := Real.exp (α * (Real.pi / 2)) with hp
  set q : ℝ := Real.exp (-(α * (Real.pi / 2))) with hq
  have e1 : exp (((Real.pi / 2 : ℝ) : ℂ) * I) = I := by push_cast; exact exp_pi_div_two_mul_I
  have e2 : exp (-(((Real.pi / 2 : ℝ) : ℂ) * I)) = -I := exp_neg_pi_div_two_mul_I
  have e3 : exp (((-(Real.pi / 2) : ℝ) : ℂ) * I) = -I := by
    rw [ofReal_neg, neg_mul]; exact exp_neg_pi_div_two_mul_I
  have e4 : exp (-(((-(Real.pi / 2) : ℝ) : ℂ) * I)) = I := by
    rw [ofReal_neg, neg_mul, neg_neg]; push_cast; exact exp_pi_div_two_mul_I
  have hq' : exp (((-(α * (Real.pi / 2))) : ℝ) : ℂ) = (q : ℂ) := by rw [hq, ofReal_exp]
  have hp' : exp (((α * (Real.pi / 2)) : ℝ) : ℂ) = (p : ℂ) := by rw [hp, ofReal_exp]
  have hp'' : exp (((-(α * (-(Real.pi / 2)))) : ℝ) : ℂ) = (p : ℂ) := by
    rw [hp, ofReal_exp]; congr 2; ring
  have hq'' : exp (((α * (-(Real.pi / 2))) : ℝ) : ℂ) = (q : ℂ) := by
    rw [hq, ofReal_exp]; congr 2; ring
  rw [e1, e2, hq', hp'] at h1
  rw [e3, e4, hp'', hq''] at h2
  have k1 : (q : ℂ) * A = p * B := by linear_combination (-I) * h1 + ((q : ℂ) * A - p * B) * I_sq
  have k2 : (p : ℂ) * A = q * B := by linear_combination I * h2 + ((p : ℂ) * A - q * B) * I_sq
  have k3 : ((p : ℂ) ^ 2 - q ^ 2) * A = 0 := by linear_combination p * k2 - q * k1
  have hne : (p : ℂ) ^ 2 - q ^ 2 ≠ 0 := by
    have hpq : p ^ 2 ≠ q ^ 2 := by
      rw [hp, hq, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      intro h
      have := Real.exp_injective h
      have hpi := Real.pi_pos
      push_cast at this
      have : α * Real.pi = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact hα h
      · exact hpi.ne' h
    intro h
    apply hpq
    have h' : ((p ^ 2 - q ^ 2 : ℝ) : ℂ) = 0 := by push_cast; exact h
    have := ofReal_eq_zero.mp h'
    linarith
  exact (mul_eq_zero.mp k3).resolve_left hne

/-- All nonconstant Fourier coefficients vanish. -/
theorem homCoeff_eq_zero {W : ℂ → ℂ} {D a b : ℝ} (hD : 1 < D)
    (hW : DifferentiableOn ℂ W {Z : ℂ | 0 < Z.re})
    (hhom : ∀ Z : ℂ, 0 < Z.re → W ((D : ℂ) * Z) = (D : ℂ) * W Z)
    (hbd : ∀ Z : ℂ, 0 < Z.re → a * Z.re ≤ (W Z).re ∧ (W Z).re ≤ b * Z.re)
    {k : ℤ} (hk : k ≠ 0) : homCoeff W (Real.log D) k = 0 := by
  have hLpos : 0 < Real.log D := Real.log_pos hD
  set L := Real.log D with hLdef
  set A := homCoeff W L k
  set B := (starRingEnd ℂ) (homCoeff W L (-k))
  set α : ℝ := 2 * Real.pi * k / L with hα
  have hα0 : α ≠ 0 := by
    rw [hα]
    have : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) this) hLpos.ne'
  let f : ℝ → ℂ := fun y => (1 / 2) * (exp (y * I) * exp ((-(α * y)) : ℝ) * A +
      exp (-(y * I)) * exp ((α * y : ℝ)) * B)
  have hf : Continuous f := by fun_prop
  have hg : Continuous (fun y : ℝ => (b - a) / 2 * Real.cos y * L) := by fun_prop
  have hbound : ∀ y ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), ‖f y‖ ≤ (b - a) / 2 * Real.cos y * L := by
    intro y hy
    have hy' : |y| < Real.pi / 2 := abs_lt.mpr hy
    have := norm_coeff_expr_le hD hW hhom hbd hk hy'
    have heq : f y = (1 / 2) * (exp (y * I) * exp ((-(2 * Real.pi * k * y / L) : ℝ)) * A +
        exp (-(y * I)) * exp ((2 * Real.pi * k * y / L : ℝ)) * B) := by
      simp only [f, hα]
      congr 4 <;> ring_nf
    rw [heq]
    exact this
  obtain ⟨hlo, hhi⟩ := norm_le_endpoints_of_Ioo hf hg (by linarith [Real.pi_pos]) hbound
  rw [Real.cos_neg, Real.cos_pi_div_two, mul_zero, zero_mul, norm_le_zero_iff] at hlo
  rw [Real.cos_pi_div_two, mul_zero, zero_mul, norm_le_zero_iff] at hhi
  have h1 := (mul_eq_zero.mp hhi).resolve_left (by norm_num)
  have h2 := (mul_eq_zero.mp hlo).resolve_left (by norm_num)
  exact eq_zero_of_boundary_values hα0 h1 h2

lemma homWeight_zero (L : ℝ) (x : ℝ) : homWeight L 0 x = 1 := by
  unfold homWeight; simp

/-- Fourier uniqueness: the normalized function is constant on the strip. -/
theorem homChi_eq_const {W : ℂ → ℂ} {D a b : ℝ} (hD : 1 < D)
    (hW : DifferentiableOn ℂ W {Z : ℂ | 0 < Z.re})
    (hhom : ∀ Z : ℂ, 0 < Z.re → W ((D : ℂ) * Z) = (D : ℂ) * W Z)
    (hbd : ∀ Z : ℂ, 0 < Z.re → a * Z.re ≤ (W Z).re ∧ (W Z).re ≤ b * Z.re)
    {ζ : ℂ} (hζ : ζ ∈ halfStrip) :
    homChi W ζ = homCoeff W (Real.log D) 0 / (Real.log D : ℂ) := by
  have hLpos : 0 < Real.log D := Real.log_pos hD
  haveI : Fact (0 < Real.log D) := ⟨hLpos⟩
  have hy : |ζ.im| < Real.pi / 2 := hζ
  have hL' : (Real.log D : ℂ) ≠ 0 := by exact_mod_cast hLpos.ne'
  let c : ℂ := homCoeff W (Real.log D) 0 / (Real.log D : ℂ)
  let f : ℝ → ℂ := fun x => homChi W (x + ζ.im * I) - c
  have hper : Function.Periodic f (Real.log D) := by
    intro x
    have hmem : ((x : ℂ) + ζ.im * I) ∈ halfStrip := by
      show |((x : ℂ) + ζ.im * I).im| < Real.pi / 2
      simpa using hy
    show homChi W (((x + Real.log D : ℝ) : ℂ) + ζ.im * I) - c = homChi W ((x : ℂ) + ζ.im * I) - c
    rw [show (((x + Real.log D : ℝ)) : ℂ) + ζ.im * I = ((x : ℂ) + ζ.im * I) + (Real.log D : ℂ) by
      push_cast; ring, homChi_add_log hD hhom hmem]
  have hcont : Continuous f := (continuous_homChi_line hW hy).sub continuous_const
  let F : C(AddCircle (Real.log D), ℂ) := ⟨hper.lift, continuous_coinduced_dom.mpr hcont⟩
  have hFx : ∀ x : ℝ, F (x : AddCircle (Real.log D)) = f x := fun x => rfl
  have hcoeff : ∀ n : ℤ, fourierCoeff F n = 0 := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral _ n 0, zero_add]
    have hint : ∀ x : ℝ, (fourier (-n) (x : AddCircle (Real.log D)) • F (x : AddCircle (Real.log D))) =
        homChi W (x + ζ.im * I) * homWeight (Real.log D) n x - c * homWeight (Real.log D) n x := by
      intro x
      rw [hFx, fourier_coe_apply, smul_eq_mul]
      simp only [f, homWeight]
      ring
    simp_rw [hint]
    have hi1 : IntervalIntegrable (fun x : ℝ => homChi W (x + ζ.im * I) * homWeight (Real.log D) n x)
        volume 0 (Real.log D) :=
      ((continuous_homChi_line hW hy).mul (continuous_homWeight _ n)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x : ℝ => c * homWeight (Real.log D) n x) volume 0 (Real.log D) :=
      (continuous_const.mul (continuous_homWeight _ n)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      integral_homChi_line hD hW hhom n hy]
    by_cases hn : n = 0
    · subst hn
      simp only [homWeight_zero, intervalIntegral.integral_const, sub_zero, Int.cast_zero, mul_zero,
        zero_mul, zero_div, neg_zero, ofReal_zero, exp_zero, one_mul, Complex.real_smul, mul_one]
      simp only [c]
      field_simp
      ring
    · rw [homCoeff_eq_zero hD hW hhom hbd hn, integral_homWeight_eq_zero hLpos.ne' hn]
      simp only [mul_zero, sub_zero, smul_zero]
  have hsum := has_pointwise_sum_fourier_series_of_summable (f := F)
    (by rw [show fourierCoeff F = 0 from funext hcoeff]; exact summable_zero)
    (ζ.re : AddCircle (Real.log D))
  simp_rw [hcoeff, zero_smul] at hsum
  have h0 : F (ζ.re : AddCircle (Real.log D)) = 0 := hsum.unique hasSum_zero
  rw [hFx] at h0
  have hre : ((ζ.re : ℝ) : ℂ) + ζ.im * I = ζ := re_add_im ζ
  simp only [f, hre] at h0
  exact sub_eq_zero.mp h0

/-- **Half-plane rigidity.** A holomorphic map of the right half-plane that commutes with a real
dilation `Z ↦ D Z` (`D > 1`) and whose real part is pinched between two multiples of `Re Z` is a
real multiple of the identity. -/
theorem eq_real_mul_of_homogeneous_of_re_bounds {W : ℂ → ℂ} {D a b : ℝ} (hD : 1 < D)
    (hW : DifferentiableOn ℂ W {Z : ℂ | 0 < Z.re})
    (hhom : ∀ Z : ℂ, 0 < Z.re → W ((D : ℂ) * Z) = (D : ℂ) * W Z)
    (hbd : ∀ Z : ℂ, 0 < Z.re → a * Z.re ≤ (W Z).re ∧ (W Z).re ≤ b * Z.re) :
    ∃ l : ℝ, ∀ Z : ℂ, 0 < Z.re → W Z = l * Z := by
  set c : ℂ := homCoeff W (Real.log D) 0 / (Real.log D : ℂ)
  have hWc : ∀ Z : ℂ, 0 < Z.re → W Z = c * Z := by
    intro Z hZ
    have hZ0 : Z ≠ 0 := by
      intro h; rw [h, zero_re] at hZ; exact lt_irrefl _ hZ
    have hmem : log Z ∈ halfStrip := by
      show |(log Z).im| < Real.pi / 2
      rw [log_im]
      exact abs_arg_lt_pi_div_two_iff.mpr (Or.inl hZ)
    have h := homChi_eq_const hD hW hhom hbd hmem
    unfold homChi at h
    rw [exp_log hZ0] at h
    have hne : exp (-log Z) ≠ 0 := exp_ne_zero _
    rw [exp_neg, exp_log hZ0] at h
    field_simp at h
    show W Z = homCoeff W (Real.log D) 0 / (Real.log D : ℂ) * Z
    rw [h]
    ring
  have hcim : c.im = 0 := by
    by_contra hne
    set t : ℝ := (|b - c.re| + |c.re - a| + 1) / c.im
    have hZ : 0 < ((1 : ℂ) + t * I).re := by simp
    obtain ⟨h1, h2⟩ := hbd _ hZ
    rw [hWc _ hZ] at h1 h2
    have hre1 : ((1 : ℂ) + t * I).re = 1 := by simp
    have hre2 : (c * ((1 : ℂ) + t * I)).re = c.re - c.im * t := by simp
    rw [hre1, hre2] at h1 h2
    have ht : c.im * t = |b - c.re| + |c.re - a| + 1 := by
      simp only [t]; field_simp
    have := le_abs_self (c.re - a)
    have := abs_nonneg (b - c.re)
    linarith
  refine ⟨c.re, fun Z hZ => ?_⟩
  rw [hWc Z hZ]
  congr 1
  exact Complex.ext (by simp) (by simp [hcim])

/-- The small boundary rectangle `0 < Re Z < r`, `|Im Z| < r` of the right half-plane. -/
def boundaryRect (r : ℝ) : Set ℂ := {Z : ℂ | 0 < Z.re ∧ Z.re < r ∧ |Z.im| < r}

lemma isOpen_boundaryRect (r : ℝ) : IsOpen (boundaryRect r) :=
  (isOpen_lt continuous_const continuous_re).and
    ((isOpen_lt continuous_re continuous_const).and
      (isOpen_lt (continuous_abs.comp continuous_im) continuous_const))

lemma div_mem_boundaryRect {D r : ℝ} (hD : 1 < D) {Z : ℂ} (hZ : Z ∈ boundaryRect r) :
    Z / (D : ℂ) ∈ boundaryRect r := by
  obtain ⟨h1, h2, h3⟩ := hZ
  have hD0 : (0 : ℝ) < D := by linarith
  have hre : (Z / (D : ℂ)).re = Z.re / D := by simp
  have him : (Z / (D : ℂ)).im = Z.im / D := by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hre]; positivity
  · rw [hre, div_lt_iff₀ hD0]; nlinarith
  · rw [him, abs_div, abs_of_pos hD0, div_lt_iff₀ hD0]
    nlinarith [abs_nonneg Z.im]

/-- Every point of the half-plane is brought into the boundary rectangle by some power of
`Z ↦ Z / D`. -/
lemma exists_pow_div_mem_boundaryRect {D r : ℝ} (hD : 1 < D) (hr : 0 < r) {Z : ℂ}
    (hZ : 0 < Z.re) : ∃ n : ℕ, ∀ m ≥ n, Z / (D : ℂ) ^ m ∈ boundaryRect r := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((‖Z‖ + 1) / r) hD
  refine ⟨n, fun m hm => ?_⟩
  have hD0 : (0 : ℝ) < D := by linarith
  have hDm : (D : ℝ) ^ n ≤ D ^ m := pow_le_pow_right₀ hD.le hm
  have hpos : (0 : ℝ) < D ^ m := pow_pos hD0 m
  have hbig : ‖Z‖ + 1 < r * D ^ m := by
    have := (div_lt_iff₀ hr).mp hn
    nlinarith
  have hre : (Z / (D : ℂ) ^ m).re = Z.re / D ^ m := by
    rw [← ofReal_pow, div_ofReal_re]
  have him : (Z / (D : ℂ) ^ m).im = Z.im / D ^ m := by
    rw [← ofReal_pow, div_ofReal_im]
  refine ⟨?_, ?_, ?_⟩
  · rw [hre]; positivity
  · rw [hre, div_lt_iff₀ hpos]
    nlinarith [Complex.re_le_norm Z, norm_nonneg Z]
  · rw [him, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
    nlinarith [Complex.abs_im_le_norm Z]

/-- **Local half-plane rigidity**, for any open subset `S` of the half-plane that is invariant
under `Z ↦ Z / D` and absorbs every point of the half-plane under iteration of that map. -/
theorem eq_real_mul_of_local_homogeneous' {W : ℂ → ℂ} {D a b : ℝ} {S : Set ℂ} (hD : 1 < D)
    (hSo : IsOpen S) (hSH : ∀ Z ∈ S, 0 < Z.re) (hSdiv : ∀ Z ∈ S, Z / (D : ℂ) ∈ S)
    (hSabs : ∀ Z : ℂ, 0 < Z.re → ∃ n : ℕ, Z / (D : ℂ) ^ n ∈ S)
    (hW : DifferentiableOn ℂ W S)
    (hhom : ∀ Z ∈ S, (D : ℂ) * Z ∈ S → W ((D : ℂ) * Z) = (D : ℂ) * W Z)
    (hbd : ∀ Z ∈ S, a * Z.re ≤ (W Z).re ∧ (W Z).re ≤ b * Z.re) :
    ∃ l : ℝ, ∀ Z ∈ S, W Z = l * Z := by
  have hD0 : (0 : ℝ) < D := by linarith
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD0.ne'
  have hpow : ∀ Z ∈ S, ∀ m : ℕ, Z / (D : ℂ) ^ m ∈ S := by
    intro Z hZ m
    induction m with
    | zero => simpa using hZ
    | succ k hk => rw [pow_succ, ← div_div]; exact hSdiv _ hk
  have hSabs' : ∀ Z : ℂ, 0 < Z.re → ∃ n : ℕ, ∀ m ≥ n, Z / (D : ℂ) ^ m ∈ S := by
    intro Z hZ
    obtain ⟨n, hn⟩ := hSabs Z hZ
    refine ⟨n, fun m hm => ?_⟩
    have := hpow _ hn (m - n)
    rwa [div_div, ← pow_add, Nat.add_sub_cancel' hm] at this
  -- homogeneity along a whole chain `Z / D ^ m`
  have hchain : ∀ Z ∈ S, ∀ m : ℕ, W Z = (D : ℂ) ^ m * W (Z / (D : ℂ) ^ m) := by
    intro Z hZ m
    induction m with
    | zero => simp
    | succ m ih =>
      have hm := hpow Z hZ m
      have hm1 := hpow Z hZ (m + 1)
      have hstep := hhom _ hm1 (by
        rw [pow_succ, ← div_div, mul_div_cancel₀ _ hDc]; exact hm)
      rw [pow_succ, ← div_div, mul_div_cancel₀ _ hDc] at hstep
      rw [ih, hstep, pow_succ, ← div_div]
      ring
  classical
  let N : ℂ → ℕ := fun Z => if h : 0 < Z.re then Classical.choose (hSabs' Z h) else 0
  have hN : ∀ Z, 0 < Z.re → ∀ m ≥ N Z, Z / (D : ℂ) ^ m ∈ S := by
    intro Z hZ m hm
    have := Classical.choose_spec (hSabs' Z hZ)
    simp only [N, dif_pos hZ] at hm
    exact this m hm
  let Wext : ℂ → ℂ := fun Z => (D : ℂ) ^ N Z * W (Z / (D : ℂ) ^ N Z)
  have hlevel : ∀ Z, 0 < Z.re → ∀ m ≥ N Z, Wext Z = (D : ℂ) ^ m * W (Z / (D : ℂ) ^ m) := by
    intro Z hZ m hm
    have hk := hchain _ (hN Z hZ (N Z) le_rfl) (m - N Z)
    simp only [Wext]
    rw [hk, ← mul_assoc, ← pow_add, div_div, ← pow_add, Nat.add_sub_cancel' hm]
  have hext_eq : ∀ Z ∈ S, Wext Z = W Z := by
    intro Z hZ
    rw [hlevel Z (hSH Z hZ) (N Z) le_rfl, ← hchain Z hZ]
  have hdiff : DifferentiableOn ℂ Wext {Z : ℂ | 0 < Z.re} := by
    intro Z0 hZ0
    set m := N Z0 + 1
    have hopen : IsOpen {Z : ℂ | 0 < Z.re ∧ Z / (D : ℂ) ^ m ∈ S} :=
      (isOpen_lt continuous_const continuous_re).and
        (hSo.preimage (continuous_id.div_const ((D : ℂ) ^ m)))
    have hmem : Z0 ∈ {Z : ℂ | 0 < Z.re ∧ Z / (D : ℂ) ^ m ∈ S} :=
      ⟨hZ0, hN Z0 hZ0 m (Nat.le_succ _)⟩
    have hloc : ∀ᶠ Z in 𝓝 Z0, Wext Z = (D : ℂ) ^ m * W (Z / (D : ℂ) ^ m) := by
      filter_upwards [hopen.mem_nhds hmem] with Z hZ
      have h1 := hlevel Z hZ.1 (max m (N Z)) (le_max_right _ _)
      have h2 := hchain _ hZ.2 (max m (N Z) - m)
      rw [h1, h2, ← mul_assoc, ← pow_add, div_div, ← pow_add,
        Nat.add_sub_cancel' (le_max_left _ _)]
    have hdW : DifferentiableAt ℂ (fun Z => (D : ℂ) ^ m * W (Z / (D : ℂ) ^ m)) Z0 := by
      apply DifferentiableAt.const_mul
      exact (hW.differentiableAt (hSo.mem_nhds hmem.2)).comp Z0
        (differentiableAt_id.div_const _)
    exact (hdW.congr_of_eventuallyEq hloc).differentiableWithinAt
  have hhomext : ∀ Z : ℂ, 0 < Z.re → Wext ((D : ℂ) * Z) = (D : ℂ) * Wext Z := by
    intro Z hZ
    have hDZ : 0 < ((D : ℂ) * Z).re := by
      rw [show ((D : ℂ) * Z).re = D * Z.re by simp]; positivity
    set m := max (N Z) (N ((D : ℂ) * Z) - 1) with hm
    rw [hlevel _ hDZ (m + 1) (by omega), hlevel Z hZ m (le_max_left _ _)]
    rw [pow_succ, show (D : ℂ) * Z / ((D : ℂ) ^ m * D) = Z / (D : ℂ) ^ m by field_simp]
    ring
  have hbdext : ∀ Z : ℂ, 0 < Z.re → a * Z.re ≤ (Wext Z).re ∧ (Wext Z).re ≤ b * Z.re := by
    intro Z hZ
    rw [hlevel Z hZ (N Z) le_rfl]
    set Y := Z / (D : ℂ) ^ N Z
    have hY := hbd Y (hN Z hZ (N Z) le_rfl)
    have hDp : (0 : ℝ) < D ^ N Z := pow_pos hD0 _
    have hre : ((D : ℂ) ^ N Z * W Y).re = D ^ N Z * (W Y).re := by
      rw [← ofReal_pow, re_ofReal_mul]
    have hZre : Z.re = D ^ N Z * Y.re := by
      simp only [Y]
      rw [← ofReal_pow, div_ofReal_re]
      field_simp
    rw [hre, hZre]
    constructor <;> nlinarith [hY.1, hY.2]
  obtain ⟨l, hl⟩ := eq_real_mul_of_homogeneous_of_re_bounds hD hdiff hhomext hbdext
  exact ⟨l, fun Z hZ => by rw [← hext_eq Z hZ, hl Z (hSH Z hZ)]⟩

/-- **Local half-plane rigidity** on a boundary rectangle at `0`. -/
theorem eq_real_mul_of_local_homogeneous {W : ℂ → ℂ} {D a b r : ℝ} (hD : 1 < D) (hr : 0 < r)
    (hW : DifferentiableOn ℂ W (boundaryRect r))
    (hhom : ∀ Z ∈ boundaryRect r, (D : ℂ) * Z ∈ boundaryRect r → W ((D : ℂ) * Z) = (D : ℂ) * W Z)
    (hbd : ∀ Z ∈ boundaryRect r, a * Z.re ≤ (W Z).re ∧ (W Z).re ≤ b * Z.re) :
    ∃ l : ℝ, ∀ Z ∈ boundaryRect r, W Z = l * Z :=
  eq_real_mul_of_local_homogeneous' hD (isOpen_boundaryRect r) (fun Z hZ => hZ.1)
    (fun Z hZ => div_mem_boundaryRect hD hZ)
    (fun Z hZ => let ⟨n, hn⟩ := exists_pow_div_mem_boundaryRect hD hr hZ; ⟨n, hn n le_rfl⟩)
    hW hhom hbd

/-- The horodisc `B(r, r)`, tangent to the imaginary axis at `0`. -/
lemma horodisc_re_pos {r : ℝ} {Z : ℂ} (hZ : Z ∈ Metric.ball (r : ℂ) r) : 0 < Z.re := by
  have h := Metric.mem_ball.mp hZ
  rw [dist_eq_norm] at h
  have := Complex.abs_re_le_norm (Z - r)
  simp only [sub_re, ofReal_re] at this
  have := abs_lt.mp (lt_of_le_of_lt this h)
  linarith

lemma horodisc_div_mem {D r : ℝ} (hD : 1 < D) (hr : 0 < r) {Z : ℂ}
    (hZ : Z ∈ Metric.ball (r : ℂ) r) : Z / (D : ℂ) ∈ Metric.ball (r : ℂ) r := by
  have hD0 : (0 : ℝ) < D := by linarith
  rw [Metric.mem_ball, dist_eq_norm] at hZ ⊢
  -- `|Z - r| < r ↔ |Z|² < 2 r Re Z`, which is preserved by dividing `Z` by `D > 1`
  have key : ∀ Y : ℂ, ‖Y - r‖ < r ↔ ‖Y‖ ^ 2 < 2 * r * Y.re := by
    intro Y
    rw [← sq_lt_sq₀ (norm_nonneg _) hr.le, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
    constructor <;> intro h <;> nlinarith
  rw [key] at hZ ⊢
  have hre : (Z / (D : ℂ)).re = Z.re / D := by simp
  have hnorm : ‖Z / (D : ℂ)‖ = ‖Z‖ / D := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD0]
  rw [hre, hnorm, div_pow]
  have hRe : 0 < Z.re := by nlinarith [sq_nonneg ‖Z‖]
  rw [div_lt_iff₀ (by positivity)]
  have : ‖Z‖ ^ 2 < 2 * r * Z.re := hZ
  calc ‖Z‖ ^ 2 < 2 * r * Z.re := this
    _ ≤ 2 * r * (Z.re / D) * D ^ 2 := by
        rw [show 2 * r * (Z.re / D) * D ^ 2 = 2 * r * Z.re * D by field_simp]
        nlinarith

lemma horodisc_absorbs {D r : ℝ} (hD : 1 < D) (hr : 0 < r) {Z : ℂ} (hZ : 0 < Z.re) :
    ∃ n : ℕ, Z / (D : ℂ) ^ n ∈ Metric.ball (r : ℂ) r := by
  have hD0 : (0 : ℝ) < D := by linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖Z‖ ^ 2 / (2 * r * Z.re)) hD
  refine ⟨n, ?_⟩
  have hDn : (0 : ℝ) < D ^ n := pow_pos hD0 n
  rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hr.le,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : (Z / (D : ℂ) ^ n - r).re = Z.re / D ^ n - r := by
    rw [sub_re, ← ofReal_pow, div_ofReal_re, ofReal_re]
  have him : (Z / (D : ℂ) ^ n - r).im = Z.im / D ^ n := by
    rw [sub_im, ← ofReal_pow, div_ofReal_im, ofReal_im, sub_zero]
  rw [hre, him]
  have hnormsq : ‖Z‖ ^ 2 = Z.re ^ 2 + Z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hbig : ‖Z‖ ^ 2 < 2 * r * Z.re * D ^ n := by
    have := (div_lt_iff₀ (by positivity)).mp hn
    linarith
  have h1 : (Z.re / D ^ n - r) * (Z.re / D ^ n - r) + Z.im / D ^ n * (Z.im / D ^ n) =
      (Z.re ^ 2 + Z.im ^ 2) / (D ^ n) ^ 2 - 2 * r * Z.re / D ^ n + r ^ 2 := by
    field_simp; ring
  rw [h1, ← hnormsq]
  have h2 : ‖Z‖ ^ 2 / (D ^ n) ^ 2 < 2 * r * Z.re / D ^ n := by
    rw [div_lt_div_iff₀ (by positivity) hDn]
    nlinarith
  linarith

/-- **Local half-plane rigidity** on the horodisc `B(r, r)`. -/
theorem eq_real_mul_of_horodisc_homogeneous {W : ℂ → ℂ} {D a b r : ℝ} (hD : 1 < D) (hr : 0 < r)
    (hW : DifferentiableOn ℂ W (Metric.ball (r : ℂ) r))
    (hhom : ∀ Z ∈ Metric.ball (r : ℂ) r, (D : ℂ) * Z ∈ Metric.ball (r : ℂ) r →
      W ((D : ℂ) * Z) = (D : ℂ) * W Z)
    (hbd : ∀ Z ∈ Metric.ball (r : ℂ) r, a * Z.re ≤ (W Z).re ∧ (W Z).re ≤ b * Z.re) :
    ∃ l : ℝ, ∀ Z ∈ Metric.ball (r : ℂ) r, W Z = l * Z :=
  eq_real_mul_of_local_homogeneous' hD Metric.isOpen_ball (fun Z hZ => horodisc_re_pos hZ)
    (fun Z hZ => horodisc_div_mem hD hr hZ) (fun Z hZ => horodisc_absorbs hD hr hZ) hW hhom hbd
end

end Submission.Obl.basin_graph_saturation_local_equations
