import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# Anti-concentration for sums of independent bounded variables

For independent finite random variables `x i` (law `p i`), each of diameter at most `R`,
with total pairwise variance `V = ∑ i ∑ a ∑ b p i a * p i b * (x i a - x i b)^2 > 0`,
every window `|∑ i x i (ω i) - c| ≤ R` has product mass at most `30 * R / √V`.

The proof is entirely finite: the discrete Fejér kernel
`∑_{j,k ≤ N} cos ((j-k) y) = (∑ cos (j y))^2 + (∑ sin (j y))^2 ≥ 0`
dominates the indicator of the window, the Fourier coefficient of the product law factors,
each factor satisfies `‖φ_i(v)‖² ≤ 1 - v² V_i / 3` for `|v| R ≤ 1`, and the resulting
discrete Gaussian sums are bounded by geometric series.
-/

namespace Submission.Obl.br3_finite_bounded_sum_concentration

open Finset Real


theorem sum_sum_cos_sub {α : Type*} (s : Finset α) (w θ : α → ℝ) :
    ∑ a ∈ s, ∑ b ∈ s, w a * w b * Real.cos (θ a - θ b) =
      (∑ a ∈ s, w a * Real.cos (θ a)) ^ 2 + (∑ a ∈ s, w a * Real.sin (θ a)) ^ 2 := by
  simp only [Real.cos_sub, sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The discrete Fejér kernel. -/
noncomputable def fejer (N : ℕ) (y : ℝ) : ℝ :=
  ∑ j ∈ range (N + 1), ∑ k ∈ range (N + 1), Real.cos ((j : ℝ) * y - (k : ℝ) * y)

theorem fejer_nonneg (N : ℕ) (y : ℝ) : 0 ≤ fejer N y := by
  have h := sum_sum_cos_sub (range (N + 1)) (fun _ => (1 : ℝ)) (fun j => (j : ℝ) * y)
  simp only [one_mul] at h
  rw [fejer, h]
  positivity

theorem cos_ge_half {y : ℝ} (hy : |y| ≤ 1) : (1 / 2 : ℝ) ≤ Real.cos y := by
  have h2 := Real.one_sub_sq_div_two_le_cos (x := y)
  have h3 : y ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg y]
  linarith

theorem fejer_lower (N : ℕ) (hN : 0 < N) (y : ℝ) (hy : |y| ≤ 1 / N) :
    ((N : ℝ) + 1) ^ 2 / 2 ≤ fejer N y := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hterm : ∀ j ∈ range (N + 1), ∀ k ∈ range (N + 1),
      (1 / 2 : ℝ) ≤ Real.cos ((j : ℝ) * y - (k : ℝ) * y) := by
    intro j hj k hk
    have hj' : (j : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hk' : (k : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    apply cos_ge_half
    rw [← sub_mul, abs_mul]
    have hd : |(j : ℝ) - k| ≤ N := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    calc |(j : ℝ) - k| * |y| ≤ N * (1 / N) :=
          mul_le_mul hd hy (abs_nonneg _) hNpos.le
      _ = 1 := by field_simp
  calc ((N : ℝ) + 1) ^ 2 / 2 = ∑ j ∈ range (N + 1), ∑ k ∈ range (N + 1), (1 / 2 : ℝ) := by
        simp only [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ fejer N y := sum_le_sum fun j hj => sum_le_sum fun k hk => hterm j hj k hk

theorem cos_le_one_sub {y : ℝ} (hy : |y| ≤ 1) : Real.cos y ≤ 1 - y ^ 2 / 3 := by
  have h := Real.cos_bound hy
  have h4 : |y| ^ 4 ≤ y ^ 2 := by
    have : |y| ^ 4 = |y| ^ 2 * |y| ^ 2 := by ring
    rw [this, sq_abs]
    have : |y| ^ 2 ≤ 1 := by nlinarith [abs_nonneg y]
    rw [sq_abs] at this
    nlinarith [sq_nonneg y]
  have := (abs_le.mp h).2
  nlinarith [sq_nonneg y]



/-- Fourier coefficient of a finite real-weighted family at frequency `v`. -/
noncomputable def phi {Ω : Type*} [Fintype Ω] (p x : Ω → ℝ) (v : ℝ) : ℂ :=
  ∑ a, ((p a : ℝ) : ℂ) * Complex.exp (((v * x a : ℝ) : ℂ) * Complex.I)

theorem phi_re {Ω : Type*} [Fintype Ω] (p x : Ω → ℝ) (v : ℝ) :
    (phi p x v).re = ∑ a, p a * Real.cos (v * x a) := by
  rw [phi, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem phi_im {Ω : Type*} [Fintype Ω] (p x : Ω → ℝ) (v : ℝ) :
    (phi p x v).im = ∑ a, p a * Real.sin (v * x a) := by
  rw [phi, Complex.im_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem norm_phi_sq {Ω : Type*} [Fintype Ω] (p x : Ω → ℝ) (v : ℝ) :
    ‖phi p x v‖ ^ 2 = ∑ a, ∑ b, p a * p b * Real.cos (v * x a - v * x b) := by
  rw [Complex.sq_norm, Complex.normSq_apply, phi_re, phi_im,
    sum_sum_cos_sub univ p (fun a => v * x a)]
  ring

/-- A weighted average of `cos (v * (x - c))` is at most the modulus of `phi`. -/
theorem sum_cos_le_norm_phi {Ω : Type*} [Fintype Ω] (p x : Ω → ℝ) (v c : ℝ) :
    ∑ a, p a * Real.cos (v * (x a - c)) ≤ ‖phi p x v‖ := by
  set A := ∑ a, p a * Real.cos (v * x a)
  set B := ∑ a, p a * Real.sin (v * x a)
  have hsum : ∑ a, p a * Real.cos (v * (x a - c)) = Real.cos (v * c) * A + Real.sin (v * c) * B := by
    simp only [A, B, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show v * (x a - c) = v * x a - v * c by ring, Real.cos_sub]
    ring
  have hnorm : ‖phi p x v‖ ^ 2 = A ^ 2 + B ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, phi_re, phi_im]; ring
  have hcs := Real.cos_sq_add_sin_sq (v * c)
  have hsq : (Real.cos (v * c) * A + Real.sin (v * c) * B) ^ 2 ≤ ‖phi p x v‖ ^ 2 := by
    rw [hnorm]
    nlinarith [sq_nonneg (Real.sin (v * c) * A - Real.cos (v * c) * B)]
  rw [hsum]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2



/-- The Fourier coefficient of a product law factors. -/
theorem phi_pi {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    (p x : ι → Ω → ℝ) (v : ℝ) :
    phi (fun ω : ι → Ω => ∏ i, p i (ω i)) (fun ω => ∑ i, x i (ω i)) v =
      ∏ i, phi (p i) (x i) v := by
  unfold phi
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.prod_mul_distrib, Complex.ofReal_prod, ← Complex.exp_sum]
  congr 2
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]

/-- One bounded factor: its Fourier coefficient decays with its pairwise variance. -/
theorem norm_phi_sq_le {Ω : Type*} [Fintype Ω] (p x : Ω → ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (R v : ℝ)
    (hx : ∀ a b, |x a - x b| ≤ R) (hv : |v| * R ≤ 1) :
    ‖phi p x v‖ ^ 2 ≤ 1 - v ^ 2 * (∑ a, ∑ b, p a * p b * (x a - x b) ^ 2) / 3 := by
  rw [norm_phi_sq]
  have hpt : ∀ a b, p a * p b * Real.cos (v * x a - v * x b) ≤
      p a * p b - v ^ 2 * (p a * p b * (x a - x b) ^ 2) / 3 := by
    intro a b
    have hab : |v * x a - v * x b| ≤ 1 := by
      rw [← mul_sub, abs_mul]
      calc |v| * |x a - x b| ≤ |v| * R := mul_le_mul_of_nonneg_left (hx a b) (abs_nonneg v)
        _ ≤ 1 := hv
    have hc := cos_le_one_sub hab
    have hpp : 0 ≤ p a * p b := mul_nonneg (hp0 a) (hp0 b)
    have : p a * p b * Real.cos (v * x a - v * x b) ≤ p a * p b * (1 - (v * x a - v * x b) ^ 2 / 3) :=
      mul_le_mul_of_nonneg_left hc hpp
    nlinarith
  calc ∑ a, ∑ b, p a * p b * Real.cos (v * x a - v * x b)
      ≤ ∑ a, ∑ b, (p a * p b - v ^ 2 * (p a * p b * (x a - x b) ^ 2) / 3) :=
        sum_le_sum fun a _ => sum_le_sum fun b _ => hpt a b
    _ = (∑ a, p a) * (∑ b, p b) - v ^ 2 * (∑ a, ∑ b, p a * p b * (x a - x b) ^ 2) / 3 := by
        rw [Finset.sum_mul_sum]
        simp only [Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
    _ = 1 - v ^ 2 * (∑ a, ∑ b, p a * p b * (x a - x b) ^ 2) / 3 := by rw [hp1]; ring

/-- The product law's Fourier coefficient has Gaussian decay at low frequency. -/
theorem norm_phi_pi_le {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    (p x : ι → Ω → ℝ) (hp0 : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1) (R v : ℝ)
    (hx : ∀ i a b, |x i a - x i b| ≤ R) (hv : |v| * R ≤ 1) :
    ‖phi (fun ω : ι → Ω => ∏ i, p i (ω i)) (fun ω => ∑ i, x i (ω i)) v‖ ≤
      Real.exp (-(v ^ 2 * (∑ i, ∑ a, ∑ b, p i a * p i b * (x i a - x i b) ^ 2) / 6)) := by
  rw [phi_pi, norm_prod]
  have hsq : (∏ i, ‖phi (p i) (x i) v‖) ^ 2 ≤
      (Real.exp (-(v ^ 2 * (∑ i, ∑ a, ∑ b, p i a * p i b * (x i a - x i b) ^ 2) / 6))) ^ 2 := by
    rw [← Finset.prod_pow, ← Real.exp_nat_mul]
    have : ((2 : ℕ) : ℝ) * -(v ^ 2 * (∑ i, ∑ a, ∑ b, p i a * p i b * (x i a - x i b) ^ 2) / 6) =
        ∑ i, -(v ^ 2 * (∑ a, ∑ b, p i a * p i b * (x i a - x i b) ^ 2) / 3) := by
      rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [this, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun i _ => sq_nonneg _) fun i _ => ?_
    calc ‖phi (p i) (x i) v‖ ^ 2 ≤ 1 - v ^ 2 * (∑ a, ∑ b, p i a * p i b * (x i a - x i b) ^ 2) / 3 :=
          norm_phi_sq_le (p i) (x i) (hp0 i) (hp1 i) R v (hx i) hv
      _ ≤ Real.exp (-(v ^ 2 * (∑ a, ∑ b, p i a * p i b * (x i a - x i b) ^ 2) / 3)) := by
          have := Real.add_one_le_exp (-(v ^ 2 * (∑ a, ∑ b, p i a * p i b * (x i a - x i b) ^ 2) / 3))
          linarith
  exact (pow_le_pow_iff_left₀ (Finset.prod_nonneg fun i _ => norm_nonneg _) (Real.exp_pos _).le
    two_ne_zero).mp hsq



/-- A Gaussian term is dominated by a geometric one. -/
theorem exp_neg_sq_le (a d : ℝ) (ha : 0 < a) (n : ℕ) (hd : |d| = n) :
    Real.exp (-(a * d ^ 2)) ≤ Real.exp 1 * Real.exp (-(2 * Real.sqrt a)) ^ n := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hs : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hd2 : d ^ 2 = (n : ℝ) ^ 2 := by rw [← sq_abs, hd]
  rw [hd2]
  nlinarith [sq_nonneg (Real.sqrt a * n - 1)]

/-- Row sums of a discrete Gaussian kernel. -/
theorem gauss_row_sum (a : ℝ) (ha : 0 < a) (N j : ℕ) (hj : j ≤ N) :
    ∑ k ∈ range (N + 1), Real.exp (-(a * ((j : ℝ) - k) ^ 2)) ≤
      2 * Real.exp 1 * (1 + 1 / (2 * Real.sqrt a)) := by
  set s := Real.sqrt a with hs_def
  have hs : 0 < s := Real.sqrt_pos.mpr ha
  set r := Real.exp (-(2 * s)) with hr_def
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    rw [hr_def, Real.exp_lt_one_iff]; linarith
  have hgeom : ∀ n : ℕ, ∑ i ∈ range n, r ^ i ≤ 1 + 1 / (2 * s) := by
    intro n
    have h1 : ∑ i ∈ range n, r ^ i ≤ r ^ 0 / (1 - r) := by
      rw [range_eq_Ico]; exact geom_sum_Ico_le_of_lt_one hr0 hr1
    have h2 : r ≤ 1 / (1 + 2 * s) := by
      rw [hr_def, Real.exp_neg, ← one_div]
      apply one_div_le_one_div_of_le (by linarith)
      have := Real.add_one_le_exp (2 * s); linarith
    have h3 : 1 / (1 - r) ≤ 1 + 1 / (2 * s) := by
      have hpos : 0 < 1 - r := by linarith
      rw [div_le_iff₀ hpos]
      have : r * (1 + 2 * s) ≤ 1 := by
        rw [le_div_iff₀ (by linarith)] at h2; linarith
      have : (1 + 1 / (2 * s)) * (1 - r) = 1 + 1 / (2 * s) - r * (1 + 2 * s) / (2 * s) := by
        field_simp; ring
      rw [this]
      have : r * (1 + 2 * s) / (2 * s) ≤ 1 / (2 * s) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      linarith
    calc ∑ i ∈ range n, r ^ i ≤ r ^ 0 / (1 - r) := h1
      _ = 1 / (1 - r) := by rw [pow_zero]
      _ ≤ 1 + 1 / (2 * s) := h3
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hj)]
  have hpart1 : ∑ k ∈ range (j + 1), Real.exp (-(a * ((j : ℝ) - k) ^ 2)) ≤
      Real.exp 1 * (1 + 1 / (2 * s)) := by
    calc ∑ k ∈ range (j + 1), Real.exp (-(a * ((j : ℝ) - k) ^ 2))
        ≤ ∑ k ∈ range (j + 1), Real.exp 1 * r ^ (j + 1 - 1 - k) := by
          refine sum_le_sum fun k hk => ?_
          have hk : k ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hk)
          apply exp_neg_sq_le a _ ha
          rw [show j + 1 - 1 - k = j - k by omega, Nat.cast_sub hk]
          exact abs_of_nonneg (by have : (k : ℝ) ≤ j := by exact_mod_cast hk
                                  linarith)
      _ = Real.exp 1 * ∑ k ∈ range (j + 1), r ^ k := by
          rw [← Finset.mul_sum, Finset.sum_range_reflect (fun k => r ^ k) (j + 1)]
      _ ≤ Real.exp 1 * (1 + 1 / (2 * s)) :=
          mul_le_mul_of_nonneg_left (hgeom _) (Real.exp_pos 1).le
  have hpart2 : ∑ k ∈ Ico (j + 1) (N + 1), Real.exp (-(a * ((j : ℝ) - k) ^ 2)) ≤
      Real.exp 1 * (1 + 1 / (2 * s)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    calc ∑ k ∈ range (N + 1 - (j + 1)), Real.exp (-(a * ((j : ℝ) - ((j + 1 + k : ℕ) : ℝ)) ^ 2))
        ≤ ∑ k ∈ range (N + 1 - (j + 1)), Real.exp 1 * r ^ k := by
          refine sum_le_sum fun k _ => ?_
          calc Real.exp (-(a * ((j : ℝ) - ((j + 1 + k : ℕ) : ℝ)) ^ 2))
              ≤ Real.exp 1 * r ^ (k + 1) := by
                apply exp_neg_sq_le a _ ha
                push_cast
                rw [show (j : ℝ) - (j + 1 + k) = -((k : ℝ) + 1) by ring, abs_neg]
                exact abs_of_nonneg (by positivity)
            _ ≤ Real.exp 1 * r ^ k := by
                apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
                exact pow_le_pow_of_le_one hr0 hr1.le (Nat.le_succ k)
      _ = Real.exp 1 * ∑ k ∈ range (N + 1 - (j + 1)), r ^ k := by rw [← Finset.mul_sum]
      _ ≤ Real.exp 1 * (1 + 1 / (2 * s)) :=
          mul_le_mul_of_nonneg_left (hgeom _) (Real.exp_pos 1).le
  linarith


/-- **Anti-concentration** for a sum of independent bounded variables: every
window of half-width `R` (at least the diameter of each summand) has product
mass at most `30 * R / sqrt V`, where `V` is the total pairwise variance. -/
theorem anti_concentration {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    (p x : ι → Ω → ℝ) (hp0 : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1)
    (R : ℝ) (hR : 0 < R) (hx : ∀ i a b, |x i a - x i b| ≤ R)
    (hV : 0 < ∑ i, ∑ a, ∑ b, p i a * p i b * (x i a - x i b) ^ 2) (c : ℝ) :
    ∑ ω ∈ (univ : Finset (ι → Ω)).filter (fun ω => |∑ i, x i (ω i) - c| ≤ R),
        ∏ i, p i (ω i) ≤
      30 * R / Real.sqrt (∑ i, ∑ a, ∑ b, p i a * p i b * (x i a - x i b) ^ 2) := by
  set V := ∑ i, ∑ a, ∑ b, p i a * p i b * (x i a - x i b) ^ 2 with hV_def
  set μ : (ι → Ω) → ℝ := fun ω => ∏ i, p i (ω i) with hμ_def
  set S : (ι → Ω) → ℝ := fun ω => ∑ i, x i (ω i) with hS_def
  have hμ0 : ∀ ω, 0 ≤ μ ω := fun ω => Finset.prod_nonneg fun i _ => hp0 i (ω i)
  have hsqV : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV
  set N : ℕ := ⌈Real.sqrt V / R⌉₊ with hN_def
  have hNpos : 0 < N := Nat.ceil_pos.mpr (div_pos hsqV hR)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hNge : Real.sqrt V / R ≤ N := Nat.le_ceil _
  set h : ℝ := 1 / (N * R) with hh_def
  have hh : 0 < h := by positivity
  set K : ℝ := 2 / ((N : ℝ) + 1) ^ 2 with hK_def
  have hK : 0 ≤ K := by positivity
  -- Step 1: dominate the indicator by the Fejér kernel.
  have step1 : ∑ ω ∈ (univ : Finset (ι → Ω)).filter (fun ω => |S ω - c| ≤ R), μ ω ≤
      ∑ ω, μ ω * (K * fejer N (h * (S ω - c))) := by
    rw [Finset.sum_filter]
    refine sum_le_sum fun ω _ => ?_
    split_ifs with hω
    · have hy : |h * (S ω - c)| ≤ 1 / N := by
        rw [abs_mul, abs_of_pos hh]
        calc h * |S ω - c| ≤ h * R := mul_le_mul_of_nonneg_left hω hh.le
          _ = 1 / N := by rw [hh_def]; field_simp
      have hf := fejer_lower N hNpos _ hy
      have : 1 ≤ K * fejer N (h * (S ω - c)) := by
        rw [hK_def, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      calc μ ω = μ ω * 1 := (mul_one _).symm
        _ ≤ μ ω * (K * fejer N (h * (S ω - c))) := mul_le_mul_of_nonneg_left this (hμ0 ω)
    · exact mul_nonneg (hμ0 ω) (mul_nonneg hK (fejer_nonneg _ _))
  -- Step 2: expand the kernel and use Gaussian decay of the Fourier coefficient.
  set a : ℝ := h ^ 2 * V / 6 with ha_def
  have ha : 0 < a := by positivity
  have step2 : ∑ ω, μ ω * fejer N (h * (S ω - c)) ≤
      ∑ j ∈ range (N + 1), ∑ k ∈ range (N + 1), Real.exp (-(a * ((j : ℝ) - k) ^ 2)) := by
    have hexp : ∑ ω, μ ω * fejer N (h * (S ω - c)) =
        ∑ j ∈ range (N + 1), ∑ k ∈ range (N + 1),
          ∑ ω, μ ω * Real.cos ((((j : ℝ) - k) * h) * (S ω - c)) := by
      simp only [fejer, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ω _ => ?_
      congr 2; ring
    rw [hexp]
    refine sum_le_sum fun j hj => sum_le_sum fun k hk => ?_
    have hj' : (j : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hk' : (k : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    set v : ℝ := ((j : ℝ) - k) * h with hv_def
    have hv : |v| * R ≤ 1 := by
      rw [hv_def, abs_mul, abs_of_pos hh]
      have hd : |(j : ℝ) - k| ≤ N := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      calc |(j : ℝ) - k| * h * R ≤ N * h * R := by
            apply mul_le_mul_of_nonneg_right _ hR.le
            exact mul_le_mul_of_nonneg_right hd hh.le
        _ = 1 := by rw [hh_def]; field_simp
    calc ∑ ω, μ ω * Real.cos (v * (S ω - c)) ≤ ‖phi μ S v‖ := sum_cos_le_norm_phi μ S v c
      _ ≤ Real.exp (-(v ^ 2 * V / 6)) := norm_phi_pi_le p x hp0 hp1 R v hx hv
      _ = Real.exp (-(a * ((j : ℝ) - k) ^ 2)) := by
          congr 1; rw [hv_def, ha_def]; ring
  -- Step 3: the Gaussian row sums.
  have step3 : ∑ j ∈ range (N + 1), ∑ k ∈ range (N + 1), Real.exp (-(a * ((j : ℝ) - k) ^ 2)) ≤
      ((N : ℝ) + 1) * (2 * Real.exp 1 * (1 + 1 / (2 * Real.sqrt a))) := by
    calc ∑ j ∈ range (N + 1), ∑ k ∈ range (N + 1), Real.exp (-(a * ((j : ℝ) - k) ^ 2))
        ≤ ∑ j ∈ range (N + 1), 2 * Real.exp 1 * (1 + 1 / (2 * Real.sqrt a)) :=
          sum_le_sum fun j hj => gauss_row_sum a ha N j (Nat.lt_succ_iff.mp (mem_range.mp hj))
      _ = ((N : ℝ) + 1) * (2 * Real.exp 1 * (1 + 1 / (2 * Real.sqrt a))) := by
          rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  -- Step 4: arithmetic.
  have hsa : h * Real.sqrt V / 3 ≤ Real.sqrt a := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, mul_pow, Real.sq_sqrt hV.le, ha_def]
    have : 0 ≤ h ^ 2 * V := by positivity
    linarith
  have hsa_pos : 0 < h * Real.sqrt V / 3 := by positivity
  have hinv : 1 / (2 * Real.sqrt a) ≤ 3 * N * R / (2 * Real.sqrt V) := by
    calc 1 / (2 * Real.sqrt a) ≤ 1 / (2 * (h * Real.sqrt V / 3)) := by
          apply one_div_le_one_div_of_le (by positivity); linarith
      _ = 3 * N * R / (2 * Real.sqrt V) := by rw [hh_def]; field_simp
  have he : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9; norm_num at this; linarith
  have hN1 : R / Real.sqrt V * Real.sqrt V = R := by field_simp
  have hNinv : 1 / ((N : ℝ) + 1) ≤ R / Real.sqrt V := by
    rw [div_le_div_iff₀ (by positivity) hsqV]
    have := hNge
    rw [div_le_iff₀ hR] at this
    linarith
  have hfrac : (N : ℝ) / ((N : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  calc ∑ ω ∈ (univ : Finset (ι → Ω)).filter (fun ω => |∑ i, x i (ω i) - c| ≤ R), ∏ i, p i (ω i)
      = ∑ ω ∈ (univ : Finset (ι → Ω)).filter (fun ω => |S ω - c| ≤ R), μ ω := rfl
    _ ≤ ∑ ω, μ ω * (K * fejer N (h * (S ω - c))) := step1
    _ = K * ∑ ω, μ ω * fejer N (h * (S ω - c)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => ?_; ring
    _ ≤ K * (((N : ℝ) + 1) * (2 * Real.exp 1 * (1 + 1 / (2 * Real.sqrt a)))) :=
        mul_le_mul_of_nonneg_left (step2.trans step3) hK
    _ = 4 * Real.exp 1 * (1 / ((N : ℝ) + 1)) +
          4 * Real.exp 1 * (1 / ((N : ℝ) + 1)) * (1 / (2 * Real.sqrt a)) := by
        rw [hK_def]; field_simp; ring
    _ ≤ 4 * 3 * (R / Real.sqrt V) + 4 * 3 * (1 / ((N : ℝ) + 1)) * (3 * N * R / (2 * Real.sqrt V)) := by
        have h1 : 0 ≤ 1 / ((N : ℝ) + 1) := by positivity
        have h2 : 0 ≤ 1 / (2 * Real.sqrt a) := by positivity
        gcongr
    _ = 12 * (R / Real.sqrt V) + 18 * ((N : ℝ) / ((N : ℝ) + 1)) * (R / Real.sqrt V) := by
        field_simp; ring
    _ ≤ 12 * (R / Real.sqrt V) + 18 * 1 * (R / Real.sqrt V) := by
        have : 0 ≤ R / Real.sqrt V := by positivity
        gcongr
    _ = 30 * R / Real.sqrt V := by ring

end Submission.Obl.br3_finite_bounded_sum_concentration

open Submission.Obl.br3_finite_bounded_sum_concentration in
theorem Submission.br3_finite_bounded_sum_concentration : ∃ C : ℝ, 0 < C ∧ (∀ (n t : ℕ) (p : Fin t → Fin n → ℝ) (x : Fin t → Fin n → ℝ) (R : ℝ), 0 < R → (∀ i a, 0 ≤ p i a) → (∀ i, ∑ a : Fin n, p i a = 1) → (∀ i a b, |x i a - x i b| ≤ R) → ∀ V : ℝ, V = ∑ i : Fin t, ∑ a : Fin n, ∑ b : Fin n, p i a * p i b * (x i a - x i b)^2 → 0 < V → ∀ c : ℝ, (∑ ω ∈ Finset.univ.filter (fun ω : Fin t → Fin n => |(∑ i : Fin t, x i (ω i)) - c| ≤ R), ∏ i : Fin t, p i (ω i)) ≤ C * R / Real.sqrt V) := by
  refine ⟨30, by norm_num, ?_⟩
  intro n t p x R hR hp0 hp1 hx V hVdef hV c
  subst hVdef
  exact anti_concentration p x hp0 hp1 R hR hx hV c
