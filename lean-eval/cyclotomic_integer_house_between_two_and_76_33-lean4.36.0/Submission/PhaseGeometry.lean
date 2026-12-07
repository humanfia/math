import Mathlib.Algebra.Order.Round
import Submission.PeriodOrbit
import Submission.ShortSums

namespace Submission.PhaseGeometry

lemma exists_two_mul_sub_of_odd (p : ℕ) (hp : Odd p) (l : ℤ) :
    ∃ j q : ℤ, l = 2 * j - (p : ℤ) * q := by
  obtain ⟨s, hs⟩ := hp
  rcases Int.even_or_odd' l with ⟨k, hk | hk⟩
  · exact ⟨k, 0, by simp [hk]⟩
  · refine ⟨k - s, -1, ?_⟩
    rw [hk, hs]
    push_cast
    ring

lemma exists_phase_approximation (p : ℕ) (hp : Odd p) (hp_pos : 0 < p)
    (θ : ℝ) :
    ∃ j q : ℤ,
      |θ + 2 * Real.pi * j / p - q * Real.pi| ≤
        Real.pi / (2 * p) := by
  let a : ℝ := -(p : ℝ) * θ / Real.pi
  let l : ℤ := round a
  obtain ⟨j, q, hl⟩ := exists_two_mul_sub_of_odd p hp l
  refine ⟨j, q, ?_⟩
  have hp_real : (0 : ℝ) < p := by exact_mod_cast hp_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hround : |a - (l : ℝ)| ≤ (1 : ℝ) / 2 := by
    simpa only [l] using (abs_sub_round a)
  have hdelta :
      θ + 2 * Real.pi * (j : ℝ) / p - (q : ℝ) * Real.pi =
        -(Real.pi / p) * (a - (l : ℝ)) := by
    dsimp [a]
    rw [hl]
    push_cast
    field_simp [ne_of_gt hp_real, ne_of_gt hpi]
    ring
  rw [hdelta, abs_mul, abs_neg, abs_of_pos (div_pos hpi hp_real)]
  calc
    Real.pi / (p : ℝ) * |a - (l : ℝ)| ≤
        Real.pi / (p : ℝ) * ((1 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hround (div_nonneg hpi.le hp_real.le)
    _ = Real.pi / (2 * p) := by
      field_simp [ne_of_gt hp_real]

lemma nineteen_twentieths_lt_cos_pi_div_ten :
    (19 : ℝ) / 20 < Real.cos (Real.pi / 10) := by
  have hsqrt_nonneg : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  have hsqrt_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt_lower : (20 : ℝ) / 9 < Real.sqrt 5 := by
    nlinarith
  have hangle_nonneg : 0 ≤ Real.pi / 10 := by positivity
  have hangle_le : Real.pi / 10 ≤ Real.pi / 2 := by
    nlinarith [Real.pi_pos]
  have hcos_nonneg : 0 ≤ Real.cos (Real.pi / 10) :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos], hangle_le⟩
  have hdouble := Real.cos_two_mul (Real.pi / 10)
  rw [show 2 * (Real.pi / 10) = Real.pi / 5 by ring,
    Real.cos_pi_div_five] at hdouble
  nlinarith

lemma norm_root_mul_add_conj
    {p : ℕ} (hp_pos : 0 < p) (j : ℤ) (z : ℂ) :
    let ξ := Complex.exp (2 * Real.pi * Complex.I * (j / p))
    ‖ξ * z + star (ξ * z)‖ =
      2 * ‖z‖ *
        |Real.cos (Complex.arg z + 2 * Real.pi * (j : ℝ) / p)| := by
  dsimp only
  let φ : ℝ := 2 * Real.pi * (j : ℝ) / p
  have hp_real : (0 : ℝ) < p := by exact_mod_cast hp_pos
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (j / p)) =
      Complex.exp ((φ : ℂ) * Complex.I) := by
    dsimp [φ]
    congr 1
    push_cast
    field_simp [ne_of_gt hp_real]
  have hmul :
      Complex.exp (2 * Real.pi * Complex.I * (j / p)) * z =
        (‖z‖ : ℂ) *
          Complex.exp (((Complex.arg z + φ : ℝ) : ℂ) * Complex.I) := by
    calc
      Complex.exp (2 * Real.pi * Complex.I * (j / p)) * z =
          Complex.exp ((φ : ℂ) * Complex.I) * z := by rw [hexp]
      _ = Complex.exp ((φ : ℂ) * Complex.I) *
          ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by
            rw [Complex.norm_mul_exp_arg_mul_I]
      _ = (‖z‖ : ℂ) * (Complex.exp ((φ : ℂ) * Complex.I) *
          Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by ring
      _ = (‖z‖ : ℂ) *
          Complex.exp (((Complex.arg z + φ : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]
            congr 2
            push_cast
            ring
  have hre :
      (Complex.exp (2 * Real.pi * Complex.I * (j / p)) * z).re =
        ‖z‖ * Real.cos (Complex.arg z + φ) := by
    rw [hmul]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.exp_ofReal_mul_I_re]
  have hadd :
      Complex.exp (2 * Real.pi * Complex.I * (j / p)) * z +
          star (Complex.exp (2 * Real.pi * Complex.I * (j / p)) * z) =
        ((2 * (Complex.exp (2 * Real.pi * Complex.I * (j / p)) * z).re : ℝ) :
          ℂ) := by
    exact Complex.add_conj _
  rw [hadd, Complex.norm_real, Real.norm_eq_abs, hre]
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg (norm_nonneg z)]
  dsimp [φ]
  ring

theorem exists_pow_norm_add_conj_ge
    {p : ℕ} [NeZero p] (hp_odd : Odd p) (hp_five : 5 ≤ p)
    {ω z : ℂ} (hω : IsPrimitiveRoot ω p) :
    ∃ k : ℕ, (19 : ℝ) / 10 * ‖z‖ ≤
      ‖ω ^ k * z + star (ω ^ k * z)‖ := by
  obtain ⟨j, q, happrox⟩ :=
    exists_phase_approximation p hp_odd (NeZero.pos p) (Complex.arg z)
  let ξ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (j / p))
  have hξpow : ξ ^ p = 1 := by
    dsimp [ξ]
    rw [← Complex.exp_nat_mul]
    apply (Complex.exp_eq_one_iff).2
    refine ⟨j, ?_⟩
    have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
    field_simp [hp_ne]
  obtain ⟨k, -, hk⟩ := hω.eq_pow_of_pow_eq_one hξpow
  refine ⟨k, ?_⟩
  rw [hk, norm_root_mul_add_conj (NeZero.pos p) j z]
  let δ : ℝ := Complex.arg z + 2 * Real.pi * (j : ℝ) / p -
    (q : ℝ) * Real.pi
  have hδ : |δ| ≤ Real.pi / (2 * p) := by simpa only [δ] using happrox
  have hp_real : (5 : ℝ) ≤ p := by exact_mod_cast hp_five
  have hp_nat : 0 < p := NeZero.pos p
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_nat
  have hδ_ten : |δ| ≤ Real.pi / 10 := by
    calc
      |δ| ≤ Real.pi / (2 * p) := hδ
      _ ≤ Real.pi / 10 := by
        rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * p)
          (by norm_num : (0 : ℝ) < 10)]
        nlinarith [Real.pi_pos]
  have hcos : Real.cos (Real.pi / 10) ≤ Real.cos |δ| := by
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg δ)
      (by nlinarith [Real.pi_pos]) hδ_ten
  rw [Real.cos_abs] at hcos
  have hperiod :
      |Real.cos (Complex.arg z + 2 * Real.pi * (j : ℝ) / p)| =
        |Real.cos δ| := by
    have hangle :
        Complex.arg z + 2 * Real.pi * (j : ℝ) / p =
          δ + (q : ℝ) * Real.pi := by
      dsimp [δ]
      ring
    rw [hangle, Real.cos_add_int_mul_pi, abs_mul]
    simp
  rw [hperiod]
  have hcos_lower : (19 : ℝ) / 20 ≤ |Real.cos δ| := by
    calc
      (19 : ℝ) / 20 ≤ Real.cos (Real.pi / 10) :=
        (nineteen_twentieths_lt_cos_pi_div_ten).le
      _ ≤ Real.cos δ := hcos
      _ ≤ |Real.cos δ| := le_abs_self _
  have hz_nonneg := norm_nonneg z
  nlinarith

lemma exists_phase_near_zero (p : ℕ) (hp_pos : 0 < p) (θ : ℝ) :
    ∃ j : ℤ, |θ + 2 * Real.pi * j / p| ≤ Real.pi / p := by
  let a : ℝ := -(p : ℝ) * θ / (2 * Real.pi)
  let j : ℤ := round a
  refine ⟨j, ?_⟩
  have hp_real : (0 : ℝ) < p := by exact_mod_cast hp_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hround : |a - (j : ℝ)| ≤ (1 : ℝ) / 2 := by
    simpa only [j] using (abs_sub_round a)
  have hdelta : θ + 2 * Real.pi * (j : ℝ) / p =
      -(2 * Real.pi / p) * (a - (j : ℝ)) := by
    dsimp [a]
    field_simp [ne_of_gt hp_real, ne_of_gt hpi]
    ring
  rw [hdelta, abs_mul, abs_neg,
    abs_of_pos (div_pos (mul_pos (by norm_num) hpi) hp_real)]
  calc
    2 * Real.pi / (p : ℝ) * |a - (j : ℝ)| ≤
        2 * Real.pi / (p : ℝ) * ((1 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hround
        (div_nonneg (mul_nonneg (by norm_num) hpi.le) hp_real.le)
    _ = Real.pi / p := by ring

lemma four_fifths_lt_cos_pi_div_five :
    (4 : ℝ) / 5 < Real.cos (Real.pi / 5) := by
  rw [Real.cos_pi_div_five]
  have hsqrt_nonneg : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  have hsqrt_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem exists_pow_add_conj_re_ge
    {p : ℕ} [NeZero p] (hp_five : 5 ≤ p)
    {ω z : ℂ} (hω : IsPrimitiveRoot ω p) :
    ∃ k : ℕ, (8 : ℝ) / 5 * ‖z‖ ≤
      (ω ^ k * z + star (ω ^ k * z)).re := by
  obtain ⟨j, happrox⟩ :=
    exists_phase_near_zero p (NeZero.pos p) (Complex.arg z)
  let ξ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (j / p))
  have hξpow : ξ ^ p = 1 := by
    dsimp [ξ]
    rw [← Complex.exp_nat_mul]
    apply (Complex.exp_eq_one_iff).2
    refine ⟨j, ?_⟩
    have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
    field_simp [hp_ne]
  obtain ⟨k, -, hk⟩ := hω.eq_pow_of_pow_eq_one hξpow
  refine ⟨k, ?_⟩
  have hp_real : (5 : ℝ) ≤ p := by exact_mod_cast hp_five
  have hp_pos : (0 : ℝ) < p := by positivity
  have hangle :
      |Complex.arg z + 2 * Real.pi * (j : ℝ) / p| ≤ Real.pi / 5 := by
    calc
      |Complex.arg z + 2 * Real.pi * (j : ℝ) / p| ≤ Real.pi / p := happrox
      _ ≤ Real.pi / 5 := by
        rw [div_le_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 5)]
        nlinarith [Real.pi_pos]
  have hcos : Real.cos (Real.pi / 5) ≤
      Real.cos (Complex.arg z + 2 * Real.pi * (j : ℝ) / p) := by
    have hcos_abs : Real.cos (Real.pi / 5) ≤
        Real.cos |Complex.arg z + 2 * Real.pi * (j : ℝ) / p| :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by nlinarith [Real.pi_pos]) hangle
    simpa only [Real.cos_abs] using hcos_abs
  have hre :
      (ξ * z + star (ξ * z)).re =
        2 * ‖z‖ *
          Real.cos (Complex.arg z + 2 * Real.pi * (j : ℝ) / p) := by
    let φ : ℝ := 2 * Real.pi * (j : ℝ) / p
    have hexp : ξ = Complex.exp ((φ : ℂ) * Complex.I) := by
      dsimp [ξ, φ]
      congr 1
      push_cast
      field_simp [ne_of_gt hp_pos]
    have hmul : ξ * z = (‖z‖ : ℂ) *
        Complex.exp (((Complex.arg z + φ : ℝ) : ℂ) * Complex.I) := by
      calc
        ξ * z = Complex.exp ((φ : ℂ) * Complex.I) * z := by rw [hexp]
        _ = Complex.exp ((φ : ℂ) * Complex.I) *
            ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by
              rw [Complex.norm_mul_exp_arg_mul_I]
        _ = (‖z‖ : ℂ) * (Complex.exp ((φ : ℂ) * Complex.I) *
            Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by ring
        _ = (‖z‖ : ℂ) *
            Complex.exp (((Complex.arg z + φ : ℝ) : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]
              congr 2
              push_cast
              ring
    have hsingle : (ξ * z).re =
        ‖z‖ * Real.cos (Complex.arg z + φ) := by
      rw [hmul]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.exp_ofReal_mul_I_re]
    have hadd := congrArg Complex.re (Complex.add_conj (ξ * z))
    simp only [Complex.ofReal_re] at hadd
    change (ξ * z + (starRingEnd ℂ) (ξ * z)).re = _
    rw [hadd, hsingle]
    dsimp [φ]
    ring
  rw [hk, hre]
  have hz_nonneg := norm_nonneg z
  nlinarith [four_fifths_lt_cos_pi_div_five]

theorem exists_fourier_pair_norm_ge
    {p : ℕ} [NeZero p] [Fact p.Prime]
    (hp_odd : Odd p) (hp_five : 5 ≤ p)
    {ω : ℂ} (hω : IsPrimitiveRoot ω p)
    (r : ZMod p) (hr : r ≠ 0) (z : ℂ) :
    ∃ k : ZMod p, (19 : ℝ) / 10 * ‖z‖ ≤
      ‖AddChar.zmodChar p hω.pow_eq_one (-(r * k)) * z +
        star (AddChar.zmodChar p hω.pow_eq_one (-(r * k)) * z)‖ := by
  have hcop : r.val.Coprime p := by
    apply Nat.Coprime.symm
    apply (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    intro hdiv
    have hr_val : r.val = 0 := Nat.eq_zero_of_dvd_of_lt hdiv (ZMod.val_lt r)
    exact hr ((ZMod.val_eq_zero r).mp hr_val)
  let ρ : ℂ := ω ^ r.val
  have hρ : IsPrimitiveRoot ρ p := hω.pow_of_coprime r.val hcop
  obtain ⟨j, hj⟩ := exists_pow_norm_add_conj_ge hp_odd hp_five
    (z := z) hρ
  refine ⟨-(j : ZMod p), ?_⟩
  have hchar : AddChar.zmodChar p hω.pow_eq_one
      (-(r * (-(j : ZMod p)))) = ρ ^ j := by
    rw [AddChar.zmodChar_apply]
    dsimp [ρ]
    rw [← pow_mul]
    apply PeriodOrbit.primitiveRoot_pow_eq_of_natCast_eq hω
    simp
  simpa only [hchar] using hj

lemma seventeen_twentieths_lt_cos_pi_div_six :
    (17 : ℝ) / 20 < Real.cos (Real.pi / 6) := by
  rw [Real.cos_pi_div_six]
  have hsqrt_nonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have hsqrt_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem exists_pow_norm_add_conj_ge_seventeen_tenths
    {p : ℕ} [NeZero p] (hp_odd : Odd p) (hp_three : 3 ≤ p)
    {ω z : ℂ} (hω : IsPrimitiveRoot ω p) :
    ∃ k : ℕ, (17 : ℝ) / 10 * ‖z‖ ≤
      ‖ω ^ k * z + star (ω ^ k * z)‖ := by
  obtain ⟨j, q, happrox⟩ :=
    exists_phase_approximation p hp_odd (NeZero.pos p) (Complex.arg z)
  let ξ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (j / p))
  have hξpow : ξ ^ p = 1 := by
    dsimp [ξ]
    rw [← Complex.exp_nat_mul]
    apply (Complex.exp_eq_one_iff).2
    refine ⟨j, ?_⟩
    have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
    field_simp [hp_ne]
  obtain ⟨k, -, hk⟩ := hω.eq_pow_of_pow_eq_one hξpow
  refine ⟨k, ?_⟩
  rw [hk, norm_root_mul_add_conj (NeZero.pos p) j z]
  let δ : ℝ := Complex.arg z + 2 * Real.pi * (j : ℝ) / p -
    (q : ℝ) * Real.pi
  have hδ : |δ| ≤ Real.pi / (2 * p) := by simpa only [δ] using happrox
  have hp_real : (3 : ℝ) ≤ p := by exact_mod_cast hp_three
  have hp_pos : (0 : ℝ) < p := by positivity
  have hδ_six : |δ| ≤ Real.pi / 6 := by
    calc
      |δ| ≤ Real.pi / (2 * p) := hδ
      _ ≤ Real.pi / 6 := by
        rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * p)
          (by norm_num : (0 : ℝ) < 6)]
        nlinarith [Real.pi_pos]
  have hcos : Real.cos (Real.pi / 6) ≤ Real.cos |δ| := by
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg δ)
      (by nlinarith [Real.pi_pos]) hδ_six
  rw [Real.cos_abs] at hcos
  have hperiod :
      |Real.cos (Complex.arg z + 2 * Real.pi * (j : ℝ) / p)| =
        |Real.cos δ| := by
    have hangle :
        Complex.arg z + 2 * Real.pi * (j : ℝ) / p =
          δ + (q : ℝ) * Real.pi := by
      dsimp [δ]
      ring
    rw [hangle, Real.cos_add_int_mul_pi, abs_mul]
    simp
  rw [hperiod]
  have hcos_lower : (17 : ℝ) / 20 ≤ |Real.cos δ| := by
    calc
      (17 : ℝ) / 20 ≤ Real.cos (Real.pi / 6) :=
        seventeen_twentieths_lt_cos_pi_div_six.le
      _ ≤ Real.cos δ := hcos
      _ ≤ |Real.cos δ| := le_abs_self _
  nlinarith [norm_nonneg z]

theorem exists_fourier_pair_norm_ge_seventeen_tenths
    {p : ℕ} [NeZero p] [Fact p.Prime]
    (hp_odd : Odd p) (hp_three : 3 ≤ p)
    {ω : ℂ} (hω : IsPrimitiveRoot ω p)
    (r : ZMod p) (hr : r ≠ 0) (z : ℂ) :
    ∃ k : ZMod p, (17 : ℝ) / 10 * ‖z‖ ≤
      ‖AddChar.zmodChar p hω.pow_eq_one (-(r * k)) * z +
        star (AddChar.zmodChar p hω.pow_eq_one (-(r * k)) * z)‖ := by
  have hcop : r.val.Coprime p := by
    apply Nat.Coprime.symm
    apply (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    intro hdiv
    have hr_val : r.val = 0 := Nat.eq_zero_of_dvd_of_lt hdiv (ZMod.val_lt r)
    exact hr ((ZMod.val_eq_zero r).mp hr_val)
  let ρ : ℂ := ω ^ r.val
  have hρ : IsPrimitiveRoot ρ p := hω.pow_of_coprime r.val hcop
  obtain ⟨j, hj⟩ := exists_pow_norm_add_conj_ge_seventeen_tenths
    hp_odd hp_three (z := z) hρ
  refine ⟨-(j : ZMod p), ?_⟩
  have hchar : AddChar.zmodChar p hω.pow_eq_one
      (-(r * (-(j : ZMod p)))) = ρ ^ j := by
    rw [AddChar.zmodChar_apply]
    dsimp [ρ]
    rw [← pow_mul]
    apply PeriodOrbit.primitiveRoot_pow_eq_of_natCast_eq hω
    simp
  simpa only [hchar] using hj

theorem exists_pow_add_conj_re_ge_one
    {p : ℕ} [NeZero p] (hp_three : 3 ≤ p)
    {ω z : ℂ} (hω : IsPrimitiveRoot ω p) :
    ∃ k : ℕ, ‖z‖ ≤ (ω ^ k * z + star (ω ^ k * z)).re := by
  obtain ⟨j, happrox⟩ :=
    exists_phase_near_zero p (NeZero.pos p) (Complex.arg z)
  let ξ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (j / p))
  have hξpow : ξ ^ p = 1 := by
    dsimp [ξ]
    rw [← Complex.exp_nat_mul]
    apply (Complex.exp_eq_one_iff).2
    refine ⟨j, ?_⟩
    have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
    field_simp [hp_ne]
  obtain ⟨k, -, hk⟩ := hω.eq_pow_of_pow_eq_one hξpow
  refine ⟨k, ?_⟩
  have hp_real : (3 : ℝ) ≤ p := by exact_mod_cast hp_three
  have hp_pos : (0 : ℝ) < p := by positivity
  have hangle :
      |Complex.arg z + 2 * Real.pi * (j : ℝ) / p| ≤ Real.pi / 3 := by
    calc
      |Complex.arg z + 2 * Real.pi * (j : ℝ) / p| ≤ Real.pi / p := happrox
      _ ≤ Real.pi / 3 := by
        rw [div_le_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 3)]
        nlinarith [Real.pi_pos]
  have hcos_abs : Real.cos (Real.pi / 3) ≤
      Real.cos |Complex.arg z + 2 * Real.pi * (j : ℝ) / p| :=
    Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by nlinarith [Real.pi_pos]) hangle
  have hcos : Real.cos (Real.pi / 3) ≤
      Real.cos (Complex.arg z + 2 * Real.pi * (j : ℝ) / p) := by
    simpa only [Real.cos_abs] using hcos_abs
  have hre :
      (ξ * z + star (ξ * z)).re =
        2 * ‖z‖ *
          Real.cos (Complex.arg z + 2 * Real.pi * (j : ℝ) / p) := by
    let φ : ℝ := 2 * Real.pi * (j : ℝ) / p
    have hexp : ξ = Complex.exp ((φ : ℂ) * Complex.I) := by
      dsimp [ξ, φ]
      congr 1
      push_cast
      field_simp [ne_of_gt hp_pos]
    have hmul : ξ * z = (‖z‖ : ℂ) *
        Complex.exp (((Complex.arg z + φ : ℝ) : ℂ) * Complex.I) := by
      calc
        ξ * z = Complex.exp ((φ : ℂ) * Complex.I) * z := by rw [hexp]
        _ = Complex.exp ((φ : ℂ) * Complex.I) *
            ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by
              rw [Complex.norm_mul_exp_arg_mul_I]
        _ = (‖z‖ : ℂ) * (Complex.exp ((φ : ℂ) * Complex.I) *
            Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by ring
        _ = (‖z‖ : ℂ) *
            Complex.exp (((Complex.arg z + φ : ℝ) : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]
              congr 2
              push_cast
              ring
    have hsingle : (ξ * z).re =
        ‖z‖ * Real.cos (Complex.arg z + φ) := by
      rw [hmul]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.exp_ofReal_mul_I_re]
    have hadd := congrArg Complex.re (Complex.add_conj (ξ * z))
    simp only [Complex.ofReal_re] at hadd
    change (ξ * z + (starRingEnd ℂ) (ξ * z)).re = _
    rw [hadd, hsingle]
    dsimp [φ]
    ring
  rw [hk, hre, Real.cos_pi_div_three] at *
  nlinarith [norm_nonneg z]

theorem exists_fourier_pair_re_ge_one
    {p : ℕ} [NeZero p] [Fact p.Prime] (hp_three : 3 ≤ p)
    {ω : ℂ} (hω : IsPrimitiveRoot ω p)
    (r : ZMod p) (hr : r ≠ 0) (z : ℂ) :
    ∃ k : ZMod p, ‖z‖ ≤
      (AddChar.zmodChar p hω.pow_eq_one (-(r * k)) * z +
        star (AddChar.zmodChar p hω.pow_eq_one (-(r * k)) * z)).re := by
  have hcop : r.val.Coprime p := by
    apply Nat.Coprime.symm
    apply (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    intro hdiv
    have hr_val : r.val = 0 := Nat.eq_zero_of_dvd_of_lt hdiv (ZMod.val_lt r)
    exact hr ((ZMod.val_eq_zero r).mp hr_val)
  let ρ : ℂ := ω ^ r.val
  have hρ : IsPrimitiveRoot ρ p := hω.pow_of_coprime r.val hcop
  obtain ⟨j, hj⟩ := exists_pow_add_conj_re_ge_one hp_three (z := z) hρ
  refine ⟨-(j : ZMod p), ?_⟩
  have hchar : AddChar.zmodChar p hω.pow_eq_one
      (-(r * (-(j : ZMod p)))) = ρ ^ j := by
    rw [AddChar.zmodChar_apply]
    dsimp [ρ]
    rw [← pow_mul]
    apply PeriodOrbit.primitiveRoot_pow_eq_of_natCast_eq hω
    simp
  simpa only [hchar] using hj

lemma exists_phase_approximation_avoiding
    (p : ℕ) [NeZero p] (hp_odd : Odd p) (hp_three : 3 ≤ p)
    (θ : ℝ) (e : ZMod p) :
    ∃ j q : ℤ, (j : ZMod p) ≠ e ∧
      |θ + 2 * Real.pi * j / p - q * Real.pi| ≤ Real.pi / p := by
  obtain ⟨j, q, happrox⟩ :=
    exists_phase_approximation p hp_odd (NeZero.pos p) θ
  by_cases hj : (j : ZMod p) ≠ e
  · exact ⟨j, q, hj, happrox.trans (by
      have hp_pos : (0 : ℝ) < p := by positivity
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * p) hp_pos]
      nlinarith [Real.pi_pos])⟩
  push Not at hj
  obtain ⟨s, hs⟩ := hp_odd
  have hs_pos : 0 < s := by omega
  have hs_lt : s < p := by omega
  have hs_ne : (s : ZMod p) ≠ 0 := by
    intro hs0
    have hdiv : p ∣ s := (ZMod.natCast_eq_zero_iff s p).mp hs0
    have : s = 0 := Nat.eq_zero_of_dvd_of_lt hdiv hs_lt
    omega
  let δ : ℝ := θ + 2 * Real.pi * (j : ℝ) / p - (q : ℝ) * Real.pi
  have hδ : |δ| ≤ Real.pi / (2 * p) := by simpa only [δ] using happrox
  have hp_pos : (0 : ℝ) < p := by positivity
  have hhalf : Real.pi / (2 * p) ≤ Real.pi / p := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * p) hp_pos]
    nlinarith [Real.pi_pos]
  by_cases hδnonneg : 0 ≤ δ
  · refine ⟨j + s, q + 1, ?_, ?_⟩
    · push_cast
      rw [hj]
      intro heq
      apply hs_ne
      apply add_left_cancel (a := e)
      simpa using heq
    · have hrewrite :
          θ + 2 * Real.pi * ((j + s : ℤ) : ℝ) / p -
              ((q + 1 : ℤ) : ℝ) * Real.pi = δ - Real.pi / p := by
        dsimp [δ]
        rw [hs]
        push_cast
        field_simp [ne_of_gt hp_pos]
        ring
      rw [hrewrite, abs_le]
      constructor <;> nlinarith [abs_le.mp hδ, hhalf, Real.pi_pos]
  · push Not at hδnonneg
    refine ⟨j - s, q - 1, ?_, ?_⟩
    · push_cast
      rw [hj]
      intro heq
      apply hs_ne
      have hneg : -(s : ZMod p) = 0 := by
        apply add_left_cancel (a := e)
        simpa [sub_eq_add_neg] using heq
      exact neg_eq_zero.mp hneg
    · have hrewrite :
          θ + 2 * Real.pi * ((j - s : ℤ) : ℝ) / p -
              ((q - 1 : ℤ) : ℝ) * Real.pi = δ + Real.pi / p := by
        dsimp [δ]
        rw [hs]
        push_cast
        field_simp [ne_of_gt hp_pos]
        ring
      rw [hrewrite, abs_le]
      constructor <;> nlinarith [abs_le.mp hδ, hhalf, Real.pi_pos]

lemma intCast_eq_of_exp_int_div_eq_pow
    (p : ℕ) [NeZero p] (j : ℤ) (a : ℕ)
    (h : Complex.exp (2 * Real.pi * Complex.I * (j / p)) =
      Complex.exp (2 * Real.pi * Complex.I / p) ^ a) :
    (j : ZMod p) = a := by
  rw [← Complex.exp_nat_mul] at h
  have hp_nat : 0 < p := NeZero.pos p
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_nat
  have hargj : 2 * Real.pi * Complex.I * (j / p) =
      (((2 * Real.pi * (j : ℝ) / p : ℝ) : ℂ) * Complex.I) := by
    push_cast
    field_simp [ne_of_gt hp_pos]
  have harga : (a : ℕ) * (2 * Real.pi * Complex.I / p) =
      (((2 * Real.pi * (a : ℝ) / p : ℝ) : ℂ) * Complex.I) := by
    push_cast
    field_simp [ne_of_gt hp_pos]
  rw [hargj, harga] at h
  obtain ⟨q, hq⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hq' :
      ((2 * Real.pi * (j : ℝ) / p : ℝ) : ℂ) =
        ((2 * Real.pi * (a : ℝ) / p + (q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
    apply mul_right_cancel₀ (by norm_num : Complex.I ≠ 0)
    calc
      ((2 * Real.pi * (j : ℝ) / p : ℝ) : ℂ) * Complex.I =
          ((2 * Real.pi * (a : ℝ) / p : ℝ) : ℂ) * Complex.I +
            (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hq
      _ = ((2 * Real.pi * (a : ℝ) / p + (q : ℝ) *
          (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hscalar : 2 * Real.pi * (j : ℝ) / p =
      2 * Real.pi * (a : ℝ) / p + (q : ℝ) * (2 * Real.pi) :=
    Complex.ofReal_injective hq'
  have hreal : (j : ℝ) = a + q * p := by
    field_simp [ne_of_gt hp_pos] at hscalar
    nlinarith [Real.pi_pos]
  have hint : j = (a : ℤ) + q * p := by exact_mod_cast hreal
  rw [hint]
  push_cast
  simp

lemma seventeen_twentieths_lt_cos_pi_div_seven :
    (17 : ℝ) / 20 < Real.cos (Real.pi / 7) := by
  have hx_ne : (Real.pi / 7 : ℝ) ≠ 0 := by positivity
  have hcos := Real.one_sub_sq_div_two_lt_cos hx_ne
  have hpi_upper := Real.pi_lt_d2
  have hpi_upper' : Real.pi < (63 : ℝ) / 20 := by
    norm_num at hpi_upper ⊢
    exact hpi_upper
  have hsq : Real.pi ^ 2 < ((63 : ℝ) / 20) ^ 2 := by
    have hprod : 0 < ((63 : ℝ) / 20 - Real.pi) *
        ((63 : ℝ) / 20 + Real.pi) :=
      mul_pos (sub_pos.mpr hpi_upper')
        (add_pos (by norm_num) Real.pi_pos)
    nlinarith
  have haux : (17 : ℝ) / 20 < 1 - (Real.pi / 7) ^ 2 / 2 := by
    nlinarith
  exact haux.trans hcos

theorem exists_pow_norm_add_conj_ge_seventeen_tenths_avoiding
    {p : ℕ} [NeZero p] [Fact p.Prime] (hp_seven : 7 ≤ p)
    {ω z : ℂ} (hω : IsPrimitiveRoot ω p) (e : ZMod p) :
    ∃ k : ℕ, (k : ZMod p) ≠ e ∧
      (17 : ℝ) / 10 * ‖z‖ ≤ ‖ω ^ k * z + star (ω ^ k * z)‖ := by
  let η : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hη : IsPrimitiveRoot η p :=
    Complex.isPrimitiveRoot_exp p (NeZero.ne p)
  have hepow : (ω ^ e.val) ^ p = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  obtain ⟨a, -, ha⟩ := hη.eq_pow_of_pow_eq_one hepow
  obtain ⟨j, q, hjne, hj⟩ := exists_phase_approximation_avoiding
    p ((Fact.out : Nat.Prime p).odd_of_ne_two (by omega)) (by omega)
      (Complex.arg z) (a : ZMod p)
  let ξ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (j / p))
  have hξpow : ξ ^ p = 1 := by
    dsimp [ξ]
    rw [← Complex.exp_nat_mul]
    apply (Complex.exp_eq_one_iff).2
    refine ⟨j, ?_⟩
    have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
    field_simp [hp_ne]
  have hξne : ξ ≠ ω ^ e.val := by
    intro hξ
    apply hjne
    apply intCast_eq_of_exp_int_div_eq_pow p j a
    change ξ = η ^ a
    exact hξ.trans ha.symm
  obtain ⟨k, -, hk⟩ := hω.eq_pow_of_pow_eq_one hξpow
  refine ⟨k, ?_, ?_⟩
  · intro hke
    apply hξne
    rw [← hk]
    exact PeriodOrbit.primitiveRoot_pow_eq_of_natCast_eq hω k e.val
      (by simpa using hke)
  · rw [hk, norm_root_mul_add_conj (NeZero.pos p) j z]
    let δ : ℝ := Complex.arg z + 2 * Real.pi * (j : ℝ) / p -
      (q : ℝ) * Real.pi
    have hδ : |δ| ≤ Real.pi / p := by simpa only [δ] using hj
    have hp_real : (7 : ℝ) ≤ p := by exact_mod_cast hp_seven
    have hp_pos : (0 : ℝ) < p := by positivity
    have hδ_seven : |δ| ≤ Real.pi / 7 := by
      calc
        |δ| ≤ Real.pi / p := hδ
        _ ≤ Real.pi / 7 := by
          rw [div_le_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 7)]
          nlinarith [Real.pi_pos]
    have hcos : Real.cos (Real.pi / 7) ≤ Real.cos |δ| :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg δ)
        (by nlinarith [Real.pi_pos]) hδ_seven
    rw [Real.cos_abs] at hcos
    have hperiod :
        |Real.cos (Complex.arg z + 2 * Real.pi * (j : ℝ) / p)| =
          |Real.cos δ| := by
      have hangle :
          Complex.arg z + 2 * Real.pi * (j : ℝ) / p =
            δ + (q : ℝ) * Real.pi := by
        dsimp [δ]
        ring
      rw [hangle, Real.cos_add_int_mul_pi, abs_mul]
      simp
    rw [hperiod]
    have hcos_lower : (17 : ℝ) / 20 ≤ |Real.cos δ| := by
      calc
        (17 : ℝ) / 20 ≤ Real.cos (Real.pi / 7) :=
          seventeen_twentieths_lt_cos_pi_div_seven.le
        _ ≤ Real.cos δ := hcos
        _ ≤ |Real.cos δ| := le_abs_self _
    nlinarith [norm_nonneg z]

theorem exists_fourier_pair_norm_ge_seventeen_tenths_avoiding
    {p : ℕ} [NeZero p] [Fact p.Prime] (hp_seven : 7 ≤ p)
    {ω : ℂ} (hω : IsPrimitiveRoot ω p)
    (r : ZMod p) (hr : r ≠ 0) (z : ℂ) (e : ZMod p) :
    ∃ k : ZMod p, k ≠ e ∧ (17 : ℝ) / 10 * ‖z‖ ≤
      ‖AddChar.zmodChar p hω.pow_eq_one (-(r * k)) * z +
        star (AddChar.zmodChar p hω.pow_eq_one (-(r * k)) * z)‖ := by
  have hcop : r.val.Coprime p := by
    apply Nat.Coprime.symm
    apply (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    intro hdiv
    have hr_val : r.val = 0 := Nat.eq_zero_of_dvd_of_lt hdiv (ZMod.val_lt r)
    exact hr ((ZMod.val_eq_zero r).mp hr_val)
  let ρ : ℂ := ω ^ r.val
  have hρ : IsPrimitiveRoot ρ p := hω.pow_of_coprime r.val hcop
  obtain ⟨j, hjne, hj⟩ :=
    exists_pow_norm_add_conj_ge_seventeen_tenths_avoiding
      hp_seven (z := z) hρ (-e)
  refine ⟨-(j : ZMod p), ?_, ?_⟩
  · intro heq
    apply hjne
    simpa using congrArg Neg.neg heq
  · have hchar : AddChar.zmodChar p hω.pow_eq_one
        (-(r * (-(j : ZMod p)))) = ρ ^ j := by
      rw [AddChar.zmodChar_apply]
      dsimp [ρ]
      rw [← pow_mul]
      apply PeriodOrbit.primitiveRoot_pow_eq_of_natCast_eq hω
      simp
    simpa only [hchar] using hj

theorem exists_pow_norm_add_conj_ge_eight_fifths_avoiding
    {p : ℕ} [NeZero p] [Fact p.Prime] (hp_five : 5 ≤ p)
    {ω z : ℂ} (hω : IsPrimitiveRoot ω p) (e : ZMod p) :
    ∃ k : ℕ, (k : ZMod p) ≠ e ∧
      (8 : ℝ) / 5 * ‖z‖ ≤ ‖ω ^ k * z + star (ω ^ k * z)‖ := by
  let η : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hη : IsPrimitiveRoot η p :=
    Complex.isPrimitiveRoot_exp p (NeZero.ne p)
  have hepow : (ω ^ e.val) ^ p = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  obtain ⟨a, -, ha⟩ := hη.eq_pow_of_pow_eq_one hepow
  obtain ⟨j, q, hjne, hj⟩ := exists_phase_approximation_avoiding
    p ((Fact.out : Nat.Prime p).odd_of_ne_two (by omega)) (by omega)
      (Complex.arg z) (a : ZMod p)
  let ξ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (j / p))
  have hξpow : ξ ^ p = 1 := by
    dsimp [ξ]
    rw [← Complex.exp_nat_mul]
    apply (Complex.exp_eq_one_iff).2
    refine ⟨j, ?_⟩
    have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
    field_simp [hp_ne]
  have hξne : ξ ≠ ω ^ e.val := by
    intro hξ
    apply hjne
    apply intCast_eq_of_exp_int_div_eq_pow p j a
    change ξ = η ^ a
    exact hξ.trans ha.symm
  obtain ⟨k, -, hk⟩ := hω.eq_pow_of_pow_eq_one hξpow
  refine ⟨k, ?_, ?_⟩
  · intro hke
    apply hξne
    rw [← hk]
    exact PeriodOrbit.primitiveRoot_pow_eq_of_natCast_eq hω k e.val
      (by simpa using hke)
  · rw [hk, norm_root_mul_add_conj (NeZero.pos p) j z]
    let δ : ℝ := Complex.arg z + 2 * Real.pi * (j : ℝ) / p -
      (q : ℝ) * Real.pi
    have hδ : |δ| ≤ Real.pi / p := by simpa only [δ] using hj
    have hp_real : (5 : ℝ) ≤ p := by exact_mod_cast hp_five
    have hp_pos : (0 : ℝ) < p := by positivity
    have hδ_five : |δ| ≤ Real.pi / 5 := by
      calc
        |δ| ≤ Real.pi / p := hδ
        _ ≤ Real.pi / 5 := by
          rw [div_le_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 5)]
          nlinarith [Real.pi_pos]
    have hcos : Real.cos (Real.pi / 5) ≤ Real.cos |δ| :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg δ)
        (by nlinarith [Real.pi_pos]) hδ_five
    rw [Real.cos_abs] at hcos
    have hperiod :
        |Real.cos (Complex.arg z + 2 * Real.pi * (j : ℝ) / p)| =
          |Real.cos δ| := by
      have hangle :
          Complex.arg z + 2 * Real.pi * (j : ℝ) / p =
            δ + (q : ℝ) * Real.pi := by
        dsimp [δ]
        ring
      rw [hangle, Real.cos_add_int_mul_pi, abs_mul]
      simp
    rw [hperiod]
    have hcos_lower : (4 : ℝ) / 5 ≤ |Real.cos δ| := by
      calc
        (4 : ℝ) / 5 ≤ Real.cos (Real.pi / 5) :=
          four_fifths_lt_cos_pi_div_five.le
        _ ≤ Real.cos δ := hcos
        _ ≤ |Real.cos δ| := le_abs_self _
    nlinarith [norm_nonneg z]

theorem exists_fourier_pair_norm_ge_eight_fifths_avoiding
    {p : ℕ} [NeZero p] [Fact p.Prime] (hp_five : 5 ≤ p)
    {ω : ℂ} (hω : IsPrimitiveRoot ω p)
    (r : ZMod p) (hr : r ≠ 0) (z : ℂ) (e : ZMod p) :
    ∃ k : ZMod p, k ≠ e ∧ (8 : ℝ) / 5 * ‖z‖ ≤
      ‖AddChar.zmodChar p hω.pow_eq_one (-(r * k)) * z +
        star (AddChar.zmodChar p hω.pow_eq_one (-(r * k)) * z)‖ := by
  have hcop : r.val.Coprime p := by
    apply Nat.Coprime.symm
    apply (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    intro hdiv
    have hr_val : r.val = 0 := Nat.eq_zero_of_dvd_of_lt hdiv (ZMod.val_lt r)
    exact hr ((ZMod.val_eq_zero r).mp hr_val)
  let ρ : ℂ := ω ^ r.val
  have hρ : IsPrimitiveRoot ρ p := hω.pow_of_coprime r.val hcop
  obtain ⟨j, hjne, hj⟩ :=
    exists_pow_norm_add_conj_ge_eight_fifths_avoiding
      hp_five (z := z) hρ (-e)
  refine ⟨-(j : ZMod p), ?_, ?_⟩
  · intro heq
    apply hjne
    simpa using congrArg Neg.neg heq
  · have hchar : AddChar.zmodChar p hω.pow_eq_one
        (-(r * (-(j : ZMod p)))) = ρ ^ j := by
      rw [AddChar.zmodChar_apply]
      dsimp [ρ]
      rw [← pow_mul]
      apply PeriodOrbit.primitiveRoot_pow_eq_of_natCast_eq hω
      simp
    simpa only [hchar] using hj

lemma exists_phase_near_zero_avoiding
    (p : ℕ) [NeZero p] [Fact p.Prime] (hp_three : 3 ≤ p)
    (θ : ℝ) (e : ZMod p) :
    ∃ j : ℤ, (j : ZMod p) ≠ e ∧
      |θ + 2 * Real.pi * j / p| ≤ 2 * Real.pi / p := by
  obtain ⟨j, hj⟩ := exists_phase_near_zero p (NeZero.pos p) θ
  by_cases hje : (j : ZMod p) ≠ e
  · exact ⟨j, hje, hj.trans (by
      have hp_pos : (0 : ℝ) < p := by positivity
      rw [div_le_div_iff₀ hp_pos hp_pos]
      nlinarith [Real.pi_pos])⟩
  push Not at hje
  let δ : ℝ := θ + 2 * Real.pi * (j : ℝ) / p
  have hδ : |δ| ≤ Real.pi / p := by simpa only [δ] using hj
  have hp_pos : (0 : ℝ) < p := by positivity
  by_cases hδnonneg : 0 ≤ δ
  · refine ⟨j - 1, ?_, ?_⟩
    · push_cast
      rw [hje]
      intro heq
      simp [sub_eq_add_neg] at heq
    · have hrewrite :
          θ + 2 * Real.pi * ((j - 1 : ℤ) : ℝ) / p =
            δ - 2 * Real.pi / p := by
        dsimp [δ]
        push_cast
        field_simp [ne_of_gt hp_pos]
        ring
      rw [hrewrite, abs_le]
      have htwice : 2 * Real.pi / p = 2 * (Real.pi / p) := by ring
      rw [htwice]
      constructor <;> nlinarith [abs_le.mp hδ]
  · push Not at hδnonneg
    refine ⟨j + 1, ?_, ?_⟩
    · push_cast
      rw [hje]
      intro heq
      simp at heq
    · have hrewrite :
          θ + 2 * Real.pi * ((j + 1 : ℤ) : ℝ) / p =
            δ + 2 * Real.pi / p := by
        dsimp [δ]
        push_cast
        field_simp [ne_of_gt hp_pos]
        ring
      rw [hrewrite, abs_le]
      have htwice : 2 * Real.pi / p = 2 * (Real.pi / p) := by ring
      rw [htwice]
      constructor <;> nlinarith [abs_le.mp hδ]

lemma root_mul_add_conj_re
    {p : ℕ} (hp_pos : 0 < p) (j : ℤ) (z : ℂ) :
    let ξ := Complex.exp (2 * Real.pi * Complex.I * (j / p))
    (ξ * z + star (ξ * z)).re =
      2 * ‖z‖ * Real.cos (Complex.arg z + 2 * Real.pi * (j : ℝ) / p) := by
  dsimp only
  let φ : ℝ := 2 * Real.pi * (j : ℝ) / p
  have hp_real : (0 : ℝ) < p := by exact_mod_cast hp_pos
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (j / p)) =
      Complex.exp ((φ : ℂ) * Complex.I) := by
    dsimp [φ]
    congr 1
    push_cast
    field_simp [ne_of_gt hp_real]
  have hmul :
      Complex.exp (2 * Real.pi * Complex.I * (j / p)) * z =
        (‖z‖ : ℂ) *
          Complex.exp (((Complex.arg z + φ : ℝ) : ℂ) * Complex.I) := by
    calc
      Complex.exp (2 * Real.pi * Complex.I * (j / p)) * z =
          Complex.exp ((φ : ℂ) * Complex.I) * z := by rw [hexp]
      _ = Complex.exp ((φ : ℂ) * Complex.I) *
          ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by
            rw [Complex.norm_mul_exp_arg_mul_I]
      _ = (‖z‖ : ℂ) * (Complex.exp ((φ : ℂ) * Complex.I) *
          Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by ring
      _ = (‖z‖ : ℂ) *
          Complex.exp (((Complex.arg z + φ : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]
            congr 2
            push_cast
            ring
  have hsingle :
      (Complex.exp (2 * Real.pi * Complex.I * (j / p)) * z).re =
        ‖z‖ * Real.cos (Complex.arg z + φ) := by
    rw [hmul]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.exp_ofReal_mul_I_re]
  have hadd := congrArg Complex.re
    (Complex.add_conj (Complex.exp (2 * Real.pi * Complex.I * (j / p)) * z))
  simp only [Complex.ofReal_re] at hadd
  change (Complex.exp (2 * Real.pi * Complex.I * (j / p)) * z +
      (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I * (j / p)) * z)).re = _
  rw [hadd, hsingle]
  dsimp [φ]
  ring

lemma five_sixths_lt_cos_two_pi_div_eleven :
    (5 : ℝ) / 6 < Real.cos (2 * Real.pi / 11) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hx_ne : (2 * Real.pi / 11 : ℝ) ≠ 0 := by positivity
  have hcos := Real.one_sub_sq_div_two_lt_cos hx_ne
  have hpi_upper := Real.pi_lt_d2
  have hsq : Real.pi ^ 2 < ((63 : ℝ) / 20) ^ 2 := by
    norm_num at hpi_upper
    nlinarith
  have haux : (5 : ℝ) / 6 < 1 - (2 * Real.pi / 11) ^ 2 / 2 := by
    nlinarith
  exact haux.trans hcos

theorem exists_pow_add_conj_re_ge_five_thirds_avoiding
    {p : ℕ} [NeZero p] [Fact p.Prime] (hp_eleven : 11 ≤ p)
    {ω z : ℂ} (hω : IsPrimitiveRoot ω p) (e : ZMod p) :
    ∃ k : ℕ, (k : ZMod p) ≠ e ∧
      (5 : ℝ) / 3 * ‖z‖ ≤ (ω ^ k * z + star (ω ^ k * z)).re := by
  let η : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hη : IsPrimitiveRoot η p :=
    Complex.isPrimitiveRoot_exp p (NeZero.ne p)
  have hepow : (ω ^ e.val) ^ p = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  obtain ⟨a, -, ha⟩ := hη.eq_pow_of_pow_eq_one hepow
  obtain ⟨j, hjne, hj⟩ := exists_phase_near_zero_avoiding
    p (by omega) (Complex.arg z) (a : ZMod p)
  let ξ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (j / p))
  have hξpow : ξ ^ p = 1 := by
    dsimp [ξ]
    rw [← Complex.exp_nat_mul]
    apply (Complex.exp_eq_one_iff).2
    refine ⟨j, ?_⟩
    have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
    field_simp [hp_ne]
  have hξne : ξ ≠ ω ^ e.val := by
    intro hξ
    apply hjne
    apply intCast_eq_of_exp_int_div_eq_pow p j a
    change ξ = η ^ a
    exact hξ.trans ha.symm
  obtain ⟨k, -, hk⟩ := hω.eq_pow_of_pow_eq_one hξpow
  refine ⟨k, ?_, ?_⟩
  · intro hke
    apply hξne
    rw [← hk]
    exact PeriodOrbit.primitiveRoot_pow_eq_of_natCast_eq hω k e.val
      (by simpa using hke)
  · rw [hk, root_mul_add_conj_re (NeZero.pos p) j z]
    have hp_real : (11 : ℝ) ≤ p := by exact_mod_cast hp_eleven
    have hp_pos : (0 : ℝ) < p := by positivity
    have hangle :
        |Complex.arg z + 2 * Real.pi * (j : ℝ) / p| ≤
          2 * Real.pi / 11 := by
      calc
        |Complex.arg z + 2 * Real.pi * (j : ℝ) / p| ≤
            2 * Real.pi / p := hj
        _ ≤ 2 * Real.pi / 11 := by
          rw [div_le_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 11)]
          nlinarith [Real.pi_pos]
    have hcos_abs : Real.cos (2 * Real.pi / 11) ≤
        Real.cos |Complex.arg z + 2 * Real.pi * (j : ℝ) / p| :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by nlinarith [Real.pi_pos]) hangle
    have hcos : Real.cos (2 * Real.pi / 11) ≤
        Real.cos (Complex.arg z + 2 * Real.pi * (j : ℝ) / p) := by
      simpa only [Real.cos_abs] using hcos_abs
    nlinarith [five_sixths_lt_cos_two_pi_div_eleven, norm_nonneg z]

theorem exists_fourier_pair_re_ge_five_thirds_avoiding
    {p : ℕ} [NeZero p] [Fact p.Prime] (hp_eleven : 11 ≤ p)
    {ω : ℂ} (hω : IsPrimitiveRoot ω p)
    (r : ZMod p) (hr : r ≠ 0) (z : ℂ) (e : ZMod p) :
    ∃ k : ZMod p, k ≠ e ∧ (5 : ℝ) / 3 * ‖z‖ ≤
      (AddChar.zmodChar p hω.pow_eq_one (-(r * k)) * z +
        star (AddChar.zmodChar p hω.pow_eq_one (-(r * k)) * z)).re := by
  have hcop : r.val.Coprime p := by
    apply Nat.Coprime.symm
    apply (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    intro hdiv
    have hr_val : r.val = 0 := Nat.eq_zero_of_dvd_of_lt hdiv (ZMod.val_lt r)
    exact hr ((ZMod.val_eq_zero r).mp hr_val)
  let ρ : ℂ := ω ^ r.val
  have hρ : IsPrimitiveRoot ρ p := hω.pow_of_coprime r.val hcop
  obtain ⟨j, hjne, hj⟩ := exists_pow_add_conj_re_ge_five_thirds_avoiding
    hp_eleven (z := z) hρ (-e)
  refine ⟨-(j : ZMod p), ?_, ?_⟩
  · intro hje
    apply hjne
    simpa using congrArg Neg.neg hje
  · have hchar : AddChar.zmodChar p hω.pow_eq_one
        (-(r * (-(j : ZMod p)))) = ρ ^ j := by
      rw [AddChar.zmodChar_apply]
      dsimp [ρ]
      rw [← pow_mul]
      apply PeriodOrbit.primitiveRoot_pow_eq_of_natCast_eq hω
      simp
    simpa only [hchar] using hj

end Submission.PhaseGeometry
