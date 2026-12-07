import Submission.PhaseGeometry

namespace Submission.PhaseFour

open scoped ZMod
open AddChar ZMod

noncomputable def phase {p : ℕ} [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (r : ZMod p) (z : ℂ) (q : ZMod p) : ℂ :=
  AddChar.zmodChar p hω.pow_eq_one (-(r * q)) * z

noncomputable def pair {p : ℕ} [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (r : ZMod p) (z : ℂ) (q : ZMod p) : ℂ :=
  phase hω r z q + phase hω (-r) (star z) q

lemma phase_mul {p : ℕ} [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (r s : ZMod p) (z w : ℂ) (q : ZMod p) :
    phase hω r z q * phase hω s w q = phase hω (r + s) (z * w) q := by
  dsimp only [phase]
  calc
    AddChar.zmodChar p hω.pow_eq_one (-(r * q)) * z *
          (AddChar.zmodChar p hω.pow_eq_one (-(s * q)) * w) =
        (AddChar.zmodChar p hω.pow_eq_one (-(r * q)) *
            AddChar.zmodChar p hω.pow_eq_one (-(s * q))) * (z * w) := by ring
    _ = _ := by
      rw [← map_add_eq_mul]
      congr 1
      ring_nf

lemma star_phase {p : ℕ} [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (r : ZMod p) (z : ℂ) (q : ZMod p) :
    star (phase hω r z q) = phase hω (-r) (star z) q := by
  dsimp only [phase]
  change (starRingEnd ℂ)
      (AddChar.zmodChar p hω.pow_eq_one (-(r * q)) * z) =
    AddChar.zmodChar p hω.pow_eq_one (-(-r * q)) * (starRingEnd ℂ) z
  rw [map_mul, PeriodEnergy.star_zmodChar hω]
  congr 1
  ring_nf

lemma star_pair {p : ℕ} [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (r : ZMod p) (z : ℂ) (q : ZMod p) :
    star (pair hω r z q) = pair hω r z q := by
  rw [pair, star_add, star_phase, star_phase]
  simp only [neg_neg, star_star]
  ring

lemma phase_zero {p : ℕ} [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (z : ℂ) (q : ZMod p) :
    phase hω 0 z q = z := by simp [phase]

lemma sum_phase {p : ℕ} [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (r : ZMod p) (z : ℂ) :
    ∑ q : ZMod p, phase hω r z q = if r = 0 then p * z else 0 := by
  classical
  let χ : AddChar (ZMod p) ℂ := AddChar.zmodChar p hω.pow_eq_one
  have hχ_primitive : χ.IsPrimitive := by
    simpa [χ] using AddChar.zmodChar_primitive_of_primitive_root p hω
  by_cases hr : r = 0
  · subst r
    simp [phase]
  · rw [if_neg hr]
    change (∑ q : ZMod p, χ (-(r * q)) * z) = 0
    rw [← Finset.sum_mul]
    have hsum : ∑ q : ZMod p, χ ((-r) * q) = 0 := by
      simpa [mul_comm] using
        AddChar.sum_eq_zero_of_ne_one (hχ_primitive (neg_ne_zero.mpr hr))
    have hsum' : ∑ q : ZMod p, χ (-(r * q)) = 0 := by
      simpa only [neg_mul] using hsum
    rw [hsum', zero_mul]

lemma mul_star_eq_one_of_normSq_eq_one {z : ℂ}
    (hz : Complex.normSq z = 1) :
    z * star z = 1 := by
  calc
    z * star z = star z * z := mul_comm _ _
    _ = (Complex.normSq z : ℂ) :=
      Complex.normSq_eq_conj_mul_self.symm
    _ = 1 := by rw [hz]; norm_num

lemma phase_normSq_eq_one {p : ℕ} [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (r : ZMod p) (z : ℂ)
    (hz : Complex.normSq z = 1) (q : ZMod p) :
    Complex.normSq (phase hω r z q) = 1 := by
  let χ : AddChar (ZMod p) ℂ := AddChar.zmodChar p hω.pow_eq_one
  have hpow : (χ (-(r * q))) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    simp
  have hnorm : ‖χ (-(r * q))‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one hpow (NeZero.ne p)
  rw [phase, Complex.normSq_mul, hz, mul_one, Complex.normSq_eq_norm_sq,
    hnorm]
  norm_num

lemma phase_pow_two {p : ℕ} [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (r : ZMod p) (z : ℂ) (q : ZMod p) :
    phase hω r z q ^ 2 = phase hω (r + r) (z ^ 2) q := by
  rw [pow_two, phase_mul, pow_two]

lemma phase_pow_three {p : ℕ} [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (r : ZMod p) (z : ℂ) (q : ZMod p) :
    phase hω r z q ^ 3 = phase hω (r + r + r) (z ^ 3) q := by
  rw [pow_succ, phase_pow_two, phase_mul, pow_succ]
  congr 1

lemma phase_pow_four {p : ℕ} [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (r : ZMod p) (z : ℂ) (q : ZMod p) :
    phase hω r z q ^ 4 =
      phase hω (r + r + r + r) (z ^ 4) q := by
  rw [show phase hω r z q ^ 4 = phase hω r z q ^ 3 * phase hω r z q by ring,
    phase_pow_three, phase_mul]
  congr 1

lemma pair_sq {p : ℕ} [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (r : ZMod p) (z : ℂ)
    (hz : Complex.normSq z = 1) (q : ZMod p) :
    pair hω r z q ^ 2 =
      phase hω (r + r) (z ^ 2) q + 2 +
        phase hω (-(r + r)) ((star z) ^ 2) q := by
  have hprod : phase hω r z q * phase hω (-r) (star z) q = 1 := by
    rw [phase_mul]
    rw [show r + -r = 0 by abel, mul_star_eq_one_of_normSq_eq_one hz]
    simp [phase_zero]
  rw [pair]
  calc
    (phase hω r z q + phase hω (-r) (star z) q) ^ 2 =
        phase hω r z q ^ 2 +
          2 * (phase hω r z q * phase hω (-r) (star z) q) +
          phase hω (-r) (star z) q ^ 2 := by ring
    _ = _ := by rw [hprod, phase_pow_two, phase_pow_two]; congr 2 <;> ring

lemma pair_cube {p : ℕ} [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (r : ZMod p) (z : ℂ)
    (hz : Complex.normSq z = 1) (q : ZMod p) :
    pair hω r z q ^ 3 =
      phase hω (r + r + r) (z ^ 3) q + 3 * phase hω r z q +
        3 * phase hω (-r) (star z) q +
          phase hω (-(r + r + r)) ((star z) ^ 3) q := by
  let y : ℂ := phase hω r z q
  let y' : ℂ := phase hω (-r) (star z) q
  have hprod : y * y' = 1 := by
    dsimp only [y, y']
    rw [phase_mul]
    rw [show r + -r = 0 by abel, mul_star_eq_one_of_normSq_eq_one hz]
    simp [phase_zero]
  have hcubic : (y + y') ^ 3 = y ^ 3 + 3 * y + 3 * y' + y' ^ 3 := by
    calc
      (y + y') ^ 3 = y ^ 3 + 3 * (y * y') * y +
          3 * (y * y') * y' + y' ^ 3 := by ring
      _ = _ := by rw [hprod]; ring
  rw [pair]
  change (y + y') ^ 3 = _
  rw [hcubic]
  dsimp only [y, y']
  rw [phase_pow_three, phase_pow_three]
  congr 2
  all_goals ring

lemma pair_fourth {p : ℕ} [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (r : ZMod p) (z : ℂ)
    (hz : Complex.normSq z = 1) (q : ZMod p) :
    pair hω r z q ^ 4 =
      phase hω (r + r + r + r) (z ^ 4) q +
        4 * phase hω (r + r) (z ^ 2) q + 6 +
        4 * phase hω (-(r + r)) ((star z) ^ 2) q +
      phase hω (-(r + r + r + r)) ((star z) ^ 4) q := by
  let y : ℂ := phase hω r z q
  let y' : ℂ := phase hω (-r) (star z) q
  have hprod : y * y' = 1 := by
    dsimp only [y, y']
    rw [phase_mul]
    rw [show r + -r = 0 by abel, mul_star_eq_one_of_normSq_eq_one hz]
    simp [phase_zero]
  have hquartic : (y + y') ^ 4 =
      y ^ 4 + 4 * y ^ 2 + 6 + 4 * y' ^ 2 + y' ^ 4 := by
    calc
      (y + y') ^ 4 = y ^ 4 + 4 * (y * y') * y ^ 2 +
          6 * (y * y') ^ 2 + 4 * (y * y') * y' ^ 2 + y' ^ 4 := by ring
      _ = _ := by rw [hprod]; ring
  rw [pair]
  change (y + y') ^ 4 = _
  rw [hquartic]
  dsimp only [y, y']
  rw [phase_pow_four, phase_pow_two, phase_pow_two, phase_pow_four]
  congr 2
  all_goals ring

lemma pair_sq_general {p : ℕ} [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (r : ZMod p) (z : ℂ) (q : ZMod p) :
    pair hω r z q ^ 2 =
      phase hω (r + r) (z ^ 2) q + 2 * Complex.normSq z +
        phase hω (-(r + r)) ((star z) ^ 2) q := by
  have hprod : phase hω r z q * phase hω (-r) (star z) q =
      (Complex.normSq z : ℂ) := by
    rw [phase_mul]
    rw [show r + -r = 0 by abel]
    simp only [phase_zero]
    calc
      z * star z = star z * z := mul_comm _ _
      _ = (Complex.normSq z : ℂ) :=
        Complex.normSq_eq_conj_mul_self.symm
  rw [pair]
  calc
    (phase hω r z q + phase hω (-r) (star z) q) ^ 2 =
        phase hω r z q ^ 2 +
          2 * (phase hω r z q * phase hω (-r) (star z) q) +
          phase hω (-r) (star z) q ^ 2 := by ring
    _ = _ := by
      rw [hprod, phase_pow_two, phase_pow_two]
      congr 2
      all_goals ring

lemma pair_fourth_general {p : ℕ} [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (r : ZMod p) (z : ℂ) (q : ZMod p) :
    pair hω r z q ^ 4 =
      phase hω (r + r + r + r) (z ^ 4) q +
        4 * Complex.normSq z * phase hω (r + r) (z ^ 2) q +
        6 * (Complex.normSq z : ℂ) ^ 2 +
        4 * Complex.normSq z * phase hω (-(r + r)) ((star z) ^ 2) q +
      phase hω (-(r + r + r + r)) ((star z) ^ 4) q := by
  let y : ℂ := phase hω r z q
  let y' : ℂ := phase hω (-r) (star z) q
  let R : ℂ := Complex.normSq z
  have hprod : y * y' = R := by
    dsimp only [y, y', R]
    rw [phase_mul]
    rw [show r + -r = 0 by abel]
    simp only [phase_zero]
    calc
      z * star z = star z * z := mul_comm _ _
      _ = (Complex.normSq z : ℂ) :=
        Complex.normSq_eq_conj_mul_self.symm
  have hquartic : (y + y') ^ 4 =
      y ^ 4 + 4 * R * y ^ 2 + 6 * R ^ 2 + 4 * R * y' ^ 2 + y' ^ 4 := by
    calc
      (y + y') ^ 4 = y ^ 4 + 4 * (y * y') * y ^ 2 +
          6 * (y * y') ^ 2 + 4 * (y * y') * y' ^ 2 + y' ^ 4 := by ring
      _ = _ := by rw [hprod]
  rw [pair]
  change (y + y') ^ 4 = _
  rw [hquartic]
  dsimp only [y, y', R]
  rw [phase_pow_four, phase_pow_two, phase_pow_two, phase_pow_four]
  congr 2
  all_goals ring

theorem sum_pair_sq {p : ℕ} [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (r : ZMod p) (z : ℂ)
    (hz : Complex.normSq z = 1) (h2r : r + r ≠ 0) :
    ∑ q : ZMod p, pair hω r z q ^ 2 = 2 * p := by
  classical
  simp_rw [pair_sq hω r z hz]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul]
  rw [sum_phase, sum_phase]
  have hneg2r : -r + -r ≠ 0 := by
    simpa only [neg_add_rev] using neg_ne_zero.mpr h2r
  simp [h2r, hneg2r]
  ring

theorem sum_pair_mul_pair {p : ℕ} [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (r s : ZMod p) (z w : ℂ)
    (hplus : r + s ≠ 0) (hminus : r - s ≠ 0) :
    ∑ q : ZMod p, pair hω r z q * pair hω s w q = 0 := by
  classical
  have hpoint (q : ZMod p) :
      pair hω r z q * pair hω s w q =
        phase hω (r + s) (z * w) q +
        phase hω (r - s) (z * star w) q +
        phase hω (-r + s) (star z * w) q +
        phase hω (-r - s) (star z * star w) q := by
    rw [pair, pair]
    calc
      (phase hω r z q + phase hω (-r) (star z) q) *
          (phase hω s w q + phase hω (-s) (star w) q) =
        phase hω r z q * phase hω s w q +
        phase hω r z q * phase hω (-s) (star w) q +
        phase hω (-r) (star z) q * phase hω s w q +
        phase hω (-r) (star z) q * phase hω (-s) (star w) q := by ring
      _ = _ := by
        rw [phase_mul, phase_mul, phase_mul, phase_mul]
        congr 2
        all_goals ring
  simp_rw [hpoint]
  simp only [Finset.sum_add_distrib]
  rw [sum_phase, sum_phase, sum_phase, sum_phase]
  have hneg_plus : -r - s ≠ 0 := by
    intro h
    apply hplus
    linear_combination -h
  have hneg_minus : -r + s ≠ 0 := by
    intro h
    apply hminus
    linear_combination -h
  simp [hplus, hminus, hneg_plus, hneg_minus]

theorem sum_pair_cube_mul_pair {p : ℕ} [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (r s : ZMod p) (z w : ℂ)
    (hz : Complex.normSq z = 1)
    (hplus : r + s ≠ 0) (hminus : r - s ≠ 0) :
    ∑ q : ZMod p, pair hω r z q ^ 3 * pair hω s w q =
      (if r + r + r + s = 0 then p * (z ^ 3 * w) else 0) +
      (if r + r + r - s = 0 then p * (z ^ 3 * star w) else 0) +
      (if -(r + r + r) + s = 0 then p * ((star z) ^ 3 * w) else 0) +
      (if -(r + r + r) - s = 0 then
        p * ((star z) ^ 3 * star w) else 0) := by
  classical
  have hpoint (q : ZMod p) :
      pair hω r z q ^ 3 * pair hω s w q =
        phase hω (r + r + r + s) (z ^ 3 * w) q +
        phase hω (r + r + r - s) (z ^ 3 * star w) q +
        3 * phase hω (r + s) (z * w) q +
        3 * phase hω (r - s) (z * star w) q +
        3 * phase hω (-r + s) (star z * w) q +
        3 * phase hω (-r - s) (star z * star w) q +
        phase hω (-(r + r + r) + s) ((star z) ^ 3 * w) q +
        phase hω (-(r + r + r) - s) ((star z) ^ 3 * star w) q := by
    rw [pair_cube hω r z hz, pair]
    calc
      (phase hω (r + r + r) (z ^ 3) q + 3 * phase hω r z q +
            3 * phase hω (-r) (star z) q +
            phase hω (-(r + r + r)) ((star z) ^ 3) q) *
          (phase hω s w q + phase hω (-s) (star w) q) =
        phase hω (r + r + r) (z ^ 3) q * phase hω s w q +
        phase hω (r + r + r) (z ^ 3) q * phase hω (-s) (star w) q +
        3 * (phase hω r z q * phase hω s w q) +
        3 * (phase hω r z q * phase hω (-s) (star w) q) +
        3 * (phase hω (-r) (star z) q * phase hω s w q) +
        3 * (phase hω (-r) (star z) q * phase hω (-s) (star w) q) +
        phase hω (-(r + r + r)) ((star z) ^ 3) q * phase hω s w q +
        phase hω (-(r + r + r)) ((star z) ^ 3) q *
          phase hω (-s) (star w) q := by ring
      _ = _ := by
        rw [phase_mul, phase_mul, phase_mul, phase_mul, phase_mul, phase_mul,
          phase_mul, phase_mul]
        congr 2
        all_goals ring
  simp_rw [hpoint]
  simp only [Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]
  rw [sum_phase, sum_phase, sum_phase, sum_phase, sum_phase, sum_phase,
    sum_phase, sum_phase]
  have hneg_plus : -r - s ≠ 0 := by
    intro h
    apply hplus
    linear_combination -h
  have hneg_minus : -r + s ≠ 0 := by
    intro h
    apply hminus
    linear_combination -h
  simp [hplus, hminus, hneg_plus, hneg_minus]

lemma zmod_natCast_ne_zero_of_pos_of_lt {k p : ℕ}
    (hk : 0 < k) (hkp : k < p) : (k : ZMod p) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hk hkp

theorem sum_pair_cube_mul_pair_collision {p : ℕ} [NeZero p] {ω : ℂ}
    [Fact p.Prime] (hp : 11 ≤ p)
    (hω : IsPrimitiveRoot ω p) (r s : ZMod p) (z w : ℂ)
    (hz : Complex.normSq z = 1) (hs0 : s ≠ 0)
    (hplus : r + s ≠ 0) (hminus : r - s ≠ 0) :
    ∑ q : ZMod p, pair hω r z q ^ 3 * pair hω s w q =
      if r + r + r + s = 0 then
        p * (z ^ 3 * w + (star z) ^ 3 * star w)
      else if r + r + r - s = 0 then
        p * (z ^ 3 * star w + (star z) ^ 3 * w)
      else 0 := by
  rw [sum_pair_cube_mul_pair hω r s z w hz hplus hminus]
  have hneg_plus : -(r + r + r) - s = -(r + r + r + s) := by ring
  have hneg_minus : -(r + r + r) + s = -(r + r + r - s) := by ring
  rw [hneg_plus, hneg_minus]
  simp only [neg_eq_zero]
  have htwo : (2 : ZMod p) ≠ 0 :=
    zmod_natCast_ne_zero_of_pos_of_lt (p := p) (k := 2) (by norm_num) (by omega)
  by_cases hfirst : r + r + r + s = 0
  · have hsecond : r + r + r - s ≠ 0 := by
      intro hsecond
      have h2s : (2 : ZMod p) * s = 0 := by
        linear_combination hfirst - hsecond
      exact hs0 ((mul_eq_zero.mp h2s).resolve_left htwo)
    simp [hfirst, hsecond]
    ring
  · by_cases hsecond : r + r + r - s = 0
    · simp [hfirst, hsecond]
      ring
    · simp [hfirst, hsecond]

theorem sum_pair_fourth {p : ℕ} [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (r : ZMod p) (z : ℂ)
    (hz : Complex.normSq z = 1) (h2r : r + r ≠ 0)
    (h4r : r + r + r + r ≠ 0) :
    ∑ q : ZMod p, pair hω r z q ^ 4 = 6 * p := by
  classical
  simp_rw [pair_fourth hω r z hz]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul]
  simp_rw [← Finset.mul_sum]
  rw [sum_phase, sum_phase, sum_phase, sum_phase]
  have hneg2r : -r + -r ≠ 0 := by
    intro h
    apply h2r
    linear_combination -h
  have hneg4r : -r + (-r + (-r + -r)) ≠ 0 := by
    intro h
    apply h4r
    linear_combination -h
  simp [h2r, h4r, hneg2r, hneg4r]
  ring

theorem sum_pair_sq_general {p : ℕ} [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (r : ZMod p) (z : ℂ)
    (h2r : r + r ≠ 0) :
    ∑ q : ZMod p, pair hω r z q ^ 2 = 2 * p * Complex.normSq z := by
  classical
  simp_rw [pair_sq_general hω r z]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul]
  rw [sum_phase, sum_phase]
  have hneg2r : -(r + r) ≠ 0 := neg_ne_zero.mpr h2r
  rw [if_neg hneg2r]
  simp [h2r]
  ring

theorem sum_pair_fourth_general {p : ℕ} [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (r : ZMod p) (z : ℂ)
    (h2r : r + r ≠ 0) (h4r : r + r + r + r ≠ 0) :
    ∑ q : ZMod p, pair hω r z q ^ 4 =
      6 * p * (Complex.normSq z : ℂ) ^ 2 := by
  classical
  simp_rw [pair_fourth_general hω r z]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul]
  simp_rw [← Finset.mul_sum]
  rw [sum_phase, sum_phase, sum_phase, sum_phase]
  have hneg2r : -(r + r) ≠ 0 := neg_ne_zero.mpr h2r
  have hneg4r : -(r + r + r + r) ≠ 0 := neg_ne_zero.mpr h4r
  rw [if_neg hneg2r, if_neg hneg4r]
  simp [h2r, h4r]
  ring

theorem sum_pair_sq_mul_pair_sq {p : ℕ} [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (r s : ZMod p) (z w : ℂ)
    (hz : Complex.normSq z = 1) (hw : Complex.normSq w = 1)
    (h2r : r + r ≠ 0) (h2s : s + s ≠ 0)
    (hplus : r + r + (s + s) ≠ 0)
    (hminus : r + r - (s + s) ≠ 0) :
    ∑ q : ZMod p, pair hω r z q ^ 2 * pair hω s w q ^ 2 = 4 * p := by
  classical
  have hpoint (q : ZMod p) :
      pair hω r z q ^ 2 * pair hω s w q ^ 2 =
        phase hω (r + r + (s + s)) (z ^ 2 * w ^ 2) q +
        phase hω (r + r - (s + s)) (z ^ 2 * (star w) ^ 2) q +
        2 * phase hω (r + r) (z ^ 2) q +
        2 * phase hω (s + s) (w ^ 2) q + 4 +
        2 * phase hω (-(s + s)) ((star w) ^ 2) q +
        2 * phase hω (-(r + r)) ((star z) ^ 2) q +
        phase hω (-(r + r) + (s + s)) ((star z) ^ 2 * w ^ 2) q +
        phase hω (-(r + r) - (s + s))
          ((star z) ^ 2 * (star w) ^ 2) q := by
    rw [pair_sq hω r z hz, pair_sq hω s w hw]
    calc
      (phase hω (r + r) (z ^ 2) q + 2 +
            phase hω (-(r + r)) ((star z) ^ 2) q) *
          (phase hω (s + s) (w ^ 2) q + 2 +
            phase hω (-(s + s)) ((star w) ^ 2) q) =
          phase hω (r + r) (z ^ 2) q * phase hω (s + s) (w ^ 2) q +
          phase hω (r + r) (z ^ 2) q *
            phase hω (-(s + s)) ((star w) ^ 2) q +
          2 * phase hω (r + r) (z ^ 2) q +
          2 * phase hω (s + s) (w ^ 2) q + 4 +
          2 * phase hω (-(s + s)) ((star w) ^ 2) q +
          2 * phase hω (-(r + r)) ((star z) ^ 2) q +
          phase hω (-(r + r)) ((star z) ^ 2) q *
            phase hω (s + s) (w ^ 2) q +
          phase hω (-(r + r)) ((star z) ^ 2) q *
            phase hω (-(s + s)) ((star w) ^ 2) q := by ring
      _ = _ := by
        rw [phase_mul, phase_mul, phase_mul, phase_mul]
        congr 2
        all_goals ring
  simp_rw [hpoint]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul]
  simp_rw [← Finset.mul_sum]
  rw [sum_phase, sum_phase, sum_phase, sum_phase, sum_phase, sum_phase,
    sum_phase, sum_phase]
  have hneg2r : -r + -r ≠ 0 := by
    intro h
    apply h2r
    linear_combination -h
  have hneg2s : -s + -s ≠ 0 := by
    intro h
    apply h2s
    linear_combination -h
  have hneg_plus : -r + -r - (s + s) ≠ 0 := by
    intro h
    apply hplus
    linear_combination -h
  have hneg_minus : -r + -r + (s + s) ≠ 0 := by
    intro h
    apply hminus
    linear_combination -h
  simp [h2r, h2s, hplus, hminus, hneg2r, hneg2s, hneg_plus, hneg_minus]
  ring

theorem sum_two_pair_sq {p : ℕ} [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (r s : ZMod p) (z w : ℂ)
    (hz : Complex.normSq z = 1) (hw : Complex.normSq w = 1)
    (h2r : r + r ≠ 0) (h2s : s + s ≠ 0)
    (hplus : r + s ≠ 0) (hminus : r - s ≠ 0) :
    ∑ q : ZMod p, (pair hω r z q + pair hω s w q) ^ 2 = 4 * p := by
  simp_rw [show ∀ q : ZMod p,
      (pair hω r z q + pair hω s w q) ^ 2 =
        pair hω r z q ^ 2 +
          2 * (pair hω r z q * pair hω s w q) +
          pair hω s w q ^ 2 by intro q; ring]
  simp only [Finset.sum_add_distrib]
  rw [← Finset.mul_sum, sum_pair_sq hω r z hz h2r,
    sum_pair_mul_pair hω r s z w hplus hminus,
    sum_pair_sq hω s w hw h2s]
  ring

theorem sum_two_pair_fourth {p : ℕ} [NeZero p] {ω : ℂ}
    [Fact p.Prime] (hp : 11 ≤ p)
    (hω : IsPrimitiveRoot ω p) (r s : ZMod p) (z w : ℂ)
    (hz : Complex.normSq z = 1) (hw : Complex.normSq w = 1)
    (hr0 : r ≠ 0) (hs0 : s ≠ 0)
    (h2r : r + r ≠ 0) (h4r : r + r + r + r ≠ 0)
    (h2s : s + s ≠ 0) (h4s : s + s + s + s ≠ 0)
    (hplus : r + s ≠ 0) (hminus : r - s ≠ 0)
    (h2plus : r + r + (s + s) ≠ 0)
    (h2minus : r + r - (s + s) ≠ 0) :
    ∑ q : ZMod p, (pair hω r z q + pair hω s w q) ^ 4 =
      36 * p +
        4 * (if r + r + r + s = 0 then
          p * (z ^ 3 * w + (star z) ^ 3 * star w)
        else if r + r + r - s = 0 then
          p * (z ^ 3 * star w + (star z) ^ 3 * w)
        else 0) +
        4 * (if s + s + s + r = 0 then
          p * (w ^ 3 * z + (star w) ^ 3 * star z)
        else if s + s + s - r = 0 then
          p * (w ^ 3 * star z + (star w) ^ 3 * z)
        else 0) := by
  have hplus' : s + r ≠ 0 := by simpa only [add_comm] using hplus
  have hminus' : s - r ≠ 0 := by
    intro h
    apply hminus
    linear_combination -h
  have hswap :
      (∑ q : ZMod p, pair hω r z q * pair hω s w q ^ 3) =
        ∑ q : ZMod p, pair hω s w q ^ 3 * pair hω r z q := by
    apply Finset.sum_congr rfl
    intro q _
    ring
  simp_rw [show ∀ q : ZMod p,
      (pair hω r z q + pair hω s w q) ^ 4 =
        pair hω r z q ^ 4 +
        4 * (pair hω r z q ^ 3 * pair hω s w q) +
        6 * (pair hω r z q ^ 2 * pair hω s w q ^ 2) +
        4 * (pair hω r z q * pair hω s w q ^ 3) +
        pair hω s w q ^ 4 by intro q; ring]
  simp only [Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]
  rw [sum_pair_fourth hω r z hz h2r h4r,
    sum_pair_cube_mul_pair_collision hp hω r s z w hz hs0 hplus hminus,
    sum_pair_sq_mul_pair_sq hω r s z w hz hw h2r h2s h2plus h2minus,
    hswap,
    sum_pair_cube_mul_pair_collision hp hω s r w z hw hr0 hplus' hminus',
    sum_pair_fourth hω s w hw h2s h4s]
  ring

lemma two_cos_add_two_cos_sq_le (a b : ℝ) :
    (2 * Real.cos a + 2 * Real.cos b) ^ 2 ≤
      16 + 4 * Real.cos (3 * a - b) := by
  let A : ℝ := (a + b) / 2
  let D : ℝ := (a - b) / 2
  let C : ℝ := Real.cos A
  let S : ℝ := Real.sin A
  let d : ℝ := Real.cos D
  let u : ℝ := Real.cos (2 * D)
  let v : ℝ := Real.sin (2 * D)
  let x : ℝ := d ^ 2
  have hx_nonneg : 0 ≤ x := by positivity
  have hx_le_one : x ≤ 1 := by
    have htrig := Real.sin_sq_add_cos_sq D
    change Real.sin D ^ 2 + d ^ 2 = 1 at htrig
    dsimp only [x]
    nlinarith [sq_nonneg (Real.sin D)]
  have hu : u = 2 * x - 1 := by
    dsimp only [u, x, d]
    rw [Real.cos_two_mul]
  have huv : u ^ 2 + v ^ 2 = 1 := by
    have htrig := Real.sin_sq_add_cos_sq (2 * D)
    dsimp only [u, v]
    nlinarith
  have hCS : C ^ 2 + S ^ 2 = 1 := by
    have htrig := Real.sin_sq_add_cos_sq A
    dsimp only [C, S]
    nlinarith
  let qa : ℝ := 3 + 2 * u ^ 2 - 4 * x
  let qd : ℝ := 3 + 2 * v ^ 2
  let det : ℝ := qa * qd - 4 * u ^ 2 * v ^ 2
  have hqa_poly : qa = 8 * x ^ 2 - 12 * x + 5 := by
    dsimp only [qa]
    rw [hu]
    ring
  have hqa_pos : 0 < qa := by
    rw [hqa_poly]
    nlinarith [sq_nonneg (4 * x - 3)]
  have hdet_poly : det = 32 * x ^ 3 - 32 * x ^ 2 - 12 * x + 15 := by
    have hv_sq : v ^ 2 = 1 - (2 * x - 1) ^ 2 := by
      rw [hu] at huv
      nlinarith
    dsimp only [det, qa, qd]
    rw [hu, hv_sq]
    ring
  have hdet_nonneg : 0 ≤ det := by
    by_cases hx : x ≤ (3 : ℝ) / 4
    · have hxmul : 0 ≤ x * ((3 : ℝ) / 4 - x) :=
        mul_nonneg hx_nonneg (sub_nonneg.mpr hx)
      have hquot : 32 * x ^ 2 - 8 * x - 18 ≤ 0 := by
        nlinarith
      have hprod : 0 ≤
          (x - (3 : ℝ) / 4) * (32 * x ^ 2 - 8 * x - 18) :=
        mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx) hquot
      rw [hdet_poly]
      nlinarith
    · push Not at hx
      let y : ℝ := 1 - x
      have hy_nonneg : 0 ≤ y := by dsimp only [y]; linarith
      have hy_le : y ≤ (1 : ℝ) / 4 := by dsimp only [y]; linarith
      have hy_mul : 0 ≤ y ^ 2 * ((1 : ℝ) / 4 - y) :=
        mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hy_le)
      have hcubic : 32 * y ^ 3 ≤ 8 * y ^ 2 := by
        nlinarith
      have hquad : 1 ≤ 3 - 20 * y + 56 * y ^ 2 := by
        nlinarith [sq_nonneg (28 * y - 5)]
      have hdet_y : det = 3 - 20 * y + 64 * y ^ 2 - 32 * y ^ 3 := by
        rw [hdet_poly]
        dsimp only [y]
        ring
      rw [hdet_y]
      nlinarith
  let Q : ℝ := 3 + 2 * (C * u - S * v) ^ 2 - 4 * x * C ^ 2
  have hidentity : qa * Q =
      (qa * C - 2 * u * v * S) ^ 2 + det * S ^ 2 := by
    dsimp only [Q, qa, qd, det]
    nlinarith [hCS]
  have hQ_nonneg : 0 ≤ Q := by
    have hrhs : 0 ≤ (qa * C - 2 * u * v * S) ^ 2 + det * S ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg hdet_nonneg (sq_nonneg S))
    have hprod : 0 ≤ qa * Q := by rw [hidentity]; exact hrhs
    by_contra hQ
    push Not at hQ
    have := mul_neg_of_pos_of_neg hqa_pos hQ
    linarith
  have hsum : 2 * Real.cos a + 2 * Real.cos b = 4 * C * d := by
    have ha : a = A + D := by dsimp only [A, D]; ring
    have hb : b = A - D := by dsimp only [A, D]; ring
    rw [ha, hb, Real.cos_add, Real.cos_sub]
    dsimp only [C, S, d]
    ring
  have hangle : 3 * a - b = 2 * (A + 2 * D) := by
    dsimp only [A, D]
    ring
  have hinner : Real.cos (A + 2 * D) = C * u - S * v := by
    rw [Real.cos_add]
  have hcos : Real.cos (3 * a - b) = 2 * (C * u - S * v) ^ 2 - 1 := by
    rw [hangle, Real.cos_two_mul, hinner]
  rw [hsum, hcos]
  dsimp only [Q, x] at hQ_nonneg
  nlinarith

lemma two_cos_add_two_cos_sq_le_fifteen (a b : ℝ) :
    (2 * Real.cos a + 2 * Real.cos b) ^ 2 ≤
      15 + 4 * Real.cos (3 * a - b) := by
  let A : ℝ := (a + b) / 2
  let D : ℝ := (a - b) / 2
  let C : ℝ := Real.cos A
  let S : ℝ := Real.sin A
  let d : ℝ := Real.cos D
  let u : ℝ := Real.cos (2 * D)
  let v : ℝ := Real.sin (2 * D)
  let x : ℝ := d ^ 2
  have hx_nonneg : 0 ≤ x := by positivity
  have hx_le_one : x ≤ 1 := by
    have htrig := Real.sin_sq_add_cos_sq D
    change Real.sin D ^ 2 + d ^ 2 = 1 at htrig
    dsimp only [x]
    nlinarith [sq_nonneg (Real.sin D)]
  have hu : u = 2 * x - 1 := by
    dsimp only [u, x, d]
    rw [Real.cos_two_mul]
  have huv : u ^ 2 + v ^ 2 = 1 := by
    have htrig := Real.sin_sq_add_cos_sq (2 * D)
    dsimp only [u, v]
    nlinarith
  have hCS : C ^ 2 + S ^ 2 = 1 := by
    have htrig := Real.sin_sq_add_cos_sq A
    dsimp only [C, S]
    nlinarith
  let qa : ℝ := (11 : ℝ) / 4 + 2 * u ^ 2 - 4 * x
  let qd : ℝ := (11 : ℝ) / 4 + 2 * v ^ 2
  let det : ℝ := qa * qd - 4 * u ^ 2 * v ^ 2
  have hqa_poly : qa = 8 * x ^ 2 - 12 * x + (19 : ℝ) / 4 := by
    dsimp only [qa]
    rw [hu]
    ring
  have hqa_pos : 0 < qa := by
    rw [hqa_poly]
    nlinarith [sq_nonneg (x - (3 : ℝ) / 4)]
  have hdet_poly :
      det = 32 * x ^ 3 - 32 * x ^ 2 - 11 * x + (209 : ℝ) / 16 := by
    have hv_sq : v ^ 2 = 1 - (2 * x - 1) ^ 2 := by
      rw [hu] at huv
      nlinarith
    dsimp only [det, qa, qd]
    rw [hu, hv_sq]
    ring
  have hdet_nonneg : 0 ≤ det := by
    by_cases hx : x ≤ (3 : ℝ) / 4
    · have hxmul : 0 ≤ x * ((3 : ℝ) / 4 - x) :=
        mul_nonneg hx_nonneg (sub_nonneg.mpr hx)
      have hfactor : 0 ≤ -32 * x ^ 2 + 8 * x + 17 := by
        nlinarith
      have hprod : 0 ≤ ((3 : ℝ) / 4 - x) *
          (-32 * x ^ 2 + 8 * x + 17) :=
        mul_nonneg (sub_nonneg.mpr hx) hfactor
      rw [hdet_poly]
      nlinarith
    · push Not at hx
      let y : ℝ := 1 - x
      have hy_nonneg : 0 ≤ y := by dsimp only [y]; linarith
      have hy_le : y ≤ (1 : ℝ) / 4 := by dsimp only [y]; linarith
      have hcubic : 32 * y ^ 3 ≤ 8 * y ^ 2 := by
        have hmul : 0 ≤ y ^ 2 * ((1 : ℝ) / 4 - y) :=
          mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hy_le)
        nlinarith
      have hquad : 0 ≤ (33 : ℝ) / 16 - 21 * y + 56 * y ^ 2 := by
        nlinarith [sq_nonneg (y - (3 : ℝ) / 16)]
      have hdet_y :
          det = (33 : ℝ) / 16 - 21 * y + 64 * y ^ 2 - 32 * y ^ 3 := by
        rw [hdet_poly]
        dsimp only [y]
        ring
      rw [hdet_y]
      nlinarith
  let Q : ℝ := (11 : ℝ) / 4 + 2 * (C * u - S * v) ^ 2 - 4 * x * C ^ 2
  have hidentity : qa * Q =
      (qa * C - 2 * u * v * S) ^ 2 + det * S ^ 2 := by
    dsimp only [Q, qa, qd, det]
    nlinarith [hCS]
  have hQ_nonneg : 0 ≤ Q := by
    have hrhs : 0 ≤ (qa * C - 2 * u * v * S) ^ 2 + det * S ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg hdet_nonneg (sq_nonneg S))
    have hprod : 0 ≤ qa * Q := by rw [hidentity]; exact hrhs
    by_contra hQ
    push Not at hQ
    have := mul_neg_of_pos_of_neg hqa_pos hQ
    linarith
  have hsum : 2 * Real.cos a + 2 * Real.cos b = 4 * C * d := by
    have ha : a = A + D := by dsimp only [A, D]; ring
    have hb : b = A - D := by dsimp only [A, D]; ring
    rw [ha, hb, Real.cos_add, Real.cos_sub]
    dsimp only [C, S, d]
    ring
  have hangle : 3 * a - b = 2 * (A + 2 * D) := by
    dsimp only [A, D]
    ring
  have hinner : Real.cos (A + 2 * D) = C * u - S * v := by
    rw [Real.cos_add]
  have hcos : Real.cos (3 * a - b) = 2 * (C * u - S * v) ^ 2 - 1 := by
    rw [hangle, Real.cos_two_mul, hinner]
  rw [hsum, hcos]
  dsimp only [Q, x] at hQ_nonneg
  nlinarith

lemma unit_pair_sq_le_exception {z w : ℂ}
    (hz : Complex.normSq z = 1) (hw : Complex.normSq w = 1) :
    (z + star z + (w + star w)).re ^ 2 ≤
      16 + 2 * (z ^ 3 * star w + (star z) ^ 3 * w).re := by
  let a : ℝ := Complex.arg z
  let b : ℝ := Complex.arg w
  have hznorm_sq : ‖z‖ ^ 2 = 1 := by
    simpa only [Complex.normSq_eq_norm_sq] using hz
  have hwnorm_sq : ‖w‖ ^ 2 = 1 := by
    simpa only [Complex.normSq_eq_norm_sq] using hw
  have hznorm : ‖z‖ = 1 := by
    nlinarith [norm_nonneg z]
  have hwnorm : ‖w‖ = 1 := by
    nlinarith [norm_nonneg w]
  have hzpolar : z = Complex.exp ((a : ℂ) * Complex.I) := by
    calc
      z = (‖z‖ : ℂ) * Complex.exp (Complex.arg z * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I z).symm
      _ = Complex.exp ((a : ℂ) * Complex.I) := by rw [hznorm]; simp [a]
  have hwpolar : w = Complex.exp ((b : ℂ) * Complex.I) := by
    calc
      w = (‖w‖ : ℂ) * Complex.exp (Complex.arg w * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I w).symm
      _ = Complex.exp ((b : ℂ) * Complex.I) := by rw [hwnorm]; simp [b]
  have hstar_exp (t : ℝ) :
      star (Complex.exp ((t : ℂ) * Complex.I)) =
        Complex.exp ((-t : ℝ) * Complex.I) := by
    change (starRingEnd ℂ) (Complex.exp ((t : ℂ) * Complex.I)) = _
    rw [← Complex.exp_conj]
    congr 1
    simp
  have hleft :
      (z + star z + (w + star w)).re =
        2 * Real.cos a + 2 * Real.cos b := by
    rw [hzpolar, hwpolar, hstar_exp, hstar_exp]
    simp only [Complex.add_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    ring
  have hprod : z ^ 3 * star w =
      Complex.exp (((3 * a - b : ℝ) : ℂ) * Complex.I) := by
    rw [hzpolar, hwpolar, hstar_exp, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hconj : (star z) ^ 3 * w = star (z ^ 3 * star w) := by
    rw [star_mul, star_pow, star_star]
    ring
  have hright :
      (z ^ 3 * star w + (star z) ^ 3 * w).re =
        2 * Real.cos (3 * a - b) := by
    rw [hconj, hprod, hstar_exp]
    simp only [Complex.add_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    ring
  rw [hleft, hright]
  nlinarith [two_cos_add_two_cos_sq_le a b]

lemma unit_pair_sq_le_exception_fifteen {z w : ℂ}
    (hz : Complex.normSq z = 1) (hw : Complex.normSq w = 1) :
    (z + star z + (w + star w)).re ^ 2 ≤
      15 + 2 * (z ^ 3 * star w + (star z) ^ 3 * w).re := by
  let a : ℝ := Complex.arg z
  let b : ℝ := Complex.arg w
  have hznorm_sq : ‖z‖ ^ 2 = 1 := by
    simpa only [Complex.normSq_eq_norm_sq] using hz
  have hwnorm_sq : ‖w‖ ^ 2 = 1 := by
    simpa only [Complex.normSq_eq_norm_sq] using hw
  have hznorm : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have hwnorm : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
  have hzpolar : z = Complex.exp ((a : ℂ) * Complex.I) := by
    calc
      z = (‖z‖ : ℂ) * Complex.exp (Complex.arg z * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I z).symm
      _ = Complex.exp ((a : ℂ) * Complex.I) := by rw [hznorm]; simp [a]
  have hwpolar : w = Complex.exp ((b : ℂ) * Complex.I) := by
    calc
      w = (‖w‖ : ℂ) * Complex.exp (Complex.arg w * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I w).symm
      _ = Complex.exp ((b : ℂ) * Complex.I) := by rw [hwnorm]; simp [b]
  have hstar_exp (t : ℝ) :
      star (Complex.exp ((t : ℂ) * Complex.I)) =
        Complex.exp ((-t : ℝ) * Complex.I) := by
    change (starRingEnd ℂ) (Complex.exp ((t : ℂ) * Complex.I)) = _
    rw [← Complex.exp_conj]
    congr 1
    simp
  have hleft :
      (z + star z + (w + star w)).re =
        2 * Real.cos a + 2 * Real.cos b := by
    rw [hzpolar, hwpolar, hstar_exp, hstar_exp]
    simp only [Complex.add_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    ring
  have hprod : z ^ 3 * star w =
      Complex.exp (((3 * a - b : ℝ) : ℂ) * Complex.I) := by
    rw [hzpolar, hwpolar, hstar_exp, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hconj : (star z) ^ 3 * w = star (z ^ 3 * star w) := by
    rw [star_mul, star_pow, star_star]
    ring
  have hright :
      (z ^ 3 * star w + (star z) ^ 3 * w).re =
        2 * Real.cos (3 * a - b) := by
    rw [hconj, hprod, hstar_exp]
    simp only [Complex.add_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    ring
  rw [hleft, hright]
  nlinarith [two_cos_add_two_cos_sq_le_fifteen a b]

lemma unit_pair_sq_le_sixteen {z w : ℂ}
    (hz : Complex.normSq z = 1) (hw : Complex.normSq w = 1) :
    (z + star z + (w + star w)).re ^ 2 ≤ 16 := by
  have hznorm_sq : ‖z‖ ^ 2 = 1 := by
    simpa only [Complex.normSq_eq_norm_sq] using hz
  have hwnorm_sq : ‖w‖ ^ 2 = 1 := by
    simpa only [Complex.normSq_eq_norm_sq] using hw
  have hznorm : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have hwnorm : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
  have hzabs : |z.re| ≤ 1 := by
    simpa only [hznorm] using Complex.abs_re_le_norm z
  have hwabs : |w.re| ≤ 1 := by
    simpa only [hwnorm] using Complex.abs_re_le_norm w
  have hzupper : z.re ≤ 1 := (le_abs_self z.re).trans hzabs
  have hzlower : -1 ≤ z.re := by nlinarith [neg_le_abs z.re]
  have hwupper : w.re ≤ 1 := (le_abs_self w.re).trans hwabs
  have hwlower : -1 ≤ w.re := by nlinarith [neg_le_abs w.re]
  have hstar_re (u : ℂ) : (star u).re = u.re := by
    change ((starRingEnd ℂ) u).re = u.re
    exact Complex.conj_re u
  have hreal : (z + star z + (w + star w)).re = 2 * z.re + 2 * w.re := by
    simp only [Complex.add_re]
    rw [hstar_re, hstar_re]
    ring
  rw [hreal]
  have hlower : -4 ≤ 2 * z.re + 2 * w.re := by linarith
  have hupper : 2 * z.re + 2 * w.re ≤ 4 := by linarith
  have hsum : 0 ≤ 4 + (2 * z.re + 2 * w.re) := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hupper) hsum]

lemma neg_two_le_unit_exception {z w : ℂ}
    (hz : Complex.normSq z = 1) (hw : Complex.normSq w = 1) :
    -2 ≤ (z ^ 3 * star w + (star z) ^ 3 * w).re := by
  have hznorm_sq : ‖z‖ ^ 2 = 1 := by
    simpa only [Complex.normSq_eq_norm_sq] using hz
  have hwnorm_sq : ‖w‖ ^ 2 = 1 := by
    simpa only [Complex.normSq_eq_norm_sq] using hw
  have hznorm : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have hwnorm : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
  let u : ℂ := z ^ 3 * star w
  have hunorm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_mul, norm_pow, norm_star, hznorm, hwnorm]
    norm_num
  have huabs : |u.re| ≤ 1 := by
    simpa only [hunorm] using Complex.abs_re_le_norm u
  have hure : -1 ≤ u.re := by
    nlinarith [neg_le_abs u.re]
  have hconj : (star z) ^ 3 * w = star u := by
    dsimp only [u]
    rw [star_mul, star_pow, star_star]
    ring
  rw [hconj]
  change -2 ≤ u.re + (star u).re
  have hstar_re : (star u).re = u.re := by
    change ((starRingEnd ℂ) u).re = u.re
    exact Complex.conj_re u
  rw [hstar_re]
  linarith

def residuesEleven : List (ZMod 11) :=
  List.ofFn fun r : Fin 11 => (r.val : ZMod 11)

def frequencyTargetEleven (a r q : ZMod 11) (k : ℕ) : Bool :=
  decide (a * (-(r * q)) = (k : ZMod 11)) ||
    decide (a * (-(r * q)) = -(k : ZMod 11))

def frequencyCheckEleven (a r s : ZMod 11) : Bool :=
  !(decide (a ≠ 0 ∧ r ≠ 0 ∧ s ≠ 0 ∧ r ≠ s ∧ r ≠ -s)) ||
    residuesEleven.any fun q =>
      decide (q ≠ 0) &&
        (((frequencyTargetEleven a r q 1 && frequencyTargetEleven a s q 2) ||
            (frequencyTargetEleven a r q 2 && frequencyTargetEleven a s q 1)) ||
          ((frequencyTargetEleven a r q 4 && frequencyTargetEleven a s q 5) ||
            (frequencyTargetEleven a r q 5 && frequencyTargetEleven a s q 4)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem frequencyCertificateEleven :
    (residuesEleven.all fun a =>
      residuesEleven.all fun r =>
        residuesEleven.all fun s => frequencyCheckEleven a r s) = true := by
  decide

lemma mem_residuesEleven (r : ZMod 11) : r ∈ residuesEleven := by
  rw [residuesEleven, List.mem_ofFn]
  exact ⟨⟨r.val, r.val_lt⟩, ZMod.natCast_zmod_val r⟩

lemma exists_frequency_pair_eleven (a r s : ZMod 11)
    (ha : a ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hrs : r ≠ s) (hrns : r ≠ -s) :
    ∃ q : ZMod 11, q ≠ 0 ∧
      (((frequencyTargetEleven a r q 1 = true ∧
          frequencyTargetEleven a s q 2 = true) ∨
        (frequencyTargetEleven a r q 2 = true ∧
          frequencyTargetEleven a s q 1 = true)) ∨
       ((frequencyTargetEleven a r q 4 = true ∧
          frequencyTargetEleven a s q 5 = true) ∨
        (frequencyTargetEleven a r q 5 = true ∧
          frequencyTargetEleven a s q 4 = true))) := by
  have ha_checked :
      (residuesEleven.all fun r =>
        residuesEleven.all fun s => frequencyCheckEleven a r s) = true :=
    PeriodEnergy.List.mem_of_all_eq_true frequencyCertificateEleven
      (mem_residuesEleven a)
  have hr_checked :
      (residuesEleven.all fun s => frequencyCheckEleven a r s) = true :=
    PeriodEnergy.List.mem_of_all_eq_true ha_checked (mem_residuesEleven r)
  have hchecked : frequencyCheckEleven a r s = true :=
    PeriodEnergy.List.mem_of_all_eq_true hr_checked (mem_residuesEleven s)
  have hvalid : a ≠ 0 ∧ r ≠ 0 ∧ s ≠ 0 ∧ r ≠ s ∧ r ≠ -s :=
    ⟨ha, hr, hs, hrs, hrns⟩
  have hvalidBool :
      decide (a ≠ 0 ∧ r ≠ 0 ∧ s ≠ 0 ∧ r ≠ s ∧ r ≠ -s) = true := by
    simp only [decide_eq_true_eq]
    exact hvalid
  simp only [frequencyCheckEleven, hvalidBool, Bool.not_true] at hchecked
  have hchecked' : (residuesEleven.any fun q =>
      decide (q ≠ 0) &&
        (((frequencyTargetEleven a r q 1 && frequencyTargetEleven a s q 2) ||
            (frequencyTargetEleven a r q 2 && frequencyTargetEleven a s q 1)) ||
          ((frequencyTargetEleven a r q 4 && frequencyTargetEleven a s q 5) ||
            (frequencyTargetEleven a r q 5 && frequencyTargetEleven a s q 4)))) = true := by
    simpa using hchecked
  rw [List.any_eq_true] at hchecked'
  obtain ⟨q, -, hq⟩ := hchecked'
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hq
  exact ⟨q, hq.1, hq.2⟩

lemma cos_two_pi_div_eleven_add_cos_four_pi_div_eleven_gt :
    (11 : ℝ) / 9 <
      Real.cos (2 * Real.pi / 11) + Real.cos (4 * Real.pi / 11) := by
  have hcos := PhaseGeometry.five_sixths_lt_cos_two_pi_div_eleven
  have hdouble := Real.cos_two_mul (2 * Real.pi / 11)
  rw [show 2 * (2 * Real.pi / 11) = 4 * Real.pi / 11 by ring] at hdouble
  nlinarith [sq_nonneg (Real.cos (2 * Real.pi / 11) - (5 : ℝ) / 6)]

lemma cos_eight_pi_div_eleven_add_cos_ten_pi_div_eleven_lt :
    Real.cos (8 * Real.pi / 11) + Real.cos (10 * Real.pi / 11) <
      -(4 : ℝ) / 3 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_two := PhaseGeometry.five_sixths_lt_cos_two_pi_div_eleven
  have hcos_one : (5 : ℝ) / 6 < Real.cos (Real.pi / 11) := by
    have hmono := Real.cos_lt_cos_of_nonneg_of_le_pi
      (by positivity : 0 ≤ Real.pi / 11)
      (by nlinarith : 2 * Real.pi / 11 ≤ Real.pi)
      (by nlinarith : Real.pi / 11 < 2 * Real.pi / 11)
    exact lt_trans hcos_two hmono
  have hcos_three : (1 : ℝ) / 2 < Real.cos (3 * Real.pi / 11) := by
    have hmono := Real.cos_lt_cos_of_nonneg_of_le_pi
      (by positivity : 0 ≤ 3 * Real.pi / 11)
      (by nlinarith : Real.pi / 3 ≤ Real.pi)
      (by nlinarith : 3 * Real.pi / 11 < Real.pi / 3)
    rw [Real.cos_pi_div_three] at hmono
    exact hmono
  have height : Real.cos (8 * Real.pi / 11) =
      -Real.cos (3 * Real.pi / 11) := by
    rw [show 8 * Real.pi / 11 = Real.pi - 3 * Real.pi / 11 by ring,
      Real.cos_pi_sub]
  have hten : Real.cos (10 * Real.pi / 11) =
      -Real.cos (Real.pi / 11) := by
    rw [show 10 * Real.pi / 11 = Real.pi - Real.pi / 11 by ring,
      Real.cos_pi_sub]
  rw [height, hten]
  linarith

lemma standardElevenRoot_power_add_star_re (k : ℕ) :
    let η : ℂ := Complex.exp (2 * Real.pi * Complex.I / 11)
    (η ^ k + star (η ^ k)).re =
      2 * Real.cos (2 * Real.pi * k / 11) := by
  dsimp only
  have hpow :
      Complex.exp (2 * Real.pi * Complex.I / 11) ^ k =
        Complex.exp ((((2 * Real.pi * k / 11 : ℝ) : ℂ)) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hpow]
  have hadd := congrArg Complex.re
    (Complex.add_conj
      (Complex.exp ((((2 * Real.pi * k / 11 : ℝ) : ℂ)) * Complex.I)))
  simp only [Complex.ofReal_re] at hadd
  change (Complex.exp ((((2 * Real.pi * k / 11 : ℝ) : ℂ)) * Complex.I) +
      (starRingEnd ℂ)
        (Complex.exp ((((2 * Real.pi * k / 11 : ℝ) : ℂ)) * Complex.I))).re = _
  rw [hadd, Complex.exp_ofReal_mul_I_re]

lemma zmodChar_pair_re_of_frequencyTargetEleven {ω : ℂ}
    (hω : IsPrimitiveRoot ω 11) (a k : ℕ) (hk : k < 11)
    (haω : Complex.exp (2 * Real.pi * Complex.I / 11) ^ a = ω)
    (r q : ZMod 11) (htarget : frequencyTargetEleven (a : ZMod 11) r q k = true) :
    (AddChar.zmodChar 11 hω.pow_eq_one (-(r * q)) +
        star (AddChar.zmodChar 11 hω.pow_eq_one (-(r * q)))).re =
      2 * Real.cos (2 * Real.pi * k / 11) := by
  let η : ℂ := Complex.exp (2 * Real.pi * Complex.I / 11)
  have hη : IsPrimitiveRoot η 11 :=
    Complex.isPrimitiveRoot_exp 11 (by norm_num)
  let χ : AddChar (ZMod 11) ℂ := AddChar.zmodChar 11 hω.pow_eq_one
  let ψ : AddChar (ZMod 11) ℂ := AddChar.zmodChar 11 hη.pow_eq_one
  let e : ZMod 11 := -(r * q)
  have hchar : χ e = ψ ((a : ZMod 11) * e) := by
    dsimp only [χ, ψ]
    rw [AddChar.zmodChar_apply, AddChar.zmodChar_apply, ← haω, ← pow_mul]
    apply PeriodOrbit.primitiveRoot_pow_eq_of_natCast_eq hη
    push_cast
    rw [ZMod.natCast_zmod_val e]
    exact (ZMod.natCast_zmod_val ((a : ZMod 11) * e)).symm
  have hψk : ψ (k : ZMod 11) = η ^ k := by
    dsimp only [ψ]
    rw [AddChar.zmodChar_apply, ZMod.val_natCast_of_lt hk]
  simp only [frequencyTargetEleven, Bool.or_eq_true,
    decide_eq_true_eq] at htarget
  rcases htarget with htarget | htarget
  · have hu : χ e = η ^ k := by
      calc
        χ e = ψ ((a : ZMod 11) * e) := hchar
        _ = ψ (k : ZMod 11) := congrArg ψ htarget
        _ = η ^ k := hψk
    change (χ e + star (χ e)).re = _
    rw [hu]
    exact standardElevenRoot_power_add_star_re k
  · have hstaru : star (χ e) = η ^ k := by
      calc
        star (χ e) = star (ψ ((a : ZMod 11) * e)) :=
          congrArg star hchar
        _ = ψ (-((a : ZMod 11) * e)) :=
          PeriodEnergy.star_zmodChar hη ((a : ZMod 11) * e)
        _ = ψ (k : ZMod 11) := by
          congr 1
          rw [htarget]
          simp
        _ = η ^ k := hψk
    have hu : χ e = star (η ^ k) := by
      have h := congrArg star hstaru
      simpa only [star_star] using h
    change (χ e + star (χ e)).re = _
    rw [hu]
    simp only [star_star]
    calc
      (star (η ^ k) + η ^ k).re = (η ^ k + star (η ^ k)).re := by ring
      _ = _ := standardElevenRoot_power_add_star_re k

lemma pair_add_neg_re {p : ℕ} [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (r : ZMod p) (z : ℂ) (q : ZMod p) :
    (pair hω r z q + pair hω r z (-q)).re =
      (AddChar.zmodChar p hω.pow_eq_one (-(r * q)) +
          star (AddChar.zmodChar p hω.pow_eq_one (-(r * q)))).re *
        (z + star z).re := by
  let χ : AddChar (ZMod p) ℂ := AddChar.zmodChar p hω.pow_eq_one
  let u : ℂ := χ (-(r * q))
  have hchar_neg : χ (-(-(r * q))) = star u := by
    dsimp only [u]
    exact (PeriodEnergy.star_zmodChar hω (-(r * q))).symm
  have hchar_pos : χ (r * q) = star u := by
    simpa only [neg_neg] using hchar_neg
  have hchar_neg' : χ (-(r * -q)) = star u := by
    rw [show -(r * -q) = r * q by ring]
    exact hchar_pos
  have hchar_pos' : χ (-(-r * -q)) = u := by
    congr 1
    ring
  have heq : pair hω r z q + pair hω r z (-q) =
      (u + star u) * (z + star z) := by
    simp only [pair, phase]
    change (u * z + χ (-(-r * q)) * star z) +
        (χ (-(r * -q)) * z + χ (-(-r * -q)) * star z) = _
    rw [show -(-r * q) = r * q by ring, hchar_pos, hchar_neg', hchar_pos']
    ring
  rw [heq, Complex.mul_re]
  have hu_im : (u + star u).im = 0 := by
    change (u + (starRingEnd ℂ) u).im = 0
    simp only [Complex.add_im, Complex.conj_im]
    ring
  have hz_im : (z + star z).im = 0 := by
    change (z + (starRingEnd ℂ) z).im = 0
    simp only [Complex.add_im, Complex.conj_im]
    ring
  rw [hu_im, hz_im]
  simp only [mul_zero, sub_zero]
  rfl

lemma large_abs_of_positive_coefficients
    (A B c d : ℝ) (hA_lower : -1 ≤ A) (hA_upper : A ≤ 1)
    (hB_lower : -1 ≤ B) (hB_upper : B ≤ 1)
    (hc_upper : c ≤ 1) (hd_upper : d ≤ 1)
    (hcd : (11 : ℝ) / 9 < c + d)
    (hAB : (29 : ℝ) / 15 < |A + B|) :
    (76 : ℝ) / 33 < |2 * c * A + 2 * d * B| := by
  by_cases hsum : 0 ≤ A + B
  · rw [abs_of_nonneg hsum] at hAB
    have hdefA : 0 ≤ (1 - c) * (1 - A) :=
      mul_nonneg (sub_nonneg.mpr hc_upper) (sub_nonneg.mpr hA_upper)
    have hdefB : 0 ≤ (1 - d) * (1 - B) :=
      mul_nonneg (sub_nonneg.mpr hd_upper) (sub_nonneg.mpr hB_upper)
    have hexpr : (76 : ℝ) / 33 < 2 * c * A + 2 * d * B := by
      nlinarith
    exact hexpr.trans_le (le_abs_self _)
  · push Not at hsum
    rw [abs_of_neg hsum] at hAB
    have hdefA : 0 ≤ (1 - c) * (1 + A) :=
      mul_nonneg (sub_nonneg.mpr hc_upper) (by linarith)
    have hdefB : 0 ≤ (1 - d) * (1 + B) :=
      mul_nonneg (sub_nonneg.mpr hd_upper) (by linarith)
    have hexpr : (76 : ℝ) / 33 < -(2 * c * A + 2 * d * B) := by
      nlinarith
    exact hexpr.trans_le (neg_le_abs _)

lemma averaged_two_pair_re_lt {p : ℕ} [NeZero p] {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) (r s : ZMod p) (z w : ℂ)
    (q : ZMod p) (hq : q ≠ 0)
    (hupper : ∀ t : ZMod p, t ≠ 0 →
      ‖pair hω r z t + pair hω s w t‖ < (76 : ℝ) / 33) :
    |((pair hω r z q + pair hω s w q) +
        (pair hω r z (-q) + pair hω s w (-q))).re / 2| <
      (76 : ℝ) / 33 := by
  let u : ℂ := pair hω r z q + pair hω s w q
  let v : ℂ := pair hω r z (-q) + pair hω s w (-q)
  have hu := hupper q hq
  have hv := hupper (-q) (neg_ne_zero.mpr hq)
  have hre : |(u + v).re| ≤ ‖u + v‖ := Complex.abs_re_le_norm (u + v)
  have htri : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  have hnorm : ‖u + v‖ < 2 * ((76 : ℝ) / 33) := by
    dsimp only [u, v] at hu hv ⊢
    nlinarith
  change |(u + v).re / 2| < (76 : ℝ) / 33
  rw [abs_div]
  norm_num
  have hre' : |u.re + v.re| ≤ ‖u + v‖ := by
    simpa only [Complex.add_re] using hre
  apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  nlinarith

lemma eleven_two_pair_norm_bound_contradiction_of_sum_sq_gt_fifteen
    {ω : ℂ} (hω : IsPrimitiveRoot ω 11)
    (r s : ZMod 11) (z w : ℂ)
    (hz : Complex.normSq z = 1) (hw : Complex.normSq w = 1)
    (hr0 : r ≠ 0) (hs0 : s ≠ 0) (hrs : r ≠ s) (hrns : r ≠ -s)
    (hsum_sq : 15 < (z + star z + (w + star w)).re ^ 2)
    (hupper : ∀ q : ZMod 11, q ≠ 0 →
      ‖pair hω r z q + pair hω s w q‖ < (76 : ℝ) / 33) : False := by
  classical
  have hznorm_sq : ‖z‖ ^ 2 = 1 := by
    simpa only [Complex.normSq_eq_norm_sq] using hz
  have hwnorm_sq : ‖w‖ ^ 2 = 1 := by
    simpa only [Complex.normSq_eq_norm_sq] using hw
  have hznorm : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have hwnorm : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
  have hzabs : |z.re| ≤ 1 := by
    simpa only [hznorm] using Complex.abs_re_le_norm z
  have hwabs : |w.re| ≤ 1 := by
    simpa only [hwnorm] using Complex.abs_re_le_norm w
  have hzupper : z.re ≤ 1 := (le_abs_self z.re).trans hzabs
  have hzlower : -1 ≤ z.re := by nlinarith [neg_le_abs z.re]
  have hwupper : w.re ≤ 1 := (le_abs_self w.re).trans hwabs
  have hwlower : -1 ≤ w.re := by nlinarith [neg_le_abs w.re]
  have hstar_re (u : ℂ) : (star u).re = u.re := by
    change ((starRingEnd ℂ) u).re = u.re
    exact Complex.conj_re u
  have hsum_re : (z + star z + (w + star w)).re =
      2 * (z.re + w.re) := by
    simp only [Complex.add_re]
    rw [hstar_re, hstar_re]
    ring
  have hAB : (29 : ℝ) / 15 < |z.re + w.re| := by
    rw [hsum_re] at hsum_sq
    have habs_sq : |z.re + w.re| ^ 2 = (z.re + w.re) ^ 2 := sq_abs _
    nlinarith [abs_nonneg (z.re + w.re)]
  let η : ℂ := Complex.exp (2 * Real.pi * Complex.I / 11)
  have hη : IsPrimitiveRoot η 11 :=
    Complex.isPrimitiveRoot_exp 11 (by norm_num)
  obtain ⟨a, ha_lt, haω⟩ := hη.eq_pow_of_pow_eq_one hω.pow_eq_one
  have ha0 : (a : ZMod 11) ≠ 0 := by
    intro ha
    have hpows : η ^ a = η ^ 0 :=
      PeriodOrbit.primitiveRoot_pow_eq_of_natCast_eq hη a 0 (by simpa using ha)
    apply hω.ne_one (by norm_num : 1 < 11)
    rw [← haω, hpows, pow_zero]
  obtain ⟨q, hq, htargets⟩ :=
    exists_frequency_pair_eleven (a : ZMod 11) r s ha0 hr0 hs0 hrs hrns
  have havg_bound := averaged_two_pair_re_lt hω r s z w q hq hupper
  have havg_formula (kr ks : ℕ) (hkr : kr < 11) (hks : ks < 11)
      (htr : frequencyTargetEleven (a : ZMod 11) r q kr = true)
      (hts : frequencyTargetEleven (a : ZMod 11) s q ks = true) :
      ((pair hω r z q + pair hω s w q) +
          (pair hω r z (-q) + pair hω s w (-q))).re / 2 =
        2 * Real.cos (2 * Real.pi * kr / 11) * z.re +
          2 * Real.cos (2 * Real.pi * ks / 11) * w.re := by
    have hrpair : (pair hω r z q + pair hω r z (-q)).re =
        4 * Real.cos (2 * Real.pi * kr / 11) * z.re := by
      rw [pair_add_neg_re,
        zmodChar_pair_re_of_frequencyTargetEleven hω a kr hkr haω r q htr]
      simp only [Complex.add_re, hstar_re]
      ring
    have hspair : (pair hω s w q + pair hω s w (-q)).re =
        4 * Real.cos (2 * Real.pi * ks / 11) * w.re := by
      rw [pair_add_neg_re,
        zmodChar_pair_re_of_frequencyTargetEleven hω a ks hks haω s q hts]
      simp only [Complex.add_re, hstar_re]
      ring
    rw [show (pair hω r z q + pair hω s w q) +
        (pair hω r z (-q) + pair hω s w (-q)) =
          (pair hω r z q + pair hω r z (-q)) +
            (pair hω s w q + pair hω s w (-q)) by ring,
      Complex.add_re, hrpair, hspair]
    ring
  have hpositive (kr ks : ℕ) (hkr : kr < 11) (hks : ks < 11)
      (htr : frequencyTargetEleven (a : ZMod 11) r q kr = true)
      (hts : frequencyTargetEleven (a : ZMod 11) s q ks = true)
      (hcos : (11 : ℝ) / 9 <
        Real.cos (2 * Real.pi * kr / 11) +
          Real.cos (2 * Real.pi * ks / 11)) : False := by
    have hformula := havg_formula kr ks hkr hks htr hts
    rw [hformula] at havg_bound
    have hlarge := large_abs_of_positive_coefficients z.re w.re
      (Real.cos (2 * Real.pi * kr / 11))
      (Real.cos (2 * Real.pi * ks / 11))
      hzlower hzupper hwlower hwupper
      (Real.cos_le_one _) (Real.cos_le_one _) hcos hAB
    linarith
  have hnegative (kr ks : ℕ) (hkr : kr < 11) (hks : ks < 11)
      (htr : frequencyTargetEleven (a : ZMod 11) r q kr = true)
      (hts : frequencyTargetEleven (a : ZMod 11) s q ks = true)
      (hcos : Real.cos (2 * Real.pi * kr / 11) +
          Real.cos (2 * Real.pi * ks / 11) < -(4 : ℝ) / 3) : False := by
    have hformula := havg_formula kr ks hkr hks htr hts
    rw [hformula] at havg_bound
    have hcLower := Real.neg_one_le_cos (2 * Real.pi * kr / 11)
    have hdLower := Real.neg_one_le_cos (2 * Real.pi * ks / 11)
    have hlarge' := large_abs_of_positive_coefficients z.re w.re
      (-Real.cos (2 * Real.pi * kr / 11))
      (-Real.cos (2 * Real.pi * ks / 11))
      hzlower hzupper hwlower hwupper (by linarith) (by linarith)
      (by linarith) hAB
    have hlarge : (76 : ℝ) / 33 <
        |2 * Real.cos (2 * Real.pi * kr / 11) * z.re +
          2 * Real.cos (2 * Real.pi * ks / 11) * w.re| := by
      rw [show 2 * (-Real.cos (2 * Real.pi * kr / 11)) * z.re +
          2 * (-Real.cos (2 * Real.pi * ks / 11)) * w.re =
        -(2 * Real.cos (2 * Real.pi * kr / 11) * z.re +
          2 * Real.cos (2 * Real.pi * ks / 11) * w.re) by ring,
        abs_neg] at hlarge'
      exact hlarge'
    linarith
  rcases htargets with (htargets | htargets) | (htargets | htargets)
  · exact hpositive 1 2 (by norm_num) (by norm_num) htargets.1 htargets.2
      (by
        convert cos_two_pi_div_eleven_add_cos_four_pi_div_eleven_gt using 1
        all_goals ring)
  · exact hpositive 2 1 (by norm_num) (by norm_num) htargets.1 htargets.2
      (by
        convert cos_two_pi_div_eleven_add_cos_four_pi_div_eleven_gt using 1
        all_goals ring)
  · exact hnegative 4 5 (by norm_num) (by norm_num) htargets.1 htargets.2
      (by
        convert cos_eight_pi_div_eleven_add_cos_ten_pi_div_eleven_lt using 1
        all_goals ring)
  · exact hnegative 5 4 (by norm_num) (by norm_num) htargets.1 htargets.2
      (by
        convert cos_eight_pi_div_eleven_add_cos_ten_pi_div_eleven_lt using 1
        all_goals ring)

lemma moment_bounds_contradiction (p : ℕ) (hp : 13 ≤ p) (T S₄ : ℝ)
    (hupper : S₄ - T ^ 4 ≤
      ((76 : ℝ) / 33) ^ 2 * (4 * p - T ^ 2))
    (hT16 : T ^ 2 ≤ 16)
    (hsmall : T ^ 2 ≤ 12 → 28 * p ≤ S₄)
    (hlarge : 12 < T ^ 2 → 4 * p + 2 * p * T ^ 2 ≤ S₄) : False := by
  have hpR : (13 : ℝ) ≤ p := by exact_mod_cast hp
  have hTsq : 0 ≤ T ^ 2 := sq_nonneg T
  by_cases hT12 : T ^ 2 ≤ 12
  · have hinterval : 0 ≤ (12 - T ^ 2) * (12 + T ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hT12) (by linarith)
    have hlower := hsmall hT12
    nlinarith
  · push Not at hT12
    have hlower := hlarge hT12
    have hinterval : 0 ≤ (T ^ 2 - 12) * (16 - T ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hT12.le) (sub_nonneg.mpr hT16)
    have hcoefficient : 0 ≤
        4 * (1 - ((76 : ℝ) / 33) ^ 2) + 2 * T ^ 2 := by
      nlinarith
    have hpdelta : 0 ≤ ((p : ℝ) - 13) *
        (4 * (1 - ((76 : ℝ) / 33) ^ 2) + 2 * T ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hpR) hcoefficient
    nlinarith

lemma moment_bounds_contradiction_eleven_collision (T S₄ : ℝ)
    (hupper : S₄ - T ^ 4 ≤
      ((76 : ℝ) / 33) ^ 2 * (4 * 11 - T ^ 2))
    (hT16 : T ^ 2 ≤ 16)
    (hsmall : T ^ 2 ≤ 12 → 28 * 11 ≤ S₄)
    (hcollision : 6 * 11 + 2 * 11 * T ^ 2 ≤ S₄) : False := by
  have hTsq : 0 ≤ T ^ 2 := sq_nonneg T
  by_cases hT11 : T ^ 2 ≤ 11
  · have hlower := hsmall (by linarith)
    have hinterval : 0 ≤ T ^ 2 * (11 - T ^ 2) :=
      mul_nonneg hTsq (sub_nonneg.mpr hT11)
    nlinarith
  · push Not at hT11
    have hinterval : 0 ≤ (T ^ 2 - 11) * (16 - T ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hT11.le) (sub_nonneg.mpr hT16)
    nlinarith

lemma fifteen_lt_sq_of_eleven_noncollision (T S₄ : ℝ)
    (hupper : S₄ - T ^ 4 ≤
      ((76 : ℝ) / 33) ^ 2 * (4 * 11 - T ^ 2))
    (hS₄ : S₄ = 36 * 11) : 15 < T ^ 2 := by
  by_contra hT15
  push Not at hT15
  have hTsq : 0 ≤ T ^ 2 := sq_nonneg T
  have hinterval : 0 ≤ T ^ 2 * (15 - T ^ 2) :=
    mul_nonneg hTsq (sub_nonneg.mpr hT15)
  nlinarith

set_option maxHeartbeats 1000000 in
theorem two_pair_norm_bound_contradiction {p : ℕ} [NeZero p] {ω : ℂ}
    [Fact p.Prime] (hp : 11 ≤ p) (hω : IsPrimitiveRoot ω p)
    (r s : ZMod p) (z w : ℂ)
    (hz : Complex.normSq z = 1) (hw : Complex.normSq w = 1)
    (hr0 : r ≠ 0) (hs0 : s ≠ 0) (hrs : r ≠ s) (hrns : r ≠ -s)
    (hupper : ∀ q : ZMod p, q ≠ 0 →
      ‖pair hω r z q + pair hω s w q‖ < (76 : ℝ) / 33) : False := by
  classical
  have hplus : r + s ≠ 0 := by
    intro h
    apply hrns
    linear_combination h
  have hminus : r - s ≠ 0 := by
    intro h
    apply hrs
    linear_combination h
  have htwo : (2 : ZMod p) ≠ 0 :=
    zmod_natCast_ne_zero_of_pos_of_lt (p := p) (k := 2) (by norm_num) (by omega)
  have hfour : (4 : ZMod p) ≠ 0 :=
    zmod_natCast_ne_zero_of_pos_of_lt (p := p) (k := 4) (by norm_num) (by omega)
  have height : (8 : ZMod p) ≠ 0 :=
    zmod_natCast_ne_zero_of_pos_of_lt (p := p) (k := 8) (by norm_num) (by omega)
  have hten : (10 : ZMod p) ≠ 0 :=
    zmod_natCast_ne_zero_of_pos_of_lt (p := p) (k := 10) (by norm_num) (by omega)
  have h2r : r + r ≠ 0 := by
    intro h
    apply (mul_ne_zero htwo hr0)
    linear_combination h
  have h4r : r + r + r + r ≠ 0 := by
    intro h
    apply (mul_ne_zero hfour hr0)
    linear_combination h
  have h2s : s + s ≠ 0 := by
    intro h
    apply (mul_ne_zero htwo hs0)
    linear_combination h
  have h4s : s + s + s + s ≠ 0 := by
    intro h
    apply (mul_ne_zero hfour hs0)
    linear_combination h
  have h2plus : r + r + (s + s) ≠ 0 := by
    intro h
    apply (mul_ne_zero htwo hplus)
    linear_combination h
  have h2minus : r + r - (s + s) ≠ 0 := by
    intro h
    apply (mul_ne_zero htwo hminus)
    linear_combination h
  let X : ZMod p → ℂ := fun q => pair hω r z q + pair hω s w q
  let x : ZMod p → ℝ := fun q => (X q).re
  have hXstar (q : ZMod p) : star (X q) = X q := by
    dsimp only [X]
    rw [star_add, star_pair, star_pair]
  have hXeq (q : ZMod p) : X q = ((x q : ℝ) : ℂ) := by
    have hstar := hXstar q
    change (starRingEnd ℂ) (X q) = X q at hstar
    exact (Complex.conj_eq_iff_re.mp hstar).symm
  have hpow_re (k : ℕ) (q : ZMod p) : (X q ^ k).re = x q ^ k := by
    rw [hXeq]
    norm_cast
  have hsum_pow_re (k : ℕ) :
      (∑ q : ZMod p, X q ^ k).re = ∑ q : ZMod p, x q ^ k := by
    change Complex.reCLM (∑ q : ZMod p, X q ^ k) = _
    rw [map_sum]
    simp only [Complex.reCLM_apply, hpow_re]
  have hsecondC : ∑ q : ZMod p, X q ^ 2 = 4 * p := by
    simpa only [X] using
      sum_two_pair_sq hω r s z w hz hw h2r h2s hplus hminus
  have hsecond : ∑ q : ZMod p, x q ^ 2 = 4 * p := by
    calc
      ∑ q : ZMod p, x q ^ 2 = (∑ q : ZMod p, X q ^ 2).re :=
        (hsum_pow_re 2).symm
      _ = (4 * (p : ℂ)).re := congrArg Complex.re hsecondC
      _ = 4 * p := by norm_num
  have hfourthC : ∑ q : ZMod p, X q ^ 4 =
      36 * p +
        4 * (if r + r + r + s = 0 then
          p * (z ^ 3 * w + (star z) ^ 3 * star w)
        else if r + r + r - s = 0 then
          p * (z ^ 3 * star w + (star z) ^ 3 * w)
        else 0) +
        4 * (if s + s + s + r = 0 then
          p * (w ^ 3 * z + (star w) ^ 3 * star z)
        else if s + s + s - r = 0 then
          p * (w ^ 3 * star z + (star w) ^ 3 * z)
        else 0) := by
    simpa only [X] using sum_two_pair_fourth (by omega : 11 ≤ p)
      hω r s z w hz hw hr0 hs0
      h2r h4r h2s h4s hplus hminus h2plus h2minus
  let T : ℝ := x 0
  let S₄ : ℝ := ∑ q : ZMod p, x q ^ 4
  have hXzero : X 0 = z + star z + (w + star w) := by
    simp [X, pair, phase]
  have hTexpr : T ^ 2 = (z + star z + (w + star w)).re ^ 2 := by
    dsimp only [T, x]
    rw [hXzero]
  have hT16 : T ^ 2 ≤ 16 := by
    rw [hTexpr]
    exact unit_pair_sq_le_sixteen hz hw
  let E : Finset (ZMod p) := Finset.univ.erase 0
  have hupper_term (q : ZMod p) (hq : q ∈ E) :
      x q ^ 4 ≤ ((76 : ℝ) / 33) ^ 2 * x q ^ 2 := by
    have hq0 : q ≠ 0 := (Finset.mem_erase.mp hq).1
    have hnorm : |x q| = ‖X q‖ := by
      rw [hXeq, Complex.norm_real, Real.norm_eq_abs]
    have habs : |x q| < (76 : ℝ) / 33 := by
      rw [hnorm]
      exact hupper q hq0
    have habs_sq : |x q| ^ 2 < ((76 : ℝ) / 33) ^ 2 := by
      nlinarith [abs_nonneg (x q)]
    have hsq : x q ^ 2 ≤ ((76 : ℝ) / 33) ^ 2 := by
      simpa only [sq_abs] using habs_sq.le
    have hproduct : 0 ≤ x q ^ 2 *
        (((76 : ℝ) / 33) ^ 2 - x q ^ 2) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hsq)
    nlinarith
  have hupper_sum :
      (∑ q ∈ E, x q ^ 4) ≤
        ((76 : ℝ) / 33) ^ 2 * ∑ q ∈ E, x q ^ 2 := by
    calc
      (∑ q ∈ E, x q ^ 4) ≤
          ∑ q ∈ E, ((76 : ℝ) / 33) ^ 2 * x q ^ 2 := by
            apply Finset.sum_le_sum
            intro q hq
            exact hupper_term q hq
      _ = ((76 : ℝ) / 33) ^ 2 * ∑ q ∈ E, x q ^ 2 := by
        rw [Finset.mul_sum]
  have hsplit2 : (∑ q ∈ E, x q ^ 2) + T ^ 2 = 4 * p := by
    have h := Finset.sum_erase_add (s := (Finset.univ : Finset (ZMod p)))
      (f := fun q => x q ^ 2) (Finset.mem_univ 0)
    change (∑ q ∈ E, x q ^ 2) + T ^ 2 = ∑ q : ZMod p, x q ^ 2 at h
    rwa [hsecond] at h
  have hsplit4 : (∑ q ∈ E, x q ^ 4) + T ^ 4 = S₄ := by
    have h := Finset.sum_erase_add (s := (Finset.univ : Finset (ZMod p)))
      (f := fun q => x q ^ 4) (Finset.mem_univ 0)
    change (∑ q ∈ E, x q ^ 4) + T ^ 4 = S₄ at h
    exact h
  have hmoment_upper : S₄ - T ^ 4 ≤
      ((76 : ℝ) / 33) ^ 2 * (4 * p - T ^ 2) := by
    nlinarith
  have hwstar : Complex.normSq (star w) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_star, ← Complex.normSq_eq_norm_sq, hw]
  have hzstar : Complex.normSq (star z) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_star, ← Complex.normSq_eq_norm_sq, hz]
  have hnotC_of_A (hA : r + r + r + s = 0) : s + s + s + r ≠ 0 := by
    intro hC
    have hzero : (8 : ZMod p) * r = 0 := by
      linear_combination 3 * hA - hC
    exact (mul_ne_zero height hr0) hzero
  have hnotD_of_A (hA : r + r + r + s = 0) : s + s + s - r ≠ 0 := by
    intro hD
    have hzero : (10 : ZMod p) * r = 0 := by
      linear_combination 3 * hA - hD
    exact (mul_ne_zero hten hr0) hzero
  have hnotC_of_B (hB : r + r + r - s = 0) : s + s + s + r ≠ 0 := by
    intro hC
    have hzero : (10 : ZMod p) * r = 0 := by
      linear_combination 3 * hB + hC
    exact (mul_ne_zero hten hr0) hzero
  have hnotD_of_B (hB : r + r + r - s = 0) : s + s + s - r ≠ 0 := by
    intro hD
    have hzero : (8 : ZMod p) * r = 0 := by
      linear_combination 3 * hB + hD
    exact (mul_ne_zero height hr0) hzero
  have hsmall : T ^ 2 ≤ 12 → 28 * p ≤ S₄ := by
    intro hT12
    by_cases hA : r + r + r + s = 0
    · have hC := hnotC_of_A hA
      have hD := hnotD_of_A hA
      have hS : S₄ = 36 * p +
          4 * p * (z ^ 3 * w + (star z) ^ 3 * star w).re := by
        calc
          S₄ = (∑ q : ZMod p, X q ^ 4).re := (hsum_pow_re 4).symm
          _ = _ := by rw [hfourthC]; simp [hA, hC, hD]; ring
      have hE := neg_two_le_unit_exception hz hwstar
      simp only [star_star] at hE
      rw [hS]
      have hp0 : (0 : ℝ) ≤ p := by positivity
      nlinarith
    · by_cases hB : r + r + r - s = 0
      · have hC := hnotC_of_B hB
        have hD := hnotD_of_B hB
        have hS : S₄ = 36 * p +
            4 * p * (z ^ 3 * star w + (star z) ^ 3 * w).re := by
          calc
            S₄ = (∑ q : ZMod p, X q ^ 4).re := (hsum_pow_re 4).symm
            _ = _ := by rw [hfourthC]; simp [hA, hB, hC, hD]; ring
        have hE := neg_two_le_unit_exception hz hw
        rw [hS]
        have hp0 : (0 : ℝ) ≤ p := by positivity
        nlinarith
      · by_cases hC : s + s + s + r = 0
        · have hS : S₄ = 36 * p +
              4 * p * (w ^ 3 * z + (star w) ^ 3 * star z).re := by
            calc
              S₄ = (∑ q : ZMod p, X q ^ 4).re := (hsum_pow_re 4).symm
              _ = _ := by rw [hfourthC]; simp [hA, hB, hC]; ring
          have hE := neg_two_le_unit_exception hw hzstar
          simp only [star_star] at hE
          rw [hS]
          have hp0 : (0 : ℝ) ≤ p := by positivity
          nlinarith
        · by_cases hD : s + s + s - r = 0
          · have hS : S₄ = 36 * p +
                4 * p * (w ^ 3 * star z + (star w) ^ 3 * z).re := by
              calc
                S₄ = (∑ q : ZMod p, X q ^ 4).re := (hsum_pow_re 4).symm
                _ = _ := by rw [hfourthC]; simp [hA, hB, hC, hD]; ring
            have hE := neg_two_le_unit_exception hw hz
            rw [hS]
            have hp0 : (0 : ℝ) ≤ p := by positivity
            nlinarith
          · have hS : S₄ = 36 * p := by
              calc
                S₄ = (∑ q : ZMod p, X q ^ 4).re := (hsum_pow_re 4).symm
                _ = _ := by rw [hfourthC]; simp [hA, hB, hC, hD]
            rw [hS]
            have hp0 : (0 : ℝ) ≤ p := by positivity
            nlinarith
  have hlarge : 12 < T ^ 2 → 4 * p + 2 * p * T ^ 2 ≤ S₄ := by
    intro hT12
    by_cases hA : r + r + r + s = 0
    · have hC := hnotC_of_A hA
      have hD := hnotD_of_A hA
      have hS : S₄ = 36 * p +
          4 * p * (z ^ 3 * w + (star z) ^ 3 * star w).re := by
        calc
          S₄ = (∑ q : ZMod p, X q ^ 4).re := (hsum_pow_re 4).symm
          _ = _ := by rw [hfourthC]; simp [hA, hC, hD]; ring
      have htrig := unit_pair_sq_le_exception hz hwstar
      simp only [star_star] at htrig
      have hleft :
          (z + star z + (star w + w)).re ^ 2 = T ^ 2 := by
        calc
          _ = (z + star z + (w + star w)).re ^ 2 := by ring
          _ = T ^ 2 := hTexpr.symm
      rw [hleft] at htrig
      rw [hS]
      have hp0 : (0 : ℝ) ≤ p := by positivity
      nlinarith
    · by_cases hB : r + r + r - s = 0
      · have hC := hnotC_of_B hB
        have hD := hnotD_of_B hB
        have hS : S₄ = 36 * p +
            4 * p * (z ^ 3 * star w + (star z) ^ 3 * w).re := by
          calc
            S₄ = (∑ q : ZMod p, X q ^ 4).re := (hsum_pow_re 4).symm
            _ = _ := by rw [hfourthC]; simp [hA, hB, hC, hD]; ring
        have htrig := unit_pair_sq_le_exception hz hw
        rw [← hTexpr] at htrig
        rw [hS]
        have hp0 : (0 : ℝ) ≤ p := by positivity
        nlinarith
      · by_cases hC : s + s + s + r = 0
        · have hS : S₄ = 36 * p +
              4 * p * (w ^ 3 * z + (star w) ^ 3 * star z).re := by
            calc
              S₄ = (∑ q : ZMod p, X q ^ 4).re := (hsum_pow_re 4).symm
              _ = _ := by rw [hfourthC]; simp [hA, hB, hC]; ring
          have htrig := unit_pair_sq_le_exception hw hzstar
          simp only [star_star] at htrig
          have hleft :
              (w + star w + (star z + z)).re ^ 2 = T ^ 2 := by
            calc
              _ = (z + star z + (w + star w)).re ^ 2 := by ring
              _ = T ^ 2 := hTexpr.symm
          rw [hleft] at htrig
          rw [hS]
          have hp0 : (0 : ℝ) ≤ p := by positivity
          nlinarith
        · by_cases hD : s + s + s - r = 0
          · have hS : S₄ = 36 * p +
                4 * p * (w ^ 3 * star z + (star w) ^ 3 * z).re := by
              calc
                S₄ = (∑ q : ZMod p, X q ^ 4).re := (hsum_pow_re 4).symm
                _ = _ := by rw [hfourthC]; simp [hA, hB, hC, hD]; ring
            have htrig := unit_pair_sq_le_exception hw hz
            have hleft : (w + star w + (z + star z)).re ^ 2 = T ^ 2 := by
              calc
                _ = (z + star z + (w + star w)).re ^ 2 := by ring
                _ = T ^ 2 := hTexpr.symm
            rw [hleft] at htrig
            rw [hS]
            have hp0 : (0 : ℝ) ≤ p := by positivity
            nlinarith
          · have hS : S₄ = 36 * p := by
              calc
                S₄ = (∑ q : ZMod p, X q ^ 4).re := (hsum_pow_re 4).symm
                _ = _ := by rw [hfourthC]; simp [hA, hB, hC, hD]
            rw [hS]
            have hp0 : (0 : ℝ) ≤ p := by positivity
            nlinarith
  by_cases hp13 : 13 ≤ p
  · exact moment_bounds_contradiction p hp13 T S₄ hmoment_upper hT16 hsmall hlarge
  · have hp_cases : p = 11 ∨ p = 12 := by omega
    have hp_eq : p = 11 := by
      rcases hp_cases with hp_eq | hp_eq
      · exact hp_eq
      · subst p
        have hprime : Nat.Prime 12 := Fact.out
        norm_num at hprime
    subst p
    by_cases hA : r + r + r + s = 0
    · have hC := hnotC_of_A hA
      have hD := hnotD_of_A hA
      have hS : S₄ = 36 * 11 +
          4 * 11 * (z ^ 3 * w + (star z) ^ 3 * star w).re := by
        calc
          S₄ = (∑ q : ZMod 11, X q ^ 4).re := (hsum_pow_re 4).symm
          _ = _ := by rw [hfourthC]; simp [hA, hC, hD]; ring
      have htrig := unit_pair_sq_le_exception_fifteen hz hwstar
      simp only [star_star] at htrig
      have hleft :
          (z + star z + (star w + w)).re ^ 2 = T ^ 2 := by
        calc
          _ = (z + star z + (w + star w)).re ^ 2 := by ring
          _ = T ^ 2 := hTexpr.symm
      rw [hleft] at htrig
      have hcollision : 6 * 11 + 2 * 11 * T ^ 2 ≤ S₄ := by
        rw [hS]
        nlinarith
      exact moment_bounds_contradiction_eleven_collision T S₄
        hmoment_upper hT16 hsmall hcollision
    · by_cases hB : r + r + r - s = 0
      · have hC := hnotC_of_B hB
        have hD := hnotD_of_B hB
        have hS : S₄ = 36 * 11 +
            4 * 11 * (z ^ 3 * star w + (star z) ^ 3 * w).re := by
          calc
            S₄ = (∑ q : ZMod 11, X q ^ 4).re := (hsum_pow_re 4).symm
            _ = _ := by rw [hfourthC]; simp [hA, hB, hC, hD]; ring
        have htrig := unit_pair_sq_le_exception_fifteen hz hw
        rw [← hTexpr] at htrig
        have hcollision : 6 * 11 + 2 * 11 * T ^ 2 ≤ S₄ := by
          rw [hS]
          nlinarith
        exact moment_bounds_contradiction_eleven_collision T S₄
          hmoment_upper hT16 hsmall hcollision
      · by_cases hC : s + s + s + r = 0
        · have hS : S₄ = 36 * 11 +
              4 * 11 * (w ^ 3 * z + (star w) ^ 3 * star z).re := by
            calc
              S₄ = (∑ q : ZMod 11, X q ^ 4).re := (hsum_pow_re 4).symm
              _ = _ := by rw [hfourthC]; simp [hA, hB, hC]; ring
          have htrig := unit_pair_sq_le_exception_fifteen hw hzstar
          simp only [star_star] at htrig
          have hleft :
              (w + star w + (star z + z)).re ^ 2 = T ^ 2 := by
            calc
              _ = (z + star z + (w + star w)).re ^ 2 := by ring
              _ = T ^ 2 := hTexpr.symm
          rw [hleft] at htrig
          have hcollision : 6 * 11 + 2 * 11 * T ^ 2 ≤ S₄ := by
            rw [hS]
            nlinarith
          exact moment_bounds_contradiction_eleven_collision T S₄
            hmoment_upper hT16 hsmall hcollision
        · by_cases hD : s + s + s - r = 0
          · have hS : S₄ = 36 * 11 +
                4 * 11 * (w ^ 3 * star z + (star w) ^ 3 * z).re := by
              calc
                S₄ = (∑ q : ZMod 11, X q ^ 4).re := (hsum_pow_re 4).symm
                _ = _ := by rw [hfourthC]; simp [hA, hB, hC, hD]; ring
            have htrig := unit_pair_sq_le_exception_fifteen hw hz
            have hleft : (w + star w + (z + star z)).re ^ 2 = T ^ 2 := by
              calc
                _ = (z + star z + (w + star w)).re ^ 2 := by ring
                _ = T ^ 2 := hTexpr.symm
            rw [hleft] at htrig
            have hcollision : 6 * 11 + 2 * 11 * T ^ 2 ≤ S₄ := by
              rw [hS]
              nlinarith
            exact moment_bounds_contradiction_eleven_collision T S₄
              hmoment_upper hT16 hsmall hcollision
          · have hS : S₄ = 36 * 11 := by
              calc
                S₄ = (∑ q : ZMod 11, X q ^ 4).re := (hsum_pow_re 4).symm
                _ = _ := by rw [hfourthC]; simp [hA, hB, hC, hD]
            have hT15 := fifteen_lt_sq_of_eleven_noncollision T S₄
              hmoment_upper hS
            have hsum_sq : 15 < (z + star z + (w + star w)).re ^ 2 := by
              rwa [← hTexpr]
            exact eleven_two_pair_norm_bound_contradiction_of_sum_sq_gt_fifteen
              hω r s z w hz hw hr0 hs0 hrs hrns hsum_sq hupper

end Submission.PhaseFour
