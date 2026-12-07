import Mathlib

open Polynomial
open scoped ComplexConjugate

private lemma putnam_1975_a2_real_forward {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) :
    x * y < 1 ∧ 0 < (1 + x) * (1 + y) ∧ 0 < (1 - x) * (1 - y) := by
  have hx' := abs_lt.mp hx
  have hy' := abs_lt.mp hy
  constructor
  · have hmulabs : |x * y| < 1 := by
      rw [abs_mul]
      calc
        |x| * |y| ≤ |x| * 1 := mul_le_mul_of_nonneg_left hy.le (abs_nonneg x)
        _ < 1 * 1 := mul_lt_mul_of_pos_right hx (by norm_num : (0 : ℝ) < 1)
        _ = 1 := by norm_num
    exact lt_of_le_of_lt (le_abs_self (x * y)) hmulabs
  constructor
  · exact mul_pos (by linarith [hx'.1]) (by linarith [hy'.1])
  · exact mul_pos (by linarith [hx'.2]) (by linarith [hy'.2])

private lemma putnam_1975_a2_real_reverse {x y : ℝ}
    (hxy : x * y < 1) (hneg : 0 < (1 + x) * (1 + y))
    (hpos : 0 < (1 - x) * (1 - y)) :
    |x| < 1 ∧ |y| < 1 := by
  have hxlt : x < 1 := by
    by_contra hxnot
    have hxge : 1 ≤ x := le_of_not_gt hxnot
    rcases (mul_pos_iff.mp hpos) with h | h
    · linarith [h.1]
    · have hyge : 1 ≤ y := by linarith [h.2]
      have hmul : 0 ≤ (x - 1) * (y - 1) :=
        mul_nonneg (sub_nonneg.mpr hxge) (sub_nonneg.mpr hyge)
      nlinarith
  have hxgt : -1 < x := by
    by_contra hxnot
    have hxle : x ≤ -1 := le_of_not_gt hxnot
    rcases (mul_pos_iff.mp hneg) with h | h
    · linarith [h.1]
    · have hyle : y ≤ -1 := by linarith [h.2]
      have hmul : 0 ≤ (-x - 1) * (-y - 1) := mul_nonneg (by linarith) (by linarith)
      nlinarith
  have hylt : y < 1 := by
    by_contra hynot
    have hyge : 1 ≤ y := le_of_not_gt hynot
    rcases (mul_pos_iff.mp hpos) with h | h
    · linarith [h.2]
    · have hxge : 1 ≤ x := by linarith [h.1]
      have hmul : 0 ≤ (x - 1) * (y - 1) :=
        mul_nonneg (sub_nonneg.mpr hxge) (sub_nonneg.mpr hyge)
      nlinarith
  have hygt : -1 < y := by
    by_contra hynot
    have hyle : y ≤ -1 := le_of_not_gt hynot
    rcases (mul_pos_iff.mp hneg) with h | h
    · linarith [h.2]
    · have hxle : x ≤ -1 := by linarith [h.1]
      have hmul : 0 ≤ (-x - 1) * (-y - 1) := mul_nonneg (by linarith) (by linarith)
      nlinarith
  exact ⟨abs_lt.mpr ⟨hxgt, hxlt⟩, abs_lt.mpr ⟨hygt, hylt⟩⟩

private lemma putnam_1975_a2_pair_forward {b c : ℝ} {z w : ℂ}
    (hsum : (b : ℂ) = -(z + w)) (hprod : (c : ℂ) = z * w)
    (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    c < 1 ∧ c - b > -1 ∧ c + b > -1 := by
  have hsum_im0 : z.im + w.im = 0 := by
    have h := congrArg Complex.im hsum
    simp at h
    linarith
  have hprod_im0 : z.re * w.im + z.im * w.re = 0 := by
    have h := congrArg Complex.im hprod
    simp [Complex.mul_im] at h
    linarith
  by_cases hz0 : z.im = 0
  · have hw0 : w.im = 0 := by linarith
    have hzre : |z.re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm z) hz
    have hwre : |w.re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm w) hw
    rcases putnam_1975_a2_real_forward hzre hwre with ⟨hxy, hneg, hpos⟩
    have hb : b = -(z.re + w.re) := by
      have h := congrArg Complex.re hsum
      simp at h
      linarith
    have hc : c = z.re * w.re := by
      have h := congrArg Complex.re hprod
      simp [Complex.mul_re, hz0, hw0] at h
      linarith
    constructor
    · rwa [hc]
    constructor
    · rw [hc, hb]
      nlinarith
    · rw [hc, hb]
      nlinarith
  · have hwconj : w = conj z := by
      have hwim : w.im = -z.im := by linarith
      have hprod' : z.im * (w.re - z.re) = 0 := by
        rw [hwim] at hprod_im0
        nlinarith
      have hdiff : w.re - z.re = 0 := (mul_eq_zero.mp hprod').resolve_left hz0
      have hwre : w.re = z.re := by linarith
      exact Complex.ext hwre hwim
    have hc : c = Complex.normSq z := by
      have hcC : (c : ℂ) = (Complex.normSq z : ℂ) := by
        simpa [hwconj, Complex.mul_conj] using hprod
      have h := congrArg Complex.re hcC
      simpa using h
    have hb : b = -2 * z.re := by
      have h := congrArg Complex.re hsum
      simp [hwconj] at h
      linarith
    have hc1 : c < 1 := by
      have hsq : ‖z‖ ^ 2 < 1 := (sq_lt_one_iff₀ (norm_nonneg z)).mpr hz
      simpa [Complex.sq_norm, hc] using hsq
    refine ⟨hc1, ?_, ?_⟩
    · rw [hc, hb, Complex.normSq_apply]
      have himsq : 0 < z.im ^ 2 := sq_pos_of_ne_zero hz0
      have hs : 0 ≤ (z.re + 1) ^ 2 := sq_nonneg (z.re + 1)
      nlinarith
    · rw [hc, hb, Complex.normSq_apply]
      have himsq : 0 < z.im ^ 2 := sq_pos_of_ne_zero hz0
      have hs : 0 ≤ (z.re - 1) ^ 2 := sq_nonneg (z.re - 1)
      nlinarith

private lemma putnam_1975_a2_pair_reverse {b c : ℝ} {z w : ℂ}
    (hsum : (b : ℂ) = -(z + w)) (hprod : (c : ℂ) = z * w)
    (hcond : c < 1 ∧ c - b > -1 ∧ c + b > -1) :
    ‖z‖ < 1 ∧ ‖w‖ < 1 := by
  rcases hcond with ⟨hc1, hcm, hcp⟩
  have hsum_im0 : z.im + w.im = 0 := by
    have h := congrArg Complex.im hsum
    simp at h
    linarith
  have hprod_im0 : z.re * w.im + z.im * w.re = 0 := by
    have h := congrArg Complex.im hprod
    simp [Complex.mul_im] at h
    linarith
  by_cases hz0 : z.im = 0
  · have hw0 : w.im = 0 := by linarith
    have hb : b = -(z.re + w.re) := by
      have h := congrArg Complex.re hsum
      simp at h
      linarith
    have hc : c = z.re * w.re := by
      have h := congrArg Complex.re hprod
      simp [Complex.mul_re, hz0, hw0] at h
      linarith
    have hxy : z.re * w.re < 1 := by rwa [← hc]
    have hneg : 0 < (1 + z.re) * (1 + w.re) := by
      rw [hc, hb] at hcm
      nlinarith
    have hpos : 0 < (1 - z.re) * (1 - w.re) := by
      rw [hc, hb] at hcp
      nlinarith
    rcases putnam_1975_a2_real_reverse hxy hneg hpos with ⟨hzabs, hwabs⟩
    constructor
    · rwa [← (Complex.abs_re_eq_norm (z := z)).mpr hz0]
    · rwa [← (Complex.abs_re_eq_norm (z := w)).mpr hw0]
  · have hwconj : w = conj z := by
      have hwim : w.im = -z.im := by linarith
      have hprod' : z.im * (w.re - z.re) = 0 := by
        rw [hwim] at hprod_im0
        nlinarith
      have hdiff : w.re - z.re = 0 := (mul_eq_zero.mp hprod').resolve_left hz0
      have hwre : w.re = z.re := by linarith
      exact Complex.ext hwre hwim
    have hc : c = Complex.normSq z := by
      have hcC : (c : ℂ) = (Complex.normSq z : ℂ) := by
        simpa [hwconj, Complex.mul_conj] using hprod
      have h := congrArg Complex.re hcC
      simpa using h
    have hzlt : ‖z‖ < 1 := by
      have hsq : ‖z‖ ^ 2 < 1 := by
        simpa [Complex.sq_norm, hc] using hc1
      exact (sq_lt_one_iff₀ (norm_nonneg z)).mp hsq
    constructor
    · exact hzlt
    · simpa [hwconj, Complex.norm_conj] using hzlt

-- fun (b, c) => c < 1 ∧ c - b > -1 ∧ c + b > -1
/--
For which ordered pairs $(b, c)$ of real numbers do both roots of $z^2 + bz + c$ lie strictly inside the unit disk (i.e., $\{|z| < 1\}$) in the complex plane?
-/
theorem putnam_1975_a2
: ∀ b c : ℝ, (∀ z : ℂ, (X^2 + (C (b : ℂ))*X + (C (c : ℂ)) : Polynomial ℂ).eval z = 0 → ‖z‖ < 1) ↔ ((fun (b, c) => c < 1 ∧ c - b > -1 ∧ c + b > -1) : (ℝ × ℝ) → Prop ) (b, c) := by
  intro b c
  classical
  let p : Polynomial ℂ := X ^ 2 + C (b : ℂ) * X + C (c : ℂ)
  have hpmonic : p.Monic := by
    simpa [p] using (Polynomial.isMonicOfDegree_add_add_two (b : ℂ) (c : ℂ)).monic
  have hpne : p ≠ 0 := hpmonic.ne_zero
  have hpdeg : p.natDegree = 2 := by
    simpa [p] using (Polynomial.isMonicOfDegree_add_add_two (b : ℂ) (c : ℂ)).natDegree_eq
  have hcard : p.roots.card = 2 := by
    simpa [hpdeg] using (IsAlgClosed.card_roots_eq_natDegree (p := p))
  obtain ⟨z, w, hroots⟩ := Multiset.card_eq_two.mp hcard
  have hroots_quad :
      (C (1 : ℂ) * X ^ 2 + C (b : ℂ) * X + C (c : ℂ)).roots = {z, w} := by
    simpa [p] using hroots
  have hsum : (b : ℂ) = -(z + w) := by
    simpa using
      (Polynomial.eq_neg_mul_add_of_roots_quadratic_eq_pair (R := ℂ) (a := (1 : ℂ))
        (b := (b : ℂ)) (c := (c : ℂ)) (x1 := z) (x2 := w) hroots_quad)
  have hprod : (c : ℂ) = z * w := by
    simpa using
      (Polynomial.eq_mul_mul_of_roots_quadratic_eq_pair (R := ℂ) (a := (1 : ℂ))
        (b := (b : ℂ)) (c := (c : ℂ)) (x1 := z) (x2 := w) hroots_quad)
  constructor
  · intro h
    have hz_eval : p.eval z = 0 := by
      have hzmem : z ∈ p.roots := by simp [hroots]
      simpa [Polynomial.IsRoot] using Polynomial.isRoot_of_mem_roots hzmem
    have hw_eval : p.eval w = 0 := by
      have hwmem : w ∈ p.roots := by simp [hroots]
      simpa [Polynomial.IsRoot] using Polynomial.isRoot_of_mem_roots hwmem
    have hz : ‖z‖ < 1 := h z (by simpa [p] using hz_eval)
    have hw : ‖w‖ < 1 := h w (by simpa [p] using hw_eval)
    exact putnam_1975_a2_pair_forward hsum hprod hz hw
  · intro hcond u hu
    have hzw_norm := putnam_1975_a2_pair_reverse hsum hprod hcond
    have humem : u ∈ p.roots := by
      exact (Polynomial.mem_roots hpne).mpr (by simpa [Polynomial.IsRoot, p] using hu)
    have huzw : u = z ∨ u = w := by
      simpa [hroots] using humem
    rcases huzw with rfl | rfl
    · exact hzw_norm.1
    · exact hzw_norm.2
