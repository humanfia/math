import Submission.NormTwoGap

namespace Submission.PhaseFive

open scoped ZMod

lemma pair_sq_eq_norm_sq
    {p : ℕ} [NeZero p] {ω : ℂ} (hω : IsPrimitiveRoot ω p)
    (r : ZMod p) (z : ℂ) (q : ZMod p) :
    PhaseFour.pair hω r z q ^ 2 =
      ((‖PhaseFour.pair hω r z q‖ ^ 2 : ℝ) : ℂ) := by
  calc
    PhaseFour.pair hω r z q ^ 2 =
        star (PhaseFour.pair hω r z q) *
          PhaseFour.pair hω r z q := by
            rw [PhaseFour.star_pair hω]
            ring
    _ = ((Complex.normSq (PhaseFour.pair hω r z q) : ℝ) : ℂ) :=
      Complex.normSq_eq_conj_mul_self.symm
    _ = ((‖PhaseFour.pair hω r z q‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.normSq_eq_norm_sq]

lemma pair_fourth_eq_norm_fourth
    {p : ℕ} [NeZero p] {ω : ℂ} (hω : IsPrimitiveRoot ω p)
    (r : ZMod p) (z : ℂ) (q : ZMod p) :
    PhaseFour.pair hω r z q ^ 4 =
      ((‖PhaseFour.pair hω r z q‖ ^ 4 : ℝ) : ℂ) := by
  rw [show PhaseFour.pair hω r z q ^ 4 =
    (PhaseFour.pair hω r z q ^ 2) ^ 2 by ring,
    pair_sq_eq_norm_sq]
  push_cast
  ring

theorem norm_sub_star_sq_lt_one_of_five_phase_bounds
    {ω : ℂ} (hω : IsPrimitiveRoot ω 5)
    (r : ZMod 5) (hr : r ≠ 0) (z : ℂ)
    (hz : Complex.normSq z = 2)
    (hupper : ∀ q : ZMod 5, q ≠ 0 →
      ‖PhaseFour.pair hω r z q‖ < (76 : ℝ) / 33) :
    ‖z - star z‖ ^ 2 < 1 := by
  classical
  have h2r : r + r ≠ 0 := by
    have hall : ∀ s : ZMod 5, s ≠ 0 → s + s ≠ 0 := by decide
    exact hall r hr
  have h4r : r + r + r + r ≠ 0 := by
    have hall : ∀ s : ZMod 5, s ≠ 0 → s + s + s + s ≠ 0 := by decide
    exact hall r hr
  let Y : ZMod 5 → ℝ := fun q => ‖PhaseFour.pair hω r z q‖ ^ 2
  have hsum_two : ∑ q : ZMod 5, Y q = 20 := by
    have h := PhaseFour.sum_pair_sq_general hω r z h2r
    simp_rw [pair_sq_eq_norm_sq hω r z] at h
    rw [hz] at h
    norm_num at h
    exact_mod_cast h
  have hsum_four : ∑ q : ZMod 5, (Y q) ^ 2 = 120 := by
    have h := PhaseFour.sum_pair_fourth_general hω r z h2r h4r
    simp_rw [pair_fourth_eq_norm_fourth hω r z] at h
    rw [hz] at h
    norm_num at h
    have hreal :
        ∑ q : ZMod 5, ‖PhaseFour.pair hω r z q‖ ^ 4 = 120 := by
      exact_mod_cast h
    have hpow (q : ZMod 5) :
        ‖PhaseFour.pair hω r z q‖ ^ 4 = (Y q) ^ 2 := by
      dsimp [Y]
      ring
    simpa only [hpow] using hreal
  let E : Finset (ZMod 5) := Finset.univ.erase 0
  have hY_nonneg (q : ZMod 5) : 0 ≤ Y q := by
    dsimp [Y]
    positivity
  have hY_le (q : ZMod 5) (hq : q ∈ E) :
      Y q ≤ ((76 : ℝ) / 33) ^ 2 := by
    have hq0 : q ≠ 0 := by
      simpa only [E, Finset.mem_erase, Finset.mem_univ, and_true] using hq
    have h := hupper q hq0
    dsimp [Y]
    nlinarith [norm_nonneg (PhaseFour.pair hω r z q)]
  have hweighted :
      ∑ q ∈ E, (Y q) ^ 2 ≤
        ((76 : ℝ) / 33) ^ 2 * ∑ q ∈ E, Y q := by
    calc
      ∑ q ∈ E, (Y q) ^ 2 ≤
          ∑ q ∈ E, ((76 : ℝ) / 33) ^ 2 * Y q := by
            apply Finset.sum_le_sum
            intro q hq
            nlinarith [hY_nonneg q, hY_le q hq]
      _ = ((76 : ℝ) / 33) ^ 2 * ∑ q ∈ E, Y q := by
        rw [Finset.mul_sum]
  have hzero_mem : (0 : ZMod 5) ∈ (Finset.univ : Finset (ZMod 5)) :=
    Finset.mem_univ _
  have hsum_two_E : ∑ q ∈ E, Y q = 20 - Y 0 := by
    have hsplit := Finset.sum_erase_add (s := (Finset.univ : Finset (ZMod 5)))
      (f := Y) hzero_mem
    change (∑ q ∈ E, Y q) + Y 0 = ∑ q : ZMod 5, Y q at hsplit
    rw [hsum_two] at hsplit
    linarith
  have hsum_four_E : ∑ q ∈ E, (Y q) ^ 2 = 120 - (Y 0) ^ 2 := by
    have hsplit := Finset.sum_erase_add (s := (Finset.univ : Finset (ZMod 5)))
      (f := fun q => (Y q) ^ 2) hzero_mem
    change (∑ q ∈ E, (Y q) ^ 2) + (Y 0) ^ 2 =
      ∑ q : ZMod 5, (Y q) ^ 2 at hsplit
    rw [hsum_four] at hsplit
    linarith
  have hYzero_gt : 7 < Y 0 := by
    by_contra hnot
    push Not at hnot
    rw [hsum_two_E, hsum_four_E] at hweighted
    have hprod : 0 ≤ Y 0 * (7 - Y 0) :=
      mul_nonneg (hY_nonneg 0) (sub_nonneg.mpr hnot)
    norm_num at hweighted
    nlinarith
  have hpair_zero :
      PhaseFour.pair hω r z 0 = z + star z := by
    simp [PhaseFour.pair, PhaseFour.phase]
  have hparallelogram :
      ‖z - star z‖ ^ 2 + ‖z + star z‖ ^ 2 = 8 := by
    rw [Complex.sq_norm, Complex.sq_norm]
    rw [Complex.normSq_apply, Complex.normSq_apply]
    rw [Complex.star_def]
    simp only [Complex.sub_re, Complex.conj_re, Complex.add_re,
      Complex.sub_im, Complex.conj_im, Complex.add_im]
    rw [Complex.normSq_apply] at hz
    nlinarith
  have hplus : ‖z + star z‖ ^ 2 = Y 0 := by
    dsimp [Y]
    exact congrArg (fun w : ℂ => ‖w‖ ^ 2) hpair_zero.symm
  rw [hplus] at hparallelogram
  linarith

end Submission.PhaseFive
