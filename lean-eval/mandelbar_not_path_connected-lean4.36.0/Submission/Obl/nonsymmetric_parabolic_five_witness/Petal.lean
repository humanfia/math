import Submission.Port.RealIrreducible
import Mathlib

open Filter Function
open scoped Topology

namespace Submission.Obl.nonsymmetric_parabolic_five_witness

/-- A cubic error estimate gives forward motion in the reciprocal coordinate. -/
theorem reciprocal_step {H : ℂ → ℂ} {t : ℂ} (ht : t ≠ 0)
    (hr : ‖t‖ ≤ 1 / 20)
    (hH : ‖H t - t - t ^ 2‖ ≤ ‖t‖ ^ 3) :
    H t ≠ 0 ∧ ‖(-(H t)⁻¹) - (-t⁻¹) - 1‖ ≤ 1 / 2 := by
  have hp : 0 < ‖t‖ := norm_pos_iff.mpr ht
  have hsq : ‖t‖ ^ 2 ≤ ‖t‖ / 20 := by nlinarith
  have hcube : ‖t‖ ^ 3 ≤ ‖t‖ / 400 := by
    nlinarith [mul_le_mul_of_nonneg_left hsq hp.le]
  have hdiff : ‖H t - t‖ ≤ ‖t‖ / 10 := by
    calc
      ‖H t - t‖ = ‖(H t - t - t ^ 2) + t ^ 2‖ := by congr 1; ring
      _ ≤ ‖H t - t - t ^ 2‖ + ‖t ^ 2‖ := norm_add_le _ _
      _ ≤ ‖t‖ ^ 3 + ‖t‖ ^ 2 := by rw [norm_pow]; linarith
      _ ≤ ‖t‖ / 10 := by linarith
  have hlower : 9 / 10 * ‖t‖ ≤ ‖H t‖ := by
    have := norm_sub_norm_le (t) (H t)
    rw [norm_sub_rev] at this
    linarith
  have hne : H t ≠ 0 := by
    intro h
    rw [h, norm_zero] at hlower
    linarith
  refine ⟨hne, ?_⟩
  let D : ℂ := (-(H t)⁻¹) - (-t⁻¹) - 1
  have hid : D * (t * H t) = (1 - t) * (H t - t - t ^ 2) - t ^ 3 := by
    dsimp [D]
    field_simp
    <;> ring
  have hfactor : ‖1 - t‖ ≤ 2 := by
    calc
      ‖1 - t‖ ≤ ‖(1 : ℂ)‖ + ‖t‖ := norm_sub_le _ _
      _ ≤ 2 := by norm_num at *; linarith
  have hprod : ‖D‖ * (‖t‖ * ‖H t‖) ≤ 3 * ‖t‖ ^ 3 := by
    calc
      ‖D‖ * (‖t‖ * ‖H t‖) = ‖D * (t * H t)‖ := by simp only [norm_mul]
      _ = ‖(1 - t) * (H t - t - t ^ 2) - t ^ 3‖ := congrArg norm hid
      _ ≤ ‖(1 - t) * (H t - t - t ^ 2)‖ + ‖t ^ 3‖ := norm_sub_le _ _
      _ = ‖1 - t‖ * ‖H t - t - t ^ 2‖ + ‖t‖ ^ 3 := by rw [norm_mul, norm_pow]
      _ ≤ 2 * ‖t‖ ^ 3 + ‖t‖ ^ 3 := by gcongr
      _ = 3 * ‖t‖ ^ 3 := by ring
  have hlower' : 9 / 10 * ‖D‖ * ‖t‖ ^ 2 ≤ ‖D‖ * (‖t‖ * ‖H t‖) := by
    nlinarith [mul_le_mul_of_nonneg_left hlower (mul_nonneg (norm_nonneg D) hp.le)]
  have hupper : 3 * ‖t‖ ^ 3 ≤ 3 / 20 * ‖t‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hr (sq_nonneg ‖t‖)]
  change ‖D‖ ≤ 1 / 2
  nlinarith [sq_pos_of_pos hp]

/-- Size control from the right half-plane in the reciprocal coordinate. -/
theorem norm_le_inv_of_reciprocal_re {t : ℂ} {R : ℝ} (ht : t ≠ 0)
    (hR : 0 < R) (h : R ≤ (-t⁻¹).re) : ‖t‖ ≤ R⁻¹ := by
  have hp : 0 < ‖t‖ := norm_pos_iff.mpr ht
  have hnorm : R ≤ ‖t‖⁻¹ := by
    calc
      R ≤ (-t⁻¹).re := h
      _ ≤ |(-t⁻¹).re| := le_abs_self _
      _ ≤ ‖-t⁻¹‖ := Complex.abs_re_le_norm _
      _ = ‖t‖⁻¹ := by rw [norm_neg, norm_inv]
  have hmul := mul_le_mul_of_nonneg_right hnorm hp.le
  rw [inv_mul_cancel₀ hp.ne'] at hmul
  rw [← one_div]
  apply (le_div_iff₀ hR).mpr
  simpa only [one_div, mul_comm] using hmul

/-- Iterates in this elementary petal tend to zero and are all distinct. -/
theorem petal_convergence {H : ℂ → ℂ}
    (hH : ∀ t : ℂ, ‖t‖ ≤ 1 / 20 → ‖H t - t - t ^ 2‖ ≤ ‖t‖ ^ 3)
    {t : ℂ} (ht : t ≠ 0) (hR : 20 ≤ (-t⁻¹).re) :
    Tendsto (fun n : ℕ => H^[n] t) atTop (𝓝 0) ∧
      Function.Injective (fun n : ℕ => H^[n] t) := by
  have hi : ∀ n : ℕ, H^[n] t ≠ 0 ∧
      20 + (n : ℝ) / 2 ≤ (-(H^[n] t)⁻¹).re := by
    intro n
    induction n with
    | zero => simpa using And.intro ht hR
    | succ n ih =>
      have hr : ‖H^[n] t‖ ≤ 1 / 20 := by
        rw [one_div]
        apply norm_le_inv_of_reciprocal_re ih.1 (by norm_num : (0 : ℝ) < 20)
        linarith [Nat.cast_nonneg (α := ℝ) n]
      obtain ⟨hne, hstep⟩ := reciprocal_step ih.1 hr (hH _ hr)
      rw [Function.iterate_succ_apply']
      refine ⟨hne, ?_⟩
      have habs := Complex.abs_re_le_norm
        (-(H (H^[n] t))⁻¹ - (-(H^[n] t)⁻¹) - 1)
      simp only [Complex.sub_re, Complex.one_re] at habs
      have hlo := (abs_le.mp (habs.trans hstep)).1
      push_cast
      linarith
  have hs : StrictMono (fun n : ℕ => (-(H^[n] t)⁻¹).re) := by
    apply strictMono_nat_of_lt_succ
    intro n
    have hr : ‖H^[n] t‖ ≤ 1 / 20 := by
      rw [one_div]
      apply norm_le_inv_of_reciprocal_re (hi n).1 (by norm_num : (0 : ℝ) < 20)
      linarith [(hi n).2, Nat.cast_nonneg (α := ℝ) n]
    have hstep := (reciprocal_step (hi n).1 hr (hH _ hr)).2
    have habs := Complex.abs_re_le_norm
        (-(H (H^[n] t))⁻¹ - (-(H^[n] t)⁻¹) - 1)
    simp only [Complex.sub_re, Complex.one_re] at habs
    have hlo := (abs_le.mp (habs.trans hstep)).1
    rw [Function.iterate_succ_apply']
    linarith
  refine ⟨?_, fun m n h => hs.injective (congrArg (fun w : ℂ => (-w⁻¹).re) h)⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hu : ∀ n : ℕ, ‖H^[n] t‖ ≤ (20 + (n : ℝ) / 2)⁻¹ := fun n =>
    norm_le_inv_of_reciprocal_re (hi n).1 (by positivity) (hi n).2
  have htop : Tendsto (fun n : ℕ => 20 + (n : ℝ) / 2) atTop atTop := by
    apply tendsto_atTop_mono (fun n : ℕ => show (n : ℝ) / 2 ≤ 20 + (n : ℝ) / 2 by linarith)
    exact tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  exact squeeze_zero (fun n => norm_nonneg _) hu (tendsto_inv_atTop_zero.comp htop)

/-- A convenient rational disk is contained in the reciprocal half-plane. -/
lemma disk_mem_petal {t : ℂ} (h : ‖t + 1 / 28‖ ≤ 1 / 1000) :
    t ≠ 0 ∧ 20 ≤ (-t⁻¹).re := by
  have hre : t.re ≤ -(1 / 30 : ℝ) := by
    have h1 := (Complex.abs_re_le_norm (t + 1 / 28)).trans h
    norm_num [Complex.add_re, Complex.div_re, Complex.normSq_apply] at h1
    have := (abs_le.mp h1).2
    linarith
  have ht : t ≠ 0 := by intro ht; simp only [ht, Complex.zero_re] at hre; norm_num at hre
  have hn : ‖t‖ ≤ (1 / 25 : ℝ) := by
    calc
      ‖t‖ = ‖(t + 1 / 28) - (1 / 28 : ℂ)‖ := by congr 1; ring
      _ ≤ ‖t + 1 / 28‖ + ‖(1 / 28 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 / 1000 + 1 / 28 := by norm_num; linarith
      _ ≤ 1 / 25 := by norm_num
  have hn2 : Complex.normSq t ≤ 1 / 625 := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg t]
  have hpos : 0 < Complex.normSq t := Complex.normSq_pos.mpr ht
  refine ⟨ht, ?_⟩
  simp only [Complex.neg_re, Complex.inv_re]
  rw [← neg_div]
  apply (le_div_iff₀ hpos).mpr
  linarith

end Submission.Obl.nonsymmetric_parabolic_five_witness
