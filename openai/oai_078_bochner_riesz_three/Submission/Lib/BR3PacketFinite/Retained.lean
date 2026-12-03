/-
Adapted from: here:o033

Finite packet helper proofs developed by session x0111.
-/

import Mathlib

/-!
The finite retained-fiber calculation in Section 10. No lower bound on
the fraction retained in an individual assigned cap is required.
-/

namespace Submission.Lib.BR3PacketFinite

/-- The average logarithmic loss on assigned fibers is at most the logarithmic
loss on the whole population. Zero retained fibers contribute zero. -/
theorem retained_fiber_log_loss {ι : Type*} (s : Finset ι) (n r : ι → ℝ)
    (hn : ∀ i ∈ s, 0 ≤ n i) (hr : ∀ i ∈ s, 0 ≤ r i)
    (hsub : ∀ i ∈ s, r i ≤ n i) (hN : 0 < ∑ i ∈ s, r i) :
    (∑ i ∈ s, (r i / (∑ j ∈ s, r j)) * Real.log (n i / r i)) ≤
      Real.log ((∑ i ∈ s, n i) / (∑ i ∈ s, r i)) := by
  let N := ∑ i ∈ s, r i
  let M := ∑ i ∈ s, n i
  change 0 < N at hN
  have hNM : N ≤ M := Finset.sum_le_sum hsub
  have hM : 0 < M := hN.trans_le hNM
  have hW : 0 < M / N := div_pos hM hN
  have hpoint (i : ι) (hi : i ∈ s) :
      (r i / N) * Real.log (n i / r i) ≤
        (r i / N) * Real.log (M / N) + n i / M - r i / N := by
    rcases (hr i hi).eq_or_lt with hr0 | hr0
    · simp only [← hr0, zero_div, zero_mul, zero_add, sub_zero]
      exact div_nonneg (hn i hi) hM.le
    · have hn0 : 0 < n i := hr0.trans_le (hsub i hi)
      have hratio : 0 < n i / r i := div_pos hn0 hr0
      have ht := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hratio hW)) (div_pos hr0 hN).le
      rw [Real.log_div hratio.ne' hW.ne'] at ht
      have hc : (r i / N) * ((n i / r i) / (M / N) - 1) = n i / M - r i / N := by
        field_simp [hN.ne', hM.ne', hr0.ne']
      rw [hc] at ht
      linarith
  have hsum := Finset.sum_le_sum hpoint
  have hsumr : ∑ i ∈ s, r i / N = 1 := by
    rw [← Finset.sum_div]
    exact div_self hN.ne'
  have hsumn : ∑ i ∈ s, n i / M = 1 := by
    rw [← Finset.sum_div]
    exact div_self hM.ne'
  simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    hsumr, hsumn, one_mul, add_sub_cancel_right] using hsum

/-- Full assigned fibers give a retained conditional-entropy/weight bound even
when different fibers retain arbitrarily different fractions. -/
theorem retained_assigned_score_ge {ι : Type*} (s : Finset ι) (n r w : ι → ℝ)
    (hn : ∀ i ∈ s, 0 ≤ n i) (hr : ∀ i ∈ s, 0 ≤ r i)
    (hsub : ∀ i ∈ s, r i ≤ n i) (hN : 0 < ∑ i ∈ s, r i)
    {g δ : ℝ} (hcap : ∀ i ∈ s, 0 < r i → g - δ ≤ Real.log (n i) + w i) :
    g - δ - Real.log ((∑ i ∈ s, n i) / (∑ i ∈ s, r i)) ≤
      ∑ i ∈ s, (r i / (∑ j ∈ s, r j)) * (Real.log (r i) + w i) := by
  let N := ∑ i ∈ s, r i
  have hpoint (i : ι) (hi : i ∈ s) :
      (r i / N) * (g - δ) ≤ (r i / N) * (Real.log (r i) + w i) +
        (r i / N) * Real.log (n i / r i) := by
    rcases (hr i hi).eq_or_lt with hr0 | hr0
    · simp [← hr0]
    · have hn0 : 0 < n i := hr0.trans_le (hsub i hi)
      calc
        _ ≤ (r i / N) * (Real.log (n i) + w i) :=
          mul_le_mul_of_nonneg_left (hcap i hi hr0) (div_pos hr0 hN).le
        _ = _ := by rw [Real.log_div hn0.ne' hr0.ne']; ring
  have hsum := Finset.sum_le_sum hpoint
  have hsumr : ∑ i ∈ s, r i / N = 1 := by
    rw [← Finset.sum_div]
    exact div_self hN.ne'
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsumr, one_mul] at hsum
  have hloss := retained_fiber_log_loss s n r hn hr hsub hN
  change g - δ ≤ _ + _ at hsum
  linarith

/-- The retained earlier packet score loses at most three halves of the
whole-population logarithmic retention cost, as in (10.7). -/
theorem retained_packet_score_ge {ι : Type*} (s : Finset ι) (n r w : ι → ℝ)
    (hn : ∀ i ∈ s, 0 ≤ n i) (hr : ∀ i ∈ s, 0 ≤ r i)
    (hsub : ∀ i ∈ s, r i ≤ n i) (hN : 0 < ∑ i ∈ s, r i)
    {g δ m : ℝ} (hcap : ∀ i ∈ s, 0 < r i → g - δ ≤ Real.log (n i) + w i) :
    Real.log (∑ i ∈ s, n i) + (3 / 2 : ℝ) * Real.log m + g / 2 -
        (3 / 2 : ℝ) * Real.log ((∑ i ∈ s, n i) / (∑ i ∈ s, r i)) - δ / 2 ≤
      Real.log (∑ i ∈ s, r i) + (3 / 2 : ℝ) * Real.log m +
        (1 / 2 : ℝ) * ∑ i ∈ s, (r i / (∑ j ∈ s, r j)) *
          (Real.log (r i) + w i) := by
  have hM : 0 < ∑ i ∈ s, n i := hN.trans_le (Finset.sum_le_sum hsub)
  have hlog := Real.log_div hM.ne' hN.ne'
  have hs := retained_assigned_score_ge s n r w hn hr hsub hN hcap
  rw [hlog] at hs ⊢
  linarith

end Submission.Lib.BR3PacketFinite
