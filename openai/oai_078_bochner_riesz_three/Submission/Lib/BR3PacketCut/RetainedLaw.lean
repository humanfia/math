/-
Adapted from: here:o044

Finite packet-cut helpers developed by x0156 and x0225.
Source: Submission/Obl/br3_endpoint_packet_moment_of_positive_transport/RetainedLaw.lean,
o044 branch x0225 at 46e5a24 (with the inherited x0156 helpers).
-/

import Submission.Lib.BR3PacketCredit.Retention

/-!
Construct the normalized law after the exceptional coarse fibers are removed.
This complements the pointwise retention estimate with an actual finite law.
-/

namespace Submission.Lib.BR3PacketCut

open scoped BigOperators

/-- Trimming low-retention coarse fibers leaves at least a `1-z` fraction
of the conditioned event. Renormalization preserves the conditional-credit
bound. The output is an explicit probability table, including zero rows. -/
theorem exists_retained_credit_law
    {P W : Type*} [Fintype P] [Fintype W]
    (p a : P → W → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (ha : ∀ i j, 0 ≤ a i j)
    (hap : ∀ i j, a i j ≤ p i j)
    (hpsum : (∑ i, ∑ j, p i j) = 1)
    {pA u z : ℝ} (hpA : pA = ∑ i, ∑ j, a i j)
    (hpApos : 0 < pA) (hu : 0 ≤ u) (hz : 0 < z) (hz1 : z < 1)
    (hcredit : ∀ i j, p i j ≤ u * ∑ k, p i k) :
    ∃ (B : ℝ) (b : P → W → ℝ),
      pA * (1 - z) ≤ B ∧ 0 < B ∧
      (∀ i j, b i j =
        (if pA * z * ∑ k, p i k ≤ ∑ k, a i k then a i j else 0) / B) ∧
      (∀ i j, 0 ≤ b i j) ∧ (∑ i, ∑ j, b i j) = 1 ∧
      ∀ i j, b i j ≤ (u / (pA * z)) * ∑ k, b i k := by
  classical
  let kept : P → W → ℝ := fun i j =>
    if pA * z * ∑ k, p i k ≤ ∑ k, a i k then a i j else 0
  let B : ℝ := ∑ i, ∑ j, kept i j
  let bad : ℝ := ∑ i, if (∑ j, a i j) < pA * z * ∑ j, p i j
    then ∑ j, a i j else 0
  have hbad := (Submission.Lib.BR3PacketCredit.conditional_credit_retention
    p a hp ha hap hpsum hpA hpApos hu hz hcredit).1
  have hbad' : bad ≤ z * pA := by
    apply (div_le_iff₀ hpApos).mp
    simpa only [bad, Finset.sum_div, ite_div, zero_div] using hbad
  have hsplit : B + bad = pA := by
    dsimp [B, bad, kept]
    rw [← Finset.sum_add_distrib]
    conv_rhs => rw [hpA]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : pA * z * ∑ k, p i k ≤ ∑ k, a i k
    · have hn : ¬(∑ k, a i k) < pA * z * ∑ k, p i k := not_lt.mpr hi
      simp [hi, hn]
    · have hn : (∑ k, a i k) < pA * z * ∑ k, p i k := lt_of_not_ge hi
      simp [hi, hn]
  have hBbound : pA * (1 - z) ≤ B := by nlinarith
  have hBpos : 0 < B := (mul_pos hpApos (sub_pos.mpr hz1)).trans_le hBbound
  let b : P → W → ℝ := fun i j => kept i j / B
  refine ⟨B, b, hBbound, hBpos, ?_, ?_, ?_, ?_⟩
  · intro i j
    rfl
  · intro i j
    apply div_nonneg _ hBpos.le
    dsimp [kept]
    split_ifs
    · exact ha i j
    · exact le_rfl
  · change (∑ i, ∑ j, kept i j / B) = 1
    simp_rw [← Finset.sum_div]
    exact div_self hBpos.ne'
  · intro i j
    by_cases hi : pA * z * ∑ k, p i k ≤ ∑ k, a i k
    · have hpz : 0 < pA * z := mul_pos hpApos hz
      have hpoint := (hap i j).trans (hcredit i j)
      have hmul := mul_le_mul_of_nonneg_right hpoint hpz.le
      have hfloor := mul_le_mul_of_nonneg_left hi hu
      have hraw : a i j ≤ (u * ∑ k, a i k) / (pA * z) := by
        apply (le_div_iff₀ hpz).mpr
        nlinarith
      have hd := div_le_div_of_nonneg_right hraw hBpos.le
      have hrow : (∑ k, b i k) = (∑ k, a i k) / B := by
        simp only [b, kept, if_pos hi, ← Finset.sum_div]
      rw [hrow]
      simp only [b, kept, if_pos hi]
      convert hd using 1 <;> ring
    · simp [b, kept, hi]

end Submission.Lib.BR3PacketCut
