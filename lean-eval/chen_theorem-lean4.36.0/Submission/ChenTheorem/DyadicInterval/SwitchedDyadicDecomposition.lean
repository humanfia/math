import Submission.ChenTheorem.DyadicInterval.SwitchedHighConductor

set_option autoImplicit false

open Finset
open scoped Classical

namespace Chen.DyadicInterval

open Chen.BombieriVinogradov

/-!
# Dyadic reconstruction of the restricted switched twist

Both separated variables are partitioned into disjoint doubling intervals.
The adjacent-endpoint sharp rectangles then reconstruct the exact shifted
product interval, with no smoothing or boundary approximation.
-/

noncomputable def unorderedRestrictedBilinearTerm {h : ℕ}
    (x k : ℕ) (ψ : DirichletCharacter ℂ h) (u n : ℕ) : ℂ :=
  if u * n ∈ tripleSupport x then
    unorderedRestrictedPairCoefficient x k u *
      unorderedRestrictedLastCoefficient x k n * ψ (u * n)
  else 0

theorem unorderedRestrictedBilinearTerm_pair_one
    {h : ℕ} (x k : ℕ) (ψ : DirichletCharacter ℂ h) (n : ℕ) :
    unorderedRestrictedBilinearTerm x k ψ 1 n = 0 := by
  unfold unorderedRestrictedBilinearTerm unorderedRestrictedPairCoefficient
  rw [unorderedPairCoefficient_eq_zero_of_le_one x (by omega)]
  split_ifs <;> simp

theorem unorderedRestrictedBilinearTerm_last_one
    {h : ℕ} (x k : ℕ) (ψ : DirichletCharacter ℂ h) (u : ℕ) :
    unorderedRestrictedBilinearTerm x k ψ u 1 = 0 := by
  unfold unorderedRestrictedBilinearTerm unorderedRestrictedLastCoefficient
  rw [unorderedLastPrimeCoefficient_eq_zero_of_le_one x (by omega)]
  split_ifs <;> simp

private theorem sum_Icc_one_eq_sum_Ioc_one
    {R : Type*} [AddCommMonoid R]
    (X : ℕ) (hX : 1 ≤ X) (f : ℕ → R) (hf : f 1 = 0) :
    (∑ n ∈ Icc 1 X, f n) = ∑ n ∈ Ioc 1 X, f n := by
  have hset : Icc 1 X = Ioc 0 X := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hset]
  have hsplit := Finset.sum_Ioc_consecutive f
    (show 0 ≤ 1 by omega) hX
  calc
    (∑ n ∈ Ioc 0 X, f n) =
        (∑ n ∈ Ioc 0 1, f n) + ∑ n ∈ Ioc 1 X, f n := hsplit.symm
    _ = ∑ n ∈ Ioc 1 X, f n := by
      simp only [Nat.Ioc_succ_singleton, sum_singleton, hf, zero_add]

theorem unorderedRestrictedFactorTwist_eq_full_bilinear
    {h : ℕ} (x k : ℕ) (ψ : DirichletCharacter ℂ h) (hx : 2 ≤ x) :
    unorderedRestrictedFactorTwist x k ψ =
      ∑ u ∈ Ioc 1 (x * x),
        ∑ n ∈ Ioc 1 x, unorderedRestrictedBilinearTerm x k ψ u n := by
  rw [unorderedRestrictedFactorTwist_eq_grouped]
  let f : ℕ → ℕ → ℂ := unorderedRestrictedBilinearTerm x k ψ
  have hlastSubset : unorderedLastPrimes x ⊆ Icc 1 x := by
    intro n hn
    have hnData := Finset.mem_filter.mp hn
    exact Finset.mem_Icc.mpr
      ⟨hnData.2.1.one_le,
        Nat.le_of_lt_succ (Finset.mem_range.mp hnData.1)⟩
  have hextendLast (u : ℕ) :
      (∑ n ∈ unorderedLastPrimes x, f u n) =
        ∑ n ∈ Icc 1 x, f u n := by
    apply Finset.sum_subset hlastSubset
    intro n hnIcc hnNot
    unfold f unorderedRestrictedBilinearTerm
      unorderedRestrictedLastCoefficient unorderedLastPrimeCoefficient
    rw [ite_eq_right hnNot]
    split_ifs <;> simp
  have hremoveLast (u : ℕ) :
      (∑ n ∈ Icc 1 x, f u n) = ∑ n ∈ Ioc 1 x, f u n :=
    sum_Icc_one_eq_sum_Ioc_one x (by omega) (f u)
      (unorderedRestrictedBilinearTerm_last_one x k ψ u)
  have hremovePair :
      (∑ u ∈ Icc 1 (x * x), ∑ n ∈ Ioc 1 x, f u n) =
        ∑ u ∈ Ioc 1 (x * x), ∑ n ∈ Ioc 1 x, f u n := by
    apply sum_Icc_one_eq_sum_Ioc_one (x * x)
      (Nat.mul_pos (by omega) (by omega))
    simp [f, unorderedRestrictedBilinearTerm_pair_one]
  calc
    (∑ u ∈ Icc 1 (x * x),
        ∑ n ∈ unorderedLastPrimes x,
          if u * n ∈ tripleSupport x then
            unorderedRestrictedPairCoefficient x k u *
              unorderedRestrictedLastCoefficient x k n * ψ (u * n)
          else 0) =
        ∑ u ∈ Icc 1 (x * x),
          ∑ n ∈ unorderedLastPrimes x, f u n := by rfl
    _ = ∑ u ∈ Icc 1 (x * x), ∑ n ∈ Icc 1 x, f u n := by
      apply Finset.sum_congr rfl
      intro u hu
      exact hextendLast u
    _ = ∑ u ∈ Icc 1 (x * x), ∑ n ∈ Ioc 1 x, f u n := by
      apply Finset.sum_congr rfl
      intro u hu
      exact hremoveLast u
    _ = ∑ u ∈ Ioc 1 (x * x), ∑ n ∈ Ioc 1 x, f u n := hremovePair
    _ = ∑ u ∈ Ioc 1 (x * x),
        ∑ n ∈ Ioc 1 x, unorderedRestrictedBilinearTerm x k ψ u n := rfl

theorem unorderedRestrictedBilinearTerm_zero_of_pair_gt
    {h : ℕ} (x k : ℕ) (ψ : DirichletCharacter ℂ h)
    {u n : ℕ} (hn : 1 < n) (hu : x * x < u) :
    unorderedRestrictedBilinearTerm x k ψ u n = 0 := by
  unfold unorderedRestrictedBilinearTerm tripleSupport
  rw [ite_eq_right]
  intro hmem
  have hupper := (Finset.mem_Icc.mp hmem).2
  have : x < u * n := by
    have hxu : x < u := by nlinarith
    exact hxu.trans_le (Nat.le_mul_of_pos_right u (by omega))
  omega

theorem unorderedRestrictedBilinearTerm_zero_of_last_gt
    {h : ℕ} (x k : ℕ) (ψ : DirichletCharacter ℂ h)
    {u n : ℕ} (hu : 1 < u) (hn : x < n) :
    unorderedRestrictedBilinearTerm x k ψ u n = 0 := by
  unfold unorderedRestrictedBilinearTerm tripleSupport
  rw [ite_eq_right]
  intro hmem
  have hupper := (Finset.mem_Icc.mp hmem).2
  have : x < u * n := hn.trans_le (Nat.le_mul_of_pos_left n (by omega))
  omega

/-- Exact reconstruction by all doubling rectangles. -/
theorem unorderedRestrictedFactorTwist_eq_sum_dyadicRectangles
    {h : ℕ} (x k : ℕ) (ψ : DirichletCharacter ℂ h) (hx : 2 ≤ x) :
    unorderedRestrictedFactorTwist x k ψ =
      ∑ i ∈ typeIIDyadicIndices (x * x),
        ∑ j ∈ typeIIDyadicIndices x,
          unorderedRestrictedIntervalRectangle x k (2 ^ i) (2 ^ j) ψ := by
  rw [unorderedRestrictedFactorTwist_eq_full_bilinear x k ψ hx]
  let f : ℕ → ℕ → ℂ := unorderedRestrictedBilinearTerm x k ψ
  calc
    (∑ u ∈ Ioc 1 (x * x), ∑ n ∈ Ioc 1 x, f u n) =
        ∑ i ∈ typeIIDyadicIndices (x * x),
          ∑ u ∈ typeIIDyadicBlock 1 i,
            ∑ n ∈ Ioc 1 x, f u n := by
      apply sum_Ioc_eq_sum_typeIIDyadicBlocks (show 1 ≤ 1 by omega)
      intro u hu
      apply Finset.sum_eq_zero
      intro n hn
      exact unorderedRestrictedBilinearTerm_zero_of_pair_gt x k ψ
        (Finset.mem_Ioc.mp hn).1 hu
    _ = ∑ i ∈ typeIIDyadicIndices (x * x),
        ∑ j ∈ typeIIDyadicIndices x,
          ∑ u ∈ typeIIDyadicBlock 1 i,
            ∑ n ∈ typeIIDyadicBlock 1 j, f u n := by
      apply Finset.sum_congr rfl
      intro i hi
      calc
        (∑ u ∈ typeIIDyadicBlock 1 i,
            ∑ n ∈ Ioc 1 x, f u n) =
            ∑ u ∈ typeIIDyadicBlock 1 i,
              ∑ j ∈ typeIIDyadicIndices x,
                ∑ n ∈ typeIIDyadicBlock 1 j, f u n := by
          apply Finset.sum_congr rfl
          intro u hu
          apply sum_Ioc_eq_sum_typeIIDyadicBlocks (show 1 ≤ 1 by omega)
          intro n hn
          have huData := Finset.mem_Ioc.mp
            (show u ∈ Ioc (2 ^ i) (2 ^ (i + 1)) by
              simpa only [typeIIDyadicBlock, mul_one] using hu)
          exact unorderedRestrictedBilinearTerm_zero_of_last_gt x k ψ
            (by have : 0 < 2 ^ i := pow_pos (by omega) _; omega) hn
        _ = ∑ j ∈ typeIIDyadicIndices x,
            ∑ u ∈ typeIIDyadicBlock 1 i,
              ∑ n ∈ typeIIDyadicBlock 1 j, f u n := by
          rw [Finset.sum_comm]
    _ = ∑ i ∈ typeIIDyadicIndices (x * x),
        ∑ j ∈ typeIIDyadicIndices x,
          unorderedRestrictedIntervalRectangle x k (2 ^ i) (2 ^ j) ψ := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [unorderedRestrictedIntervalRectangle_eq_sum x k
        (2 ^ i) (2 ^ j) ψ hx]
      simp only [typeIIDyadicBlock_eq_Ioc_add, mul_one, f,
        unorderedRestrictedBilinearTerm]

end Chen.DyadicInterval
