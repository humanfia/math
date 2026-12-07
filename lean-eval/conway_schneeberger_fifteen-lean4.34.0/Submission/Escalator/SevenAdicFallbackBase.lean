import Submission.Escalator.SevenAdicOrdinarySelector

namespace Submission.Escalator

def sevenAdicResidueHasSmallGoodShift (residue complement : ℕ) : Prop :=
  ∃ t : ℕ, t ∈ [1, 2, 3] ∧
    let shifted := (residue + 588 - (complement * t ^ 2) % 588) % 588
    sevenAdicGoodForCriterion shifted

instance instDecidableSevenAdicResidueHasSmallGoodShift
    (residue complement : ℕ) :
    Decidable (sevenAdicResidueHasSmallGoodShift residue complement) := by
  unfold sevenAdicResidueHasSmallGoodShift
  infer_instance

private theorem sevenAdicFallback_sub_mod_eq (modulus m subtrahend : ℕ)
    (hmodulus : 0 < modulus) (hlt : subtrahend ≤ m) :
    (m - subtrahend) % modulus =
      (m % modulus + modulus - subtrahend % modulus) % modulus := by
  have hm : m ≡ m % modulus + modulus [MOD modulus] := by
    simp [Nat.ModEq]
  have hs : subtrahend ≡ subtrahend % modulus [MOD modulus] := by
    simp [Nat.ModEq]
  have hresidue : subtrahend % modulus ≤ m % modulus + modulus := by
    have hle := (Nat.mod_lt subtrahend hmodulus).le
    omega
  exact Nat.ModEq.sub hlt hresidue hm hs

theorem sevenAdic_smallShift_iff_residue {m complement : ℕ}
    (hbound : 9 * complement < m) :
    sevenAdicHasSmallGoodShift m complement ↔
      sevenAdicResidueHasSmallGoodShift (m % 588) complement := by
  constructor
  · rintro ⟨t, ht, hgood⟩
    have htThree : t ≤ 3 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      omega
    have hlt : complement * t ^ 2 < m := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> norm_num at hbound ⊢ <;> omega
    refine ⟨t, ht, ?_⟩
    unfold sevenAdicGoodForCriterion at hgood ⊢
    have hmod := sevenAdicFallback_sub_mod_eq 588 m (complement * t ^ 2)
      (by norm_num) hlt.le
    dsimp only
    rw [← hmod, Nat.mod_mod_of_dvd _ (by norm_num : 49 ∣ 588),
      Nat.mod_mod_of_dvd _ (by norm_num : 12 ∣ 588)]
    exact hgood
  · rintro ⟨t, ht, hgood⟩
    have htThree : t ≤ 3 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      omega
    have hlt : complement * t ^ 2 < m := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> norm_num at hbound ⊢ <;> omega
    refine ⟨t, ht, ?_⟩
    unfold sevenAdicGoodForCriterion at hgood ⊢
    have hmod := sevenAdicFallback_sub_mod_eq 588 m (complement * t ^ 2)
      (by norm_num) hlt.le
    dsimp only at hgood
    rw [← hmod, Nat.mod_mod_of_dvd _ (by norm_num : 49 ∣ 588),
      Nat.mod_mod_of_dvd _ (by norm_num : 12 ∣ 588)] at hgood
    exact hgood

theorem sevenAdic_badResidue_mod_588 {m : ℕ}
    (hbad : sevenAdicSquarefreeBadResidue m) :
    sevenAdicSquarefreeBadResidue (m % 588) := by
  unfold sevenAdicSquarefreeBadResidue at hbad ⊢
  rw [Nat.mod_mod_of_dvd m (by norm_num : 49 ∣ 588),
    Nat.mod_mod_of_dvd m (by norm_num : 12 ∣ 588)]
  exact hbad

end Submission.Escalator
