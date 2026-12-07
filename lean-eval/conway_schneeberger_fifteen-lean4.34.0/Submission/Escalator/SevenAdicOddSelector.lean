import Submission.Escalator.SevenAdicKaplanskyCriterion

namespace Submission.Escalator

private theorem sevenAdicSelector_sub_mod_eq (modulus m subtrahend : ℕ)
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

private theorem sevenAdic_shifted_mod_fortyNine (residue t : ℕ) :
    ((residue + 588 - (315 * t ^ 2) % 588) % 588) % 49 =
      (residue % 49 + 49 - (21 * t ^ 2) % 49) % 49 := by
  rw [Nat.mod_mod_of_dvd _ (by norm_num : 49 ∣ 588)]
  have hsub : (315 * t ^ 2) % 588 ≤ residue + 588 := by
    have hlt := Nat.mod_lt (315 * t ^ 2) (by norm_num : 0 < 588)
    omega
  rw [sevenAdicSelector_sub_mod_eq 49 (residue + 588) ((315 * t ^ 2) % 588)
    (by norm_num) hsub]
  rw [Nat.add_mod residue 588 49]
  norm_num
  norm_num [Nat.mul_mod]

private theorem sevenAdic_shifted_mod_twelve (residue t : ℕ) :
    ((residue + 588 - (315 * t ^ 2) % 588) % 588) % 12 =
      (residue % 12 + 12 - (3 * t ^ 2) % 12) % 12 := by
  rw [Nat.mod_mod_of_dvd _ (by norm_num : 12 ∣ 588)]
  have hsub : (315 * t ^ 2) % 588 ≤ residue + 588 := by
    have hlt := Nat.mod_lt (315 * t ^ 2) (by norm_num : 0 < 588)
    omega
  rw [sevenAdicSelector_sub_mod_eq 12 (residue + 588) ((315 * t ^ 2) % 588)
    (by norm_num) hsub]
  rw [Nat.add_mod residue 588 12]
  norm_num
  norm_num [Nat.mul_mod]

private theorem sevenAdic_shift_twentyOne_good (residue : Fin 49)
    (hseven : residue.val ≠ 7)
    (hfourteen : residue.val ≠ 14) (htwentyOne : residue.val ≠ 21)
    (hfortyTwo : residue.val ≠ 42) :
    (residue.val + 49 - 21) % 49 ≠ 0 ∧
      (residue.val + 49 - 21) % 49 ≠ 21 ∧
      (residue.val + 49 - 21) % 49 ≠ 35 ∧
      (residue.val + 49 - 21) % 49 ≠ 42 := by
  have hlt := residue.isLt
  by_cases hsmall : residue.val < 21
  · have heq : (residue.val + 49 - 21) % 49 = residue.val + 28 := by
      rw [Nat.mod_eq_of_lt]
      all_goals omega
    rw [heq]
    omega
  · have heq : (residue.val + 49 - 21) % 49 = residue.val - 21 := by
      calc
        (residue.val + 49 - 21) % 49 = ((residue.val - 21) + 49) % 49 := by
          congr 1
          omega
        _ = (residue.val - 21) % 49 := by simp
        _ = residue.val - 21 := Nat.mod_eq_of_lt (by omega)
    rw [heq]
    omega

private theorem sevenAdic_odd_mod_fortyNine_selector (residue : Fin 49) :
    ∃ t : ℕ, t ∈ [1, 3, 5] ∧
      let shifted := (residue.val + 49 - (21 * t ^ 2) % 49) % 49
      shifted ≠ 0 ∧ shifted ≠ 21 ∧ shifted ≠ 35 ∧ shifted ≠ 42 := by
  by_cases hseven : residue.val = 7
  · exact ⟨3, by simp, by norm_num [hseven]⟩
  by_cases hfourteen : residue.val = 14
  · exact ⟨5, by simp, by norm_num [hfourteen]⟩
  by_cases htwentyOne : residue.val = 21
  · exact ⟨3, by simp, by norm_num [htwentyOne]⟩
  by_cases hfortyTwo : residue.val = 42
  · exact ⟨5, by simp, by norm_num [hfortyTwo]⟩
  refine ⟨1, by simp, ?_⟩
  norm_num
  exact sevenAdic_shift_twentyOne_good residue hseven hfourteen
    htwentyOne hfortyTwo

private theorem sevenAdic_even_mod_fortyNine_selector (residue : Fin 49) :
    ∃ t : ℕ, t ∈ [2, 4, 6] ∧
      let shifted := (residue.val + 49 - (21 * t ^ 2) % 49) % 49
      shifted ≠ 0 ∧ shifted ≠ 21 ∧ shifted ≠ 35 ∧ shifted ≠ 42 := by
  by_cases hseven : residue.val = 7
  · exact ⟨4, by simp, by norm_num [hseven]⟩
  by_cases hfourteen : residue.val = 14
  · exact ⟨2, by simp, by norm_num [hfourteen]⟩
  by_cases htwentyOne : residue.val = 21
  · exact ⟨4, by simp, by norm_num [htwentyOne]⟩
  by_cases hfortyTwo : residue.val = 42
  · exact ⟨2, by simp, by norm_num [hfortyTwo]⟩
  refine ⟨6, by simp, ?_⟩
  norm_num
  exact sevenAdic_shift_twentyOne_good residue hseven hfourteen
    htwentyOne hfortyTwo

private theorem sevenAdic_odd_twelve_good_of_ne_one (residue : Fin 12)
    (hodd : Odd residue.val) (hne : residue.val ≠ 1) :
    (residue.val + 12 - 3) % 12 ≠ 7 ∧
      (residue.val + 12 - 3) % 12 ≠ 10 := by
  have hlt := residue.isLt
  obtain ⟨half, hhalf⟩ := hodd
  interval_cases hresidue : residue.val
  all_goals norm_num [hresidue]
  all_goals omega

private theorem sevenAdic_odd_residue_selector (residueFortyNine : Fin 49)
    (residueTwelve : Fin 12) (hodd : Odd residueTwelve.val) :
    ∃ t : ℕ, t ∈ [1, 2, 3, 4, 5, 6] ∧
      let shiftedFortyNine :=
        (residueFortyNine.val + 49 - (21 * t ^ 2) % 49) % 49
      let shiftedTwelve :=
        (residueTwelve.val + 12 - (3 * t ^ 2) % 12) % 12
      shiftedFortyNine ≠ 0 ∧ shiftedFortyNine ≠ 21 ∧
        shiftedFortyNine ≠ 35 ∧ shiftedFortyNine ≠ 42 ∧
        shiftedTwelve ≠ 7 ∧ shiftedTwelve ≠ 10 := by
  by_cases hone : residueTwelve.val = 1
  · obtain ⟨t, htParity, hgoodFortyNine⟩ :=
      sevenAdic_even_mod_fortyNine_selector residueFortyNine
    have ht : t ∈ [1, 2, 3, 4, 5, 6] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at htParity ⊢
      omega
    refine ⟨t, ht, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at htParity
    rcases htParity with rfl | rfl | rfl <;>
      norm_num [hone] at hgoodFortyNine ⊢ <;> exact hgoodFortyNine
  · obtain ⟨t, htParity, hgoodFortyNine⟩ :=
      sevenAdic_odd_mod_fortyNine_selector residueFortyNine
    have ht : t ∈ [1, 2, 3, 4, 5, 6] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at htParity ⊢
      omega
    have hgoodTwelve := sevenAdic_odd_twelve_good_of_ne_one residueTwelve hodd hone
    refine ⟨t, ht, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at htParity
    rcases htParity with rfl | rfl | rfl <;>
      norm_num at hgoodFortyNine hgoodTwelve ⊢ <;>
      exact ⟨hgoodFortyNine.1, hgoodFortyNine.2.1,
        hgoodFortyNine.2.2.1, hgoodFortyNine.2.2.2,
        hgoodTwelve.1, hgoodTwelve.2⟩

theorem sevenAdic_odd_subtractor_selector :
    ∀ residue : Fin 588, Odd residue.val → residue.val % 49 ≠ 0 →
      ∃ t : ℕ, t ∈ [1, 2, 3, 4, 5, 6] ∧
        let shifted := (residue.val + 588 - (315 * t ^ 2) % 588) % 588
        shifted % 49 ≠ 0 ∧ shifted % 49 ≠ 21 ∧ shifted % 49 ≠ 35 ∧
          shifted % 49 ≠ 42 ∧ shifted % 12 ≠ 7 ∧ shifted % 12 ≠ 10 := by
  intro residue hodd hfortyNine
  have hoddTwelve : Odd (residue.val % 12) := by
    apply Nat.odd_iff.mpr
    rw [Nat.mod_mod_of_dvd residue.val (by norm_num : 2 ∣ 12)]
    exact Nat.odd_iff.mp hodd
  obtain ⟨t, ht, hgood⟩ := sevenAdic_odd_residue_selector
    ⟨residue.val % 49, Nat.mod_lt _ (by norm_num)⟩
    ⟨residue.val % 12, Nat.mod_lt _ (by norm_num)⟩ hoddTwelve
  refine ⟨t, ht, ?_⟩
  dsimp only
  rw [sevenAdic_shifted_mod_fortyNine, sevenAdic_shifted_mod_twelve]
  simpa using hgood

end Submission.Escalator
