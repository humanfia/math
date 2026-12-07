import Submission.Escalator.SevenAdicOrdinarySelectorCertificatesC

namespace Submission.Escalator

private theorem sevenAdicOrdinary_sub_mod_eq (modulus m subtrahend : ℕ)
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

private theorem sevenAdic_residue_selector_7 (residueFortyNine : Fin 49)
    (residueTwelve : Fin 12) (hzero : residueFortyNine.val ≠ 0) :
    ∃ t : ℕ, t ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9] ∧
      sevenAdicGoodFortyNine ((residueFortyNine.val + 49 - (7 * t ^ 2) % 49) % 49) ∧
      (residueTwelve.val + 12 - (7 * t ^ 2) % 12) % 12 ≠ 7 ∧
      (residueTwelve.val + 12 - (7 * t ^ 2) % 12) % 12 ≠ 10 := by
  have htwelveLt := residueTwelve.isLt
  interval_cases htwelve : residueTwelve.val
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_0 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_1 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_2 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_0 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_0 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_3 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_0 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_0 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_0 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_0 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_1 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_4 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]

private theorem sevenAdic_residue_selector_119 (residueFortyNine : Fin 49)
    (residueTwelve : Fin 12) (hzero : residueFortyNine.val ≠ 0) :
    ∃ t : ℕ, t ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9] ∧
      sevenAdicGoodFortyNine ((residueFortyNine.val + 49 - (21 * t ^ 2) % 49) % 49) ∧
      (residueTwelve.val + 12 - (11 * t ^ 2) % 12) % 12 ≠ 7 ∧
      (residueTwelve.val + 12 - (11 * t ^ 2) % 12) % 12 ≠ 10 := by
  have htwelveLt := residueTwelve.isLt
  interval_cases htwelve : residueTwelve.val
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_5 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_6 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_5 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_7 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_5 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_5 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_8 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_5 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_5 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_9 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_6 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_5 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]

private theorem sevenAdic_residue_selector_238 (residueFortyNine : Fin 49)
    (residueTwelve : Fin 12) (hzero : residueFortyNine.val ≠ 0) :
    ∃ t : ℕ, t ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9] ∧
      sevenAdicGoodFortyNine ((residueFortyNine.val + 49 - (42 * t ^ 2) % 49) % 49) ∧
      (residueTwelve.val + 12 - (10 * t ^ 2) % 12) % 12 ≠ 7 ∧
      (residueTwelve.val + 12 - (10 * t ^ 2) % 12) % 12 ≠ 10 := by
  have htwelveLt := residueTwelve.isLt
  interval_cases htwelve : residueTwelve.val
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_10 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_11 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_12 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_10 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_11 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_13 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_10 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_10 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_13 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_10 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_10 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_12 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]

private theorem sevenAdic_residue_selector_5 (residueFortyNine : Fin 49)
    (residueTwelve : Fin 12) (hzero : residueFortyNine.val ≠ 0) :
    ∃ t : ℕ, t ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9] ∧
      sevenAdicGoodFortyNine ((residueFortyNine.val + 49 - (5 * t ^ 2) % 49) % 49) ∧
      (residueTwelve.val + 12 - (5 * t ^ 2) % 12) % 12 ≠ 7 ∧
      (residueTwelve.val + 12 - (5 * t ^ 2) % 12) % 12 ≠ 10 := by
  have htwelveLt := residueTwelve.isLt
  interval_cases htwelve : residueTwelve.val
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_14 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_15 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_15 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_16 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_15 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_15 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_17 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_15 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_15 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_15 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_15 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_15 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      all_goals norm_num [htwelve]

private theorem sevenAdic_residue_selector_266 (residueFortyNine : Fin 49)
    (residueTwelve : Fin 12) (hzero : residueFortyNine.val ≠ 0) :
    ∃ t : ℕ, t ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9] ∧
      sevenAdicGoodFortyNine ((residueFortyNine.val + 49 - (21 * t ^ 2) % 49) % 49) ∧
      (residueTwelve.val + 12 - (2 * t ^ 2) % 12) % 12 ≠ 7 ∧
      (residueTwelve.val + 12 - (2 * t ^ 2) % 12) % 12 ≠ 10 := by
  have htwelveLt := residueTwelve.isLt
  interval_cases htwelve : residueTwelve.val
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_9 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_6 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_5 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_7 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_6 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_5 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_7 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_5 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_5 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_9 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_5 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_5 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]

private theorem sevenAdic_residue_selector_280 (residueFortyNine : Fin 49)
    (residueTwelve : Fin 12) (hzero : residueFortyNine.val ≠ 0) :
    ∃ t : ℕ, t ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9] ∧
      sevenAdicGoodFortyNine ((residueFortyNine.val + 49 - (35 * t ^ 2) % 49) % 49) ∧
      (residueTwelve.val + 12 - (4 * t ^ 2) % 12) % 12 ≠ 7 ∧
      (residueTwelve.val + 12 - (4 * t ^ 2) % 12) % 12 ≠ 10 := by
  have htwelveLt := residueTwelve.isLt
  interval_cases htwelve : residueTwelve.val
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_18 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_18 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_19 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_18 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_18 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_18 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_18 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_20 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_18 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_18 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_20 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_19 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]

private theorem sevenAdic_residue_selector_287 (residueFortyNine : Fin 49)
    (residueTwelve : Fin 12) (hzero : residueFortyNine.val ≠ 0) :
    ∃ t : ℕ, t ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9] ∧
      sevenAdicGoodFortyNine ((residueFortyNine.val + 49 - (42 * t ^ 2) % 49) % 49) ∧
      (residueTwelve.val + 12 - (11 * t ^ 2) % 12) % 12 ≠ 7 ∧
      (residueTwelve.val + 12 - (11 * t ^ 2) % 12) % 12 ≠ 10 := by
  have htwelveLt := residueTwelve.isLt
  interval_cases htwelve : residueTwelve.val
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_10 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_11 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_10 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_12 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_10 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_10 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_21 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_10 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_10 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_13 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_11 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_10 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]

private theorem sevenAdic_residue_selector_6 (residueFortyNine : Fin 49)
    (residueTwelve : Fin 12) (hzero : residueFortyNine.val ≠ 0) :
    ∃ t : ℕ, t ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9] ∧
      sevenAdicGoodFortyNine ((residueFortyNine.val + 49 - (6 * t ^ 2) % 49) % 49) ∧
      (residueTwelve.val + 12 - (6 * t ^ 2) % 12) % 12 ≠ 7 ∧
      (residueTwelve.val + 12 - (6 * t ^ 2) % 12) % 12 ≠ 10 := by
  have htwelveLt := residueTwelve.isLt
  interval_cases htwelve : residueTwelve.val
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_22 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_23 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_22 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_22 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_23 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_22 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_22 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_24 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_22 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_22 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_24 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_22 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      all_goals norm_num [htwelve]

private theorem sevenAdic_residue_selector_329 (residueFortyNine : Fin 49)
    (residueTwelve : Fin 12) (hzero : residueFortyNine.val ≠ 0) :
    ∃ t : ℕ, t ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9] ∧
      sevenAdicGoodFortyNine ((residueFortyNine.val + 49 - (35 * t ^ 2) % 49) % 49) ∧
      (residueTwelve.val + 12 - (5 * t ^ 2) % 12) % 12 ≠ 7 ∧
      (residueTwelve.val + 12 - (5 * t ^ 2) % 12) % 12 ≠ 10 := by
  have htwelveLt := residueTwelve.isLt
  interval_cases htwelve : residueTwelve.val
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_25 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_18 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_18 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_19 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_20 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_18 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_26 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_20 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_18 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_18 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_18 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]
  next =>
    obtain ⟨t, ht, hfortyNine⟩ := sevenAdic_modFortyNine_selector_18 residueFortyNine hzero
    refine ⟨t, ?_, hfortyNine, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      all_goals norm_num [htwelve]

theorem sevenAdic_large_subtractor_selector (m complement : ℕ)
    (hzero : m % 49 ≠ 0) (hcomplement : complement ∈ ordinarySevenAdicComplements)
    (hbound : 81 * complement < m) :
    ∃ t : ℕ, t ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9] ∧
      complement * t ^ 2 < m ∧
      sevenAdicGoodForCriterion (m - complement * t ^ 2) := by
  simp only [ordinarySevenAdicComplements, List.mem_cons, List.not_mem_nil, or_false] at hcomplement
  rcases hcomplement with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨t, ht, hfortyNine, htwelve⟩ := sevenAdic_residue_selector_7
      ⟨m % 49, Nat.mod_lt _ (by norm_num)⟩
      ⟨m % 12, Nat.mod_lt _ (by norm_num)⟩ hzero
    have htNine : t ≤ 9 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      omega
    have hlt : 7 * t ^ 2 < m := by nlinarith
    refine ⟨t, ht, hlt, ?_⟩
    unfold sevenAdicGoodForCriterion
    rw [sevenAdicOrdinary_sub_mod_eq 49 m (7 * t ^ 2) (by norm_num) hlt.le,
      sevenAdicOrdinary_sub_mod_eq 12 m (7 * t ^ 2) (by norm_num) hlt.le]
    norm_num [Nat.mul_mod] at hfortyNine htwelve ⊢
    exact ⟨hfortyNine.1, hfortyNine.2.1, hfortyNine.2.2.1, hfortyNine.2.2.2,
      htwelve.1, htwelve.2⟩
  · obtain ⟨t, ht, hfortyNine, htwelve⟩ := sevenAdic_residue_selector_119
      ⟨m % 49, Nat.mod_lt _ (by norm_num)⟩
      ⟨m % 12, Nat.mod_lt _ (by norm_num)⟩ hzero
    have htNine : t ≤ 9 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      omega
    have hlt : 119 * t ^ 2 < m := by nlinarith
    refine ⟨t, ht, hlt, ?_⟩
    unfold sevenAdicGoodForCriterion
    rw [sevenAdicOrdinary_sub_mod_eq 49 m (119 * t ^ 2) (by norm_num) hlt.le,
      sevenAdicOrdinary_sub_mod_eq 12 m (119 * t ^ 2) (by norm_num) hlt.le]
    norm_num [Nat.mul_mod] at hfortyNine htwelve ⊢
    exact ⟨hfortyNine.1, hfortyNine.2.1, hfortyNine.2.2.1, hfortyNine.2.2.2,
      htwelve.1, htwelve.2⟩
  · obtain ⟨t, ht, hfortyNine, htwelve⟩ := sevenAdic_residue_selector_238
      ⟨m % 49, Nat.mod_lt _ (by norm_num)⟩
      ⟨m % 12, Nat.mod_lt _ (by norm_num)⟩ hzero
    have htNine : t ≤ 9 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      omega
    have hlt : 238 * t ^ 2 < m := by nlinarith
    refine ⟨t, ht, hlt, ?_⟩
    unfold sevenAdicGoodForCriterion
    rw [sevenAdicOrdinary_sub_mod_eq 49 m (238 * t ^ 2) (by norm_num) hlt.le,
      sevenAdicOrdinary_sub_mod_eq 12 m (238 * t ^ 2) (by norm_num) hlt.le]
    norm_num [Nat.mul_mod] at hfortyNine htwelve ⊢
    exact ⟨hfortyNine.1, hfortyNine.2.1, hfortyNine.2.2.1, hfortyNine.2.2.2,
      htwelve.1, htwelve.2⟩
  · obtain ⟨t, ht, hfortyNine, htwelve⟩ := sevenAdic_residue_selector_5
      ⟨m % 49, Nat.mod_lt _ (by norm_num)⟩
      ⟨m % 12, Nat.mod_lt _ (by norm_num)⟩ hzero
    have htNine : t ≤ 9 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      omega
    have hlt : 5 * t ^ 2 < m := by nlinarith
    refine ⟨t, ht, hlt, ?_⟩
    unfold sevenAdicGoodForCriterion
    rw [sevenAdicOrdinary_sub_mod_eq 49 m (5 * t ^ 2) (by norm_num) hlt.le,
      sevenAdicOrdinary_sub_mod_eq 12 m (5 * t ^ 2) (by norm_num) hlt.le]
    norm_num [Nat.mul_mod] at hfortyNine htwelve ⊢
    exact ⟨hfortyNine.1, hfortyNine.2.1, hfortyNine.2.2.1, hfortyNine.2.2.2,
      htwelve.1, htwelve.2⟩
  · obtain ⟨t, ht, hfortyNine, htwelve⟩ := sevenAdic_residue_selector_266
      ⟨m % 49, Nat.mod_lt _ (by norm_num)⟩
      ⟨m % 12, Nat.mod_lt _ (by norm_num)⟩ hzero
    have htNine : t ≤ 9 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      omega
    have hlt : 266 * t ^ 2 < m := by nlinarith
    refine ⟨t, ht, hlt, ?_⟩
    unfold sevenAdicGoodForCriterion
    rw [sevenAdicOrdinary_sub_mod_eq 49 m (266 * t ^ 2) (by norm_num) hlt.le,
      sevenAdicOrdinary_sub_mod_eq 12 m (266 * t ^ 2) (by norm_num) hlt.le]
    norm_num [Nat.mul_mod] at hfortyNine htwelve ⊢
    exact ⟨hfortyNine.1, hfortyNine.2.1, hfortyNine.2.2.1, hfortyNine.2.2.2,
      htwelve.1, htwelve.2⟩
  · obtain ⟨t, ht, hfortyNine, htwelve⟩ := sevenAdic_residue_selector_280
      ⟨m % 49, Nat.mod_lt _ (by norm_num)⟩
      ⟨m % 12, Nat.mod_lt _ (by norm_num)⟩ hzero
    have htNine : t ≤ 9 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      omega
    have hlt : 280 * t ^ 2 < m := by nlinarith
    refine ⟨t, ht, hlt, ?_⟩
    unfold sevenAdicGoodForCriterion
    rw [sevenAdicOrdinary_sub_mod_eq 49 m (280 * t ^ 2) (by norm_num) hlt.le,
      sevenAdicOrdinary_sub_mod_eq 12 m (280 * t ^ 2) (by norm_num) hlt.le]
    norm_num [Nat.mul_mod] at hfortyNine htwelve ⊢
    exact ⟨hfortyNine.1, hfortyNine.2.1, hfortyNine.2.2.1, hfortyNine.2.2.2,
      htwelve.1, htwelve.2⟩
  · obtain ⟨t, ht, hfortyNine, htwelve⟩ := sevenAdic_residue_selector_287
      ⟨m % 49, Nat.mod_lt _ (by norm_num)⟩
      ⟨m % 12, Nat.mod_lt _ (by norm_num)⟩ hzero
    have htNine : t ≤ 9 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      omega
    have hlt : 287 * t ^ 2 < m := by nlinarith
    refine ⟨t, ht, hlt, ?_⟩
    unfold sevenAdicGoodForCriterion
    rw [sevenAdicOrdinary_sub_mod_eq 49 m (287 * t ^ 2) (by norm_num) hlt.le,
      sevenAdicOrdinary_sub_mod_eq 12 m (287 * t ^ 2) (by norm_num) hlt.le]
    norm_num [Nat.mul_mod] at hfortyNine htwelve ⊢
    exact ⟨hfortyNine.1, hfortyNine.2.1, hfortyNine.2.2.1, hfortyNine.2.2.2,
      htwelve.1, htwelve.2⟩
  · obtain ⟨t, ht, hfortyNine, htwelve⟩ := sevenAdic_residue_selector_6
      ⟨m % 49, Nat.mod_lt _ (by norm_num)⟩
      ⟨m % 12, Nat.mod_lt _ (by norm_num)⟩ hzero
    have htNine : t ≤ 9 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      omega
    have hlt : 6 * t ^ 2 < m := by nlinarith
    refine ⟨t, ht, hlt, ?_⟩
    unfold sevenAdicGoodForCriterion
    rw [sevenAdicOrdinary_sub_mod_eq 49 m (6 * t ^ 2) (by norm_num) hlt.le,
      sevenAdicOrdinary_sub_mod_eq 12 m (6 * t ^ 2) (by norm_num) hlt.le]
    norm_num [Nat.mul_mod] at hfortyNine htwelve ⊢
    exact ⟨hfortyNine.1, hfortyNine.2.1, hfortyNine.2.2.1, hfortyNine.2.2.2,
      htwelve.1, htwelve.2⟩
  · obtain ⟨t, ht, hfortyNine, htwelve⟩ := sevenAdic_residue_selector_329
      ⟨m % 49, Nat.mod_lt _ (by norm_num)⟩
      ⟨m % 12, Nat.mod_lt _ (by norm_num)⟩ hzero
    have htNine : t ≤ 9 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      omega
    have hlt : 329 * t ^ 2 < m := by nlinarith
    refine ⟨t, ht, hlt, ?_⟩
    unfold sevenAdicGoodForCriterion
    rw [sevenAdicOrdinary_sub_mod_eq 49 m (329 * t ^ 2) (by norm_num) hlt.le,
      sevenAdicOrdinary_sub_mod_eq 12 m (329 * t ^ 2) (by norm_num) hlt.le]
    norm_num [Nat.mul_mod] at hfortyNine htwelve ⊢
    exact ⟨hfortyNine.1, hfortyNine.2.1, hfortyNine.2.2.1, hfortyNine.2.2.2,
      htwelve.1, htwelve.2⟩

end Submission.Escalator
