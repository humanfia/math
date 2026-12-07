import Submission.Escalator.SevenAdicOrdinarySelectorBase

namespace Submission.Escalator

private def sevenAdic_modFortyNine_witness_0 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 2
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 1
  | 15 => 1
  | 16 => 1
  | 17 => 1
  | 18 => 1
  | 19 => 1
  | 20 => 1
  | 21 => 1
  | 22 => 1
  | 23 => 1
  | 24 => 1
  | 25 => 1
  | 26 => 1
  | 27 => 1
  | 28 => 3
  | 29 => 1
  | 30 => 1
  | 31 => 1
  | 32 => 1
  | 33 => 1
  | 34 => 1
  | 35 => 1
  | 36 => 1
  | 37 => 1
  | 38 => 1
  | 39 => 1
  | 40 => 1
  | 41 => 1
  | 42 => 2
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | 46 => 1
  | 47 => 1
  | 48 => 1
  | _ => 1

theorem sevenAdic_modFortyNine_selector_0 (residue : Fin 49)
    (hzero : residue.val ≠ 0) :
    ∃ t : ℕ, t ∈ [1, 2, 3] ∧
      sevenAdicGoodFortyNine ((residue.val + 49 - (7 * t ^ 2) % 49) % 49) := by
  refine ⟨sevenAdic_modFortyNine_witness_0 residue.val, ?_, ?_⟩
  all_goals have hlt := residue.isLt
  all_goals interval_cases hresidue : residue.val
  all_goals norm_num [sevenAdic_modFortyNine_witness_0,
    sevenAdicGoodFortyNine, hresidue] at hzero
  all_goals norm_num [sevenAdic_modFortyNine_witness_0,
    sevenAdicGoodFortyNine, hresidue]

private def sevenAdic_modFortyNine_witness_1 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 2
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 1
  | 15 => 1
  | 16 => 1
  | 17 => 1
  | 18 => 1
  | 19 => 1
  | 20 => 1
  | 21 => 1
  | 22 => 1
  | 23 => 1
  | 24 => 1
  | 25 => 1
  | 26 => 1
  | 27 => 1
  | 28 => 4
  | 29 => 1
  | 30 => 1
  | 31 => 1
  | 32 => 1
  | 33 => 1
  | 34 => 1
  | 35 => 1
  | 36 => 1
  | 37 => 1
  | 38 => 1
  | 39 => 1
  | 40 => 1
  | 41 => 1
  | 42 => 2
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | 46 => 1
  | 47 => 1
  | 48 => 1
  | _ => 1

theorem sevenAdic_modFortyNine_selector_1 (residue : Fin 49)
    (hzero : residue.val ≠ 0) :
    ∃ t : ℕ, t ∈ [1, 2, 4] ∧
      sevenAdicGoodFortyNine ((residue.val + 49 - (7 * t ^ 2) % 49) % 49) := by
  refine ⟨sevenAdic_modFortyNine_witness_1 residue.val, ?_, ?_⟩
  all_goals have hlt := residue.isLt
  all_goals interval_cases hresidue : residue.val
  all_goals norm_num [sevenAdic_modFortyNine_witness_1,
    sevenAdicGoodFortyNine, hresidue] at hzero
  all_goals norm_num [sevenAdic_modFortyNine_witness_1,
    sevenAdicGoodFortyNine, hresidue]

private def sevenAdic_modFortyNine_witness_2 : ℕ → ℕ
  | 0 => 3
  | 1 => 3
  | 2 => 3
  | 3 => 3
  | 4 => 3
  | 5 => 3
  | 6 => 3
  | 7 => 9
  | 8 => 3
  | 9 => 3
  | 10 => 3
  | 11 => 3
  | 12 => 3
  | 13 => 3
  | 14 => 6
  | 15 => 3
  | 16 => 3
  | 17 => 3
  | 18 => 3
  | 19 => 3
  | 20 => 3
  | 21 => 3
  | 22 => 3
  | 23 => 3
  | 24 => 3
  | 25 => 3
  | 26 => 3
  | 27 => 3
  | 28 => 3
  | 29 => 3
  | 30 => 3
  | 31 => 3
  | 32 => 3
  | 33 => 3
  | 34 => 3
  | 35 => 6
  | 36 => 3
  | 37 => 3
  | 38 => 3
  | 39 => 3
  | 40 => 3
  | 41 => 3
  | 42 => 3
  | 43 => 3
  | 44 => 3
  | 45 => 3
  | 46 => 3
  | 47 => 3
  | 48 => 3
  | _ => 3

theorem sevenAdic_modFortyNine_selector_2 (residue : Fin 49)
    (hzero : residue.val ≠ 0) :
    ∃ t : ℕ, t ∈ [3, 6, 9] ∧
      sevenAdicGoodFortyNine ((residue.val + 49 - (7 * t ^ 2) % 49) % 49) := by
  refine ⟨sevenAdic_modFortyNine_witness_2 residue.val, ?_, ?_⟩
  all_goals have hlt := residue.isLt
  all_goals interval_cases hresidue : residue.val
  all_goals norm_num [sevenAdic_modFortyNine_witness_2,
    sevenAdicGoodFortyNine, hresidue] at hzero
  all_goals norm_num [sevenAdic_modFortyNine_witness_2,
    sevenAdicGoodFortyNine, hresidue]

private def sevenAdic_modFortyNine_witness_3 : ℕ → ℕ
  | 0 => 2
  | 1 => 2
  | 2 => 2
  | 3 => 2
  | 4 => 2
  | 5 => 2
  | 6 => 2
  | 7 => 2
  | 8 => 2
  | 9 => 2
  | 10 => 2
  | 11 => 2
  | 12 => 2
  | 13 => 2
  | 14 => 6
  | 15 => 2
  | 16 => 2
  | 17 => 2
  | 18 => 2
  | 19 => 2
  | 20 => 2
  | 21 => 3
  | 22 => 2
  | 23 => 2
  | 24 => 2
  | 25 => 2
  | 26 => 2
  | 27 => 2
  | 28 => 3
  | 29 => 2
  | 30 => 2
  | 31 => 2
  | 32 => 2
  | 33 => 2
  | 34 => 2
  | 35 => 2
  | 36 => 2
  | 37 => 2
  | 38 => 2
  | 39 => 2
  | 40 => 2
  | 41 => 2
  | 42 => 2
  | 43 => 2
  | 44 => 2
  | 45 => 2
  | 46 => 2
  | 47 => 2
  | 48 => 2
  | _ => 2

theorem sevenAdic_modFortyNine_selector_3 (residue : Fin 49)
    (hzero : residue.val ≠ 0) :
    ∃ t : ℕ, t ∈ [2, 3, 6] ∧
      sevenAdicGoodFortyNine ((residue.val + 49 - (7 * t ^ 2) % 49) % 49) := by
  refine ⟨sevenAdic_modFortyNine_witness_3 residue.val, ?_, ?_⟩
  all_goals have hlt := residue.isLt
  all_goals interval_cases hresidue : residue.val
  all_goals norm_num [sevenAdic_modFortyNine_witness_3,
    sevenAdicGoodFortyNine, hresidue] at hzero
  all_goals norm_num [sevenAdic_modFortyNine_witness_3,
    sevenAdicGoodFortyNine, hresidue]

private def sevenAdic_modFortyNine_witness_4 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 5
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 1
  | 15 => 1
  | 16 => 1
  | 17 => 1
  | 18 => 1
  | 19 => 1
  | 20 => 1
  | 21 => 1
  | 22 => 1
  | 23 => 1
  | 24 => 1
  | 25 => 1
  | 26 => 1
  | 27 => 1
  | 28 => 3
  | 29 => 1
  | 30 => 1
  | 31 => 1
  | 32 => 1
  | 33 => 1
  | 34 => 1
  | 35 => 1
  | 36 => 1
  | 37 => 1
  | 38 => 1
  | 39 => 1
  | 40 => 1
  | 41 => 1
  | 42 => 3
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | 46 => 1
  | 47 => 1
  | 48 => 1
  | _ => 1

theorem sevenAdic_modFortyNine_selector_4 (residue : Fin 49)
    (hzero : residue.val ≠ 0) :
    ∃ t : ℕ, t ∈ [1, 3, 5] ∧
      sevenAdicGoodFortyNine ((residue.val + 49 - (7 * t ^ 2) % 49) % 49) := by
  refine ⟨sevenAdic_modFortyNine_witness_4 residue.val, ?_, ?_⟩
  all_goals have hlt := residue.isLt
  all_goals interval_cases hresidue : residue.val
  all_goals norm_num [sevenAdic_modFortyNine_witness_4,
    sevenAdicGoodFortyNine, hresidue] at hzero
  all_goals norm_num [sevenAdic_modFortyNine_witness_4,
    sevenAdicGoodFortyNine, hresidue]

private def sevenAdic_modFortyNine_witness_5 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 3
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 2
  | 15 => 1
  | 16 => 1
  | 17 => 1
  | 18 => 1
  | 19 => 1
  | 20 => 1
  | 21 => 3
  | 22 => 1
  | 23 => 1
  | 24 => 1
  | 25 => 1
  | 26 => 1
  | 27 => 1
  | 28 => 1
  | 29 => 1
  | 30 => 1
  | 31 => 1
  | 32 => 1
  | 33 => 1
  | 34 => 1
  | 35 => 1
  | 36 => 1
  | 37 => 1
  | 38 => 1
  | 39 => 1
  | 40 => 1
  | 41 => 1
  | 42 => 2
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | 46 => 1
  | 47 => 1
  | 48 => 1
  | _ => 1

theorem sevenAdic_modFortyNine_selector_5 (residue : Fin 49)
    (hzero : residue.val ≠ 0) :
    ∃ t : ℕ, t ∈ [1, 2, 3] ∧
      sevenAdicGoodFortyNine ((residue.val + 49 - (21 * t ^ 2) % 49) % 49) := by
  refine ⟨sevenAdic_modFortyNine_witness_5 residue.val, ?_, ?_⟩
  all_goals have hlt := residue.isLt
  all_goals interval_cases hresidue : residue.val
  all_goals norm_num [sevenAdic_modFortyNine_witness_5,
    sevenAdicGoodFortyNine, hresidue] at hzero
  all_goals norm_num [sevenAdic_modFortyNine_witness_5,
    sevenAdicGoodFortyNine, hresidue]

private def sevenAdic_modFortyNine_witness_6 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 4
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 2
  | 15 => 1
  | 16 => 1
  | 17 => 1
  | 18 => 1
  | 19 => 1
  | 20 => 1
  | 21 => 4
  | 22 => 1
  | 23 => 1
  | 24 => 1
  | 25 => 1
  | 26 => 1
  | 27 => 1
  | 28 => 1
  | 29 => 1
  | 30 => 1
  | 31 => 1
  | 32 => 1
  | 33 => 1
  | 34 => 1
  | 35 => 1
  | 36 => 1
  | 37 => 1
  | 38 => 1
  | 39 => 1
  | 40 => 1
  | 41 => 1
  | 42 => 2
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | 46 => 1
  | 47 => 1
  | 48 => 1
  | _ => 1

theorem sevenAdic_modFortyNine_selector_6 (residue : Fin 49)
    (hzero : residue.val ≠ 0) :
    ∃ t : ℕ, t ∈ [1, 2, 4] ∧
      sevenAdicGoodFortyNine ((residue.val + 49 - (21 * t ^ 2) % 49) % 49) := by
  refine ⟨sevenAdic_modFortyNine_witness_6 residue.val, ?_, ?_⟩
  all_goals have hlt := residue.isLt
  all_goals interval_cases hresidue : residue.val
  all_goals norm_num [sevenAdic_modFortyNine_witness_6,
    sevenAdicGoodFortyNine, hresidue] at hzero
  all_goals norm_num [sevenAdic_modFortyNine_witness_6,
    sevenAdicGoodFortyNine, hresidue]

private def sevenAdic_modFortyNine_witness_7 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 3
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 5
  | 15 => 1
  | 16 => 1
  | 17 => 1
  | 18 => 1
  | 19 => 1
  | 20 => 1
  | 21 => 3
  | 22 => 1
  | 23 => 1
  | 24 => 1
  | 25 => 1
  | 26 => 1
  | 27 => 1
  | 28 => 1
  | 29 => 1
  | 30 => 1
  | 31 => 1
  | 32 => 1
  | 33 => 1
  | 34 => 1
  | 35 => 1
  | 36 => 1
  | 37 => 1
  | 38 => 1
  | 39 => 1
  | 40 => 1
  | 41 => 1
  | 42 => 5
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | 46 => 1
  | 47 => 1
  | 48 => 1
  | _ => 1

theorem sevenAdic_modFortyNine_selector_7 (residue : Fin 49)
    (hzero : residue.val ≠ 0) :
    ∃ t : ℕ, t ∈ [1, 3, 5] ∧
      sevenAdicGoodFortyNine ((residue.val + 49 - (21 * t ^ 2) % 49) % 49) := by
  refine ⟨sevenAdic_modFortyNine_witness_7 residue.val, ?_, ?_⟩
  all_goals have hlt := residue.isLt
  all_goals interval_cases hresidue : residue.val
  all_goals norm_num [sevenAdic_modFortyNine_witness_7,
    sevenAdicGoodFortyNine, hresidue] at hzero
  all_goals norm_num [sevenAdic_modFortyNine_witness_7,
    sevenAdicGoodFortyNine, hresidue]

private def sevenAdic_modFortyNine_witness_8 : ℕ → ℕ
  | 0 => 3
  | 1 => 3
  | 2 => 3
  | 3 => 3
  | 4 => 3
  | 5 => 3
  | 6 => 3
  | 7 => 3
  | 8 => 3
  | 9 => 3
  | 10 => 3
  | 11 => 3
  | 12 => 3
  | 13 => 3
  | 14 => 9
  | 15 => 3
  | 16 => 3
  | 17 => 3
  | 18 => 3
  | 19 => 3
  | 20 => 3
  | 21 => 3
  | 22 => 3
  | 23 => 3
  | 24 => 3
  | 25 => 3
  | 26 => 3
  | 27 => 3
  | 28 => 6
  | 29 => 3
  | 30 => 3
  | 31 => 3
  | 32 => 3
  | 33 => 3
  | 34 => 3
  | 35 => 6
  | 36 => 3
  | 37 => 3
  | 38 => 3
  | 39 => 3
  | 40 => 3
  | 41 => 3
  | 42 => 9
  | 43 => 3
  | 44 => 3
  | 45 => 3
  | 46 => 3
  | 47 => 3
  | 48 => 3
  | _ => 3

theorem sevenAdic_modFortyNine_selector_8 (residue : Fin 49)
    (hzero : residue.val ≠ 0) :
    ∃ t : ℕ, t ∈ [3, 6, 9] ∧
      sevenAdicGoodFortyNine ((residue.val + 49 - (21 * t ^ 2) % 49) % 49) := by
  refine ⟨sevenAdic_modFortyNine_witness_8 residue.val, ?_, ?_⟩
  all_goals have hlt := residue.isLt
  all_goals interval_cases hresidue : residue.val
  all_goals norm_num [sevenAdic_modFortyNine_witness_8,
    sevenAdicGoodFortyNine, hresidue] at hzero
  all_goals norm_num [sevenAdic_modFortyNine_witness_8,
    sevenAdicGoodFortyNine, hresidue]

end Submission.Escalator
