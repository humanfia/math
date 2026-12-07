import Submission.Escalator.SevenAdicOrdinarySelectorCertificatesB

namespace Submission.Escalator

private def sevenAdic_modFortyNine_witness_18 : ℕ → ℕ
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
  | 21 => 2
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
  | 35 => 3
  | 36 => 1
  | 37 => 1
  | 38 => 1
  | 39 => 1
  | 40 => 1
  | 41 => 1
  | 42 => 1
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | 46 => 1
  | 47 => 1
  | 48 => 1
  | _ => 1

theorem sevenAdic_modFortyNine_selector_18 (residue : Fin 49)
    (hzero : residue.val ≠ 0) :
    ∃ t : ℕ, t ∈ [1, 2, 3] ∧
      sevenAdicGoodFortyNine ((residue.val + 49 - (35 * t ^ 2) % 49) % 49) := by
  refine ⟨sevenAdic_modFortyNine_witness_18 residue.val, ?_, ?_⟩
  all_goals have hlt := residue.isLt
  all_goals interval_cases hresidue : residue.val
  all_goals norm_num [sevenAdic_modFortyNine_witness_18,
    sevenAdicGoodFortyNine, hresidue] at hzero
  all_goals norm_num [sevenAdic_modFortyNine_witness_18,
    sevenAdicGoodFortyNine, hresidue]

private def sevenAdic_modFortyNine_witness_19 : ℕ → ℕ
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
  | 21 => 9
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
  | 35 => 3
  | 36 => 3
  | 37 => 3
  | 38 => 3
  | 39 => 3
  | 40 => 3
  | 41 => 3
  | 42 => 6
  | 43 => 3
  | 44 => 3
  | 45 => 3
  | 46 => 3
  | 47 => 3
  | 48 => 3
  | _ => 3

theorem sevenAdic_modFortyNine_selector_19 (residue : Fin 49)
    (hzero : residue.val ≠ 0) :
    ∃ t : ℕ, t ∈ [3, 6, 9] ∧
      sevenAdicGoodFortyNine ((residue.val + 49 - (35 * t ^ 2) % 49) % 49) := by
  refine ⟨sevenAdic_modFortyNine_witness_19 residue.val, ?_, ?_⟩
  all_goals have hlt := residue.isLt
  all_goals interval_cases hresidue : residue.val
  all_goals norm_num [sevenAdic_modFortyNine_witness_19,
    sevenAdicGoodFortyNine, hresidue] at hzero
  all_goals norm_num [sevenAdic_modFortyNine_witness_19,
    sevenAdicGoodFortyNine, hresidue]

private def sevenAdic_modFortyNine_witness_20 : ℕ → ℕ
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
  | 21 => 2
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
  | 35 => 4
  | 36 => 1
  | 37 => 1
  | 38 => 1
  | 39 => 1
  | 40 => 1
  | 41 => 1
  | 42 => 1
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | 46 => 1
  | 47 => 1
  | 48 => 1
  | _ => 1

theorem sevenAdic_modFortyNine_selector_20 (residue : Fin 49)
    (hzero : residue.val ≠ 0) :
    ∃ t : ℕ, t ∈ [1, 2, 4] ∧
      sevenAdicGoodFortyNine ((residue.val + 49 - (35 * t ^ 2) % 49) % 49) := by
  refine ⟨sevenAdic_modFortyNine_witness_20 residue.val, ?_, ?_⟩
  all_goals have hlt := residue.isLt
  all_goals interval_cases hresidue : residue.val
  all_goals norm_num [sevenAdic_modFortyNine_witness_20,
    sevenAdicGoodFortyNine, hresidue] at hzero
  all_goals norm_num [sevenAdic_modFortyNine_witness_20,
    sevenAdicGoodFortyNine, hresidue]

private def sevenAdic_modFortyNine_witness_21 : ℕ → ℕ
  | 0 => 3
  | 1 => 3
  | 2 => 3
  | 3 => 3
  | 4 => 3
  | 5 => 3
  | 6 => 3
  | 7 => 6
  | 8 => 3
  | 9 => 3
  | 10 => 3
  | 11 => 3
  | 12 => 3
  | 13 => 3
  | 14 => 3
  | 15 => 3
  | 16 => 3
  | 17 => 3
  | 18 => 3
  | 19 => 3
  | 20 => 3
  | 21 => 6
  | 22 => 3
  | 23 => 3
  | 24 => 3
  | 25 => 3
  | 26 => 3
  | 27 => 3
  | 28 => 9
  | 29 => 3
  | 30 => 3
  | 31 => 3
  | 32 => 3
  | 33 => 3
  | 34 => 3
  | 35 => 9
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

theorem sevenAdic_modFortyNine_selector_21 (residue : Fin 49)
    (hzero : residue.val ≠ 0) :
    ∃ t : ℕ, t ∈ [3, 6, 9] ∧
      sevenAdicGoodFortyNine ((residue.val + 49 - (42 * t ^ 2) % 49) % 49) := by
  refine ⟨sevenAdic_modFortyNine_witness_21 residue.val, ?_, ?_⟩
  all_goals have hlt := residue.isLt
  all_goals interval_cases hresidue : residue.val
  all_goals norm_num [sevenAdic_modFortyNine_witness_21,
    sevenAdicGoodFortyNine, hresidue] at hzero
  all_goals norm_num [sevenAdic_modFortyNine_witness_21,
    sevenAdicGoodFortyNine, hresidue]

private def sevenAdic_modFortyNine_witness_22 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 2
  | 7 => 1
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
  | 27 => 2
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
  | 41 => 2
  | 42 => 1
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | 46 => 1
  | 47 => 1
  | 48 => 2
  | _ => 1

theorem sevenAdic_modFortyNine_selector_22 (residue : Fin 49)
    (hzero : residue.val ≠ 0) :
    ∃ t : ℕ, t ∈ [1, 2] ∧
      sevenAdicGoodFortyNine ((residue.val + 49 - (6 * t ^ 2) % 49) % 49) := by
  refine ⟨sevenAdic_modFortyNine_witness_22 residue.val, ?_, ?_⟩
  all_goals have hlt := residue.isLt
  all_goals interval_cases hresidue : residue.val
  all_goals norm_num [sevenAdic_modFortyNine_witness_22,
    sevenAdicGoodFortyNine, hresidue] at hzero
  all_goals norm_num [sevenAdic_modFortyNine_witness_22,
    sevenAdicGoodFortyNine, hresidue]

private def sevenAdic_modFortyNine_witness_23 : ℕ → ℕ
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
  | 10 => 4
  | 11 => 2
  | 12 => 2
  | 13 => 2
  | 14 => 2
  | 15 => 2
  | 16 => 2
  | 17 => 4
  | 18 => 2
  | 19 => 2
  | 20 => 2
  | 21 => 2
  | 22 => 2
  | 23 => 2
  | 24 => 4
  | 25 => 2
  | 26 => 2
  | 27 => 2
  | 28 => 2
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
  | 45 => 4
  | 46 => 2
  | 47 => 2
  | 48 => 2
  | _ => 2

theorem sevenAdic_modFortyNine_selector_23 (residue : Fin 49)
    (hzero : residue.val ≠ 0) :
    ∃ t : ℕ, t ∈ [2, 4] ∧
      sevenAdicGoodFortyNine ((residue.val + 49 - (6 * t ^ 2) % 49) % 49) := by
  refine ⟨sevenAdic_modFortyNine_witness_23 residue.val, ?_, ?_⟩
  all_goals have hlt := residue.isLt
  all_goals interval_cases hresidue : residue.val
  all_goals norm_num [sevenAdic_modFortyNine_witness_23,
    sevenAdicGoodFortyNine, hresidue] at hzero
  all_goals norm_num [sevenAdic_modFortyNine_witness_23,
    sevenAdicGoodFortyNine, hresidue]

private def sevenAdic_modFortyNine_witness_24 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 3
  | 7 => 1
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
  | 27 => 3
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
  | 41 => 3
  | 42 => 1
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | 46 => 1
  | 47 => 1
  | 48 => 3
  | _ => 1

theorem sevenAdic_modFortyNine_selector_24 (residue : Fin 49)
    (hzero : residue.val ≠ 0) :
    ∃ t : ℕ, t ∈ [1, 3] ∧
      sevenAdicGoodFortyNine ((residue.val + 49 - (6 * t ^ 2) % 49) % 49) := by
  refine ⟨sevenAdic_modFortyNine_witness_24 residue.val, ?_, ?_⟩
  all_goals have hlt := residue.isLt
  all_goals interval_cases hresidue : residue.val
  all_goals norm_num [sevenAdic_modFortyNine_witness_24,
    sevenAdicGoodFortyNine, hresidue] at hzero
  all_goals norm_num [sevenAdic_modFortyNine_witness_24,
    sevenAdicGoodFortyNine, hresidue]

private def sevenAdic_modFortyNine_witness_25 : ℕ → ℕ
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
  | 21 => 2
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
  | 35 => 3
  | 36 => 2
  | 37 => 2
  | 38 => 2
  | 39 => 2
  | 40 => 2
  | 41 => 2
  | 42 => 6
  | 43 => 2
  | 44 => 2
  | 45 => 2
  | 46 => 2
  | 47 => 2
  | 48 => 2
  | _ => 2

theorem sevenAdic_modFortyNine_selector_25 (residue : Fin 49)
    (hzero : residue.val ≠ 0) :
    ∃ t : ℕ, t ∈ [2, 3, 6] ∧
      sevenAdicGoodFortyNine ((residue.val + 49 - (35 * t ^ 2) % 49) % 49) := by
  refine ⟨sevenAdic_modFortyNine_witness_25 residue.val, ?_, ?_⟩
  all_goals have hlt := residue.isLt
  all_goals interval_cases hresidue : residue.val
  all_goals norm_num [sevenAdic_modFortyNine_witness_25,
    sevenAdicGoodFortyNine, hresidue] at hzero
  all_goals norm_num [sevenAdic_modFortyNine_witness_25,
    sevenAdicGoodFortyNine, hresidue]

private def sevenAdic_modFortyNine_witness_26 : ℕ → ℕ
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
  | 21 => 5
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
  | 35 => 3
  | 36 => 1
  | 37 => 1
  | 38 => 1
  | 39 => 1
  | 40 => 1
  | 41 => 1
  | 42 => 1
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | 46 => 1
  | 47 => 1
  | 48 => 1
  | _ => 1

theorem sevenAdic_modFortyNine_selector_26 (residue : Fin 49)
    (hzero : residue.val ≠ 0) :
    ∃ t : ℕ, t ∈ [1, 3, 5] ∧
      sevenAdicGoodFortyNine ((residue.val + 49 - (35 * t ^ 2) % 49) % 49) := by
  refine ⟨sevenAdic_modFortyNine_witness_26 residue.val, ?_, ?_⟩
  all_goals have hlt := residue.isLt
  all_goals interval_cases hresidue : residue.val
  all_goals norm_num [sevenAdic_modFortyNine_witness_26,
    sevenAdicGoodFortyNine, hresidue] at hzero
  all_goals norm_num [sevenAdic_modFortyNine_witness_26,
    sevenAdicGoodFortyNine, hresidue]

end Submission.Escalator
