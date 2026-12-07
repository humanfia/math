import Submission.Escalator.TableTwoRowOneArithmetic

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem
open scoped Matrix

namespace Submission.Escalator

open Submission.Helpers

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def rowFiveAllowedResidue (value : ℕ) : Prop :=
  value = 0 ∨ value = 1 ∨ value = 4 ∨ value = 5 ∨ value = 6 ∨
    value = 8 ∨ value = 9 ∨ value = 13 ∨ value = 14

private instance (value : ℕ) : Decidable (rowFiveAllowedResidue value) := by
  unfold rowFiveAllowedResidue
  infer_instance

private def rowFiveTransferMatrices : List (Matrix (Fin 3) (Fin 3) ℤ) :=
  [ !![-16, 0, 0; 0, -8, -4; 0, 0, 8],
    !![-16, 0, 0; 0, -6, -10; 0, 4, -4],
    !![-16, 0, 0; 0, -6, 10; 0, 4, 4],
    !![-12, -8, -12; -5, 2, 11; 2, -4, 2],
    !![-12, -8, 12; -5, 2, -11; 2, -4, -2],
    !![-12, 8, -12; -5, -2, 11; 2, 4, 2],
    !![-12, 8, 12; -5, -2, -11; 2, 4, -2],
    !![-8, 0, -24; -7, -2, 7; 2, -4, -2],
    !![-8, 0, 24; -7, -2, -7; 2, -4, 2],
    !![-8, 0, -24; -7, 2, 7; 2, 4, -2],
    !![-8, 0, 24; -7, 2, -7; 2, 4, 2],
    !![-8, -12, -12; -2, -3, 13; 4, -2, -2],
    !![-8, -12, 12; -2, -3, -13; 4, -2, 2],
    !![-8, 0, -24; -2, -8, 2; 4, 0, -4],
    !![-8, 0, 24; -2, -8, -2; 4, 0, 4],
    !![-8, 12, -12; -2, -5, -11; 4, 2, -2],
    !![-8, 12, 12; -2, -5, 11; 4, 2, 2],
    !![0, -16, 0; -8, 0, -4; 0, 0, 8] ]

private theorem rowFiveTransferMatrices_valid :
    rowFiveTransferMatrices.Forall (fun basis =>
      gram TableTwoRow.rowFive.form basis = !![256, 0, 0; 0, 256, 0; 0, 0, 768]) := by
  decide

private theorem rowFiveTransferMatrix_selector :
    ∀ x : Fin 3 → ZMod 16,
      rowFiveAllowedResidue (x 0 ^ 2 + x 1 ^ 2 + 3 * x 2 ^ 2).val →
      ∃ basis ∈ rowFiveTransferMatrices,
        basis.map (fun value => (value : ZMod 16)) *ᵥ x = 0 := by
  decide

private theorem rowFive_represents_of_transferMatrix
    {basis : Matrix (Fin 3) (Fin 3) ℤ}
    (hvalid : gram TableTwoRow.rowFive.form basis =
      !![256, 0, 0; 0, 256, 0; 0, 0, 768])
    {x : Fin 3 → ℤ} {n : ℕ}
    (hx : evalQ oneOneThreeTernaryForm x = (n : ℤ))
    (hdiv : ∀ i, (16 : ℤ) ∣ (basis *ᵥ x) i) :
    Represents TableTwoRow.rowFive.form (n : ℤ) := by
  choose y hy using hdiv
  refine ⟨y, ?_⟩
  have heval := evalQ_gram TableTwoRow.rowFive.form basis x
  rw [hvalid] at heval
  have hyvec : basis *ᵥ x = fun i => 16 * y i := by
    funext i
    exact hy i
  rw [hyvec] at heval
  rw [evalQ_oneOneThreeTernaryForm] at hx
  simp [TableTwoRow.form, evalQ, Fin.sum_univ_three] at heval ⊢
  nlinarith [hx, heval]

theorem tableTwoRowFive_represents_of_oneOneThree {n : ℕ}
    (hresidue : rowFiveAllowedResidue (n % 16))
    (hrep : Represents oneOneThreeTernaryForm (n : ℤ)) :
    Represents TableTwoRow.rowFive.form (n : ℤ) := by
  obtain ⟨x, hx⟩ := hrep
  have hx' := hx
  rw [evalQ_oneOneThreeTernaryForm] at hx'
  have hcast := congrArg (fun value : ℤ => (value : ZMod 16)) hx'
  push_cast at hcast
  have hval : (x 0 ^ 2 + x 1 ^ 2 + 3 * x 2 ^ 2 : ZMod 16).val = n % 16 := by
    simpa using congrArg ZMod.val hcast
  have hselected := rowFiveTransferMatrix_selector
    (fun i => (x i : ZMod 16)) (by simpa [hval] using hresidue)
  obtain ⟨basis, hbasis, hzero⟩ := hselected
  have hvalid := rowFiveTransferMatrices_valid
  rw [List.forall_iff_forall_mem] at hvalid
  apply rowFive_represents_of_transferMatrix (hvalid basis hbasis) hx
  intro i
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((basis *ᵥ x) i) 16).mp
  have hi := congrFun hzero i
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hi

private def rowFiveOneOneThreeBadResidue (value : ℕ) : Prop :=
  value = 0 ∨ value = 54 ∨ value % 9 = 6

private instance (value : ℕ) : Decidable (rowFiveOneOneThreeBadResidue value) := by
  unfold rowFiveOneOneThreeBadResidue
  infer_instance

private theorem rowFive_oneOneThree_exception_bad_residue {m : ℕ}
    (hm : IsOneOneThreeException m) : rowFiveOneOneThreeBadResidue (m % 81) := by
  obtain ⟨a, k, rfl⟩ := hm
  cases a with
  | zero =>
      right
      right
      simp
  | succ a =>
      cases a with
      | zero =>
          right
          left
          simp [pow_succ]
          omega
      | succ a =>
          left
          apply Nat.dvd_iff_mod_eq_zero.mp
          refine ⟨9 ^ a * (9 * k + 6), ?_⟩
          simp [pow_succ]
          ring

private theorem rowFive_sub_mod_eq (modulus m subtrahend : ℕ)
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

private theorem rowFive_subtractor_selector :
    ∀ residue : Fin 1296, residue.val % 4 ≠ 0 →
      ∃ t : ℕ, t ∈ [1, 2, 3, 4, 5, 6] ∧
        rowFiveAllowedResidue
          ((residue.val % 16 + 16 - (2 * t ^ 2) % 16) % 16) ∧
        ¬ rowFiveOneOneThreeBadResidue
          ((residue.val % 81 + 81 - (2 * t ^ 2) % 81) % 81) := by
  decide

private theorem squarefree_mod_four_ne_zero {m : ℕ} (hsquarefree : Squarefree m) :
    m % 4 ≠ 0 := by
  intro hmod
  rw [Nat.squarefree_iff_prime_squarefree] at hsquarefree
  apply hsquarefree 2 Nat.prime_two
  simpa [pow_two] using Nat.dvd_iff_mod_eq_zero.mpr hmod

theorem tableTwoRowFive_engine
    (hregular : RegularTernaryKind.oneOneThree.RepresentsNonexceptions) :
    TableTwoRow.rowFive.Engine := by
  intro m _hmpos hsquarefree _hnotParent hbound
  have hbound' : 72 < m := by
    simpa [TableTwoRow.bound] using hbound
  have hmodFour : (m % 1296) % 4 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd m (by norm_num : 4 ∣ 1296)]
    exact squarefree_mod_four_ne_zero hsquarefree
  obtain ⟨t, ht, hresidue, hnotBad⟩ := rowFive_subtractor_selector
    ⟨m % 1296, Nat.mod_lt _ (by norm_num)⟩ hmodFour
  have hsub : 2 * t ^ 2 < m := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> omega
  have hresidue' : rowFiveAllowedResidue ((m - 2 * t ^ 2) % 16) := by
    rw [rowFive_sub_mod_eq 16 m (2 * t ^ 2) (by norm_num) hsub.le]
    simpa [Nat.mod_mod_of_dvd] using hresidue
  have hnotBad' : ¬ rowFiveOneOneThreeBadResidue ((m - 2 * t ^ 2) % 81) := by
    rw [rowFive_sub_mod_eq 81 m (2 * t ^ 2) (by norm_num) hsub.le]
    simpa [Nat.mod_mod_of_dvd] using hnotBad
  have hnotException : ¬ IsOneOneThreeException (m - 2 * t ^ 2) := by
    intro hexception
    exact hnotBad' (rowFive_oneOneThree_exception_bad_residue hexception)
  refine ⟨t, ?_, ?_, ?_⟩
  · simpa [TableTwoRow.subtractors] using ht
  · simpa [TableTwoRow.complement] using hsub
  · have hrep := tableTwoRowFive_represents_of_oneOneThree hresidue'
      (hregular (m - 2 * t ^ 2) (by
        simpa [RegularTernaryKind.IsException] using hnotException))
    convert hrep using 1
    simp [TableTwoRow.complement]

theorem all_tableTwo_engines_of_rowFive_reduced
    (honeOneThreeRegular : RegularTernaryKind.oneOneThree.RepresentsNonexceptions)
    (honeTwoFiveRegular : RegularTernaryKind.oneTwoFive.RepresentsNonexceptions)
    (hrowTwo : TableTwoRow.rowTwo.Engine)
    (hrowThree : TableTwoRow.rowThree.Engine)
    (hrowFourOdd : TableTwoRowFourOddEngine) :
    ∀ row : TableTwoRow, row.Engine :=
  all_tableTwo_engines_of_more_reduced honeTwoFiveRegular hrowTwo hrowThree hrowFourOdd
    (tableTwoRowFive_engine honeOneThreeRegular)

theorem universal_of_critical_and_rowFive_reduced_engines {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Q.PosDef)
    (hcritical : ∀ k ∈ criticalValues, Represents Q k)
    (honeOneThreeRegular : RegularTernaryKind.oneOneThree.RepresentsNonexceptions)
    (hsevenAdicEngine : SevenAdicTableOneEngine)
    (honeTwoFiveRegular : RegularTernaryKind.oneTwoFive.RepresentsNonexceptions)
    (hrowTwo : TableTwoRow.rowTwo.Engine)
    (hrowThree : TableTwoRow.rowThree.Engine)
    (hrowFourOdd : TableTwoRowFourOddEngine) :
    IsUniversal Q := by
  exact universal_of_critical_and_more_reduced_engines hQ hcritical honeOneThreeRegular
    hsevenAdicEngine honeTwoFiveRegular hrowTwo hrowThree hrowFourOdd
    (tableTwoRowFive_engine honeOneThreeRegular)

end Submission.Escalator
