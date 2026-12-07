import Submission.Escalator.TableTwoRowFiveArithmetic

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem
open scoped Matrix

namespace Submission.Escalator

open Submission.Helpers

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def rowTwoAllowedResidue (value : ℕ) : Prop :=
  value = 0 ∨ value = 2 ∨ value = 3 ∨ value = 4 ∨ value = 7

private instance (value : ℕ) : Decidable (rowTwoAllowedResidue value) := by
  unfold rowTwoAllowedResidue
  infer_instance

private def rowTwoDoubledAllowedResidue (value : ℕ) : Prop :=
  value = 0 ∨ value = 4 ∨ value = 6 ∨ value = 8 ∨ value = 14

private instance (value : ℕ) : Decidable (rowTwoDoubledAllowedResidue value) := by
  unfold rowTwoDoubledAllowedResidue
  infer_instance

private def rowTwoTransferMatrices : List (Matrix (Fin 3) (Fin 3) ℤ) :=
  [ !![-8, -2, -2; 0, -6, 10; 0, 4, 4],
    !![-8, -2, 2; 0, -6, -10; 0, 4, -4],
    !![-8, 0, -4; 0, -8, -4; 0, 0, 8],
    !![-7, -2, -7; -5, 2, 11; 2, -4, 2],
    !![-7, -2, 7; -5, 2, -11; 2, -4, -2],
    !![-7, 2, -7; -5, -2, 11; 2, 4, 2],
    !![-7, 2, 7; -5, -2, -11; 2, 4, -2],
    !![-6, -5, -5; -2, -3, 13; 4, -2, -2],
    !![-6, -5, 5; -2, -3, -13; 4, -2, 2],
    !![-6, 0, -10; -2, -8, 2; 4, 0, -4],
    !![-6, 0, 10; -2, -8, -2; 4, 0, 4],
    !![-6, 5, -5; -2, -5, -11; 4, 2, -2],
    !![-6, 5, 5; -2, -5, 11; 4, 2, 2] ]

private theorem rowTwoTransferMatrices_valid :
    rowTwoTransferMatrices.Forall (fun basis =>
      gram TableTwoRow.rowTwo.form basis = !![128, 0, 0; 0, 128, 0; 0, 0, 384]) := by
  decide

private theorem rowTwoTransferMatrix_selector :
    ∀ x : Fin 3 → ZMod 16,
      rowTwoDoubledAllowedResidue (x 0 ^ 2 + x 1 ^ 2 + 3 * x 2 ^ 2).val →
      ∃ basis ∈ rowTwoTransferMatrices,
        basis.map (fun value => (value : ZMod 16)) *ᵥ x = 0 := by
  decide

private theorem rowTwo_represents_of_transferMatrix
    {basis : Matrix (Fin 3) (Fin 3) ℤ}
    (hvalid : gram TableTwoRow.rowTwo.form basis =
      !![128, 0, 0; 0, 128, 0; 0, 0, 384])
    {x : Fin 3 → ℤ} {n : ℕ}
    (hx : evalQ oneOneThreeTernaryForm x = (2 * n : ℕ))
    (hdiv : ∀ i, (16 : ℤ) ∣ (basis *ᵥ x) i) :
    Represents TableTwoRow.rowTwo.form (n : ℤ) := by
  choose y hy using hdiv
  refine ⟨y, ?_⟩
  have heval := evalQ_gram TableTwoRow.rowTwo.form basis x
  rw [hvalid] at heval
  have hyvec : basis *ᵥ x = fun i => 16 * y i := by
    funext i
    exact hy i
  rw [hyvec] at heval
  rw [evalQ_oneOneThreeTernaryForm] at hx
  simp [TableTwoRow.form, evalQ, Fin.sum_univ_three] at heval ⊢
  push_cast at hx
  ring_nf at heval ⊢
  nlinarith [hx, heval]

theorem tableTwoRowTwo_represents_of_two_mul_oneOneThree {n : ℕ}
    (hresidue : rowTwoAllowedResidue (n % 8))
    (hrep : Represents oneOneThreeTernaryForm (2 * n : ℤ)) :
    Represents TableTwoRow.rowTwo.form (n : ℤ) := by
  obtain ⟨x, hx⟩ := hrep
  have hx' := hx
  rw [evalQ_oneOneThreeTernaryForm] at hx'
  have hcast := congrArg (fun value : ℤ => (value : ZMod 16)) hx'
  push_cast at hcast
  have hcastNat :
      (x 0 ^ 2 + x 1 ^ 2 + 3 * x 2 ^ 2 : ZMod 16) = ((2 * n : ℕ) : ZMod 16) := by
    simpa using hcast
  have hval : (x 0 ^ 2 + x 1 ^ 2 + 3 * x 2 ^ 2 : ZMod 16).val = (2 * n) % 16 := by
    calc
      _ = (((2 * n : ℕ) : ZMod 16)).val := congrArg ZMod.val hcastNat
      _ = (2 * n) % 16 := ZMod.val_natCast 16 (2 * n)
  have hdoubled : rowTwoDoubledAllowedResidue ((2 * n) % 16) := by
    unfold rowTwoAllowedResidue at hresidue
    unfold rowTwoDoubledAllowedResidue
    have hn := Nat.mod_add_div n 8
    rcases hresidue with h | h | h | h | h <;> omega
  have hselected := rowTwoTransferMatrix_selector
    (fun i => (x i : ZMod 16)) (by simpa [hval] using hdoubled)
  obtain ⟨basis, hbasis, hzero⟩ := hselected
  have hvalid := rowTwoTransferMatrices_valid
  rw [List.forall_iff_forall_mem] at hvalid
  apply rowTwo_represents_of_transferMatrix (hvalid basis hbasis) hx
  intro i
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((basis *ᵥ x) i) 16).mp
  have hi := congrFun hzero i
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hi

private def rowTwoOneOneThreeBadResidue (value : ℕ) : Prop :=
  value = 0 ∨ value = 54 ∨ value % 9 = 6

private instance (value : ℕ) : Decidable (rowTwoOneOneThreeBadResidue value) := by
  unfold rowTwoOneOneThreeBadResidue
  infer_instance

private theorem rowTwo_oneOneThree_exception_bad_residue {m : ℕ}
    (hm : IsOneOneThreeException m) : rowTwoOneOneThreeBadResidue (m % 81) := by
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

private theorem rowTwo_sub_mod_eq (modulus m subtrahend : ℕ)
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

private theorem rowTwo_subtractor_selector :
    ∀ residue : Fin 1296, residue.val % 4 ≠ 0 →
      ∃ t : ℕ, t ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] ∧
        rowTwoAllowedResidue
          ((residue.val % 8 + 8 - t ^ 2 % 8) % 8) ∧
        ¬ rowTwoOneOneThreeBadResidue
          ((2 * (residue.val % 81 + 81 - t ^ 2 % 81)) % 81) := by
  decide

private theorem rowTwo_squarefree_mod_four_ne_zero {m : ℕ}
    (hsquarefree : Squarefree m) : m % 4 ≠ 0 := by
  intro hmod
  rw [Nat.squarefree_iff_prime_squarefree] at hsquarefree
  apply hsquarefree 2 Nat.prime_two
  simpa [pow_two] using Nat.dvd_iff_mod_eq_zero.mpr hmod

theorem tableTwoRowTwo_engine
    (hregular : RegularTernaryKind.oneOneThree.RepresentsNonexceptions) :
    TableTwoRow.rowTwo.Engine := by
  intro m _hmpos hsquarefree _hnotParent hbound
  have hbound' : 144 < m := by
    simpa [TableTwoRow.bound] using hbound
  have hmodFour : (m % 1296) % 4 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd m (by norm_num : 4 ∣ 1296)]
    exact rowTwo_squarefree_mod_four_ne_zero hsquarefree
  obtain ⟨t, ht, hresidue, hnotBad⟩ := rowTwo_subtractor_selector
    ⟨m % 1296, Nat.mod_lt _ (by norm_num)⟩ hmodFour
  have htBounds : 1 ≤ t ∧ t ≤ 12 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    omega
  have hsub : t ^ 2 < m := by
    rcases htBounds with ⟨htpos, htle⟩
    interval_cases t <;> norm_num <;> omega
  have hresidue' : rowTwoAllowedResidue ((m - t ^ 2) % 8) := by
    rw [rowTwo_sub_mod_eq 8 m (t ^ 2) (by norm_num) hsub.le]
    simpa [Nat.mod_mod_of_dvd] using hresidue
  have hnotBad' :
      ¬ rowTwoOneOneThreeBadResidue ((2 * (m - t ^ 2)) % 81) := by
    rw [Nat.mul_mod, rowTwo_sub_mod_eq 81 m (t ^ 2) (by norm_num) hsub.le]
    simpa [Nat.mod_mod_of_dvd] using hnotBad
  have hnotException : ¬ IsOneOneThreeException (2 * (m - t ^ 2)) := by
    intro hexception
    exact hnotBad' (rowTwo_oneOneThree_exception_bad_residue hexception)
  refine ⟨t, ?_, ?_, ?_⟩
  · simpa [TableTwoRow.subtractors] using ht
  · simpa [TableTwoRow.complement] using hsub
  · have hrep := tableTwoRowTwo_represents_of_two_mul_oneOneThree hresidue'
      (hregular (2 * (m - t ^ 2)) (by
        simpa [RegularTernaryKind.IsException] using hnotException))
    convert hrep using 1
    simp [TableTwoRow.complement]

theorem all_tableTwo_engines_of_rowTwo_reduced
    (honeOneThreeRegular : RegularTernaryKind.oneOneThree.RepresentsNonexceptions)
    (honeTwoFiveRegular : RegularTernaryKind.oneTwoFive.RepresentsNonexceptions)
    (hrowThree : TableTwoRow.rowThree.Engine)
    (hrowFourOdd : TableTwoRowFourOddEngine) :
    ∀ row : TableTwoRow, row.Engine :=
  all_tableTwo_engines_of_rowFive_reduced honeOneThreeRegular honeTwoFiveRegular
    (tableTwoRowTwo_engine honeOneThreeRegular) hrowThree hrowFourOdd

theorem universal_of_critical_and_rowTwo_reduced_engines {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Q.PosDef)
    (hcritical : ∀ k ∈ criticalValues, Represents Q k)
    (honeOneThreeRegular : RegularTernaryKind.oneOneThree.RepresentsNonexceptions)
    (hsevenAdicEngine : SevenAdicTableOneEngine)
    (honeTwoFiveRegular : RegularTernaryKind.oneTwoFive.RepresentsNonexceptions)
    (hrowThree : TableTwoRow.rowThree.Engine)
    (hrowFourOdd : TableTwoRowFourOddEngine) :
    IsUniversal Q := by
  exact universal_of_critical_and_rowFive_reduced_engines hQ hcritical honeOneThreeRegular
    hsevenAdicEngine honeTwoFiveRegular (tableTwoRowTwo_engine honeOneThreeRegular)
    hrowThree hrowFourOdd

end Submission.Escalator
