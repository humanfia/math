import Submission.Escalator.TableTwoRowTwoArithmetic

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem
open scoped Matrix

namespace Submission.Escalator

open Submission.Helpers

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def rowThreeTransferMatrices : List (Matrix (Fin 3) (Fin 3) ℤ) :=
  [ !![-4, -2, -2; 0, 1, 5; 0, 3, -1],
    !![-4, -2, 2; 0, 1, -5; 0, 3, 1],
    !![-4, 0, -4; 0, -2, 4; 0, 2, 4],
    !![-4, -2, -2; 2, -2, 2; 2, 0, -4],
    !![-4, -2, 2; 2, -2, -2; 2, 0, 4],
    !![-4, 0, -4; 2, -2, -2; 2, 2, -2],
    !![-4, 0, 4; 2, -2, 2; 2, 2, 2],
    !![-2, -4, -2; 1, 0, 5; 3, 0, -1],
    !![0, -4, -4; -2, 0, 4; 2, 0, 4],
    !![0, -4, -4; -2, 2, -2; 2, 2, -2],
    !![0, -4, 4; -2, 2, 2; 2, 2, 2] ]

private theorem rowThreeTransferMatrices_valid :
    rowThreeTransferMatrices.Forall (fun basis =>
      gram TableTwoRow.rowThree.form basis = !![32, 0, 0; 0, 32, 0; 0, 0, 96]) := by
  decide

private theorem rowThreeTransferMatrix_selector :
    ∀ x : Fin 3 → ZMod 8,
      (x 0 ^ 2 + x 1 ^ 2 + 3 * x 2 ^ 2).val % 4 = 0 →
      ∃ basis ∈ rowThreeTransferMatrices,
        basis.map (fun value => (value : ZMod 8)) *ᵥ x = 0 := by
  decide

private theorem rowThree_represents_of_transferMatrix
    {basis : Matrix (Fin 3) (Fin 3) ℤ}
    (hvalid : gram TableTwoRow.rowThree.form basis =
      !![32, 0, 0; 0, 32, 0; 0, 0, 96])
    {x : Fin 3 → ℤ} {n : ℕ}
    (hx : evalQ oneOneThreeTernaryForm x = (2 * n : ℕ))
    (hdiv : ∀ i, (8 : ℤ) ∣ (basis *ᵥ x) i) :
    Represents TableTwoRow.rowThree.form (n : ℤ) := by
  choose y hy using hdiv
  refine ⟨y, ?_⟩
  have heval := evalQ_gram TableTwoRow.rowThree.form basis x
  rw [hvalid] at heval
  have hyvec : basis *ᵥ x = fun i => 8 * y i := by
    funext i
    exact hy i
  rw [hyvec] at heval
  rw [evalQ_oneOneThreeTernaryForm] at hx
  simp [TableTwoRow.form, evalQ, Fin.sum_univ_three] at heval ⊢
  push_cast at hx
  ring_nf at heval ⊢
  nlinarith [hx, heval]

theorem tableTwoRowThree_represents_of_two_mul_oneOneThree {n : ℕ}
    (heven : Even n) (hrep : Represents oneOneThreeTernaryForm (2 * n : ℤ)) :
    Represents TableTwoRow.rowThree.form (n : ℤ) := by
  obtain ⟨x, hx⟩ := hrep
  have hx' := hx
  rw [evalQ_oneOneThreeTernaryForm] at hx'
  have hcast := congrArg (fun value : ℤ => (value : ZMod 8)) hx'
  push_cast at hcast
  have hcastNat :
      (x 0 ^ 2 + x 1 ^ 2 + 3 * x 2 ^ 2 : ZMod 8) = ((2 * n : ℕ) : ZMod 8) := by
    simpa using hcast
  have hval : (x 0 ^ 2 + x 1 ^ 2 + 3 * x 2 ^ 2 : ZMod 8).val = (2 * n) % 8 := by
    calc
      _ = (((2 * n : ℕ) : ZMod 8)).val := congrArg ZMod.val hcastNat
      _ = (2 * n) % 8 := ZMod.val_natCast 8 (2 * n)
  have hmodFour : (2 * n) % 8 % 4 = 0 := by
    rw [Nat.mod_mod_of_dvd (2 * n) (by norm_num : 4 ∣ 8)]
    apply Nat.dvd_iff_mod_eq_zero.mp
    obtain ⟨u, rfl⟩ := heven
    exact ⟨u, by ring⟩
  have hselected := rowThreeTransferMatrix_selector
    (fun i => (x i : ZMod 8)) (by simpa [hval] using hmodFour)
  obtain ⟨basis, hbasis, hzero⟩ := hselected
  have hvalid := rowThreeTransferMatrices_valid
  rw [List.forall_iff_forall_mem] at hvalid
  apply rowThree_represents_of_transferMatrix (hvalid basis hbasis) hx
  intro i
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((basis *ᵥ x) i) 8).mp
  have hi := congrFun hzero i
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hi

private def rowThreeOneOneThreeBadResidue (value : ℕ) : Prop :=
  value = 0 ∨ value = 54 ∨ value % 9 = 6

private instance (value : ℕ) : Decidable (rowThreeOneOneThreeBadResidue value) := by
  unfold rowThreeOneOneThreeBadResidue
  infer_instance

private theorem rowThree_oneOneThree_exception_bad_residue {m : ℕ}
    (hm : IsOneOneThreeException m) : rowThreeOneOneThreeBadResidue (m % 81) := by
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

private theorem rowThree_sub_mod_eq (modulus m subtrahend : ℕ)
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

private theorem rowThree_odd_subtractor_selector :
    ∀ residue : Fin 162, Odd residue.val →
      ∃ t : ℕ, t ∈ [1, 3] ∧
        ¬ rowThreeOneOneThreeBadResidue
          ((2 * (residue.val % 81 + 81 - t ^ 2 % 81)) % 81) := by
  decide

private theorem rowThree_even_subtractor_selector :
    ∀ residue : Fin 81,
      rowThreeOneOneThreeBadResidue ((2 * residue.val) % 81) →
      ¬ rowThreeOneOneThreeBadResidue ((2 * (residue.val + 81 - 4)) % 81) := by
  decide

private theorem rowThree_not_exception_of_not_bad {n : ℕ}
    (hnotBad : ¬ rowThreeOneOneThreeBadResidue (n % 81)) :
    ¬ IsOneOneThreeException n := by
  intro hexception
  exact hnotBad (rowThree_oneOneThree_exception_bad_residue hexception)

theorem tableTwoRowThree_engine
    (hregular : RegularTernaryKind.oneOneThree.RepresentsNonexceptions) :
    TableTwoRow.rowThree.Engine := by
  intro m _hmpos _hsquarefree hnotParent hbound
  have hbound' : 9 < m := by
    simpa [TableTwoRow.bound] using hbound
  rcases m.even_or_odd with heven | hodd
  · have hparentException : IsOneOneThreeException (2 * m) := by
      by_contra hnotException
      apply hnotParent
      exact tableTwoRowThree_represents_of_two_mul_oneOneThree heven
        (hregular (2 * m) (by
          simpa [RegularTernaryKind.IsException] using hnotException))
    have hparentBad := rowThree_oneOneThree_exception_bad_residue hparentException
    have hparentBad' :
        rowThreeOneOneThreeBadResidue ((2 * (m % 81)) % 81) := by
      simpa [Nat.mul_mod] using hparentBad
    have hnotBad := rowThree_even_subtractor_selector
      ⟨m % 81, Nat.mod_lt _ (by norm_num)⟩ hparentBad'
    have hnotBad' :
        ¬ rowThreeOneOneThreeBadResidue ((2 * (m - 4)) % 81) := by
      rw [Nat.mul_mod, rowThree_sub_mod_eq 81 m 4 (by norm_num) (by omega)]
      simpa [Nat.mod_mod_of_dvd, Nat.mul_mod, Nat.add_mod] using hnotBad
    refine ⟨2, by simp [TableTwoRow.subtractors], ?_, ?_⟩
    · norm_num [TableTwoRow.complement]
      omega
    · have hremEven : Even (m - 4) := by
        obtain ⟨u, hu⟩ := heven
        refine ⟨u - 2, ?_⟩
        omega
      have hrep := tableTwoRowThree_represents_of_two_mul_oneOneThree hremEven
        (hregular (2 * (m - 4)) (by
          simpa [RegularTernaryKind.IsException] using
            rowThree_not_exception_of_not_bad hnotBad'))
      convert hrep using 1
      norm_num [TableTwoRow.complement]
  · have hoddResidue : Odd (m % 162) := by
      apply Nat.odd_iff.mpr
      rw [Nat.mod_mod_of_dvd m (by norm_num : 2 ∣ 162)]
      exact Nat.odd_iff.mp hodd
    obtain ⟨t, ht, hnotBad⟩ := rowThree_odd_subtractor_selector
      ⟨m % 162, Nat.mod_lt _ (by norm_num)⟩ hoddResidue
    have hsub : t ^ 2 < m := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> norm_num <;> omega
    have hnotBad' :
        ¬ rowThreeOneOneThreeBadResidue ((2 * (m - t ^ 2)) % 81) := by
      rw [Nat.mul_mod, rowThree_sub_mod_eq 81 m (t ^ 2) (by norm_num) hsub.le]
      simpa [Nat.mod_mod_of_dvd] using hnotBad
    refine ⟨t, ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> simp [TableTwoRow.subtractors]
    · simpa [TableTwoRow.complement] using hsub
    · have hremEven : Even (m - t ^ 2) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · rw [Nat.even_iff]
          have hm := Nat.mod_add_div m 2
          have hmOdd := Nat.odd_iff.mp hodd
          norm_num
          omega
        · rw [Nat.even_iff]
          have hm := Nat.mod_add_div m 2
          have hmOdd := Nat.odd_iff.mp hodd
          norm_num
          omega
      have hrep := tableTwoRowThree_represents_of_two_mul_oneOneThree hremEven
        (hregular (2 * (m - t ^ 2)) (by
          simpa [RegularTernaryKind.IsException] using
            rowThree_not_exception_of_not_bad hnotBad'))
      convert hrep using 1
      simp [TableTwoRow.complement]

theorem all_tableTwo_engines_of_rowThree_reduced
    (honeOneThreeRegular : RegularTernaryKind.oneOneThree.RepresentsNonexceptions)
    (honeTwoFiveRegular : RegularTernaryKind.oneTwoFive.RepresentsNonexceptions)
    (hrowFourOdd : TableTwoRowFourOddEngine) :
    ∀ row : TableTwoRow, row.Engine :=
  all_tableTwo_engines_of_rowTwo_reduced honeOneThreeRegular honeTwoFiveRegular
    (tableTwoRowThree_engine honeOneThreeRegular) hrowFourOdd

theorem universal_of_critical_and_rowThree_reduced_engines {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Q.PosDef)
    (hcritical : ∀ k ∈ criticalValues, Represents Q k)
    (honeOneThreeRegular : RegularTernaryKind.oneOneThree.RepresentsNonexceptions)
    (hsevenAdicEngine : SevenAdicTableOneEngine)
    (honeTwoFiveRegular : RegularTernaryKind.oneTwoFive.RepresentsNonexceptions)
    (hrowFourOdd : TableTwoRowFourOddEngine) :
    IsUniversal Q := by
  exact universal_of_critical_and_rowTwo_reduced_engines hQ hcritical honeOneThreeRegular
    hsevenAdicEngine honeTwoFiveRegular (tableTwoRowThree_engine honeOneThreeRegular)
    hrowFourOdd

end Submission.Escalator
