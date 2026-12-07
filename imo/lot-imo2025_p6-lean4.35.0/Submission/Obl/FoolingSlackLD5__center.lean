import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackLD5__center.Basic
import Submission.Obl.FoolingSlackLD5__center.Levels
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackLD5.center`

The centre cell `z₀ = (u-1, v-1)` of the quadrant structure is white, is not one of the inward
flags, and every inward flag `z` has a black cell in the closed bounding box of `z` and `z₀`
(namely the flag's distinguishing black cell).

The bookkeeping is in `Basic.lean` and the level-function machinery (cross inequalities, row and
column parts) in `Levels.lean`.
-/

open Finset
open Submission.Obl.FoolingSlackLD5__center

theorem Submission.FoolingSlackLD5.center : ∀ (n : ℕ), 9 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n → (∀ x : Imo2025P6.Point n, x ∈ all_black → (∃ i : Fin L, (row i, col i) = x) ∨ (∃ i : Fin D, (row2 i, col2 i) = x)) → 5 ≤ L ∧ 5 ≤ D → ∀ (k m u v : ℕ), u = k + m ∧ v = k + (D - m) ∧ 1 ≤ u ∧ u ≤ n ∧ 1 ≤ v ∧ v ≤ n ∧ (∀ i : Fin L, (i.val < k ↔ (row i).val + (col i).val < D + 2 * i.val)) ∧ (∀ j : Fin D, (j.val < m ↔ (row2 j).val + D - 1 < (col2 j).val + 2 * j.val)) ∧ (∀ i : Fin L, (i.val < k ↔ (row i).val < u ∧ (col i).val < v)) ∧ (∀ j : Fin D, (j.val < m ↔ (row2 j).val < u ∧ v ≤ (col2 j).val)) → ∀ S : Finset (Imo2025P6.Point n), (∀ z : Imo2025P6.Point n, z ∈ S ↔ ((∃ i : Fin L, i.val < k ∧ z.1.val + 1 = (row i).val ∧ z.2 = col i) ∨ (∃ i : Fin L, i.val < k ∧ z.1 = row i ∧ z.2.val + 1 = (col i).val) ∨ (∃ i : Fin L, k ≤ i.val ∧ (row i).val + 1 = z.1.val ∧ z.2 = col i) ∨ (∃ i : Fin L, k ≤ i.val ∧ z.1 = row i ∧ (col i).val + 1 = z.2.val) ∨ (∃ j : Fin D, j.val < m ∧ z.1.val + 1 = (row2 j).val ∧ z.2 = col2 j) ∨ (∃ j : Fin D, j.val < m ∧ z.1 = row2 j ∧ (col2 j).val + 1 = z.2.val) ∨ (∃ j : Fin D, m ≤ j.val ∧ (row2 j).val + 1 = z.1.val ∧ z.2 = col2 j) ∨ (∃ j : Fin D, m ≤ j.val ∧ z.1 = row2 j ∧ z.2.val + 1 = (col2 j).val))) → ∀ z0 : Imo2025P6.Point n, z0.1.val + 1 = u → z0.2.val + 1 = v → z0 ∉ all_black ∧ z0 ∉ S ∧ (∀ z ∈ S, ∃ b ∈ all_black, min z.1.val z0.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z0.1.val ∧ min z.2.val z0.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z0.2.val) := by
  intro n hn all_black hcard hrow hcol L D row col row2 col2
    hI hIrow hIcol hJ hJrow hJcol hmaxL hmaxD hLD hcover h5
    k m u v hdata S hS z0 hz0u hz0v
  obtain ⟨hu, hv, h1u, hun, h1v, hvn, hidxI, hidxJ, hQI, hQJ⟩ := hdata
  have Ssetup : ChainSetup n all_black L D row col row2 col2 :=
    ⟨hcard, hrow, hcol, hI, hIrow, hIcol, hJ, hJrow, hJcol, hLD, hcover⟩
  have Lv : LevelData Ssetup k m u v :=
    ⟨hu, hv, h1u, hun, h1v, hvn, hidxI, hidxJ, hQI, hQJ⟩
  have hkL : k ≤ L := ChainSetup.k_le_L Ssetup Lv
  have hmD : m ≤ D := ChainSetup.m_le_D Ssetup Lv hkL h5.2 hmaxD
  have hRI := ChainSetup.row_part_I Ssetup Lv hmD
  have hRJ := ChainSetup.row_part_J Ssetup Lv hkL
  have hCI := ChainSetup.col_part_I Ssetup Lv hmD
  have hCJ := ChainSetup.col_part_J Ssetup Lv hkL
  -- arithmetic facts about the truncated subtractions appearing in the hypotheses
  have hdm : D - m + m = D := Nat.sub_add_cancel hmD
  have hd1 : D - 1 + 1 = D := Nat.sub_add_cancel (by omega)
  have hu1 : u - 1 + 1 = u := Nat.sub_add_cancel h1u
  have hv1 : v - 1 + 1 = v := Nat.sub_add_cancel h1v
  have hd1' : D - 1 + 1 = D := hd1
  have hz0u' : z0.1.val = u - 1 := Nat.eq_sub_of_add_eq hz0u
  have hz0v' : z0.2.val = v - 1 := Nat.eq_sub_of_add_eq hz0v
  -- ## 1. the centre cell is white
  have hwhite : z0 ∉ all_black := by
    intro hmem
    rcases hcover z0 hmem with ⟨i, hi⟩ | ⟨j, hj⟩
    · -- an I-cell at the centre
      have ha : (row i).val = u - 1 := by
        have h1 : (row i).val = z0.1.val := by
          simpa using congrArg (fun p : Imo2025P6.Point n => p.1.val) hi
        omega
      have hp : (col i).val = v - 1 := by
        have h1 : (col i).val = z0.2.val := by
          simpa using congrArg (fun p : Imo2025P6.Point n => p.2.val) hi
        omega
      have hik : i.val < k := (hQI i).mpr ⟨by omega, by omega⟩
      have hd := (hidxI i).mp hik
      omega
    · -- a J-cell at the centre
      have hb : (row2 j).val = u - 1 := by
        have h1 : (row2 j).val = z0.1.val := by
          simpa using congrArg (fun p : Imo2025P6.Point n => p.1.val) hj
        omega
      have hq : (col2 j).val = v - 1 := by
        have h1 : (col2 j).val = z0.2.val := by
          simpa using congrArg (fun p : Imo2025P6.Point n => p.2.val) hj
        omega
      have hjm : ¬ (j.val < m) := by
        intro hlt
        have := ((hQJ j).mp hlt).2
        omega
      have hmj : m ≤ j.val := not_lt.mp hjm
      have hd : ¬ ((row2 j).val + D - 1 < (col2 j).val + 2 * j.val) := (hidxJ j).not.mp hjm
      rw [Nat.add_sub_assoc (by omega : 1 ≤ D)] at hd
      omega
  -- ## 2. the centre cell is not a flag
  have hfresh : z0 ∉ S := by
    intro hmem
    have hflag := (hS z0).mp hmem
    rcases hflag with ⟨i, hik, h1, h2⟩ | ⟨i, hik, h1, h2⟩ | ⟨i, hik, h1, h2⟩ | ⟨i, hik, h1, h2⟩
      | ⟨j, hjm, h1, h2⟩ | ⟨j, hjm, h1, h2⟩ | ⟨j, hjm, h1, h2⟩ | ⟨j, hjm, h1, h2⟩
    · -- (a_i - 1, p_i) is the centre: a_i = u, but i < k gives a_i < u
      have ha : (row i).val = u := by omega
      have := (hRI i).mp hik
      omega
    · -- (a_i, p_i - 1) is the centre: p_i = v, but i < k gives p_i < v
      have hp : (col i).val = v := by omega
      have := (hCI i).mp hik
      omega
    · -- (a_i + 1, p_i) is the centre: a_i = u - 2, but i >= k gives a_i >= u
      have ha : (row i).val = u - 2 := by omega
      have := (hRI i).not.mp (not_lt.mpr hik)
      omega
    · -- (a_i, p_i + 1) is the centre: p_i = v - 2, but i >= k gives p_i >= v
      have hp : (col i).val = v - 2 := by omega
      have := (hCI i).not.mp (not_lt.mpr hik)
      omega
    · -- (b_j - 1, q_j) is the centre: b_j = u, but j < m gives b_j < u
      have hb : (row2 j).val = u := by omega
      have := (hRJ j).mp hjm
      omega
    · -- (b_j, q_j + 1) is the centre: q_j = v - 2, but j < m gives q_j >= v
      have hq : (col2 j).val = v - 2 := by omega
      have := (hCJ j).mp hjm
      omega
    · -- (b_j + 1, q_j) is the centre: b_j = u - 2, but j >= m gives b_j >= u
      have hb : (row2 j).val = u - 2 := by omega
      have := (hRJ j).not.mp (not_lt.mpr hjm)
      omega
    · -- (b_j, q_j - 1) is the centre: q_j = v, but j >= m gives q_j < v
      have hq : (col2 j).val = v := by omega
      have := (hCJ j).not.mp (not_lt.mpr hjm)
      omega
  -- ## 3. every flag is separated from the centre by its distinguishing black cell
  have hsep : ∀ z ∈ S, ∃ b ∈ all_black, min z.1.val z0.1.val ≤ b.1.val ∧
      b.1.val ≤ max z.1.val z0.1.val ∧
      min z.2.val z0.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z0.2.val := by
    intro z hz
    have hflag := (hS z).mp hz
    rcases hflag with ⟨i, hik, h1, h2⟩ | ⟨i, hik, h1, h2⟩ | ⟨i, hik, h1, h2⟩ | ⟨i, hik, h1, h2⟩
      | ⟨j, hjm, h1, h2⟩ | ⟨j, hjm, h1, h2⟩ | ⟨j, hjm, h1, h2⟩ | ⟨j, hjm, h1, h2⟩
    · -- NW, above: witness (a_i, p_i)
      have ha := (hRI i).mp hik
      have hp := (hCI i).mp hik
      have h2v : z.2.val = (col i).val := congrArg Fin.val h2
      refine ⟨(row i, col i), hI i, ?_, ?_, ?_, ?_⟩ <;> simp only [Prod.fst, Prod.snd] <;> omega
    · -- NW, left: witness (a_i, p_i)
      have hp := (hCI i).mp hik
      have h1v : z.1.val = (row i).val := congrArg Fin.val h1
      refine ⟨(row i, col i), hI i, ?_, ?_, ?_, ?_⟩ <;> simp only [Prod.fst, Prod.snd] <;> omega
    · -- SE, below: witness (a_i, p_i)
      have ha := (hRI i).not.mp (not_lt.mpr hik)
      have h2v : z.2.val = (col i).val := congrArg Fin.val h2
      refine ⟨(row i, col i), hI i, ?_, ?_, ?_, ?_⟩ <;> simp only [Prod.fst, Prod.snd] <;> omega
    · -- SE, right: witness (a_i, p_i)
      have hp := (hCI i).not.mp (not_lt.mpr hik)
      have h1v : z.1.val = (row i).val := congrArg Fin.val h1
      refine ⟨(row i, col i), hI i, ?_, ?_, ?_, ?_⟩ <;> simp only [Prod.fst, Prod.snd] <;> omega
    · -- NE, above: witness (b_j, q_j)
      have hb := (hRJ j).mp hjm
      have h2v : z.2.val = (col2 j).val := congrArg Fin.val h2
      refine ⟨(row2 j, col2 j), hJ j, ?_, ?_, ?_, ?_⟩ <;> simp only [Prod.fst, Prod.snd] <;> omega
    · -- NE, right: witness (b_j, q_j)
      have hq := (hCJ j).mp hjm
      have h1v : z.1.val = (row2 j).val := congrArg Fin.val h1
      refine ⟨(row2 j, col2 j), hJ j, ?_, ?_, ?_, ?_⟩ <;> simp only [Prod.fst, Prod.snd] <;> omega
    · -- SW, below: witness (b_j, q_j)
      have hb := (hRJ j).not.mp (not_lt.mpr hjm)
      have h2v : z.2.val = (col2 j).val := congrArg Fin.val h2
      refine ⟨(row2 j, col2 j), hJ j, ?_, ?_, ?_, ?_⟩ <;> simp only [Prod.fst, Prod.snd] <;> omega
    · -- SW, left: witness (b_j, q_j)
      have hq := (hCJ j).not.mp (not_lt.mpr hjm)
      have h1v : z.1.val = (row2 j).val := congrArg Fin.val h1
      refine ⟨(row2 j, col2 j), hJ j, ?_, ?_, ?_, ?_⟩ <;> simp only [Prod.fst, Prod.snd] <;> omega
  exact ⟨hwhite, hfresh, hsep⟩

