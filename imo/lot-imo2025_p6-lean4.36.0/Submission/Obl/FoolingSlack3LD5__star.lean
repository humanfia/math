import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlack3LD5__star.Basic
import Submission.Obl.FoolingSlack3LD5__star.Corner
import Submission.Obl.FoolingSlack3LD5__star.Count
import Submission.Obl.FoolingSlackLD5__flags
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

open Imo2025P6
open Submission.Obl.FoolingSlack3LD5__star
open Submission.Obl.FoolingSlackLD5__flags

/-!
# `Submission.FoolingSlack3LD5.star`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.FoolingSlack3LD5__star`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/FoolingSlack3LD5__star/`
belong to this obligation.
-/
theorem Submission.FoolingSlack3LD5.star : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D ≤ n - 1 → L + D = n - 2 → (∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j)) → (∀ (row' : Fin L → Fin n) (col' : Fin L → Fin n) (row2' : Fin D → Fin n) (col2' : Fin D → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) → (∀ i j : Fin L, i < j → row' i < row' j) → (∀ i j : Fin L, i < j → col' i < col' j) → (∀ i : Fin D, (row2' i, col2' i) ∈ all_black) → (∀ i j : Fin D, i < j → row2' i < row2' j) → (∀ i j : Fin D, i < j → col2' j < col2' i) → (∀ (i : Fin L) (j : Fin D), (row' i, col' i) ≠ (row2' j, col2' j))) → 5 ≤ L → 5 ≤ D → ∀ (u v : ℕ), 1 ≤ u → u ≤ n → 1 ≤ v → v ≤ n → (∀ i : Fin L, ((row i).val < u ↔ (col i).val < v)) → (∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val)) → ∀ S : Finset (Imo2025P6.Point n), (∀ z : Imo2025P6.Point n, z ∈ S ↔ ((∃ i : Fin L, (row i).val < u ∧ z.1.val + 1 = (row i).val ∧ z.2 = col i) ∨ (∃ i : Fin L, (row i).val < u ∧ z.1 = row i ∧ z.2.val + 1 = (col i).val) ∨ (∃ i : Fin L, u ≤ (row i).val ∧ (row i).val + 1 = z.1.val ∧ z.2 = col i) ∨ (∃ i : Fin L, u ≤ (row i).val ∧ z.1 = row i ∧ (col i).val + 1 = z.2.val) ∨ (∃ j : Fin D, (row2 j).val < u ∧ z.1.val + 1 = (row2 j).val ∧ z.2 = col2 j) ∨ (∃ j : Fin D, (row2 j).val < u ∧ z.1 = row2 j ∧ (col2 j).val + 1 = z.2.val) ∨ (∃ j : Fin D, u ≤ (row2 j).val ∧ (row2 j).val + 1 = z.1.val ∧ z.2 = col2 j) ∨ (∃ j : Fin D, u ≤ (row2 j).val ∧ z.1 = row2 j ∧ z.2.val + 1 = (col2 j).val) ∨ (z.1.val + 1 = u ∧ z.2.val + 1 = v))) → (∀ z ∈ S, z ∉ all_black) ∧ 2 * n - 7 ≤ S.card 

:= by
  intro n _ hn2 B hcard hrowB hcolB L D row col row2 col2 hI hIrow hIcol hJ hJrow hJcol
    hLmax hDmax hLDle hLD hdisj hrigid h5L h5D u v hu1 hun hv1 hvn hcutI hcutJ S hS
  classical
  have hn12 : 12 ≤ n := by omega
  -- the two cut thresholds: the `I` cells above the cut, the `J` cells above it
  set k : ℕ := (Finset.univ.filter (fun i : Fin L => (row i).val < u)).card with hkdef
  set m : ℕ := (Finset.univ.filter (fun j : Fin D => (row2 j).val < u)).card with hmdef
  have hk : ∀ i : Fin L, (row i).val < u ↔ i.val < k :=
    Submission.Obl.FoolingSlackLD5__level_seg.filter_lt_eq
      (f := fun i : Fin L => (row i).val) (a := u) (k := k)
      (fun i j h => hIrow i j h) hkdef.symm
  have hm : ∀ j : Fin D, (row2 j).val < u ↔ j.val < m :=
    Submission.Obl.FoolingSlackLD5__level_seg.filter_lt_eq
      (f := fun j : Fin D => (row2 j).val) (a := u) (k := m)
      (fun i j h => hJrow i j h) hmdef.symm
  have hk_le : k ≤ L := by
    have h := Finset.card_le_card
      (Finset.filter_subset (fun i : Fin L => (row i).val < u) Finset.univ)
    simpa [hkdef] using h
  have hm_le : m ≤ D := by
    have h := Finset.card_le_card
      (Finset.filter_subset (fun j : Fin D => (row2 j).val < u) Finset.univ)
    simpa [hmdef] using h
  -- the corner cell
  set corner : Point n := (⟨u - 1, by omega⟩, ⟨v - 1, by omega⟩) with hcorner
  have hcorner_fst : corner.1.val + 1 = u := by simp [hcorner]; omega
  have hcorner_snd : corner.2.val + 1 = v := by simp [hcorner]; omega
  have hcorner_cl : corner.1.val + 1 = u ∧ corner.2.val + 1 = v := ⟨hcorner_fst, hcorner_snd⟩
  -- every cell of the flag part satisfies one of the eight flag clauses
  have hmemF : ∀ z : Point n, z ∈ Flags.flagSet row col row2 col2 k m →
      ((∃ i : Fin L, (row i).val < u ∧ z.1.val + 1 = (row i).val ∧ z.2 = col i) ∨
       (∃ i : Fin L, (row i).val < u ∧ z.1 = row i ∧ z.2.val + 1 = (col i).val) ∨
       (∃ i : Fin L, u ≤ (row i).val ∧ (row i).val + 1 = z.1.val ∧ z.2 = col i) ∨
       (∃ i : Fin L, u ≤ (row i).val ∧ z.1 = row i ∧ (col i).val + 1 = z.2.val) ∨
       (∃ j : Fin D, (row2 j).val < u ∧ z.1.val + 1 = (row2 j).val ∧ z.2 = col2 j) ∨
       (∃ j : Fin D, (row2 j).val < u ∧ z.1 = row2 j ∧ (col2 j).val + 1 = z.2.val) ∨
       (∃ j : Fin D, u ≤ (row2 j).val ∧ (row2 j).val + 1 = z.1.val ∧ z.2 = col2 j) ∨
       (∃ j : Fin D, u ≤ (row2 j).val ∧ z.1 = row2 j ∧ z.2.val + 1 = (col2 j).val)) := by
    intro z hz
    rw [Flags.mem_flagSet] at hz
    rcases hz with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · rw [mem_fam1] at h1
      obtain ⟨i, hik, ha, hb⟩ := h1
      exact Or.inl ⟨i, (hk i).mpr hik, ha, hb⟩
    · rw [mem_fam2] at h2
      obtain ⟨i, hik, ha, hb⟩ := h2
      exact Or.inr (Or.inl ⟨i, (hk i).mpr hik, ha, hb⟩)
    · rw [mem_fam3] at h3
      obtain ⟨i, hik, ha, hb⟩ := h3
      have hi : u ≤ (row i).val := by
        by_contra hcon
        exact absurd ((hk i).mp (not_le.mp hcon)) (by omega)
      exact Or.inr (Or.inr (Or.inl ⟨i, hi, ha, hb⟩))
    · rw [mem_fam4] at h4
      obtain ⟨i, hik, ha, hb⟩ := h4
      have hi : u ≤ (row i).val := by
        by_contra hcon
        exact absurd ((hk i).mp (not_le.mp hcon)) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, ha, hb⟩)))
    · rw [mem_fam5] at h5
      obtain ⟨j, hjm, ha, hb⟩ := h5
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, (hm j).mpr hjm, ha, hb⟩))))
    · rw [mem_fam6] at h6
      obtain ⟨j, hjm, ha, hb⟩ := h6
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, (hm j).mpr hjm, ha, hb⟩)))))
    · rw [mem_fam7] at h7
      obtain ⟨j, hjm, ha, hb⟩ := h7
      have hj : u ≤ (row2 j).val := by
        by_contra hcon
        exact absurd ((hm j).mp (not_le.mp hcon)) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, ha, hb⟩))))))
    · rw [mem_fam8] at h8
      obtain ⟨j, hjm, ha, hb⟩ := h8
      have hj : u ≤ (row2 j).val := by
        by_contra hcon
        exact absurd ((hm j).mp (not_le.mp hcon)) (by omega)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨j, hj, ha, hb⟩)))))))
  -- the corner is not one of the eight flags
  have hcorner_not_cl : ¬ ((∃ i : Fin L, (row i).val < u ∧ corner.1.val + 1 = (row i).val ∧
        corner.2 = col i) ∨
       (∃ i : Fin L, (row i).val < u ∧ corner.1 = row i ∧ corner.2.val + 1 = (col i).val) ∨
       (∃ i : Fin L, u ≤ (row i).val ∧ (row i).val + 1 = corner.1.val ∧ corner.2 = col i) ∨
       (∃ i : Fin L, u ≤ (row i).val ∧ corner.1 = row i ∧ (col i).val + 1 = corner.2.val) ∨
       (∃ j : Fin D, (row2 j).val < u ∧ corner.1.val + 1 = (row2 j).val ∧ corner.2 = col2 j) ∨
       (∃ j : Fin D, (row2 j).val < u ∧ corner.1 = row2 j ∧ (col2 j).val + 1 = corner.2.val) ∨
       (∃ j : Fin D, u ≤ (row2 j).val ∧ (row2 j).val + 1 = corner.1.val ∧ corner.2 = col2 j) ∨
       (∃ j : Fin D, u ≤ (row2 j).val ∧ corner.1 = row2 j ∧ corner.2.val + 1 = (col2 j).val)) := by
    rintro (h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8)
    · obtain ⟨i, hi, h1a, -⟩ := h1; omega
    · obtain ⟨i, hi, h1a, h1b⟩ := h2
      have hcv : (col i).val < v := (hcutI i).mp hi
      omega
    · obtain ⟨i, hi, h1a, -⟩ := h3; omega
    · obtain ⟨i, hi, h1a, -⟩ := h4; omega
    · obtain ⟨j, hj, h1a, -⟩ := h5; omega
    · obtain ⟨j, hj, h1a, h1b⟩ := h6
      have hcv : v ≤ (col2 j).val := (hcutJ j).mp hj
      omega
    · obtain ⟨j, hj, h1a, -⟩ := h7; omega
    · obtain ⟨j, hj, h1a, -⟩ := h8; omega
  have hcorner_notin : corner ∉ Flags.flagSet row col row2 col2 k m :=
    fun h => hcorner_not_cl ((hmemF corner) h)
  constructor
  · -- whiteness: every cell of the star is white
    intro z hzS
    rw [hS z] at hzS
    rcases hzS with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
    · obtain ⟨i, -, ha, hb⟩ := h1
      intro hzB
      have hmemB : (row i, z.2) ∈ B := by rw [hb]; exact hI i
      have hzr : z.1 = row i := col_unique hcolB hzB hmemB
      have := congrArg Fin.val hzr
      omega
    · obtain ⟨i, -, ha, hb⟩ := h2
      intro hzB
      have hmemB : (z.1, col i) ∈ B := by rw [ha]; exact hI i
      have hzc : z.2 = col i := row_unique hrowB hzB hmemB
      have := congrArg Fin.val hzc
      omega
    · obtain ⟨i, -, ha, hb⟩ := h3
      intro hzB
      have hmemB : (row i, z.2) ∈ B := by rw [hb]; exact hI i
      have hzr : z.1 = row i := col_unique hcolB hzB hmemB
      have := congrArg Fin.val hzr
      omega
    · obtain ⟨i, -, ha, hb⟩ := h4
      intro hzB
      have hmemB : (z.1, col i) ∈ B := by rw [ha]; exact hI i
      have hzc : z.2 = col i := row_unique hrowB hzB hmemB
      have := congrArg Fin.val hzc
      omega
    · obtain ⟨j, -, ha, hb⟩ := h5
      intro hzB
      have hmemB : (row2 j, z.2) ∈ B := by rw [hb]; exact hJ j
      have hzr : z.1 = row2 j := col_unique hcolB hzB hmemB
      have := congrArg Fin.val hzr
      omega
    · obtain ⟨j, -, ha, hb⟩ := h6
      intro hzB
      have hmemB : (z.1, col2 j) ∈ B := by rw [ha]; exact hJ j
      have hzc : z.2 = col2 j := row_unique hrowB hzB hmemB
      have := congrArg Fin.val hzc
      omega
    · obtain ⟨j, -, ha, hb⟩ := h7
      intro hzB
      have hmemB : (row2 j, z.2) ∈ B := by rw [hb]; exact hJ j
      have hzr : z.1 = row2 j := col_unique hcolB hzB hmemB
      have := congrArg Fin.val hzr
      omega
    · obtain ⟨j, -, ha, hb⟩ := h8
      intro hzB
      have hmemB : (z.1, col2 j) ∈ B := by rw [ha]; exact hJ j
      have hzc : z.2 = col2 j := row_unique hrowB hzB hmemB
      have := congrArg Fin.val hzc
      omega
    · obtain ⟨h9a, h9b⟩ := h9
      exact corner_not_mem hrowB hcolB hI hIrow hIcol hJ hJrow hJcol hLmax hDmax hdisj hu1
        hcutI hcutJ h9a h9b
  · -- the count
    have hflagSub : Flags.flagSet row col row2 col2 k m ⊆ S := by
      intro z hzF
      rw [hS z]
      exact Flags.or_weaken_last (hmemF z hzF)
    have hcornerS : corner ∈ S := by
      rw [hS corner]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hcorner_cl)))))))
    have hsub : insert corner (Flags.flagSet row col row2 col2 k m) ⊆ S :=
      Finset.insert_subset_iff.mpr ⟨hcornerS, hflagSub⟩
    have hcardle : (Flags.flagSet row col row2 col2 k m).card + 1 ≤ S.card := by
      have h := Finset.card_le_card hsub
      rwa [Finset.card_insert_of_notMem hcorner_notin] at h
    have hcnt := Flags.flags_card_ge (B := B) hrowB hcolB hI hJ hdisj hIrow hIcol hJrow hJcol
      hk hm hk_le hm_le hu1 hv1 hcutI hcutJ hLD hn2
    omega
