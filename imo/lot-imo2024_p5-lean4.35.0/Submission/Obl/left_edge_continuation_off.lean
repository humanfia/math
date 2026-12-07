import Mathlib
import ChallengeDeps
import Submission.Obl.no_two_attempts

set_option linter.unusedVariables false

/-!
# `Submission.left_edge_continuation_off`

For every `u` with `2 ≤ u ≤ 2021` there is a path `Q₂(u)`: the staircase up to `(u,u)`,
then left along row `u` to column `0`, then down column `0` to the last row, all of whose
cells are monster-free whenever the monster of row `1` is in column `0`, `(u,u+1)` is a
monster, the staircase cells `(r,r)`, `(r,r+1)` for `1 ≤ r ≤ u-1` are monster-free and
`(u,u)` is monster-free.

Helper declarations are in `namespace Submission.Obl.left_edge_continuation_off`.
-/

namespace Submission.Obl.left_edge_continuation_off

open Imo2024P5

/-! ### Cells by row and column -/

/-- The cell in row `r` and column `c`, written as in the frozen statement. -/
def C (r c : ℕ) : Cell 2022 := (Fin.ofNat 2024 r, Fin.ofNat 2023 c)

@[simp] lemma C_fst (r c : ℕ) : (C r c).1 = Fin.ofNat 2024 r := rfl

@[simp] lemma C_snd (r c : ℕ) : (C r c).2 = Fin.ofNat 2023 c := rfl

lemma C_fst_val {r : ℕ} (h : r < 2024) (c : ℕ) : ((C r c).1).val = r := by
  simp [C, Fin.ofNat, Nat.mod_eq_of_lt h]

lemma C_snd_val {r c : ℕ} (h : c < 2023) : ((C r c).2).val = c := by
  simp [C, Fin.ofNat, Nat.mod_eq_of_lt h]

/-- Adjacency of cells given by rows and columns. -/
lemma adjacent_C {r r' c c' : ℕ} (hr : r < 2024) (hr' : r' < 2024) (hc : c < 2023)
    (hc' : c' < 2023) (h : Nat.dist r r' + Nat.dist c c' = 1) : Adjacent (C r c) (C r' c') := by
  simp only [Adjacent, C_fst_val hr, C_fst_val hr', C_snd_val hc, C_snd_val hc']
  exact h

/-- Two cells in the same row whose columns differ by one (rightward) are adjacent. -/
lemma adjacent_C_row_right {r c c' : ℕ} (hr : r < 2024) (hc : c < 2023) (hc' : c' < 2023)
    (h : c + 1 = c') : Adjacent (C r c) (C r c') := by
  refine adjacent_C hr hr hc hc' ?_
  simp only [Nat.dist, Nat.sub_self, Nat.zero_add]
  omega

/-- Two cells in the same row whose columns differ by one (leftward) are adjacent. -/
lemma adjacent_C_row_left {r c c' : ℕ} (hr : r < 2024) (hc : c < 2023) (hc' : c' < 2023)
    (h : c' + 1 = c) : Adjacent (C r c) (C r c') := by
  refine adjacent_C hr hr hc hc' ?_
  simp only [Nat.dist, Nat.sub_self, Nat.zero_add]
  omega

/-- Two cells in the same column whose rows differ by one (downward) are adjacent. -/
lemma adjacent_C_col_down {r r' c : ℕ} (hr : r < 2024) (hr' : r' < 2024) (hc : c < 2023)
    (h : r + 1 = r') : Adjacent (C r c) (C r' c) := by
  refine adjacent_C hr hr' hc hc ?_
  simp only [Nat.dist, Nat.sub_self, Nat.zero_add]
  omega

/-! ### The path `Q₂(u)` -/

/-- The `i`-th cell of the path `Q₂(u)`: the staircase up to `(u,u)`, then left along
row `u` to column `0`, then down column `0` to the last row. -/
def pathCell (u : ℕ) (i : Fin (2 * u + 2024)) : Cell 2022 :=
  if i.val ≤ 2 * u then
    if i.val % 2 = 0 then C (i.val / 2) (i.val / 2)
    else C (i.val / 2) (i.val / 2 + 1)
  else if i.val ≤ 3 * u then
    C u (3 * u - i.val)
  else
    C (i.val - 2 * u) 0

lemma pathCell_stair_even (u i : ℕ) (hi : i ≤ 2 * u) (he : i % 2 = 0)
    (hlt : i < 2 * u + 2024) :
    pathCell u ⟨i, hlt⟩ = C (i / 2) (i / 2) := by
  unfold pathCell
  rw [ite_eq_left hi, ite_eq_left he]

lemma pathCell_stair_odd (u i : ℕ) (hi : i ≤ 2 * u) (he : i % 2 ≠ 0)
    (hlt : i < 2 * u + 2024) :
    pathCell u ⟨i, hlt⟩ = C (i / 2) (i / 2 + 1) := by
  unfold pathCell
  rw [ite_eq_left hi, ite_eq_right he]

lemma pathCell_left (u i : ℕ) (h1 : ¬ i ≤ 2 * u) (h2 : i ≤ 3 * u)
    (hlt : i < 2 * u + 2024) :
    pathCell u ⟨i, hlt⟩ = C u (3 * u - i) := by
  unfold pathCell
  rw [ite_eq_right h1, ite_eq_left h2]

lemma pathCell_down (u i : ℕ) (h1 : ¬ i ≤ 2 * u) (h2 : ¬ i ≤ 3 * u)
    (hlt : i < 2 * u + 2024) :
    pathCell u ⟨i, hlt⟩ = C (i - 2 * u) 0 := by
  unfold pathCell
  rw [ite_eq_right h1, ite_eq_right h2]

lemma pathCells_ne_nil (u : ℕ) : List.ofFn (pathCell u) ≠ [] := by
  intro h
  rw [List.ofFn_eq_nil_iff] at h
  omega

lemma pathCells_head (u : ℕ) (h : List.ofFn (pathCell u) ≠ []) :
    ((List.ofFn (pathCell u)).head h).1 = 0 := by
  rw [List.head_ofFn]
  have h0 : (0 : ℕ) ≤ 2 * u := by omega
  have h0' : (0 : ℕ) % 2 = 0 := by omega
  have h0'' : (0 : ℕ) < 2 * u + 2024 := by omega
  rw [pathCell_stair_even u 0 h0 h0' h0'']
  simp [C, Fin.ofNat]

lemma pathCells_last (u : ℕ) (hu : u ≤ 2022) (h : List.ofFn (pathCell u) ≠ []) :
    ((List.ofFn (pathCell u)).getLast h).1 = Fin.last 2023 := by
  rw [List.getLast_ofFn]
  have hlt : (2 * u + 2024 - 1) < 2 * u + 2024 := by omega
  have hge : ¬ (2 * u + 2024 - 1) ≤ 3 * u := by omega
  have hge' : ¬ (2 * u + 2024 - 1) ≤ 2 * u := by omega
  rw [pathCell_down u (2 * u + 2024 - 1) hge' hge hlt]
  have hrow : 2 * u + 2024 - 1 - 2 * u = 2023 := by omega
  rw [hrow]
  apply Fin.ext
  simp [C, Fin.ofNat, Nat.mod_eq_of_lt (by norm_num : (2023 : ℕ) < 2024)]

lemma pathCells_chain (u : ℕ) (h2u : 2 ≤ u) (hu : u ≤ 2021) :
    (List.ofFn (pathCell u)).IsChain Adjacent := by
  rw [List.isChain_ofFn]
  intro i hi
  by_cases hA : i + 1 ≤ 2 * u
  · -- both cells in the staircase
    have hiA : i ≤ 2 * u := by omega
    have hi' : i < 2 * u + 2024 := by omega
    by_cases he : i % 2 = 0
    · have hodd : (i + 1) % 2 ≠ 0 := by omega
      rw [pathCell_stair_even u i hiA he hi', pathCell_stair_odd u (i + 1) hA hodd hi]
      have hdiv : (i + 1) / 2 = i / 2 := by omega
      rw [hdiv]
      exact adjacent_C_row_right (by omega) (by omega) (by omega) (by omega)
    · have heven : (i + 1) % 2 = 0 := by omega
      rw [pathCell_stair_odd u i hiA he hi', pathCell_stair_even u (i + 1) hA heven hi]
      have hdiv : (i + 1) / 2 = i / 2 + 1 := by omega
      rw [hdiv]
      exact adjacent_C_col_down (by omega) (by omega) (by omega) (by omega)
  · by_cases hB : i ≤ 2 * u
    · -- `i = 2u`: from `(u,u)` to `(u,u-1)`
      have he : i % 2 = 0 := by omega
      have hlt : (i + 1) ≤ 3 * u := by omega
      rw [pathCell_stair_even u i hB he (by omega), pathCell_left u (i + 1) (by omega) hlt hi]
      have hcol : 3 * u - (i + 1) = u - 1 := by omega
      have hrow : i / 2 = u := by omega
      rw [hcol, hrow]
      exact adjacent_C_row_left (by omega) (by omega) (by omega) (by omega)
    · by_cases hC : i + 1 ≤ 3 * u
      · -- both cells in the leftward part of row `u`
        have hi1 : i < 2 * u + 2024 := by omega
        rw [pathCell_left u i hB (by omega) hi1, pathCell_left u (i + 1) (by omega) hC hi]
        exact adjacent_C_row_left (by omega) (by omega) (by omega) (by omega)
      · by_cases hD : i ≤ 3 * u
        · -- `i = 3u`: from `(u,0)` to `(u+1,0)`
          rw [pathCell_left u i hB (by omega) (by omega), pathCell_down u (i + 1) (by omega) hC hi]
          have hcol : 3 * u - i = 0 := by omega
          have hrow : i + 1 - 2 * u = u + 1 := by omega
          rw [hcol, hrow]
          exact adjacent_C_col_down (by omega) (by omega) (by omega) (by omega)
        · -- both cells in column `0`
          rw [pathCell_down u i (by omega) (by omega) (by omega),
            pathCell_down u (i + 1) (by omega) hC hi]
          exact adjacent_C_col_down (by omega) (by omega) (by omega) (by omega)

/-- The path `Q₂(u)` for `2 ≤ u ≤ 2021`. -/
def qPath (u : ℕ) (h2u : 2 ≤ u) (hu : u ≤ 2021) : Path 2022 where
  cells := List.ofFn (pathCell u)
  nonempty := pathCells_ne_nil u
  head_first_row := pathCells_head u _
  last_last_row := pathCells_last u (by omega) _
  valid_move_seq := pathCells_chain u h2u hu

lemma mem_qPath_cells (u : ℕ) (h2u : 2 ≤ u) (hu : u ≤ 2021) (x : Cell 2022) :
    x ∈ (qPath u h2u hu).cells ↔ ∃ i : Fin (2 * u + 2024), pathCell u i = x := by
  simp only [qPath]
  exact List.mem_ofFn

/-! ### Monster cells: at most one per row and one per column -/

lemma mem_monsterCells_iff {m : MonsterData 2022} {c : Cell 2022} :
    c ∈ m.monsterCells ↔ ∃ (r : InteriorRow 2022), (r : Fin 2024) = c.1 ∧ m r = c.2 :=
  Submission.Obl.no_two_attempts.mem_monsterCells_iff

/-- Two monster cells in the same row have the same column. -/
lemma monster_row_unique {m : MonsterData 2022} {x y : Cell 2022}
    (hx : x ∈ m.monsterCells) (hy : y ∈ m.monsterCells) (h : x.1 = y.1) : x.2 = y.2 := by
  obtain ⟨rx, hx1, hx2⟩ := mem_monsterCells_iff.mp hx
  obtain ⟨ry, hy1, hy2⟩ := mem_monsterCells_iff.mp hy
  have hr : rx = ry := Subtype.ext (Fin.ext (by rw [hx1, hy1, h]))
  subst hr
  exact hx2.symm.trans hy2

/-- Two monster cells in the same column have the same row. -/
lemma monster_col_unique {m : MonsterData 2022} {x y : Cell 2022}
    (hx : x ∈ m.monsterCells) (hy : y ∈ m.monsterCells) (h : x.2 = y.2) : x.1 = y.1 := by
  obtain ⟨rx, hx1, hx2⟩ := mem_monsterCells_iff.mp hx
  obtain ⟨ry, hy1, hy2⟩ := mem_monsterCells_iff.mp hy
  have hm : m rx = m ry := by rw [hx2, hy2, h]
  have hr : rx = ry := m.injective hm
  rw [← hx1, ← hy1, hr]

/-- A cell whose row already carries a monster in a different column is not a monster. -/
lemma not_mem_of_fst_eq_of_snd_ne {m : MonsterData 2022} {x y : Cell 2022}
    (hy : y ∈ m.monsterCells) (hrow : x.1 = y.1) (hcol : x.2 ≠ y.2) : x ∉ m.monsterCells :=
  fun hx => hcol (monster_row_unique hx hy hrow)

/-- A cell whose column already carries a monster in a different row is not a monster. -/
lemma not_mem_of_snd_eq_of_fst_ne {m : MonsterData 2022} {x y : Cell 2022}
    (hy : y ∈ m.monsterCells) (hcol : x.2 = y.2) (hrow : x.1 ≠ y.1) : x ∉ m.monsterCells :=
  fun hx => hrow (monster_col_unique hx hy hcol)

/-- A cell in row `0` is never a monster. -/
lemma not_mem_of_row_zero {m : MonsterData 2022} {c : Fin 2023} :
    (((0 : Fin 2024), c) : Cell 2022) ∉ m.monsterCells := by
  intro h
  obtain ⟨r, hr1, _⟩ := mem_monsterCells_iff.mp h
  have h1 : 1 ≤ ((r : Fin 2024)).val := by
    have h := r.2
    simp only [Set.mem_Icc, Fin.le_def, Fin.val_one] at h
    exact h.1
  have h2 : ((r : Fin 2024)).val = 0 := by
    rw [hr1]
    rfl
  omega

end Submission.Obl.left_edge_continuation_off

open Submission.Obl.left_edge_continuation_off Imo2024P5 in
theorem Submission.left_edge_continuation_off : ∀ (u : ℕ), 2 ≤ u → u ≤ 2021 → ∃ q : Imo2024P5.Path 2022, ∀ m : Imo2024P5.MonsterData 2022, (((1 : Fin 2024), (0 : Fin 2023)) : Imo2024P5.Cell 2022) ∈ Imo2024P5.MonsterData.monsterCells m → (((Fin.ofNat 2024 u), (Fin.ofNat 2023 (u + 1))) : Imo2024P5.Cell 2022) ∈ Imo2024P5.MonsterData.monsterCells m → (∀ r : ℕ, 1 ≤ r → r ≤ u - 1 → (((Fin.ofNat 2024 r), (Fin.ofNat 2023 r)) : Imo2024P5.Cell 2022) ∉ Imo2024P5.MonsterData.monsterCells m ∧ (((Fin.ofNat 2024 r), (Fin.ofNat 2023 (r + 1))) : Imo2024P5.Cell 2022) ∉ Imo2024P5.MonsterData.monsterCells m) → (((Fin.ofNat 2024 u), (Fin.ofNat 2023 u)) : Imo2024P5.Cell 2022) ∉ Imo2024P5.MonsterData.monsterCells m → ∀ x : Imo2024P5.Cell 2022, x ∈ q.cells → x ∉ Imo2024P5.MonsterData.monsterCells m := by
  intro u hu2 hu2021
  refine ⟨qPath u hu2 hu2021, ?_⟩
  intro m h1 h2 h3 h4 x hx
  rw [mem_qPath_cells u hu2 hu2021 x] at hx
  obtain ⟨i, hi⟩ := hx
  rw [← hi]
  change pathCell u ⟨i.val, i.isLt⟩ ∉ m.monsterCells
  by_cases hA : i.val ≤ 2 * u
  · by_cases he : i.val % 2 = 0
    · -- an even staircase cell `(r,r)`
      rw [pathCell_stair_even u i.val hA he i.isLt]
      by_cases hz : i.val / 2 = 0
      · rw [hz]
        exact not_mem_of_row_zero
      · by_cases hu' : i.val / 2 = u
        · rw [hu']
          exact h4
        · exact (h3 (i.val / 2) (by omega) (by omega)).1
    · -- an odd staircase cell `(r,r+1)`
      rw [pathCell_stair_odd u i.val hA he i.isLt]
      by_cases hz : i.val / 2 = 0
      · rw [hz]
        exact not_mem_of_row_zero
      · exact (h3 (i.val / 2) (by omega) (by omega)).2
  · by_cases hB : i.val ≤ 3 * u
    · -- a cell `(u,j)` of row `u` with `j ≤ u-1`, whose monster is at `(u,u+1)`
      rw [pathCell_left u i.val hA hB i.isLt]
      refine not_mem_of_fst_eq_of_snd_ne (y := C u (u + 1)) h2 rfl ?_
      intro hc
      have hv : ((C u (3 * u - i.val)).2).val = ((C u (u + 1)).2).val := congrArg Fin.val hc
      rw [C_snd_val (by omega), C_snd_val (by omega)] at hv
      omega
    · -- a cell `(r,0)` of column `0` with `r ≥ u+1 ≥ 3`, whose monster is at `(1,0)`
      rw [pathCell_down u i.val hA hB i.isLt]
      refine not_mem_of_snd_eq_of_fst_ne
        (y := (((1 : Fin 2024), (0 : Fin 2023)) : Cell 2022)) h1 ?_ ?_
      · simp [C, Fin.ofNat]
      · intro hc
        have hv : ((C (i.val - 2 * u) 0).1).val = (((1 : Fin 2024))).val := congrArg Fin.val hc
        rw [C_fst_val (by omega)] at hv
        simp at hv
        omega
