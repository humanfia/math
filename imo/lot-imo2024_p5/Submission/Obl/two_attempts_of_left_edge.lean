import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.two_attempts_of_left_edge`

If the monster of row 1 is known to be in column 0, two attempts suffice:
the first attempt follows the staircase `(0,0),(0,1),(1,1),(1,2),...`; wherever it
dies, the row and column information learnt gives an explicit monster-free path
for the second attempt.

All helper declarations live in `namespace Submission.Obl.two_attempts_of_left_edge`.
-/

namespace Submission.Obl.two_attempts_of_left_edge

abbrev C : Type := Imo2024P5.Cell 2022

def stairCell (i : ℕ) : C :=
  if h : i < 4044 then
    ((⟨i / 2, by omega⟩ : Fin 2024), (⟨i / 2 + i % 2, by omega⟩ : Fin 2023))
  else if i = 4044 then
    ((2022 : Fin 2024), (2022 : Fin 2023))
  else
    ((2023 : Fin 2024), (2022 : Fin 2023))

def stairCells : List C := (List.range 4046).map stairCell

lemma length_stairCells : stairCells.length = 4046 := by
  simp [stairCells]

lemma stairCells_getElem {i : ℕ} (h : i < stairCells.length) : stairCells[i] = stairCell i := by
  simp [stairCells, List.getElem_map, List.getElem_range]

lemma stairCell_of_lt {i : ℕ} (h : i < 4044) :
    stairCell i = ((⟨i / 2, by omega⟩ : Fin 2024), (⟨i / 2 + i % 2, by omega⟩ : Fin 2023)) := by
  simp [stairCell, h]

lemma stairCell_4044 : stairCell 4044 = ((2022 : Fin 2024), (2022 : Fin 2023)) := by
  simp [stairCell]

lemma stairCell_4045 : stairCell 4045 = ((2023 : Fin 2024), (2022 : Fin 2023)) := by
  simp [stairCell]

lemma stairCell_two_mul {u : ℕ} (hu : 2 * u < 4044) :
    stairCell (2 * u) = ((⟨u, by omega⟩ : Fin 2024), (⟨u, by omega⟩ : Fin 2023)) := by
  rw [stairCell_of_lt hu]
  have hdiv : 2 * u / 2 = u := by omega
  have hmod : 2 * u % 2 = 0 := by omega
  apply Prod.ext
  · apply Fin.ext; simpa using hdiv
  · apply Fin.ext; simp only [Fin.val_mk]; omega

lemma stairCell_two_mul_succ {u : ℕ} (hu : 2 * u + 1 < 4044) :
    stairCell (2 * u + 1) = ((⟨u, by omega⟩ : Fin 2024), (⟨u + 1, by omega⟩ : Fin 2023)) := by
  rw [stairCell_of_lt hu]
  have hdiv : (2 * u + 1) / 2 = u := by omega
  have hmod : (2 * u + 1) % 2 = 1 := by omega
  apply Prod.ext
  · apply Fin.ext; simpa using hdiv
  · apply Fin.ext; simp only [Fin.val_mk]; omega

lemma adjacent_mk {r1 c1 r2 c2 : ℕ} (h1 : r1 < 2024) (h2 : c1 < 2023)
    (h3 : r2 < 2024) (h4 : c2 < 2023)
    (hh : Nat.dist r1 r2 + Nat.dist c1 c2 = 1) :
    Imo2024P5.Adjacent ((⟨r1, h1⟩ : Fin 2024), (⟨c1, h2⟩ : Fin 2023))
      ((⟨r2, h3⟩ : Fin 2024), (⟨c2, h4⟩ : Fin 2023)) := by
  simpa [Imo2024P5.Adjacent] using hh


lemma stairCell_adj (i : ℕ) (h : i + 1 < 4046) :
    Imo2024P5.Adjacent (stairCell i) (stairCell (i + 1)) := by
  by_cases h1 : i < 4044
  · by_cases h2 : i % 2 = 0
    · by_cases h3 : i + 1 < 4044
      · rw [stairCell_of_lt h1, stairCell_of_lt h3]
        apply adjacent_mk
        unfold Nat.dist
        omega
      · have hi : i = 4043 := by omega
        subst hi
        rw [stairCell_of_lt (by norm_num : 4043 < 4044), stairCell_4044]
        apply adjacent_mk
        norm_num [Nat.dist]
    · by_cases h3 : i + 1 < 4044
      · rw [stairCell_of_lt h1, stairCell_of_lt h3]
        apply adjacent_mk
        unfold Nat.dist
        omega
      · have hi : i = 4043 := by omega
        subst hi
        rw [stairCell_of_lt (by norm_num : 4043 < 4044), stairCell_4044]
        apply adjacent_mk
        norm_num [Nat.dist]
  · have hi : i = 4044 ∨ i = 4045 := by omega
    rcases hi with rfl | rfl
    · rw [stairCell_4044, stairCell_4045]
      apply adjacent_mk
      norm_num [Nat.dist]
    · omega

lemma stairCells_chain : stairCells.IsChain Imo2024P5.Adjacent := by
  rw [List.isChain_iff_getElem]
  intro i hi
  rw [length_stairCells] at hi
  have h1 : i < stairCells.length := by rw [length_stairCells]; omega
  have h2 : i + 1 < stairCells.length := by rw [length_stairCells]; omega
  rw [stairCells_getElem h1, stairCells_getElem h2]
  exact stairCell_adj i (by omega)

end Submission.Obl.two_attempts_of_left_edge

namespace Submission.Obl.two_attempts_of_left_edge

def stairPath : Imo2024P5.Path 2022 where
  cells := stairCells
  nonempty := by simp [stairCells]
  head_first_row := by
    simp [stairCells, List.head_map, List.head_range, stairCell]
  last_last_row := by
    simp [stairCells, List.getLast_map, List.getLast_range, stairCell]
  valid_move_seq := stairCells_chain

end Submission.Obl.two_attempts_of_left_edge

namespace Submission.Obl.two_attempts_of_left_edge

def stairPrefix (p : ℕ) : List C := List.ofFn (fun j : Fin p => stairCell j.val)

def rowLeftCells (u : Fin 2024) : List C :=
  List.ofFn (fun j : Fin u.val =>
    (u, (⟨u.val - 1 - j.val, by have := j.isLt; have := u.isLt; omega⟩ : Fin 2023)))

def col0Cells (u : Fin 2024) : List C :=
  List.ofFn (fun j : Fin (2023 - u.val) =>
    ((⟨u.val + 1 + j.val, by have := j.isLt; have := u.isLt; omega⟩ : Fin 2024), (0 : Fin 2023)))

def finishCells (u : Fin 2024) (p : ℕ) : List C :=
  stairPrefix p ++ rowLeftCells u ++ col0Cells u

lemma stairPrefix_length (p : ℕ) : (stairPrefix p).length = p := by
  simp [stairPrefix]

lemma stairPrefix_ne_nil {p : ℕ} (hp : 0 < p) : stairPrefix p ≠ [] := by
  rw [← List.length_pos_iff, stairPrefix_length]
  exact hp

lemma stairPrefix_chain {p : ℕ} (hp : p ≤ 4046) : (stairPrefix p).IsChain Imo2024P5.Adjacent := by
  rw [List.isChain_iff_getElem]
  intro i hi
  rw [stairPrefix_length] at hi
  simp only [stairPrefix, List.getElem_ofFn]
  exact stairCell_adj i (by omega)

lemma stairPrefix_head {p : ℕ} (hp : 0 < p) :
    (stairPrefix p).head (stairPrefix_ne_nil hp) = stairCell 0 := by
  simp [stairPrefix, List.head_ofFn]

lemma stairPrefix_getLast {p : ℕ} (hp : 0 < p) :
    (stairPrefix p).getLast (stairPrefix_ne_nil hp) = stairCell (p - 1) := by
  simp [stairPrefix, List.getLast_ofFn]

lemma stairPrefix_getLast? {p : ℕ} (hp : 0 < p) :
    (stairPrefix p).getLast? = some (stairCell (p - 1)) := by
  rw [List.getLast?_eq_getElem?]
  simp only [stairPrefix, List.length_ofFn]
  rw [List.getElem?_ofFn]
  have h : p - 1 < p := by omega
  simp [h]

end Submission.Obl.two_attempts_of_left_edge

namespace Submission.Obl.two_attempts_of_left_edge

lemma rowLeft_length (u : Fin 2024) : (rowLeftCells u).length = u.val := by
  simp [rowLeftCells]

lemma rowLeft_ne_nil {u : Fin 2024} (hu : 0 < u.val) : rowLeftCells u ≠ [] := by
  rw [← List.length_pos_iff, rowLeft_length]
  exact hu

lemma rowLeft_head {u : Fin 2024} (hu : 0 < u.val) :
    (rowLeftCells u).head (rowLeft_ne_nil hu) = (u, (⟨u.val - 1, by have := u.isLt; omega⟩ : Fin 2023)) := by
  simp [rowLeftCells, List.head_ofFn]

lemma rowLeft_getLast {u : Fin 2024} (hu : 0 < u.val) :
    (rowLeftCells u).getLast (rowLeft_ne_nil hu) = (u, (0 : Fin 2023)) := by
  simp [rowLeftCells, List.getLast_ofFn]

lemma rowLeft_head? {u : Fin 2024} (hu : 0 < u.val) :
    (rowLeftCells u).head? = some (u, (⟨u.val - 1, by have := u.isLt; omega⟩ : Fin 2023)) := by
  rw [List.head?_eq_getElem?]
  simp only [rowLeftCells]
  rw [List.getElem?_ofFn]
  simp [hu]

lemma rowLeft_getLast? {u : Fin 2024} (hu : 0 < u.val) :
    (rowLeftCells u).getLast? = some (u, (0 : Fin 2023)) := by
  rw [List.getLast?_eq_getElem?, rowLeft_length]
  simp only [rowLeftCells]
  rw [List.getElem?_ofFn]
  have h : u.val - 1 < u.val := by omega
  simp [h]

lemma rowLeft_chain (u : Fin 2024) : (rowLeftCells u).IsChain Imo2024P5.Adjacent := by
  rw [List.isChain_iff_getElem]
  intro i hi
  rw [rowLeft_length] at hi
  simp only [rowLeftCells, List.getElem_ofFn]
  apply adjacent_mk
  unfold Nat.dist
  omega

lemma col0_length (u : Fin 2024) : (col0Cells u).length = 2023 - u.val := by
  simp [col0Cells]

lemma col0_ne_nil {u : Fin 2024} (hu : 0 < 2023 - u.val) : col0Cells u ≠ [] := by
  rw [← List.length_pos_iff, col0_length]
  exact hu

lemma col0_head {u : Fin 2024} (hu : 0 < 2023 - u.val) :
    (col0Cells u).head (col0_ne_nil hu) = ((⟨u.val + 1, by have := u.isLt; omega⟩ : Fin 2024), (0 : Fin 2023)) := by
  simp [col0Cells, List.head_ofFn]

lemma col0_getLast {u : Fin 2024} (hu : 0 < 2023 - u.val) :
    (col0Cells u).getLast (col0_ne_nil hu) = ((⟨2023, by norm_num⟩ : Fin 2024), (0 : Fin 2023)) := by
  simp only [col0Cells, List.getLast_ofFn]
  apply Prod.ext
  · apply Fin.ext
    set n := u.val with hn
    simp only [Fin.val_mk]
    omega
  · rfl

lemma col0_head? {u : Fin 2024} (hu : 0 < 2023 - u.val) :
    (col0Cells u).head? = some ((⟨u.val + 1, by have := u.isLt; omega⟩ : Fin 2024), (0 : Fin 2023)) := by
  rw [List.head?_eq_getElem?]
  simp only [col0Cells]
  rw [List.getElem?_ofFn]
  simp [hu]

lemma col0_getLast? {u : Fin 2024} (hu : 0 < 2023 - u.val) :
    (col0Cells u).getLast? = some ((⟨2023, by norm_num⟩ : Fin 2024), (0 : Fin 2023)) := by
  rw [List.getLast?_eq_getElem?, col0_length]
  simp only [col0Cells]
  rw [List.getElem?_ofFn]
  have h : 2023 - u.val - 1 < 2023 - u.val := by omega
  rw [dif_pos h]
  apply congrArg some
  apply Prod.ext
  · apply Fin.ext
    set n := u.val with hn
    simp only [Fin.val_mk]
    omega
  · rfl

lemma col0_chain (u : Fin 2024) : (col0Cells u).IsChain Imo2024P5.Adjacent := by
  rw [List.isChain_iff_getElem]
  intro i hi
  rw [col0_length] at hi
  simp only [col0Cells, List.getElem_ofFn]
  apply adjacent_mk
  unfold Nat.dist
  omega

end Submission.Obl.two_attempts_of_left_edge

namespace Submission.Obl.two_attempts_of_left_edge

lemma stairPath_cells : stairPath.cells = stairCells := by
  simp only [stairPath]

lemma stairPath_cells_length : stairPath.cells.length = 4046 := by
  simp only [stairPath, length_stairCells]

lemma stairPath_cells_getElem {i : ℕ} (hi : i < stairPath.cells.length) :
    List.get stairPath.cells ⟨i, hi⟩ = stairCell i := by
  have hi' : i < stairCells.length := by
    rw [stairPath_cells_length] at hi
    rw [length_stairCells]
    exact hi
  have h : List.get stairCells ⟨i, hi'⟩ = stairCell i := stairCells_getElem hi'
  simpa only [stairPath] using h

lemma stairCell_zero : stairCell 0 = ((0 : Fin 2024), (0 : Fin 2023)) := by
  simp [stairCell]

lemma finishCells_ne_nil {u : Fin 2024} {p : ℕ} (hp : 0 < p) : finishCells u p ≠ [] := by
  rw [finishCells]
  intro h
  have h1 : stairPrefix p = [] := List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1 |>.1
  exact stairPrefix_ne_nil hp h1

lemma finishCells_head {u : Fin 2024} {p : ℕ} (hp : 0 < p) (hne : finishCells u p ≠ []) :
    (finishCells u p).head hne = stairCell 0 := by
  simp only [finishCells] at hne ⊢
  rw [List.head_append]
  have hAB : stairPrefix p ++ rowLeftCells u ≠ [] := by
    intro h
    exact stairPrefix_ne_nil hp (List.append_eq_nil_iff.mp h).1
  have hA : stairPrefix p ≠ [] := stairPrefix_ne_nil hp
  simp [hAB, hA, stairPrefix_head hp]

lemma finishCells_getLast {u : Fin 2024} {p : ℕ} (hcol : 0 < 2023 - u.val) (hne : finishCells u p ≠ []) :
    (finishCells u p).getLast hne = ((⟨2023, by norm_num⟩ : Fin 2024), (0 : Fin 2023)) := by
  simp only [finishCells] at hne ⊢
  rw [List.getLast_append]
  have hC : col0Cells u ≠ [] := col0_ne_nil hcol
  simp [hC, col0_getLast hcol]

end Submission.Obl.two_attempts_of_left_edge

namespace Submission.Obl.two_attempts_of_left_edge

lemma finishCells_chain_diag (u : Fin 2024) (hu2 : 2 ≤ u.val) (hu22 : u.val ≤ 2022) :
    (finishCells u (2 * u.val - 1)).IsChain Imo2024P5.Adjacent := by
  simp only [finishCells]
  rw [List.isChain_append]
  refine ⟨?_, col0_chain u, ?_⟩
  · rw [List.isChain_append]
    refine ⟨stairPrefix_chain (by omega), rowLeft_chain u, ?_⟩
    intro x hx y hy
    rw [stairPrefix_getLast? (by omega)] at hx
    rw [rowLeft_head? (by omega)] at hy
    simp only [Option.mem_some_iff] at hx hy
    subst hx
    subst hy
    have hcell : stairCell (2 * u.val - 1 - 1) =
        ((⟨u.val - 1, by omega⟩ : Fin 2024), (⟨u.val - 1, by omega⟩ : Fin 2023)) := by
      have he : 2 * u.val - 1 - 1 = 2 * (u.val - 1) := by omega
      rw [he, stairCell_two_mul (by omega)]
    rw [hcell]
    apply adjacent_mk
    unfold Nat.dist
    omega
  · intro x hx y hy
    rw [List.getLast?_append] at hx
    rw [rowLeft_getLast? (by omega)] at hx
    rw [col0_head? (by omega)] at hy
    simp only [Option.or, Option.mem_some_iff] at hx hy
    subst hx
    subst hy
    apply adjacent_mk
    unfold Nat.dist
    omega

lemma finishCells_chain_off (u : Fin 2024) (hu2 : 2 ≤ u.val) (hu21 : u.val ≤ 2021) :
    (finishCells u (2 * u.val + 1)).IsChain Imo2024P5.Adjacent := by
  simp only [finishCells]
  rw [List.isChain_append]
  refine ⟨?_, col0_chain u, ?_⟩
  · rw [List.isChain_append]
    refine ⟨stairPrefix_chain (by omega), rowLeft_chain u, ?_⟩
    intro x hx y hy
    rw [stairPrefix_getLast? (by omega)] at hx
    rw [rowLeft_head? (by omega)] at hy
    simp only [Option.mem_some_iff] at hx hy
    subst hx
    subst hy
    have hcell : stairCell (2 * u.val + 1 - 1) =
        ((⟨u.val, by omega⟩ : Fin 2024), (⟨u.val, by omega⟩ : Fin 2023)) := by
      have he : 2 * u.val + 1 - 1 = 2 * u.val := by omega
      rw [he, stairCell_two_mul (by omega)]
    rw [hcell]
    apply adjacent_mk
    unfold Nat.dist
    omega
  · intro x hx y hy
    rw [List.getLast?_append] at hx
    rw [rowLeft_getLast? (by omega)] at hx
    rw [col0_head? (by omega)] at hy
    simp only [Option.or, Option.mem_some_iff] at hx hy
    subst hx
    subst hy
    apply adjacent_mk
    unfold Nat.dist
    omega

end Submission.Obl.two_attempts_of_left_edge

namespace Submission.Obl.two_attempts_of_left_edge

def finishDiagPath (u : Fin 2024) (hu2 : 2 ≤ u.val) (hu22 : u.val ≤ 2022) :
    Imo2024P5.Path 2022 where
  cells := finishCells u (2 * u.val - 1)
  nonempty := finishCells_ne_nil (by omega)
  head_first_row := by
    rw [finishCells_head (u := u) (p := 2 * u.val - 1) (by omega) (finishCells_ne_nil (by omega))]
    rw [stairCell_zero]
  last_last_row := by
    rw [finishCells_getLast (u := u) (p := 2 * u.val - 1) (by omega) (finishCells_ne_nil (by omega))]
    rfl
  valid_move_seq := finishCells_chain_diag u hu2 hu22

def finishOffPath (u : Fin 2024) (hu2 : 2 ≤ u.val) (hu21 : u.val ≤ 2021) :
    Imo2024P5.Path 2022 where
  cells := finishCells u (2 * u.val + 1)
  nonempty := finishCells_ne_nil (by omega)
  head_first_row := by
    rw [finishCells_head (u := u) (p := 2 * u.val + 1) (by omega) (finishCells_ne_nil (by omega))]
    rw [stairCell_zero]
  last_last_row := by
    rw [finishCells_getLast (u := u) (p := 2 * u.val + 1) (by omega) (finishCells_ne_nil (by omega))]
    rfl
  valid_move_seq := finishCells_chain_off u hu2 hu21

end Submission.Obl.two_attempts_of_left_edge

namespace Submission.Obl.two_attempts_of_left_edge

noncomputable def secondAttempt (o : Option C) : Imo2024P5.Path 2022 :=
  match o with
  | none => stairPath
  | some y =>
    if h : 2 ≤ y.1.val ∧ y.1.val ≤ 2022 ∧ y.2.val = y.1.val then
      finishDiagPath y.1 h.1 h.2.1
    else if h : 2 ≤ y.1.val ∧ y.1.val ≤ 2021 ∧ y.2.val = y.1.val + 1 then
      finishOffPath y.1 h.1 h.2.1
    else stairPath

noncomputable def strategy : Imo2024P5.Strategy 2022 :=
  fun {k} obs =>
    match k with
    | 0 => stairPath
    | 1 => secondAttempt (obs 0)
    | _ => stairPath

lemma play_zero (m : Imo2024P5.MonsterData 2022) :
    Imo2024P5.Strategy.play strategy m 0 = Fin.elim0 :=
  Imo2024P5.Strategy.play.eq_1 strategy m

lemma play_one_zero (m : Imo2024P5.MonsterData 2022) :
    Imo2024P5.Strategy.play strategy m 1 0 = stairPath.firstMonster m := by
  show Imo2024P5.Strategy.play strategy m (Nat.succ 0) (0 : Fin 1) = _
  rw [Imo2024P5.Strategy.play.eq_2]
  have h : (0 : Fin 1) = Fin.last 0 := rfl
  rw [h, Fin.snoc_last]
  rw [play_zero]
  rfl

lemma play_two_zero (m : Imo2024P5.MonsterData 2022) :
    Imo2024P5.Strategy.play strategy m 2 0 = stairPath.firstMonster m := by
  show Imo2024P5.Strategy.play strategy m (Nat.succ (Nat.succ 0)) (0 : Fin 2) = _
  rw [Imo2024P5.Strategy.play.eq_2]
  have h : (0 : Fin 2) = Fin.castSucc (0 : Fin 1) := rfl
  rw [h, Fin.snoc_castSucc]
  exact play_one_zero m

lemma play_two_one (m : Imo2024P5.MonsterData 2022) :
    Imo2024P5.Strategy.play strategy m 2 1 =
      (secondAttempt (stairPath.firstMonster m)).firstMonster m := by
  show Imo2024P5.Strategy.play strategy m (Nat.succ (Nat.succ 0)) (1 : Fin 2) = _
  rw [Imo2024P5.Strategy.play.eq_2]
  have h : (1 : Fin 2) = Fin.last 1 := rfl
  rw [h, Fin.snoc_last]
  show (secondAttempt ((Imo2024P5.Strategy.play strategy m 1) (0 : Fin 1))).firstMonster m = _
  rw [play_one_zero]

end Submission.Obl.two_attempts_of_left_edge

namespace Submission.Obl.two_attempts_of_left_edge

lemma firstMonster_eq_none_of_forall_not_mem {p : Imo2024P5.Path 2022}
    {m : Imo2024P5.MonsterData 2022} (h : ∀ x ∈ p.cells, x ∉ m.monsterCells) :
    p.firstMonster m = none := by
  classical
  rw [Imo2024P5.Path.firstMonster]
  rw [List.find?_eq_none]
  intro x hx
  have hx' := h x hx
  simpa using hx'

lemma firstMonster_some_spec {p : Imo2024P5.Path 2022}
    {m : Imo2024P5.MonsterData 2022} {y : Imo2024P5.Cell 2022}
    (h : p.firstMonster m = some y) :
    y ∈ m.monsterCells ∧ ∃ (i : ℕ), ∃ (hi : i < p.cells.length), p.cells[i]'hi = y ∧
      ∀ (j : ℕ) (hj : j < i), p.cells[j]'(by omega) ∉ m.monsterCells := by
  classical
  rw [Imo2024P5.Path.firstMonster] at h
  obtain ⟨hpred, i, hi, hiy, hbefore⟩ := List.find?_eq_some_iff_getElem.mp h
  refine ⟨?_, i, hi, hiy, ?_⟩
  · simpa using hpred
  · intro j hj
    have h' := hbefore j hj
    simpa using h'

lemma stairFirstMonster_spec {m : Imo2024P5.MonsterData 2022} {y : C}
    (h : stairPath.firstMonster m = some y) :
    y ∈ m.monsterCells ∧ ∃ (i : ℕ), i < 4046 ∧ stairCell i = y ∧
      ∀ j < i, stairCell j ∉ m.monsterCells := by
  obtain ⟨hy, i, hi, hiy, hbefore⟩ := firstMonster_some_spec h
  have hylen : i < 4046 := by
    rw [stairPath_cells_length] at hi
    exact hi
  have hcell : stairCell i = y := by
    rw [← stairPath_cells_getElem hi]
    exact hiy
  refine ⟨hy, i, hylen, hcell, ?_⟩
  intro j hj hmem
  apply hbefore j hj
  have h4 : List.get stairPath.cells ⟨j, by omega⟩ = stairCell j := stairPath_cells_getElem _
  rwa [← h4] at hmem

lemma interior_bounds (x : Imo2024P5.InteriorRow 2022) :
    1 ≤ (x : Fin 2024).val ∧ (x : Fin 2024).val ≤ 2022 := by
  have h := x.2
  simp only [Imo2024P5.InteriorRow, Set.mem_Icc] at h
  constructor
  · exact Fin.le_def.mp h.1
  · exact Fin.le_def.mp h.2

lemma exists_row1_monster {m : Imo2024P5.MonsterData 2022}
    (hmem : ((1 : Fin 2024), (0 : Fin 2023)) ∈ Imo2024P5.MonsterData.monsterCells m) :
    ∃ x0 : Imo2024P5.InteriorRow 2022, (x0 : Fin 2024) = 1 ∧ m x0 = 0 := by
  rw [Imo2024P5.MonsterData.monsterCells, Set.mem_range] at hmem
  obtain ⟨x0, hx0⟩ := hmem
  rw [Prod.mk.injEq] at hx0
  exact ⟨x0, hx0.1, hx0.2⟩

lemma row1_monster {m : Imo2024P5.MonsterData 2022}
    (hmem : ((1 : Fin 2024), (0 : Fin 2023)) ∈ Imo2024P5.MonsterData.monsterCells m) :
    ∀ x : Imo2024P5.InteriorRow 2022, (x : Fin 2024) = 1 → m x = 0 := by
  obtain ⟨x0, hrow, hcol⟩ := exists_row1_monster hmem
  intro x hx
  have hx_eq : x = x0 := Subtype.ext (Fin.ext (by rw [hx, hrow]))
  rw [hx_eq, hcol]

lemma col0_monster {m : Imo2024P5.MonsterData 2022}
    (hmem : ((1 : Fin 2024), (0 : Fin 2023)) ∈ Imo2024P5.MonsterData.monsterCells m) :
    ∀ x : Imo2024P5.InteriorRow 2022, m x = 0 → (x : Fin 2024) = 1 := by
  obtain ⟨x0, hrow, hcol⟩ := exists_row1_monster hmem
  intro x hx
  have hx_eq : x = x0 := m.injective (by rw [hx, hcol])
  rw [hx_eq, hrow]

lemma row1_free {m : Imo2024P5.MonsterData 2022}
    (hmem : ((1 : Fin 2024), (0 : Fin 2023)) ∈ Imo2024P5.MonsterData.monsterCells m) :
    ∀ c : Fin 2023, c ≠ 0 → ((1 : Fin 2024), c) ∉ Imo2024P5.MonsterData.monsterCells m := by
  intro c hc hmem'
  rw [Imo2024P5.MonsterData.monsterCells, Set.mem_range] at hmem'
  obtain ⟨x, hx⟩ := hmem'
  rw [Prod.mk.injEq] at hx
  have h0 : m x = 0 := row1_monster hmem x hx.1
  rw [h0] at hx
  exact hc hx.2.symm

lemma col0_free {m : Imo2024P5.MonsterData 2022}
    (hmem : ((1 : Fin 2024), (0 : Fin 2023)) ∈ Imo2024P5.MonsterData.monsterCells m) :
    ∀ r : Fin 2024, r ≠ 1 → (r, (0 : Fin 2023)) ∉ Imo2024P5.MonsterData.monsterCells m := by
  intro r hr hmem'
  rw [Imo2024P5.MonsterData.monsterCells, Set.mem_range] at hmem'
  obtain ⟨x, hx⟩ := hmem'
  rw [Prod.mk.injEq] at hx
  have h1 : (x : Fin 2024) = 1 := col0_monster hmem x hx.2
  rw [hx.1] at h1
  exact hr h1

end Submission.Obl.two_attempts_of_left_edge

namespace Submission.Obl.two_attempts_of_left_edge

lemma finishCells_free {m : Imo2024P5.MonsterData 2022}
    (hmem : ((1 : Fin 2024), (0 : Fin 2023)) ∈ Imo2024P5.MonsterData.monsterCells m)
    {u : Fin 2024} (hu2 : 2 ≤ u.val) (hu22 : u.val ≤ 2022)
    {c : Fin 2023} (hcgt : u.val ≤ c.val)
    {x : Imo2024P5.InteriorRow 2022} (hxrow : (x : Fin 2024) = u) (hxcol : m x = c)
    {p i : ℕ} (hp : p ≤ i) (hieq : i < 4046)
    (hbefore : ∀ j < i, stairCell j ∉ Imo2024P5.MonsterData.monsterCells m) :
    ∀ z ∈ finishCells u p, z ∉ Imo2024P5.MonsterData.monsterCells m := by
  intro z hz hzmem
  have hz' : z ∈ stairPrefix p ++ rowLeftCells u ++ col0Cells u := by
    simpa [finishCells] using hz
  rw [List.mem_append, List.mem_append] at hz'
  rcases hz' with (hzA | hzB) | hzC
  · rw [stairPrefix, List.mem_ofFn] at hzA
    obtain ⟨j, hj⟩ := hzA
    have hjlt : j.val < i := by
      have := j.isLt
      omega
    exact hbefore j.val hjlt (by rwa [← hj] at hzmem)
  · rw [rowLeftCells, List.mem_ofFn] at hzB
    obtain ⟨j, hj⟩ := hzB
    rw [Imo2024P5.MonsterData.monsterCells, Set.mem_range] at hzmem
    obtain ⟨x', hx'⟩ := hzmem
    rw [Prod.mk.injEq] at hx'
    have hz1 : z.1 = u := by rw [← hj]
    have hz2val : z.2.val = u.val - 1 - j.val := by rw [← hj]
    have hx'u : (x' : Fin 2024) = u := by rw [hx'.1, hz1]
    have hx'x : x' = x := Subtype.ext (Fin.ext (by rw [hx'u, hxrow]))
    have hzc : z.2 = c := by rw [← hx'.2, hx'x, hxcol]
    have hcval : z.2.val = c.val := by rw [hzc]
    omega
  · rw [col0Cells, List.mem_ofFn] at hzC
    obtain ⟨j, hj⟩ := hzC
    rw [Imo2024P5.MonsterData.monsterCells, Set.mem_range] at hzmem
    obtain ⟨x', hx'⟩ := hzmem
    rw [Prod.mk.injEq] at hx'
    have hz1val : z.1.val = u.val + 1 + j.val := by rw [← hj]
    have hz2 : z.2 = (0 : Fin 2023) := by rw [← hj]
    have h0 : m x' = 0 := by rw [hx'.2, hz2]
    have hx'1 : (x' : Fin 2024) = 1 := col0_monster hmem x' h0
    have hx'val : (x' : Fin 2024).val = 1 := by rw [hx'1]; simp
    have hz1v : z.1.val = 1 := by rw [← hx'.1]; exact hx'val
    omega

end Submission.Obl.two_attempts_of_left_edge

namespace Submission.Obl.two_attempts_of_left_edge

lemma classify_stair_mem {m : Imo2024P5.MonsterData 2022}
    (hmem : ((1 : Fin 2024), (0 : Fin 2023)) ∈ Imo2024P5.MonsterData.monsterCells m)
    {y : C} {i : ℕ} (hi : i < 4046)
    (hiy : stairCell i = y) (hy : y ∈ Imo2024P5.MonsterData.monsterCells m) :
    (∃ (u : Fin 2024) (c : Fin 2023), y = (u, c) ∧ 2 ≤ u.val ∧ u.val ≤ 2022 ∧
        c.val = u.val ∧ i = 2 * u.val)
    ∨ (∃ (u : Fin 2024) (c : Fin 2023), y = (u, c) ∧ 2 ≤ u.val ∧ u.val ≤ 2021 ∧
        c.val = u.val + 1 ∧ i = 2 * u.val + 1) := by
  have hycell : y = stairCell i := hiy.symm
  rw [Imo2024P5.MonsterData.monsterCells, Set.mem_range] at hy
  obtain ⟨x, hx⟩ := hy
  rw [Prod.mk.injEq] at hx
  have hxb := interior_bounds x
  by_cases h4044 : i < 4044
  · have hsc := stairCell_of_lt h4044
    have hy1 : y.1 = (⟨i / 2, by omega⟩ : Fin 2024) := by
      have h : y = ((⟨i / 2, by omega⟩ : Fin 2024), (⟨i / 2 + i % 2, by omega⟩ : Fin 2023)) := by
        rw [hycell, hsc]
      rw [h]
    have hy2 : y.2 = (⟨i / 2 + i % 2, by omega⟩ : Fin 2023) := by
      have h : y = ((⟨i / 2, by omega⟩ : Fin 2024), (⟨i / 2 + i % 2, by omega⟩ : Fin 2023)) := by
        rw [hycell, hsc]
      rw [h]
    have hxval : (x : Fin 2024).val = i / 2 := by rw [hx.1, hy1]
    have hxcolval : (m x).val = i / 2 + i % 2 := by rw [hx.2, hy2]
    have hupper : i / 2 ≤ 2022 := by omega
    have hupper21 : i / 2 ≤ 2021 := by omega
    have hlower : 2 ≤ i / 2 := by
      by_contra hlt
      have h1 : i / 2 = 1 := by omega
      have hxrow : (x : Fin 2024) = 1 := by
        apply Fin.ext
        rw [hxval]
        exact h1
      have hzero : m x = 0 := row1_monster hmem x hxrow
      have hz : (m x).val = 0 := by rw [hzero]; simp
      omega
    by_cases hpar : i % 2 = 0
    · have hieq : i = 2 * (i / 2) := by omega
      refine Or.inl ⟨⟨i / 2, by omega⟩, ⟨i / 2, by omega⟩, ?_, hlower, hupper, ?_, ?_⟩
      · apply Prod.ext
        · exact hy1
        · apply Fin.ext
          rw [hy2]
          simp only [Fin.val_mk]
          omega
      · rfl
      · exact hieq
    · have hmod1 : i % 2 = 1 := by omega
      have hieq : i = 2 * (i / 2) + 1 := by omega
      refine Or.inr ⟨⟨i / 2, by omega⟩, ⟨i / 2 + 1, by omega⟩, ?_, hlower, hupper21, ?_, ?_⟩
      · apply Prod.ext
        · exact hy1
        · apply Fin.ext
          rw [hy2]
          simp only [Fin.val_mk]
          omega
      · rfl
      · exact hieq
  · have hi2 : i = 4044 ∨ i = 4045 := by omega
    rcases hi2 with h4044' | h4044'
    · subst h4044'
      have hy : y = ((⟨2022, by norm_num⟩ : Fin 2024), (⟨2022, by norm_num⟩ : Fin 2023)) := by
        rw [hycell, stairCell_4044]
        rfl
      refine Or.inl ⟨⟨2022, by norm_num⟩, ⟨2022, by norm_num⟩, hy, by norm_num, by norm_num, rfl, by norm_num⟩
    · subst h4044'
      have hy1 : y.1 = (⟨2023, by norm_num⟩ : Fin 2024) := by
        have h : y = ((2023 : Fin 2024), (2022 : Fin 2023)) := by rw [hycell, stairCell_4045]
        rw [h]
        rfl
      have hxval : (x : Fin 2024).val = 2023 := by rw [hx.1, hy1]
      omega

end Submission.Obl.two_attempts_of_left_edge

open Submission.Obl.two_attempts_of_left_edge in
theorem Submission.two_attempts_of_left_edge :
    ∃ s : Imo2024P5.Strategy 2022, ∀ m : Imo2024P5.MonsterData 2022,
      ((1 : Fin 2024), (0 : Fin 2023)) ∈ Imo2024P5.MonsterData.monsterCells m →
      Imo2024P5.Strategy.WinsIn s m 2 := by
  classical
  refine ⟨strategy, ?_⟩
  intro m hmem
  rw [Imo2024P5.Strategy.WinsIn]
  rcases hfm : stairPath.firstMonster m with _ | y
  · refine ⟨(0 : Fin 2), ?_⟩
    rw [play_two_zero]
    exact hfm
  · obtain ⟨hy_mem, i, hylen, hiy', hbefore'⟩ := stairFirstMonster_spec hfm
    have hy_mem' := hy_mem
    rw [Imo2024P5.MonsterData.monsterCells, Set.mem_range] at hy_mem'
    obtain ⟨x, hx⟩ := hy_mem'
    rw [Prod.mk.injEq] at hx
    rcases classify_stair_mem hmem hylen hiy' hy_mem with
      ⟨u, c, hyc, hu2, hu22, hcval, hieq⟩ | ⟨u, c, hyc, hu2, hu21, hcval, hieq⟩
    · have hxrow : (x : Fin 2024) = u := by rw [hx.1, hyc]
      have hxcol : m x = c := by rw [hx.2, hyc]
      have hsa : secondAttempt (some y) = finishDiagPath u hu2 hu22 := by
        rw [hyc]
        simp only [secondAttempt]
        have hcond : 2 ≤ u.val ∧ u.val ≤ 2022 ∧ c.val = u.val := ⟨hu2, hu22, hcval⟩
        rw [dif_pos hcond]
      have hfree : (finishDiagPath u hu2 hu22).firstMonster m = none := by
        apply firstMonster_eq_none_of_forall_not_mem
        intro z hz
        have hz' : z ∈ finishCells u (2 * u.val - 1) := by
          simpa [finishDiagPath] using hz
        exact finishCells_free hmem hu2 hu22 (by omega) hxrow hxcol (by omega) hylen hbefore' z hz'
      refine ⟨(1 : Fin 2), ?_⟩
      rw [play_two_one, hfm, hsa]
      exact hfree
    · have hxrow : (x : Fin 2024) = u := by rw [hx.1, hyc]
      have hxcol : m x = c := by rw [hx.2, hyc]
      have hsa : secondAttempt (some y) = finishOffPath u hu2 hu21 := by
        rw [hyc]
        simp only [secondAttempt]
        have hneq : ¬ ((2 ≤ u.val ∧ u.val ≤ 2022 ∧ c.val = u.val)) := by
          intro h
          omega
        rw [dif_neg hneq]
        have hcond : 2 ≤ u.val ∧ u.val ≤ 2021 ∧ c.val = u.val + 1 := ⟨hu2, hu21, hcval⟩
        rw [dif_pos hcond]
      have hfree : (finishOffPath u hu2 hu21).firstMonster m = none := by
        apply firstMonster_eq_none_of_forall_not_mem
        intro z hz
        have hz' : z ∈ finishCells u (2 * u.val + 1) := by
          simpa [finishOffPath] using hz
        exact finishCells_free hmem hu2 (by omega) (by omega) hxrow hxcol (by omega) hylen hbefore' z hz'
      refine ⟨(1 : Fin 2), ?_⟩
      rw [play_two_one, hfm, hsa]
      exact hfree
