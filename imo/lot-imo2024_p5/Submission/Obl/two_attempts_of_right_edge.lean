import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.two_attempts_of_right_edge`

If the monster in row `1` is known to be in the last column `N = 2022`, then two
attempts suffice to reach the last row, whatever the rest of the placement.

The first attempt is the "staircase"

`(0,N), (0,N-1), (1,N-1), (1,N-2), …, (N-1,1), (N-1,0), (N,0), (N+1,0)`,

which cannot meet a monster in rows `0` and `1` (row `0` is empty and the only monster
of row `1` is at column `N`, while the staircase only visits columns `N-1` and `N-2`
there).  If it dies at a cell `(u, N-u)` or `(u, N-u-1)` of row `u ≥ 2`, the observed
cell is a monster, so row `u` has no other monster and column `N` has no monster
below row `1`; following the staircase up to the cell just before the death and then
walking right along row `u` and down column `N` reaches the last row.
-/

namespace Submission.Obl.two_attempts_of_right_edge

open Imo2024P5

variable {N : ℕ}

/-! ### The staircase path -/

/-- The `i`-th cell of the staircase
`(0,N),(0,N-1),(1,N-1),(1,N-2),…,(N-1,1),(N-1,0),(N,0),(N+1,0)` of a board with
`N` columns, for `i < 2*N+2`. -/
def stairCell (N : ℕ) (i : ℕ) (hi : i < 2 * N + 2) : Cell N :=
  (⟨i / 2 + (i - 2 * N), by omega⟩, ⟨N - i / 2 - i % 2, by omega⟩)

lemma stairCell_fst (N i : ℕ) (hi : i < 2 * N + 2) :
    (stairCell N i hi).1.val = i / 2 + (i - 2 * N) := rfl

lemma stairCell_snd (N i : ℕ) (hi : i < 2 * N + 2) :
    (stairCell N i hi).2.val = N - i / 2 - i % 2 := rfl

/-- Two cells of the staircase with equal coordinates have equal index. -/
lemma stairCell_inj (N i j : ℕ) (hi : i < 2 * N + 2) (hj : j < 2 * N + 2)
    (h : stairCell N i hi = stairCell N j hj) : i = j := by
  have h1 := congrArg (fun x : Cell N => x.1.val) h
  have h2 := congrArg (fun x : Cell N => x.2.val) h
  simp only [stairCell_fst, stairCell_snd] at h1 h2
  omega

/-- Consecutive cells of the staircase are adjacent. -/
lemma stairCell_adj (N i : ℕ) (hi : i + 1 < 2 * N + 2) :
    Adjacent (stairCell N i (by omega)) (stairCell N (i + 1) hi) := by
  have h1 : (stairCell N i (by omega)).1.val = i / 2 + (i - 2 * N) := rfl
  have h2 : (stairCell N (i + 1) hi).1.val = (i + 1) / 2 + ((i + 1) - 2 * N) := rfl
  have h3 : (stairCell N i (by omega)).2.val = N - i / 2 - i % 2 := rfl
  have h4 : (stairCell N (i + 1) hi).2.val = N - (i + 1) / 2 - (i + 1) % 2 := rfl
  simp only [Adjacent, h1, h2, h3, h4, Nat.dist]
  omega

/-- The cells of the staircase, as a list. -/
def stairCells (N : ℕ) : List (Cell N) :=
  List.ofFn fun i : Fin (2 * N + 2) => stairCell N i.val i.isLt

lemma stairCells_length (N : ℕ) : (stairCells N).length = 2 * N + 2 := by
  simp [stairCells]

lemma stairCells_chain (N : ℕ) : (stairCells N).IsChain Adjacent := by
  rw [stairCells, List.isChain_ofFn]
  intro i hi
  exact stairCell_adj N i hi

lemma stairCells_getElem (N j : ℕ) (hj : j < (stairCells N).length) :
    (stairCells N)[j] = stairCell N j (by rw [stairCells_length] at hj; omega) := by
  simp only [stairCells, List.getElem_ofFn]

lemma stairCells_mem (N : ℕ) (x : Cell N) :
    x ∈ stairCells N ↔ ∃ i : Fin (2 * N + 2), stairCell N i.val i.isLt = x := by
  rw [stairCells, List.mem_ofFn]

/-- The staircase, as a path from the first row to the last row. -/
def stairPath (N : ℕ) : Path N where
  cells := stairCells N
  nonempty := by simp [stairCells]
  head_first_row := by
    simp only [stairCells]
    rw [List.head_ofFn]
    apply Fin.ext
    simp [stairCell]
  last_last_row := by
    simp only [stairCells]
    rw [List.getLast_ofFn]
    apply Fin.ext
    simp [stairCell]
    omega
  valid_move_seq := stairCells_chain N

/-! ### The tail of the second attempt -/

/-- The horizontal part of the tail: the cells `(u, N-u+1), …, (u, N)` of row `u`. -/
def tailHCell (N u : ℕ) (hu : u ≤ N) (j : Fin u) : Cell N :=
  ((⟨u, by omega⟩ : Fin (N + 2)), (⟨N - u + 1 + j.val, by omega⟩ : Fin (N + 1)))

/-- The vertical part of the tail: the cells `(u+1, N), …, (N+1, N)` of column `N`. -/
def tailVCell (N u : ℕ) (hu : u ≤ N) (j : Fin (N + 1 - u)) : Cell N :=
  ((⟨u + 1 + j.val, by omega⟩ : Fin (N + 2)), (⟨N, by omega⟩ : Fin (N + 1)))

lemma tailHCell_fst (N u : ℕ) (hu : u ≤ N) (j : Fin u) :
    (tailHCell N u hu j).1.val = u := rfl

lemma tailHCell_snd (N u : ℕ) (hu : u ≤ N) (j : Fin u) :
    (tailHCell N u hu j).2.val = N - u + 1 + j.val := rfl

lemma tailVCell_fst (N u : ℕ) (hu : u ≤ N) (j : Fin (N + 1 - u)) :
    (tailVCell N u hu j).1.val = u + 1 + j.val := rfl

lemma tailVCell_snd (N u : ℕ) (hu : u ≤ N) (j : Fin (N + 1 - u)) :
    (tailVCell N u hu j).2.val = N := rfl

/-- The tail of the second attempt: walk right along row `u` to column `N`, then down
column `N` to the last row. -/
def tailCells (N u : ℕ) (hu : u ≤ N) : List (Cell N) :=
  List.ofFn (tailHCell N u hu) ++ List.ofFn (tailVCell N u hu)

lemma tailCells_length (N u : ℕ) (hu : u ≤ N) : (tailCells N u hu).length = N + 1 := by
  simp only [tailCells, List.length_append, List.length_ofFn]
  omega

lemma tailHCell_adj (N u : ℕ) (hu : u ≤ N) (j : ℕ) (hj : j + 1 < u) :
    Adjacent (tailHCell N u hu ⟨j, by omega⟩) (tailHCell N u hu ⟨j + 1, hj⟩) := by
  simp only [Adjacent, tailHCell_fst, tailHCell_snd, Nat.dist]
  omega

lemma tailVCell_adj (N u : ℕ) (hu : u ≤ N) (j : ℕ) (hj : j + 1 < N + 1 - u) :
    Adjacent (tailVCell N u hu ⟨j, by omega⟩) (tailVCell N u hu ⟨j + 1, hj⟩) := by
  simp only [Adjacent, tailVCell_fst, tailVCell_snd, Nat.dist]
  omega

lemma tailHCell_head? (N u : ℕ) (hu : u ≤ N) (hu1 : 1 ≤ u) :
    (List.ofFn (tailHCell N u hu)).head? = some (tailHCell N u hu ⟨0, by omega⟩) := by
  have h0 : 0 < u := by omega
  rw [List.head?_eq_getElem?, List.getElem?_ofFn]
  simp only [h0, dite_eq_left]

lemma tailVCell_head? (N u : ℕ) (hu : u ≤ N) :
    (List.ofFn (tailVCell N u hu)).head? = some (tailVCell N u hu ⟨0, by omega⟩) := by
  have h0 : 0 < N + 1 - u := by omega
  rw [List.head?_eq_getElem?, List.getElem?_ofFn]
  simp only [h0, dite_eq_left]

lemma tailHCell_getLast? (N u : ℕ) (hu : u ≤ N) (hu1 : 1 ≤ u) :
    (List.ofFn (tailHCell N u hu)).getLast? = some (tailHCell N u hu ⟨u - 1, by omega⟩) := by
  have hlen : (List.ofFn (tailHCell N u hu)).length = u := by simp
  have hpos : u - 1 < u := by omega
  rw [List.getLast?_eq_getElem?, hlen, List.getElem?_ofFn]
  simp only [hpos, dite_eq_left]

lemma tailVCell_getLast? (N u : ℕ) (hu : u ≤ N) :
    (List.ofFn (tailVCell N u hu)).getLast? =
      some (tailVCell N u hu ⟨N + 1 - u - 1, by omega⟩) := by
  have hlen : (List.ofFn (tailVCell N u hu)).length = N + 1 - u := by simp
  have hpos : N + 1 - u - 1 < N + 1 - u := by omega
  rw [List.getLast?_eq_getElem?, hlen, List.getElem?_ofFn]
  simp only [hpos, dite_eq_left]

lemma tailCells_head? (N u : ℕ) (hu : u ≤ N) (hu1 : 1 ≤ u) :
    (tailCells N u hu).head? = some (tailHCell N u hu ⟨0, by omega⟩) := by
  rw [tailCells, List.head?_append, tailHCell_head? N u hu hu1, Option.some_or]

lemma tailCells_getLast? (N u : ℕ) (hu : u ≤ N) :
    (tailCells N u hu).getLast? = some (tailVCell N u hu ⟨N + 1 - u - 1, by omega⟩) := by
  rw [tailCells, List.getLast?_append, tailVCell_getLast?, Option.some_or]

lemma tailCells_chain (N u : ℕ) (hu : u ≤ N) (hu2 : 2 ≤ u) :
    (tailCells N u hu).IsChain Adjacent := by
  rw [tailCells, List.isChain_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.isChain_ofFn]
    intro j hj
    exact tailHCell_adj N u hu j hj
  · rw [List.isChain_ofFn]
    intro j hj
    exact tailVCell_adj N u hu j hj
  · intro a ha b hb
    rw [tailHCell_getLast? N u hu (by omega)] at ha
    rw [tailVCell_head? N u hu] at hb
    simp only [Option.mem_some_iff] at ha hb
    subst ha
    subst hb
    simp only [Adjacent, tailHCell_fst, tailHCell_snd, tailVCell_fst, tailVCell_snd, Nat.dist]
    omega

/-! ### The two possible second attempts -/

/-- The second attempt when the staircase dies at a cell `(u, N-u)` of row `u`:
follow the staircase up to `(u-1, N-u+1)`, then walk right along row `u` and down
column `N`. -/
def Q1Cells (N u : ℕ) (huN : u ≤ N) : List (Cell N) :=
  (stairCells N).take (2 * (u - 1) + 1) ++ tailCells N u huN

/-- The second attempt when the staircase dies at a cell `(u, N-u-1)` of row `u`:
follow the staircase up to `(u, N-u)`, then walk right along row `u` and down
column `N`. -/
def Q2Cells (N u : ℕ) (huN : u ≤ N) : List (Cell N) :=
  (stairCells N).take (2 * u + 1) ++ tailCells N u huN

lemma stairCells_head? (N : ℕ) :
    (stairCells N).head? = some (stairCell N 0 (by omega)) := by
  rw [stairCells, List.head?_eq_getElem?, List.getElem?_ofFn]
  simp

lemma take_stair_head? (N k : ℕ) (hk : k ≠ 0) :
    ((stairCells N).take k).head? = some (stairCell N 0 (by omega)) := by
  rw [List.head?_take, ite_eq_right hk, stairCells_head?]

lemma take_stair_getLast? (N v : ℕ) (hv : v ≤ N) :
    ((stairCells N).take (2 * v + 1)).getLast? = some (stairCell N (2 * v) (by omega)) := by
  have hk : 2 * v + 1 ≠ 0 := by omega
  rw [List.getLast?_take, ite_eq_right hk]
  have h1 : 2 * v + 1 - 1 = 2 * v := by omega
  rw [h1]
  simp only [stairCells, List.getElem?_ofFn]
  have h2 : 2 * v < 2 * N + 2 := by omega
  rw [dite_eq_left h2, Option.some_or]

lemma Q1Cells_head? (N u : ℕ) (huN : u ≤ N) (hu2 : 2 ≤ u) :
    (Q1Cells N u huN).head? = some (stairCell N 0 (by omega)) := by
  rw [Q1Cells, List.head?_append]
  have hk : 2 * (u - 1) + 1 ≠ 0 := by omega
  rw [take_stair_head? N (2 * (u - 1) + 1) hk, Option.some_or]

lemma Q2Cells_head? (N u : ℕ) (huN : u ≤ N) (hu2 : 2 ≤ u) :
    (Q2Cells N u huN).head? = some (stairCell N 0 (by omega)) := by
  rw [Q2Cells, List.head?_append]
  have hk : 2 * u + 1 ≠ 0 := by omega
  rw [take_stair_head? N (2 * u + 1) hk, Option.some_or]

lemma Q1Cells_getLast? (N u : ℕ) (huN : u ≤ N) (hu2 : 2 ≤ u) :
    (Q1Cells N u huN).getLast? = some (tailVCell N u huN ⟨N + 1 - u - 1, by omega⟩) := by
  rw [Q1Cells, List.getLast?_append, tailCells_getLast?, Option.some_or]

lemma Q2Cells_getLast? (N u : ℕ) (huN : u ≤ N) (hu2 : 2 ≤ u) :
    (Q2Cells N u huN).getLast? = some (tailVCell N u huN ⟨N + 1 - u - 1, by omega⟩) := by
  rw [Q2Cells, List.getLast?_append, tailCells_getLast?, Option.some_or]

lemma Q1Cells_junction (N u : ℕ) (huN : u ≤ N) (hu2 : 2 ≤ u) :
    ∀ x ∈ ((stairCells N).take (2 * (u - 1) + 1)).getLast?,
      ∀ y ∈ (tailCells N u huN).head?, Adjacent x y := by
  intro x hx y hy
  rw [take_stair_getLast? N (u - 1) (by omega)] at hx
  rw [tailCells_head? N u huN (by omega)] at hy
  simp only [Option.mem_some_iff] at hx hy
  subst hx
  subst hy
  simp only [Adjacent, stairCell_fst, stairCell_snd, tailHCell_fst, tailHCell_snd, Nat.dist]
  omega

lemma Q2Cells_junction (N u : ℕ) (huN : u ≤ N) (hu2 : 2 ≤ u) :
    ∀ x ∈ ((stairCells N).take (2 * u + 1)).getLast?,
      ∀ y ∈ (tailCells N u huN).head?, Adjacent x y := by
  intro x hx y hy
  rw [take_stair_getLast? N u huN] at hx
  rw [tailCells_head? N u huN (by omega)] at hy
  simp only [Option.mem_some_iff] at hx hy
  subst hx
  subst hy
  simp only [Adjacent, stairCell_fst, stairCell_snd, tailHCell_fst, tailHCell_snd, Nat.dist]
  omega

lemma Q1Cells_chain (N u : ℕ) (huN : u ≤ N) (hu2 : 2 ≤ u) :
    (Q1Cells N u huN).IsChain Adjacent := by
  rw [Q1Cells, List.isChain_append]
  exact ⟨(stairCells_chain N).take _,
    tailCells_chain N u huN hu2, Q1Cells_junction N u huN hu2⟩

lemma Q2Cells_chain (N u : ℕ) (huN : u ≤ N) (hu2 : 2 ≤ u) :
    (Q2Cells N u huN).IsChain Adjacent := by
  rw [Q2Cells, List.isChain_append]
  exact ⟨(stairCells_chain N).take _,
    tailCells_chain N u huN hu2, Q2Cells_junction N u huN hu2⟩

lemma Q1Cells_nonempty (N u : ℕ) (huN : u ≤ N) (hu2 : 2 ≤ u) :
    Q1Cells N u huN ≠ [] := by
  rw [Q1Cells]
  exact List.append_ne_nil_of_right_ne_nil _ (by
    have := tailCells_length N u huN
    intro h
    rw [h] at this
    simp at this)

lemma Q2Cells_nonempty (N u : ℕ) (huN : u ≤ N) (hu2 : 2 ≤ u) :
    Q2Cells N u huN ≠ [] := by
  rw [Q2Cells]
  exact List.append_ne_nil_of_right_ne_nil _ (by
    have := tailCells_length N u huN
    intro h
    rw [h] at this
    simp at this)

/-- The second attempt after a death of type `(u, N-u)`. -/
def Q1 (N u : ℕ) (hu2 : 2 ≤ u) (huN : u ≤ N) : Path N where
  cells := Q1Cells N u huN
  nonempty := Q1Cells_nonempty N u huN hu2
  head_first_row := by
    have h := List.head_of_head?_eq_some (Q1Cells_head? N u huN hu2)
    rw [h]
    apply Fin.ext
    simp [stairCell]
  last_last_row := by
    have h := List.getLast_of_getLast?_eq_some (Q1Cells_getLast? N u huN hu2)
    rw [h]
    apply Fin.ext
    simp [tailVCell]
    omega
  valid_move_seq := Q1Cells_chain N u huN hu2

/-- The second attempt after a death of type `(u, N-u-1)`. -/
def Q2 (N u : ℕ) (hu2 : 2 ≤ u) (huN : u ≤ N) : Path N where
  cells := Q2Cells N u huN
  nonempty := Q2Cells_nonempty N u huN hu2
  head_first_row := by
    have h := List.head_of_head?_eq_some (Q2Cells_head? N u huN hu2)
    rw [h]
    apply Fin.ext
    simp [stairCell]
  last_last_row := by
    have h := List.getLast_of_getLast?_eq_some (Q2Cells_getLast? N u huN hu2)
    rw [h]
    apply Fin.ext
    simp [tailVCell]
    omega
  valid_move_seq := Q2Cells_chain N u huN hu2

/-! ### Monsters: one per row, at most one per column -/

/-- The row of a monster cell lies between `1` and `N`. -/
lemma monsterCells_row_bounds {m : MonsterData N} {x : Cell N} (hx : x ∈ m.monsterCells) :
    1 ≤ x.1.val ∧ x.1.val ≤ N := by
  obtain ⟨r, rfl⟩ := Set.mem_range.mp hx
  have h := r.2
  simp only [Set.mem_Icc] at h
  exact h

/-- Two monster cells in the same row are equal. -/
lemma monsterCells_row_unique {m : MonsterData N} {x y : Cell N}
    (hx : x ∈ m.monsterCells) (hy : y ∈ m.monsterCells) (h : x.1 = y.1) : x.2 = y.2 := by
  obtain ⟨r, rfl⟩ := Set.mem_range.mp hx
  obtain ⟨s, rfl⟩ := Set.mem_range.mp hy
  have hrs : r = s := Subtype.ext h
  rw [hrs]

/-- Two monster cells in the same column are equal. -/
lemma monsterCells_col_unique {m : MonsterData N} {x y : Cell N}
    (hx : x ∈ m.monsterCells) (hy : y ∈ m.monsterCells) (h : x.2 = y.2) : x.1 = y.1 := by
  obtain ⟨r, rfl⟩ := Set.mem_range.mp hx
  obtain ⟨s, rfl⟩ := Set.mem_range.mp hy
  have hrs : r = s := m.injective h
  rw [hrs]

/-- A path meets a monster or not: it is monster-free exactly when no cell of it is a
monster. -/
lemma firstMonster_eq_none_iff {q : Path N} {m : MonsterData N} :
    q.firstMonster m = none ↔ ∀ a ∈ q.cells, a ∉ m.monsterCells := by
  unfold Path.firstMonster
  rw [List.find?_eq_none]
  constructor
  · rintro h a ha
    have h' := h a ha
    simpa [decide_eq_true_eq] using h'
  · intro h a ha
    have h' := h a ha
    simpa [decide_eq_true_eq] using h'

/-- The first monster of a path, when it exists: it is a monster on the path, and all
cells before it are monster-free. -/
lemma firstMonster_spec {q : Path N} {m : MonsterData N} {x : Cell N}
    (h : q.firstMonster m = some x) :
    x ∈ q.cells ∧ x ∈ m.monsterCells ∧
      ∃ as bs, q.cells = as ++ x :: bs ∧ ∀ a ∈ as, a ∉ m.monsterCells := by
  unfold Path.firstMonster at h
  obtain ⟨hpx, as, bs, hl, hfree⟩ := List.find?_eq_some_iff_append.mp h
  have hxmem : x ∈ m.monsterCells := by simpa [decide_eq_true_eq] using hpx
  have hxcell : x ∈ q.cells := by rw [hl]; simp
  refine ⟨hxcell, hxmem, as, bs, hl, ?_⟩
  intro a ha
  have h' := hfree a ha
  simpa [decide_eq_true_eq] using h'

/-- If the first `p`-element of a list is `x`, at a position `i` that is the only
position holding `x`, then every element of the prefix `l.take i` fails `p`. -/
lemma find?_take_free {α : Type*} {p : α → Bool} {l : List α} {x : α} {i : ℕ}
    (h : l.find? p = some x) (hi : i < l.length) (hx : l[i]'hi = x)
    (hinj : ∀ j (hj : j < l.length), l[j]'hj = x → j = i) :
    ∀ a ∈ l.take i, p a = false := by
  obtain ⟨-, as, bs, hl, hfree⟩ := List.find?_eq_some_iff_append.mp h
  subst hl
  have hlen : as.length = i := by
    have h1 : as.length < (as ++ x :: bs).length := by simp
    have h2 : (as ++ x :: bs)[as.length]'h1 = x := by simp
    exact hinj as.length h1 h2
  have htake : (as ++ x :: bs).take i = as := by
    rw [← hlen]
    simp
  rw [htake]
  intro a ha
  simpa using hfree a ha

/-- A cell of `l.take k` is a cell of `l.take k'` for every `k' ≥ k`. -/
lemma mem_take_mono {α : Type*} {l : List α} {a : α} {k k' : ℕ}
    (h : a ∈ l.take k) (hk : k ≤ k') : a ∈ l.take k' := by
  obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp h
  exact List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩

/-! ### The position of the death on the staircase -/

/-- The column of the `i`-th staircase cell is `N - u` or `N - u - 1`, where `u` is its
row (as long as `u ≤ N`). -/
lemma stairCell_col_cases (N i : ℕ) (hi : i < 2 * N + 2) (hN : 2 ≤ N)
    (hu : (stairCell N i hi).1.val ≤ N) :
    (stairCell N i hi).2.val + (stairCell N i hi).1.val = N ∨
    (stairCell N i hi).2.val + (stairCell N i hi).1.val + 1 = N := by
  rw [stairCell_fst, stairCell_snd]
  rcases lt_or_ge i (2 * N) with hlt | hge
  · have hd : i - 2 * N = 0 := by omega
    rw [hd, Nat.add_zero]
    have hsum : i / 2 + i % 2 ≤ N := by omega
    have h1 : N - i / 2 - i % 2 = N - (i / 2 + i % 2) := by omega
    have h2 : N - (i / 2 + i % 2) + i / 2 = N - i % 2 := by omega
    rw [h1, h2]
    have hB : i % 2 = 0 ∨ i % 2 = 1 := by omega
    rcases hB with h | h <;> omega
  · rcases eq_or_lt_of_le hge with heq | hgt
    · subst heq
      have h2N : 2 * N % 2 = 0 := by omega
      rw [h2N]
      simp
    · have hi1 : i = 2 * N + 1 := by omega
      subst hi1
      have hrow : (stairCell N (2 * N + 1) hi).1.val = N + 1 := by
        rw [stairCell_fst]
        omega
      omega

/-- If the `i`-th staircase cell is `(u, N-u)`, then `i = 2*u`. -/
lemma stairCell_index_first (N i : ℕ) (hi : i < 2 * N + 2) (hN : 2 ≤ N)
    (hu : (stairCell N i hi).1.val ≤ N)
    (htype : (stairCell N i hi).2.val + (stairCell N i hi).1.val = N) :
    i = 2 * (stairCell N i hi).1.val := by
  rw [stairCell_fst, stairCell_snd] at htype
  rw [stairCell_fst]
  rcases lt_or_ge i (2 * N) with hlt | hge
  · have hd : i - 2 * N = 0 := by omega
    rw [hd, Nat.add_zero] at htype ⊢
    have hB : i % 2 = 0 := by omega
    omega
  · rcases eq_or_lt_of_le hge with heq | hgt
    · subst heq
      omega
    · have hi1 : i = 2 * N + 1 := by omega
      subst hi1
      have h2N : (2 * N + 1) / 2 + (2 * N + 1 - 2 * N) = N + 1 := by omega
      omega

/-- If the `i`-th staircase cell is `(u, N-u-1)`, then `i = 2*u+1`. -/
lemma stairCell_index_second (N i : ℕ) (hi : i < 2 * N + 2) (hN : 2 ≤ N)
    (hu : (stairCell N i hi).1.val ≤ N)
    (htype : (stairCell N i hi).2.val + (stairCell N i hi).1.val + 1 = N) :
    i = 2 * (stairCell N i hi).1.val + 1 := by
  rw [stairCell_fst, stairCell_snd] at htype
  rw [stairCell_fst]
  rcases lt_or_ge i (2 * N) with hlt | hge
  · have hd : i - 2 * N = 0 := by omega
    rw [hd, Nat.add_zero] at htype ⊢
    have hB : i % 2 = 1 := by omega
    omega
  · rcases eq_or_lt_of_le hge with heq | hgt
    · subst heq
      omega
    · have hi1 : i = 2 * N + 1 := by omega
      subst hi1
      have hrow : (stairCell N (2 * N + 1) hi).1.val = N + 1 := by
        rw [stairCell_fst]
        omega
      omega

/-- A cell of row `1` on the staircase has column `< N` (for `N ≥ 2`). -/
lemma stairCell_row_one_col_lt (N i : ℕ) (hi : i < 2 * N + 2) (hN : 2 ≤ N)
    (hu : (stairCell N i hi).1.val = 1) :
    (stairCell N i hi).2.val < N := by
  rw [stairCell_fst] at hu
  rw [stairCell_snd]
  rcases lt_or_ge i (2 * N) with hlt | hge
  · have hd : i - 2 * N = 0 := by omega
    rw [hd, Nat.add_zero] at hu
    omega
  · rcases eq_or_lt_of_le hge with heq | hgt
    · subst heq
      simp at hu
      omega
    · have hi1 : i = 2 * N + 1 := by omega
      subst hi1
      simp at hu
      omega

/-! ### The tail is monster-free -/

/-- If `x = (u, N-u)` or `x = (u, N-u-1)` is a monster, then no cell of the tail
`(u, N-u+1), …, (u, N), (u+1, N), …, (N+1, N)` is a monster. -/
lemma tailCells_free {m : MonsterData N} (hN : 2 ≤ N)
    {hm : ((⟨1, by omega⟩ : Fin (N + 2)), (⟨N, by omega⟩ : Fin (N + 1))) ∈ m.monsterCells}
    {x : Cell N} (hxmem : x ∈ m.monsterCells)
    {u : ℕ} (hu2 : 2 ≤ u) (huN : u ≤ N)
    (hxrow : x.1.val = u)
    (hxcol : x.2.val = N - u ∨ x.2.val = N - u - 1) :
    ∀ a ∈ tailCells N u huN, a ∉ m.monsterCells := by
  intro a ha hmem
  rw [tailCells, List.mem_append] at ha
  rcases ha with ha | ha
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    have hrow : (tailHCell N u huN j).1.val = u := tailHCell_fst N u huN j
    have hreq : (tailHCell N u huN j).1 = x.1 := by
      apply Fin.ext
      rw [hrow, hxrow]
    have hcol := monsterCells_row_unique hmem hxmem hreq
    have hv := congrArg Fin.val hcol
    rw [tailHCell_snd] at hv
    rcases hxcol with hc | hc <;> omega
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    have hcol : (tailVCell N u huN j).2 =
        ((⟨1, by omega⟩ : Fin (N + 2)), (⟨N, by omega⟩ : Fin (N + 1))).2 := by
      apply Fin.ext
      rw [tailVCell_snd]
    have hrow := monsterCells_col_unique hmem hm hcol
    have hv := congrArg Fin.val hrow
    rw [tailVCell_fst] at hv
    have hv' : u + 1 + j.val = 1 := by simpa using hv
    have hj := j.isLt
    omega

/-! ### The prefix of the staircase before the death is monster-free -/

/-- If the first `p`-monster of the staircase is `x = stairCell i`, where `p` agrees with
being a monster, then every cell of the prefix `(stairCells N).take i` is monster-free. -/
lemma stairCells_take_free {m : MonsterData N} {x : Cell N} {i : ℕ} {p : Cell N → Bool}
    (hp : ∀ z, p z = true ↔ z ∈ m.monsterCells)
    (hfind : (stairCells N).find? p = some x)
    (hi : i < 2 * N + 2) (hxi : stairCell N i hi = x) :
    ∀ a ∈ (stairCells N).take i, a ∉ m.monsterCells := by
  have hinj : ∀ j (hj : j < (stairCells N).length),
      (stairCells N)[j]'hj = x → j = i := by
    intro j hj hjeq
    have hj' : j < 2 * N + 2 := by rwa [stairCells_length] at hj
    have hget : (stairCells N)[j]'hj = stairCell N j hj' := stairCells_getElem N j hj
    have h2 : stairCell N j hj' = stairCell N i hi := by
      rw [hget] at hjeq
      exact hjeq.trans hxi.symm
    exact stairCell_inj N j i hj' hi h2
  have hx_i : (stairCells N)[i]'(by rw [stairCells_length]; exact hi) = x := by
    rw [stairCells_getElem N i (by rw [stairCells_length]; exact hi)]
    exact hxi
  intro a ha
  have hfree := find?_take_free hfind (by rw [stairCells_length]; exact hi) hx_i hinj a ha
  intro hmem
  have : p a = true := (hp a).mpr hmem
  rw [hfree] at this
  exact Bool.noConfusion this

/-! ### The strategy -/

/-- The second attempt chosen from the observed first-monster cell: if the cell is
`(u, N-u)` (resp. `(u, N-u-1)`), walk the staircase up to the cell before it, then walk
right along row `u` and down column `N`. -/
def Q (x : Cell N) : Path N :=
  if h : 2 ≤ x.1.val ∧ x.1.val ≤ N ∧ x.2.val + x.1.val = N then
    Q1 N x.1.val h.1 h.2.1
  else if h : 2 ≤ x.1.val ∧ x.1.val ≤ N ∧ x.2.val + x.1.val + 1 = N then
    Q2 N x.1.val h.1 h.2.1
  else stairPath N

/-- The second attempt as a function of the observation. -/
def Qopt : Option (Cell N) → Path N
  | none => stairPath N
  | some x => Q x

/-- The strategy: the first attempt is the staircase; the second attempt is chosen from
the observed first monster; later attempts do not matter. -/
def strategy (N : ℕ) : Strategy N := fun {k} h =>
  match k with
  | 0 => stairPath N
  | 1 => Qopt (h 0)
  | _ => stairPath N

lemma strategy_play_one (N : ℕ) (m : MonsterData N) :
    (strategy N).play m 1 = fun _ => (stairPath N).firstMonster m := by
  rw [show (strategy N).play m 1 =
      Fin.snoc ((strategy N).play m 0)
        (((strategy N) ((strategy N).play m 0)).firstMonster m) from rfl]
  rw [show (strategy N).play m 0 = Fin.elim0 from rfl]
  rw [show (strategy N) (k := 0) (Fin.elim0) = stairPath N from rfl]
  exact Fin.snoc_zero _ _

lemma strategy_play_two (N : ℕ) (m : MonsterData N) :
    (strategy N).play m 2 (1 : Fin 2) =
      (Qopt ((stairPath N).firstMonster m)).firstMonster m := by
  rw [show (strategy N).play m 2 =
      Fin.snoc ((strategy N).play m 1)
        (((strategy N) ((strategy N).play m 1)).firstMonster m) from rfl]
  rw [strategy_play_one N m]
  rw [show (strategy N) (k := 1) (fun _ => (stairPath N).firstMonster m) =
      Qopt ((stairPath N).firstMonster m) from rfl]
  exact @Fin.snoc_last 1 (fun _ => Option (Cell N)) _ _

/-! ### The second attempt wins -/

lemma Q_firstMonster_none {m : MonsterData N} (hN : 2 ≤ N)
    (hm : ((⟨1, by omega⟩ : Fin (N + 2)), (⟨N, by omega⟩ : Fin (N + 1))) ∈ m.monsterCells)
    {x : Cell N} (hx : (stairPath N).firstMonster m = some x) :
    (Q x).firstMonster m = none := by
  classical
  obtain ⟨hxcell, hxmem, as, bs, hl, hfree⟩ := firstMonster_spec hx
  have hfind : (stairCells N).find? (fun z => decide (z ∈ m.monsterCells)) = some x := by
    simpa [stairPath, Path.firstMonster] using hx
  have hxb := monsterCells_row_bounds hxmem
  have hxstair : x ∈ stairCells N := hxcell
  obtain ⟨i, hxi⟩ := (stairCells_mem N x).mp hxstair
  -- the death cannot be in row 1, since row 1's monster is at column N
  have hu2 : 2 ≤ x.1.val := by
    rcases Nat.lt_or_ge x.1.val 2 with h | h
    · have hu1 : x.1.val = 1 := by omega
      have hxrow : x.1 = (⟨1, by omega⟩ : Fin (N + 2)) := by
        apply Fin.ext
        simpa using hu1
      have hcol := monsterCells_row_unique hxmem hm hxrow
      have hcleq : x.2.val = N := by
        have := congrArg Fin.val hcol
        simpa using this
      have hcell1 : (stairCell N i.val i.isLt).1.val = 1 := by
        rw [hxi]
        exact hu1
      have := stairCell_row_one_col_lt N i.val i.isLt hN hcell1
      rw [hxi] at this
      omega
    · exact h
  -- the column of the death is `N - u` or `N - u - 1`
  have htype : x.2.val + x.1.val = N ∨ x.2.val + x.1.val + 1 = N := by
    have huN : (stairCell N i.val i.isLt).1.val ≤ N := by rw [hxi]; exact hxb.2
    have := stairCell_col_cases N i.val i.isLt hN huN
    rwa [hxi] at this
  have hrowu : x.1.val = x.1.val := rfl
  by_cases h1 : 2 ≤ x.1.val ∧ x.1.val ≤ N ∧ x.2.val + x.1.val = N
  · -- first kind: the index is `2*u`
    rw [Q, dif_pos h1]
    apply firstMonster_eq_none_iff.mpr
    intro a ha
    have ha' : a ∈ Q1Cells N x.1.val h1.2.1 := ha
    rw [Q1Cells, List.mem_append] at ha'
    rcases ha' with ha' | ha'
    · -- before the death
      have hidx : i.val = 2 * x.1.val := by
        have huN : (stairCell N i.val i.isLt).1.val ≤ N := by rw [hxi]; exact hxb.2
        have ht : (stairCell N i.val i.isLt).2.val + (stairCell N i.val i.isLt).1.val = N := by
          rw [hxi]; exact h1.2.2
        have := stairCell_index_first N i.val i.isLt hN huN ht
        rw [hxi] at this
        exact this
      have hfree_take := stairCells_take_free (m := m) (x := x)
        (p := fun z => decide (z ∈ m.monsterCells))
        (fun z => decide_eq_true_iff) hfind (i := i.val) i.isLt hxi
      exact hfree_take a (mem_take_mono ha' (by omega))
    · exact tailCells_free (m := m) (hm := hm) (x := x) hN hxmem h1.1 h1.2.1 hrowu
        (Or.inl (by omega : x.2.val = N - x.1.val)) a ha'
  · by_cases h2 : 2 ≤ x.1.val ∧ x.1.val ≤ N ∧ x.2.val + x.1.val + 1 = N
    · -- second kind: the index is `2*u+1`
      rw [Q, dif_neg h1, dif_pos h2]
      apply firstMonster_eq_none_iff.mpr
      intro a ha
      have ha' : a ∈ Q2Cells N x.1.val h2.2.1 := ha
      rw [Q2Cells, List.mem_append] at ha'
      rcases ha' with ha' | ha'
      · have hidx : i.val = 2 * x.1.val + 1 := by
          have huN : (stairCell N i.val i.isLt).1.val ≤ N := by rw [hxi]; exact hxb.2
          have ht : (stairCell N i.val i.isLt).2.val + (stairCell N i.val i.isLt).1.val + 1 = N := by
            rw [hxi]; exact h2.2.2
          have := stairCell_index_second N i.val i.isLt hN huN ht
          rw [hxi] at this
          exact this
        have hfree_take := stairCells_take_free (m := m) (x := x)
          (p := fun z => decide (z ∈ m.monsterCells))
          (fun z => decide_eq_true_iff) hfind (i := i.val) i.isLt hxi
        have ha'' : a ∈ (stairCells N).take i.val := by rwa [hidx]
        exact hfree_take a ha''
      · have hc : x.2.val = N - x.1.val ∨ x.2.val = N - x.1.val - 1 := by omega
        exact tailCells_free (m := m) (hm := hm) (x := x) hN hxmem h2.1 h2.2.1 hrowu hc a ha'
    · rcases htype with ht | ht
      · exact absurd ⟨hu2, hxb.2, ht⟩ h1
      · exact absurd ⟨hu2, hxb.2, ht⟩ h2

end Submission.Obl.two_attempts_of_right_edge

theorem Submission.two_attempts_of_right_edge : ∃ s : Imo2024P5.Strategy 2022, ∀ m : Imo2024P5.MonsterData 2022, ((1 : Fin 2024), (2022 : Fin 2023)) ∈ Imo2024P5.MonsterData.monsterCells m → Imo2024P5.Strategy.WinsIn s m 2 := by
  classical
  refine ⟨Submission.Obl.two_attempts_of_right_edge.strategy 2022, fun m hm => ?_⟩
  have hQ : (Submission.Obl.two_attempts_of_right_edge.Qopt
      ((Submission.Obl.two_attempts_of_right_edge.stairPath 2022).firstMonster m)).firstMonster m = none := by
    cases hx : (Submission.Obl.two_attempts_of_right_edge.stairPath 2022).firstMonster m with
    | none => simpa [Submission.Obl.two_attempts_of_right_edge.Qopt, hx] using hx
    | some x => simpa [Submission.Obl.two_attempts_of_right_edge.Qopt] using
        Submission.Obl.two_attempts_of_right_edge.Q_firstMonster_none (N := 2022) (by omega) hm hx
  refine ⟨(1 : Fin 2), ?_⟩
  rw [Submission.Obl.two_attempts_of_right_edge.strategy_play_two 2022 m]
  exact hQ
