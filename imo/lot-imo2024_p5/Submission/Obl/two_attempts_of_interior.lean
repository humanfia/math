import Mathlib
import ChallengeDeps

/-!
# `Submission.two_attempts_of_interior`

If the monster in row 1 is known to be in an interior column `c1` (an element of
`Fin 2023` that is neither `0` nor `2022`), then two further attempts suffice to reach
the last row, whatever the rest of the placement.

Helper declarations are in `namespace Submission.Obl.two_attempts_of_interior`.
-/

set_option linter.unusedVariables false

namespace Submission.Obl.two_attempts_of_interior

open Imo2024P5

variable {N : ℕ}

/-- The cell in row `r` and column `c`. -/
abbrev mkCell (r : Fin (N + 2)) (c : Fin (N + 1)) : Cell N := (r, c)

/-- The cells of the vertical line in column `c`, from the first row to the last. -/
def colCells (c : Fin (N + 1)) : List (Cell N) :=
  List.ofFn fun r : Fin (N + 2) => mkCell r c

lemma colCells_inj (c : Fin (N + 1)) :
    Function.Injective fun r : Fin (N + 2) => mkCell r c := by
  intro a b h
  have := congrArg Prod.fst h
  simpa [mkCell] using this

lemma colCells_head (c : Fin (N + 1)) (h : colCells c ≠ []) :
    ((colCells c).head h).1 = 0 := by
  revert h
  unfold colCells
  intro h
  rw [List.head_ofFn]
  rfl

lemma colCells_last (c : Fin (N + 1)) (h : colCells c ≠ []) :
    ((colCells c).getLast h).1 = Fin.last (N + 1) := by
  revert h
  unfold colCells
  intro h
  rw [List.getLast_ofFn]
  simp only [mkCell]
  exact Fin.ext (by simp)

lemma colCells_chain (c : Fin (N + 1)) : (colCells c).IsChain (Adjacent (N := N)) := by
  unfold colCells
  rw [List.isChain_ofFn]
  intro i hi
  simp [Adjacent, mkCell, Nat.dist]

/-- The straight-down path in column `c`. -/
def colPath (c : Fin (N + 1)) : Path N where
  cells := colCells c
  nonempty := by simp [colCells]
  head_first_row := colCells_head c _
  last_last_row := colCells_last c _
  valid_move_seq := colCells_chain c

/-- Walk down column `c` through rows `0..t-1`, step sideways to column `c'`
in row `t-1`, then walk down column `c'` from row `t` to the last row.
Here `t` is the index (in the cell list) of the sideways step. -/
def turnCells (t : Fin (N + 2)) (c c' : Fin (N + 1)) : List (Cell N) :=
  List.ofFn fun i : Fin (N + 3) =>
    if h : i.val < t.val then mkCell ⟨i.val, by omega⟩ c
    else mkCell ⟨i.val - 1, by omega⟩ c'

lemma turnCells_head (t : Fin (N + 2)) (ht : 0 < t.val) (c c' : Fin (N + 1))
    (h : turnCells t c c' ≠ []) :
    ((turnCells t c c').head h).1 = 0 := by
  revert h
  unfold turnCells
  intro h
  rw [List.head_ofFn]
  have h0 : (0 : ℕ) < t.val := ht
  simp [mkCell, h0]

lemma turnCells_last (t : Fin (N + 2)) (c c' : Fin (N + 1)) (h : turnCells t c c' ≠ []) :
    ((turnCells t c c').getLast h).1 = Fin.last (N + 1) := by
  revert h
  unfold turnCells
  intro h
  rw [List.getLast_ofFn]
  simp only [mkCell]
  have hN : N + 3 - 1 = N + 2 := by omega
  have h1 : ¬ (N + 2 < t.val) := by omega
  simp only [hN]
  simp [mkCell, h1]
  exact Fin.ext (by simp)

lemma turnCells_chain (t : Fin (N + 2)) (ht : 0 < t.val) (c c' : Fin (N + 1))
    (hcc : Nat.dist c c' = 1) :
    (turnCells t c c').IsChain (Adjacent (N := N)) := by
  have hcc' : (c : ℕ) - (c' : ℕ) + ((c' : ℕ) - (c : ℕ)) = 1 := by
    simpa only [Nat.dist] using hcc
  unfold turnCells
  rw [List.isChain_ofFn]
  intro i hi
  by_cases hA : i + 1 < t.val
  · have hi1 : i < t.val := by omega
    simp only [dif_pos hi1, dif_pos hA, mkCell]
    simp [Adjacent, Nat.dist]
  · by_cases hB : i + 1 = t.val
    · have hi1 : i < t.val := by omega
      simp only [dif_pos hi1, dif_neg hA, mkCell]
      have hrow : (i + 1 : ℕ) - 1 = i := by omega
      simp only [hrow]
      simp [Adjacent, Nat.dist]
      omega
    · have hge : ¬ i < t.val := by omega
      have hi1 : (1 : ℕ) ≤ i := by omega
      have hrow : (i + 1 : ℕ) - 1 = i := by omega
      simp only [dif_neg hge, dif_neg hA, mkCell, hrow]
      simp [Adjacent, Nat.dist]
      omega

/-- The `t`-turn path. -/
def turnPath (t : Fin (N + 2)) (ht : 0 < t.val) (c c' : Fin (N + 1))
    (hcc : Nat.dist c c' = 1) : Path N where
  cells := turnCells t c c'
  nonempty := by simp [turnCells]
  head_first_row := turnCells_head t ht c c' _
  last_last_row := turnCells_last t c c' _
  valid_move_seq := turnCells_chain t ht c c' hcc

/-! ### First monster -/

lemma firstMonster_eq_none_of_free {p : Path N} {m : MonsterData N}
    (h : ∀ x ∈ p.cells, x ∉ m.monsterCells) : p.firstMonster m = none := by
  unfold Path.firstMonster
  rw [List.find?_eq_none]
  intro x hx
  simpa using h x hx

lemma mem_cells_of_firstMonster_eq_some {p : Path N} {m : MonsterData N} {y : Cell N}
    (h : p.firstMonster m = some y) : y ∈ p.cells := by
  unfold Path.firstMonster at h
  exact List.mem_of_find?_eq_some h

lemma mem_monsterCells_of_firstMonster_eq_some {p : Path N} {m : MonsterData N} {y : Cell N}
    (h : p.firstMonster m = some y) : y ∈ m.monsterCells := by
  unfold Path.firstMonster at h
  have := List.find?_some h
  simpa using this

/-- If every cell of `turnCells t c c'` is monster-free, the turn path has no monster. -/
lemma firstMonster_turnPath_none (t : Fin (N + 2)) (ht : 0 < t.val) (c c' : Fin (N + 1))
    (hcc : Nat.dist c c' = 1) (m : MonsterData N)
    (hfree : ∀ i : Fin (N + 3),
      (if h : i.val < t.val then mkCell ⟨i.val, by omega⟩ c
        else mkCell ⟨i.val - 1, by omega⟩ c') ∉ m.monsterCells) :
    (turnPath t ht c c' hcc).firstMonster m = none := by
  apply firstMonster_eq_none_of_free
  intro x hx
  have hx' : x ∈ List.ofFn (fun i : Fin (N + 3) =>
      if h : i.val < t.val then mkCell ⟨i.val, by omega⟩ c
      else mkCell ⟨i.val - 1, by omega⟩ c') := hx
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hx'
  rw [← hi]
  exact hfree i

/-! ### Columns -/

/-- The column just right of `c`, when `c` is not the last column. -/
def nextCol (c : Fin (N + 1)) (h : c.val ≠ N) : Fin (N + 1) :=
  ⟨c.val + 1, by omega⟩

/-- The column just left of `c`, when `c` is not the first column. -/
def prevCol (c : Fin (N + 1)) (h : c.val ≠ 0) : Fin (N + 1) :=
  ⟨c.val - 1, by omega⟩

lemma nextCol_val (c : Fin (N + 1)) (h : c.val ≠ N) :
    (nextCol c h).val = c.val + 1 := rfl

lemma prevCol_val (c : Fin (N + 1)) (h : c.val ≠ 0) :
    (prevCol c h).val = c.val - 1 := rfl

lemma dist_nextCol (c : Fin (N + 1)) (h : c.val ≠ N) :
    Nat.dist (nextCol c h) c = 1 := by
  simp only [nextCol, Nat.dist]
  omega

lemma dist_prevCol (c : Fin (N + 1)) (h : c.val ≠ 0) :
    Nat.dist (prevCol c h) c = 1 := by
  simp only [prevCol, Nat.dist]
  omega

lemma ne_of_val_ne {a b : Fin (N + 1)} (h : a.val ≠ b.val) : a ≠ b :=
  fun hab => h (congrArg Fin.val hab)

lemma nextCol_ne (c : Fin (N + 1)) (h : c.val ≠ N) : nextCol c h ≠ c := by
  intro hab
  have := congrArg Fin.val hab
  simp only [nextCol_val] at this
  omega

lemma prevCol_ne (c : Fin (N + 1)) (h : c.val ≠ 0) : prevCol c h ≠ c := by
  intro hab
  have := congrArg Fin.val hab
  simp only [prevCol_val] at this
  omega

lemma nextCol_ne_prevCol (c : Fin (N + 1)) (h1 : c.val ≠ 0) (h2 : c.val ≠ N) :
    nextCol c h2 ≠ prevCol c h1 := by
  intro hab
  have := congrArg Fin.val hab
  simp only [nextCol_val, prevCol_val] at this
  omega

/-! ### Monster cells -/

lemma interiorRow_val_bounds (r : InteriorRow N) :
    1 ≤ ((r : Fin (N + 2))).val ∧ ((r : Fin (N + 2))).val ≤ N := by
  have h := r.2
  simp only [Set.mem_Icc, Fin.le_def, Fin.val_one] at h
  exact h

/-- If row `r`'s monster is in column `c`, any monster cell in column `c` is in row `r`. -/
lemma eq_row_of_mem_monsterCells {m : MonsterData N} {x : Cell N} {r : InteriorRow N}
    (hr : m r = x.2) (hx : x ∈ m.monsterCells) : x.1 = (r : Fin (N + 2)) := by
  obtain ⟨r', hr'⟩ := hx
  have hx1 : x.1 = (r' : Fin (N + 2)) := by rw [← hr']
  have hx2 : x.2 = m r' := by rw [← hr']
  have hrr : r = r' := m.injective (by rw [hr, hx2])
  subst hrr
  exact hx1

lemma not_mem_of_col_eq_of_row_ne {m : MonsterData N} {r : InteriorRow N}
    {c : Fin (N + 1)} {row : Fin (N + 2)}
    (hr : m r = c) (hrow : row ≠ (r : Fin (N + 2))) :
    (row, c) ∉ m.monsterCells := by
  intro hmem
  exact hrow (eq_row_of_mem_monsterCells hr hmem)

lemma not_mem_of_row_eq_of_col_ne {m : MonsterData N} {r : InteriorRow N}
    {c c' : Fin (N + 1)} {row : Fin (N + 2)}
    (hr : m r = c) (hc : c' ≠ c) (hrow : row = (r : Fin (N + 2))) :
    (row, c') ∉ m.monsterCells := by
  subst hrow
  intro hmem
  obtain ⟨s, hs⟩ := hmem
  have hs1 : (s : Fin (N + 2)) = (r : Fin (N + 2)) := congrArg Prod.fst hs
  have hs2 : m s = c' := congrArg Prod.snd hs
  have hsr : s = r := Subtype.ext hs1
  subst hsr
  exact hc (hs2.symm.trans hr)

lemma not_mem_of_val_zero {m : MonsterData N} {row : Fin (N + 2)} {c : Fin (N + 1)}
    (h : row.val = 0) : (row, c) ∉ m.monsterCells := by
  intro hmem
  obtain ⟨r, hr⟩ := hmem
  have hr1 : row = (r : Fin (N + 2)) := (congrArg Prod.fst hr).symm
  have hr2 : 1 ≤ ((r : Fin (N + 2))).val := (interiorRow_val_bounds r).1
  have : (r : Fin (N + 2)).val = 0 := by rw [← hr1]; exact h
  omega

/-! ### The strategy -/

/-- The second-attempt path, given the outcome of the first attempt. -/
noncomputable def step1 (c1 c1p1 c1m1 : Fin (N + 1)) (h3 : 3 < N + 2)
    (hd1 : Nat.dist c1p1 c1 = 1) (hd2 : Nat.dist c1m1 c1 = 1)
    (o : Option (Cell N)) : Path N :=
  match o with
  | some y =>
      if hy : y.2 = c1p1 ∧ 2 ≤ y.1.val ∧ y.1.val ≤ N then
        if h2 : y.1.val = 2 then
          turnPath ⟨3, h3⟩ (by show 0 < 3; omega) c1m1 c1 hd2
        else
          turnPath ⟨y.1.val, by omega⟩ (by show 0 < y.1.val; omega) c1p1 c1 hd1
      else colPath c1p1
  | none => colPath c1p1

/-- The two-attempt strategy. -/
noncomputable def mkStrategy (c1 c1p1 c1m1 : Fin (N + 1)) (h3 : 3 < N + 2)
    (hd1 : Nat.dist c1p1 c1 = 1) (hd2 : Nat.dist c1m1 c1 = 1) : Strategy N :=
  fun {k} o =>
    match k with
    | 0 => colPath c1p1
    | 1 => step1 c1 c1p1 c1m1 h3 hd1 hd2 (o 0)
    | _ => colPath c1p1

lemma mkStrategy_zero (c1 c1p1 c1m1 : Fin (N + 1)) (h3 : 3 < N + 2)
    (hd1 : Nat.dist c1p1 c1 = 1) (hd2 : Nat.dist c1m1 c1 = 1)
    (o : Fin 0 → Option (Cell N)) :
    (mkStrategy c1 c1p1 c1m1 h3 hd1 hd2) (k := 0) o = colPath c1p1 := rfl

lemma mkStrategy_one (c1 c1p1 c1m1 : Fin (N + 1)) (h3 : 3 < N + 2)
    (hd1 : Nat.dist c1p1 c1 = 1) (hd2 : Nat.dist c1m1 c1 = 1)
    (o : Fin 1 → Option (Cell N)) :
    (mkStrategy c1 c1p1 c1m1 h3 hd1 hd2) (k := 1) o =
      step1 c1 c1p1 c1m1 h3 hd1 hd2 (o 0) := rfl

lemma play_zero (s : Strategy N) (m : MonsterData N) : s.play m 0 = Fin.elim0 := rfl

lemma play_one (s : Strategy N) (m : MonsterData N) :
    s.play m 1 = Fin.snoc (s.play m 0) ((s (s.play m 0)).firstMonster m) := rfl

lemma play_two (s : Strategy N) (m : MonsterData N) :
    s.play m 2 = Fin.snoc (s.play m 1) ((s (s.play m 1)).firstMonster m) := rfl

/-- The main general statement: for `N ≥ 2` and an interior column `c1`, two attempts suffice. -/
theorem general (N : ℕ) (hN : 2 ≤ N) (c1 : Fin (N + 1)) (h0 : c1 ≠ 0)
    (hlast : c1 ≠ Fin.last N) :
    ∃ s : Strategy N, ∀ m : MonsterData N,
      ((1 : Fin (N + 2)), c1) ∈ MonsterData.monsterCells m → Strategy.WinsIn s m 2 := by
  have h0' : c1.val ≠ 0 := fun h => h0 (Fin.ext h)
  have hlast' : c1.val ≠ N := fun h => hlast (Fin.ext h)
  have hc1_ge : 1 ≤ c1.val := Nat.one_le_iff_ne_zero.mpr h0'
  have h3 : 3 < N + 2 := by omega
  have hd1 : Nat.dist (nextCol c1 hlast') c1 = 1 := dist_nextCol c1 hlast'
  have hd2 : Nat.dist (prevCol c1 h0') c1 = 1 := dist_prevCol c1 h0'
  refine ⟨mkStrategy c1 (nextCol c1 hlast') (prevCol c1 h0') h3 hd1 hd2, ?_⟩
  intro m hm
  -- The monster of row 1 is in column c1.
  obtain ⟨x1, hx1eq⟩ := hm
  have hx1col : m x1 = c1 := congrArg Prod.snd hx1eq
  have hx1val : (x1 : Fin (N + 2)).val = 1 := by
    have := congrArg (fun p : Cell N => p.1.val) hx1eq
    simpa using this
  set s : Strategy N := mkStrategy c1 (nextCol c1 hlast') (prevCol c1 h0') h3 hd1 hd2
  have hs0 : s (s.play m 0) = colPath (nextCol c1 hlast') := by
    rw [show s = mkStrategy c1 (nextCol c1 hlast') (prevCol c1 h0') h3 hd1 hd2 from rfl,
      mkStrategy_zero]
  by_cases hobs : (colPath (nextCol c1 hlast')).firstMonster m = none
  · -- The first attempt reaches the last row.
    refine Set.mem_range.mpr ⟨Fin.castSucc (Fin.last 0), ?_⟩
    rw [play_two, Fin.snoc_castSucc, play_one, Fin.snoc_last, hs0, hobs]
  · -- The first attempt dies; analyse where.
    obtain ⟨y, hy⟩ : ∃ y, (colPath (nextCol c1 hlast')).firstMonster m = some y := by
      cases h : (colPath (nextCol c1 hlast')).firstMonster m with
      | none => exact absurd h hobs
      | some y => exact ⟨y, rfl⟩
    have hycells : y ∈ (colPath (nextCol c1 hlast')).cells :=
      mem_cells_of_firstMonster_eq_some hy
    have hymon : y ∈ m.monsterCells :=
      mem_monsterCells_of_firstMonster_eq_some hy
    obtain ⟨xu, hxueq⟩ := hymon
    have hxucol : m xu = y.2 := congrArg Prod.snd hxueq
    have hxuroweq : (xu : Fin (N + 2)) = y.1 := congrArg Prod.fst hxueq
    have hxuval : (xu : Fin (N + 2)).val = y.1.val := congrArg Fin.val hxuroweq
    -- y is in column c1+1
    have hycol : y.2 = nextCol c1 hlast' := by
      have hy' : y ∈ List.ofFn (fun r : Fin (N + 2) =>
          mkCell r (nextCol c1 hlast')) := hycells
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp hy'
      rw [← hi]
    have hxucol' : m xu = nextCol c1 hlast' := by rw [hxucol, hycol]
    -- bounds on the row of y
    have hybounds := interiorRow_val_bounds xu
    have hyge1 : 1 ≤ y.1.val := by rw [← hxuval]; exact hybounds.1
    have hyle : y.1.val ≤ N := by rw [← hxuval]; exact hybounds.2
    have hyne1 : y.1.val ≠ 1 := by
      intro h1
      have hx1row : (x1 : Fin (N + 2)) = (xu : Fin (N + 2)) := by
        apply Fin.ext
        rw [hx1val, hxuval, h1]
      have hx1x : x1 = xu := Subtype.ext hx1row
      have : m x1 = m xu := by rw [hx1x]
      rw [hx1col, hxucol, hycol] at this
      have hvals := congrArg Fin.val this
      simp only [nextCol_val] at hvals
      omega
    have hyge2 : 2 ≤ y.1.val := by omega
    -- the observation at attempt 1
    have hobs1 : (s.play m 1) (Fin.last 0) = some y := by
      rw [play_one, Fin.snoc_last, hs0, hy]
    have hstep : s (s.play m 1) =
        step1 c1 (nextCol c1 hlast') (prevCol c1 h0') h3 hd1 hd2 (some y) := by
      change step1 c1 (nextCol c1 hlast') (prevCol c1 h0') h3 hd1 hd2
        ((s.play m 1) (Fin.last 0)) = _
      rw [hobs1]
    refine Set.mem_range.mpr ⟨Fin.last 1, ?_⟩
    rw [play_two, Fin.snoc_last, hstep]
    have hycond : y.2 = nextCol c1 hlast' ∧ 2 ≤ y.1.val ∧ y.1.val ≤ N :=
      ⟨hycol, hyge2, hyle⟩
    simp only [step1]
    rw [dif_pos hycond]
    by_cases h2 : y.1.val = 2
    · rw [dif_pos h2]
      apply firstMonster_turnPath_none
      intro i
      by_cases hlt : i.val < 3
      · rw [dif_pos hlt]
        have hi012 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
        rcases hi012 with h0i | h1i | h2i
        · simp only [h0i]
          exact not_mem_of_val_zero rfl
        · simp only [h1i]
          refine not_mem_of_row_eq_of_col_ne hx1col (ne_of_val_ne ?_) (Fin.ext ?_)
          · simp only [prevCol_val]
            omega
          · simp [hx1val]
        · simp only [h2i]
          have hxu2 : (xu : Fin (N + 2)).val = 2 := by rw [hxuval, h2]
          refine not_mem_of_row_eq_of_col_ne hxucol' (ne_of_val_ne ?_) (Fin.ext ?_)
          · simp only [prevCol_val, nextCol_val]
            omega
          · simp [hxu2]
      · rw [dif_neg hlt]
        refine not_mem_of_col_eq_of_row_ne hx1col ?_
        intro heq
        have hv : i.val - 1 = (x1 : Fin (N + 2)).val := congrArg Fin.val heq
        simp only [hx1val] at hv
        omega
    · rw [dif_neg h2]
      apply firstMonster_turnPath_none
      intro i
      by_cases hlt : i.val < y.1.val
      · rw [dif_pos hlt]
        refine not_mem_of_col_eq_of_row_ne hxucol' ?_
        intro heq
        have hv : i.val = (xu : Fin (N + 2)).val := congrArg Fin.val heq
        rw [hxuval] at hv
        omega
      · rw [dif_neg hlt]
        refine not_mem_of_col_eq_of_row_ne hx1col ?_
        intro heq
        have hv : i.val - 1 = (x1 : Fin (N + 2)).val := congrArg Fin.val heq
        simp only [hx1val] at hv
        omega

end Submission.Obl.two_attempts_of_interior

/-- Two further attempts suffice once the monster in row 1 is known to be in an
interior column. -/
theorem Submission.two_attempts_of_interior :
    ∀ c1 : Fin 2023, c1 ≠ 0 → c1 ≠ 2022 →
      ∃ s : Imo2024P5.Strategy 2022, ∀ m : Imo2024P5.MonsterData 2022,
        ((1 : Fin 2024), c1) ∈ Imo2024P5.MonsterData.monsterCells m →
          Imo2024P5.Strategy.WinsIn s m 2 := by
  intro c1 h0 hlast
  exact Submission.Obl.two_attempts_of_interior.general 2022 (by norm_num) c1 h0
    (by simpa using hlast)
