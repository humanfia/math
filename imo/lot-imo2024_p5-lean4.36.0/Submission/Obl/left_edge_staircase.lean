import Mathlib
import ChallengeDeps
import Submission.Obl.no_two_attempts
import Submission.Obl.two_attempts_of_interior
set_option linter.unusedVariables false

/-!
# `Submission.left_edge_staircase`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.left_edge_staircase`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/left_edge_staircase/`
belong to this obligation.
-/

namespace Submission.Obl.left_edge_staircase

open Imo2024P5
open Submission.Obl.no_two_attempts
open Submission.Obl.two_attempts_of_interior
attribute [local instance] Classical.propDecidable

/-! ### Cells written with `Fin.ofNat` -/

/-- The cell `(r, c)` of the board, written with `Fin.ofNat`. -/
abbrev cell (r c : ℕ) : Cell 2022 := ((Fin.ofNat 2024 r, Fin.ofNat 2023 c) : Cell 2022)

lemma cell_fst (r c : ℕ) : (cell r c).1 = Fin.ofNat 2024 r := rfl

lemma cell_snd (r c : ℕ) : (cell r c).2 = Fin.ofNat 2023 c := rfl

lemma cell_fst_val {r c : ℕ} (hr : r < 2024) : (cell r c).1.val = r := by
  rw [cell_fst, Fin.val_ofNat, Nat.mod_eq_of_lt hr]

lemma cell_snd_val {r c : ℕ} (hc : c < 2023) : (cell r c).2.val = c := by
  rw [cell_snd, Fin.val_ofNat, Nat.mod_eq_of_lt hc]

lemma cell_col_ne {r c c' : ℕ} (hc : c < 2023) (hc' : c' < 2023) (h : c ≠ c') :
    cell r c ≠ cell r c' := by
  intro heq
  apply h
  have h' := congrArg (fun x : Cell 2022 => x.2.val) heq
  rwa [cell_snd_val hc, cell_snd_val hc'] at h'

/-! ### The staircase -/

/-- The `r`-th block of the staircase: the cells `(r,r)` and `(r,r+1)`. -/
def blk (r : ℕ) : List (Cell 2022) := [cell r r, cell r (r+1)]

/-- The first `n` blocks of the staircase. -/
def blocks : ℕ → List (Cell 2022)
  | 0 => []
  | n + 1 => blocks n ++ blk n

/-- The cells of the staircase path. -/
def stair : List (Cell 2022) := blocks 2022 ++ [cell 2022 2022, cell 2023 2022]

lemma blocks_succ (n : ℕ) : blocks (n + 1) = blocks n ++ blk n := rfl

lemma stair_def : stair = blocks 2022 ++ [cell 2022 2022, cell 2023 2022] := rfl

lemma mem_blk {x : Cell 2022} {n : ℕ} :
    x ∈ blk n ↔ x = cell n n ∨ x = cell n (n+1) := by
  simp [blk]

lemma mem_blocks {x : Cell 2022} {n : ℕ} :
    x ∈ blocks n ↔ ∃ r, r < n ∧ (x = cell r r ∨ x = cell r (r+1)) := by
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
    rw [blocks_succ, List.mem_append, ih, mem_blk]
    constructor
    · rintro (⟨r, hr, h⟩ | h | h)
      · exact ⟨r, by omega, h⟩
      · exact ⟨n, by omega, Or.inl h⟩
      · exact ⟨n, by omega, Or.inr h⟩
    · rintro ⟨r, hr, h⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | heq
      · exact Or.inl ⟨r, hlt, h⟩
      · rcases h with h | h
        · rw [heq] at h
          exact Or.inr (Or.inl h)
        · rw [heq] at h
          exact Or.inr (Or.inr h)

lemma mem_stair {x : Cell 2022} :
    x ∈ stair ↔ x ∈ blocks 2022 ∨ x = cell 2022 2022 ∨ x = cell 2023 2022 := by
  rw [stair_def, List.mem_append, List.mem_cons, List.mem_singleton]

lemma row_val_lt_of_mem_blocks {x : Cell 2022} {n : ℕ} (hn : n ≤ 2022)
    (hx : x ∈ blocks n) : x.1.val < n := by
  obtain ⟨r, hr, h | h⟩ := mem_blocks.mp hx
  · rw [h, cell_fst_val (by omega)]
    exact hr
  · rw [h, cell_fst_val (by omega)]
    exact hr

/-! ### The staircase is a prefix of itself at every block -/

lemma blocks_prefix : ∀ (n u : ℕ), u ≤ n → blocks u <+: blocks n := by
  intro n
  induction n with
  | zero =>
    intro u hu
    have hu0 : u = 0 := Nat.le_zero.mp hu
    subst hu0
    exact List.prefix_refl _
  | succ n ih =>
    intro u hu
    rcases Nat.lt_or_eq_of_le hu with hlt | heq
    · have hu' : u ≤ n := Nat.lt_succ_iff.mp hlt
      exact (ih u hu').trans (List.prefix_append _ _)
    · subst heq
      exact List.prefix_refl _

lemma blocks_prefix_stair {u : ℕ} (hu : u ≤ 2022) : blocks u <+: stair :=
  (blocks_prefix 2022 u hu).trans (by rw [stair_def]; exact List.prefix_append _ _)

lemma blocks_add_one_prefix_stair {u : ℕ} (hu : u ≤ 2021) : blocks (u+1) <+: stair :=
  blocks_prefix_stair (by omega)

lemma blocks_prefix_blk_stair {u : ℕ} (hu : u ≤ 2021) : blocks u ++ [cell u u] <+: stair := by
  have h1 : blocks u ++ [cell u u] <+: blocks u ++ blk u := by
    rw [blk]
    exact List.prefix_append_right_inj (blocks u) |>.mpr ⟨[cell u (u+1)], by simp⟩
  exact h1.trans (blocks_add_one_prefix_stair hu)

/-! ### Adjacency -/

lemma adjacent_same_row {r c c' : ℕ} (hc : c < 2023) (hc' : c' < 2023)
    (hd : Nat.dist c c' = 1) : Adjacent (cell r c) (cell r c') := by
  have h1 : (cell r c).1 = (cell r c').1 := rfl
  unfold Adjacent
  rw [h1, Nat.dist_self, Nat.zero_add, cell_snd_val hc, cell_snd_val hc']
  exact hd

lemma adjacent_same_col {r r' c : ℕ} (hr : r < 2024) (hr' : r' < 2024)
    (hd : Nat.dist r r' = 1) : Adjacent (cell r c) (cell r' c) := by
  have h2 : (cell r c).2 = (cell r' c).2 := rfl
  unfold Adjacent
  rw [h2, Nat.dist_self, Nat.add_zero, cell_fst_val hr, cell_fst_val hr']
  exact hd

lemma dist_self_succ (n : ℕ) : Nat.dist n (n+1) = 1 := by
  simp only [Nat.dist]
  omega

lemma adjacent_blk (r : ℕ) (hr : r ≤ 2021) : Adjacent (cell r r) (cell r (r+1)) :=
  adjacent_same_row (by omega) (by omega) (dist_self_succ r)

lemma blk_chain (r : ℕ) (hr : r ≤ 2021) : (blk r).IsChain Adjacent := by
  rw [blk, List.isChain_pair]
  exact adjacent_blk r hr

lemma head?_blocks_one : (blocks 1).head? = some (cell 0 0) := by
  rw [show blocks 1 = blk 0 from rfl]
  rfl

lemma getLast?_blocks_succ (n : ℕ) : (blocks (n+1)).getLast? = some (cell n (n+1)) := by
  rw [blocks_succ, List.getLast?_append]
  rw [show blk n = [cell n n, cell n (n+1)] from rfl]
  rfl

lemma getLast?_blocks_pos {n : ℕ} (hn : 0 < n) :
    (blocks n).getLast? = some (cell (n-1) n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  rw [getLast?_blocks_succ]
  simp only [Nat.add_sub_cancel]

lemma blocks_chain : ∀ n, n ≤ 2022 → (blocks n).IsChain Adjacent := by
  intro n
  induction n with
  | zero => intro _; exact List.isChain_nil
  | succ n ih =>
    intro hn
    have hn' : n ≤ 2022 := by omega
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      rw [show blocks (0+1) = blk 0 from rfl]
      exact blk_chain 0 (by norm_num)
    · rw [blocks_succ]
      refine List.IsChain.append (ih hn') (blk_chain n (by omega)) ?_
      intro x hx y hy
      rw [getLast?_blocks_pos hpos] at hx
      simp only [Option.mem_some_iff] at hx
      rw [show blk n = [cell n n, cell n (n+1)] from rfl] at hy
      simp only [List.head?_cons, Option.mem_some_iff] at hy
      rw [← hx, ← hy]
      exact adjacent_same_col (by omega) (by omega) (by
        simp only [Nat.dist]
        omega)

lemma stair_chain : stair.IsChain Adjacent := by
  rw [stair_def]
  refine List.IsChain.append (blocks_chain 2022 (le_refl _)) ?_ ?_
  · rw [List.isChain_pair]
    exact adjacent_same_col (by norm_num) (by norm_num) (by norm_num [Nat.dist])
  · intro x hx y hy
    rw [getLast?_blocks_pos (by norm_num)] at hx
    simp only [Option.mem_some_iff] at hx
    simp only [List.head?_cons, Option.mem_some_iff] at hy
    rw [← hx, ← hy]
    exact adjacent_same_col (by norm_num) (by norm_num) (by norm_num [Nat.dist])

lemma stair_ne_nil : stair ≠ [] := by
  rw [stair_def]
  simp

lemma stair_head? : stair.head? = some (cell 0 0) := by
  obtain ⟨t, ht⟩ : ∃ t, blocks 1 ++ t = stair :=
    blocks_prefix_stair (by norm_num : 1 ≤ 2022)
  rw [← ht, List.head?_append, head?_blocks_one]
  rfl

lemma stair_head_row (hne : stair ≠ []) : (stair.head hne).1 = 0 := by
  have h := List.head?_eq_some_head hne
  rw [stair_head?, Option.some.injEq] at h
  rw [← h, cell_fst]
  apply Fin.ext
  rw [Fin.val_ofNat, Nat.zero_mod]
  rfl

lemma stair_getLast? : stair.getLast? = some (cell 2023 2022) := by
  rw [stair_def, List.getLast?_append]
  rfl

lemma stair_last_row (hne : stair ≠ []) : (stair.getLast hne).1 = Fin.last 2023 := by
  have h := List.getLast?_eq_some_getLast hne
  rw [stair_getLast?, Option.some.injEq] at h
  rw [← h, cell_fst]
  apply Fin.ext
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by norm_num)]
  rfl

/-- The staircase path. -/
def stairPath : Path 2022 where
  cells := stair
  nonempty := stair_ne_nil
  head_first_row := stair_head_row _
  last_last_row := stair_last_row _
  valid_move_seq := stair_chain

/-! ### The first monster and prefixes of the staircase -/

lemma firstMonster_stairPath (m : MonsterData 2022) :
    stairPath.firstMonster m = stair.find? (fun x => (x ∈ m.monsterCells : Bool)) := rfl

/-- If `q` is a prefix of `l` and `l`'s first `p`-element is `b ∉ q`, then `q` has no
`p`-element. -/
lemma find?_eq_none_of_isPrefix_of_not_mem {α : Type*} {p : α → Bool} {l q : List α} {b : α}
    (hq : q <+: l) (hfind : l.find? p = some b) (hb : b ∉ q) : q.find? p = none := by
  cases hqf : q.find? p with
  | none => rfl
  | some a =>
    exfalso
    have hqa : a ∈ q := List.mem_of_find?_eq_some hqf
    obtain ⟨ha1, as, bs, hsplit, has⟩ := List.find?_eq_some_iff_append.mp hqf
    obtain ⟨t, ht⟩ := hq
    have hlsplit : l = as ++ a :: (bs ++ t) := by
      rw [← ht, hsplit, List.append_assoc]
      rfl
    have hlf : l.find? p = some a := by
      rw [List.find?_eq_some_iff_append]
      exact ⟨ha1, as, bs ++ t, hlsplit, has⟩
    rw [hfind] at hlf
    have hab : a = b := Option.some.inj hlf.symm
    exact hb (hab ▸ hqa)

lemma not_mem_of_find?_eq_none {l : List (Cell 2022)} {m : MonsterData 2022}
    (h : l.find? (fun x => (x ∈ m.monsterCells : Bool)) = none) :
    ∀ x ∈ l, x ∉ m.monsterCells := by
  rw [List.find?_eq_none] at h
  intro x hx hmem
  exact h x hx (by simpa using hmem)

/-! ### The shape of a monster on the staircase -/

lemma cell_row_one (c : ℕ) : (cell 1 c).1 = (1 : Fin 2024) := by
  apply Fin.ext
  rw [cell_fst_val (by norm_num : (1:ℕ) < 2024)]
  rfl

lemma cell_snd_one_ne_zero (r : ℕ) : (cell r 1).2 ≠ (0 : Fin 2023) := by
  intro h
  have hv : (cell r 1).2.val = (0 : Fin 2023).val := congrArg Fin.val h
  rw [cell_snd_val (c := 1) (by norm_num : (1:ℕ) < 2023)] at hv
  simp at hv

lemma cell_snd_two_ne_zero (r : ℕ) : (cell r 2).2 ≠ (0 : Fin 2023) := by
  intro h
  have hv : (cell r 2).2.val = (0 : Fin 2023).val := congrArg Fin.val h
  rw [cell_snd_val (c := 2) (by norm_num : (2:ℕ) < 2023)] at hv
  simp at hv

lemma eq_row_one_of_mem_monsterCells {m : MonsterData 2022} {x : Cell 2022}
    (h10 : ((1 : Fin 2024), (0 : Fin 2023)) ∈ m.monsterCells)
    (hx : x ∈ m.monsterCells) (hrow : x.1 = (1 : Fin 2024)) :
    x = ((1 : Fin 2024), (0 : Fin 2023)) := by
  obtain ⟨a, ha1, ha2⟩ := mem_monsterCells_iff.mp hx
  obtain ⟨a0, ha01, ha02⟩ := mem_monsterCells_iff.mp h10
  have ha01' : (a0 : Fin 2024) = (1 : Fin 2024) := by simpa using ha01
  have ha02' : m a0 = (0 : Fin 2023) := by simpa using ha02
  have hthis : (a : Fin 2024) = (a0 : Fin 2024) := by
    rw [ha1, hrow, ha01']
  have haa : a = a0 := Subtype.ext hthis
  have hxpair : x = ((a : Fin 2024), m a) := (Prod.ext ha1 ha2).symm
  rw [hxpair, haa, ha01', ha02']

lemma not_mem_monsterCells_row_one {m : MonsterData 2022} {x : Cell 2022}
    (h10 : ((1 : Fin 2024), (0 : Fin 2023)) ∈ m.monsterCells)
    (hrow : x.1 = (1 : Fin 2024)) (hcol : x.2 ≠ (0 : Fin 2023)) :
    x ∉ m.monsterCells := by
  intro hx
  exact hcol (by rw [eq_row_one_of_mem_monsterCells h10 hx hrow])

/-- A monster cell on the staircase is `(u,u)` with `2 ≤ u ≤ 2022` or `(u,u+1)` with
`2 ≤ u ≤ 2021`. -/
lemma shape_of_mem_stair_of_mem_monsterCells {m : MonsterData 2022} {x : Cell 2022}
    (h10 : ((1 : Fin 2024), (0 : Fin 2023)) ∈ m.monsterCells)
    (hstair : x ∈ stair) (hmon : x ∈ m.monsterCells) :
    (∃ u : ℕ, 2 ≤ u ∧ u ≤ 2022 ∧ x = cell u u) ∨
      (∃ u : ℕ, 2 ≤ u ∧ u ≤ 2021 ∧ x = cell u (u+1)) := by
  obtain ⟨a, ha1, ha2⟩ := mem_monsterCells_iff.mp hmon
  have hab := interiorRow_val_bounds a
  have hage : 1 ≤ (a : Fin 2024).val := hab.1
  have hale : (a : Fin 2024).val ≤ 2022 := hab.2
  rw [mem_stair] at hstair
  rcases hstair with h | h | h
  · obtain ⟨r, hr, hr' | hr'⟩ := mem_blocks.mp h
    · -- `x = cell r r`
      have har : (a : Fin 2024).val = r := by
        rw [ha1, hr', cell_fst_val (by omega)]
      have hrne : r ≠ 1 := by
        intro hr1
        have hrow : x.1 = (1 : Fin 2024) := by
          rw [hr', hr1]
          exact cell_row_one 1
        have hcol : x.2 ≠ (0 : Fin 2023) := by
          rw [hr', hr1]
          exact cell_snd_one_ne_zero 1
        exact not_mem_monsterCells_row_one h10 hrow hcol hmon
      exact Or.inl ⟨r, by omega, by omega, hr'⟩
    · -- `x = cell r (r+1)`
      have har : (a : Fin 2024).val = r := by
        rw [ha1, hr', cell_fst_val (by omega)]
      have hrne : r ≠ 1 := by
        intro hr1
        have hrow : x.1 = (1 : Fin 2024) := by
          rw [hr', hr1]
          exact cell_row_one 2
        have hcol : x.2 ≠ (0 : Fin 2023) := by
          rw [hr', hr1]
          exact cell_snd_two_ne_zero 1
        exact not_mem_monsterCells_row_one h10 hrow hcol hmon
      exact Or.inr ⟨r, by omega, by omega, hr'⟩
  · exact Or.inl ⟨2022, by norm_num, by norm_num, h⟩
  · exfalso
    have har : (a : Fin 2024).val = 2023 := by
      rw [ha1, h, cell_fst_val (by norm_num)]
    omega

/-- The main statement: the staircase works as the first attempt. -/
theorem main : ∃ p : Imo2024P5.Path 2022, ∀ m : Imo2024P5.MonsterData 2022, (((1 : Fin 2024), (0 : Fin 2023)) : Imo2024P5.Cell 2022) ∈ Imo2024P5.MonsterData.monsterCells m → (Imo2024P5.Path.firstMonster p m = none ∨ (∃ u : ℕ, 2 ≤ u ∧ u ≤ 2022 ∧ Imo2024P5.Path.firstMonster p m = some ((Fin.ofNat 2024 u, Fin.ofNat 2023 u) : Imo2024P5.Cell 2022) ∧ (∀ r : ℕ, 1 ≤ r → r ≤ u - 1 → (((Fin.ofNat 2024 r), (Fin.ofNat 2023 r)) : Imo2024P5.Cell 2022) ∉ Imo2024P5.MonsterData.monsterCells m ∧ (((Fin.ofNat 2024 r), (Fin.ofNat 2023 (r + 1))) : Imo2024P5.Cell 2022) ∉ Imo2024P5.MonsterData.monsterCells m)) ∨ (∃ u : ℕ, 2 ≤ u ∧ u ≤ 2021 ∧ Imo2024P5.Path.firstMonster p m = some ((Fin.ofNat 2024 u, Fin.ofNat 2023 (u + 1)) : Imo2024P5.Cell 2022) ∧ (∀ r : ℕ, 1 ≤ r → r ≤ u - 1 → (((Fin.ofNat 2024 r), (Fin.ofNat 2023 r)) : Imo2024P5.Cell 2022) ∉ Imo2024P5.MonsterData.monsterCells m ∧ (((Fin.ofNat 2024 r), (Fin.ofNat 2023 (r + 1))) : Imo2024P5.Cell 2022) ∉ Imo2024P5.MonsterData.monsterCells m) ∧ (((Fin.ofNat 2024 u), (Fin.ofNat 2023 u)) : Imo2024P5.Cell 2022) ∉ Imo2024P5.MonsterData.monsterCells m)) := by
  refine ⟨stairPath, ?_⟩
  intro m h10
  have hfm : stairPath.firstMonster m =
      stair.find? (fun x => (x ∈ m.monsterCells : Bool)) := rfl
  cases hfind : stair.find? (fun x => (x ∈ m.monsterCells : Bool)) with
  | none =>
    left
    rw [hfm, hfind]
  | some b =>
    have hbmem : b ∈ m.monsterCells := by
      have h := List.find?_some hfind
      simpa using h
    have hbstair : b ∈ stair := List.mem_of_find?_eq_some hfind
    rcases shape_of_mem_stair_of_mem_monsterCells h10 hbstair hbmem with
      ⟨u, hu2, hule, hb⟩ | ⟨u, hu2, hule, hb⟩
    · -- the first monster is `(u,u)`
      right; left
      refine ⟨u, hu2, hule, ?_, ?_⟩
      · rw [hfm, hfind, hb]
      · intro r hr1 hrle
        have hru : r < u := by omega
        have hpre : blocks u <+: stair := blocks_prefix_stair (by omega)
        have hbnot : b ∉ blocks u := by
          rw [hb]
          intro hmem
          have hlt := row_val_lt_of_mem_blocks (n := u) (by omega) hmem
          rw [cell_fst_val (by omega)] at hlt
          omega
        have hq := find?_eq_none_of_isPrefix_of_not_mem hpre hfind hbnot
        have hfree := not_mem_of_find?_eq_none hq
        exact ⟨hfree _ (mem_blocks.mpr ⟨r, hru, Or.inl rfl⟩),
          hfree _ (mem_blocks.mpr ⟨r, hru, Or.inr rfl⟩)⟩
    · -- the first monster is `(u,u+1)`
      right; right
      refine ⟨u, hu2, hule, ?_, ?_, ?_⟩
      · rw [hfm, hfind, hb]
      · intro r hr1 hrle
        have hru : r < u := by omega
        have hpre : blocks u ++ [cell u u] <+: stair := blocks_prefix_blk_stair (by omega)
        have hbnot : b ∉ blocks u ++ [cell u u] := by
          rw [hb]
          intro hmem
          rw [List.mem_append, List.mem_singleton] at hmem
          rcases hmem with hmem | hmem
          · have hlt := row_val_lt_of_mem_blocks (n := u) (by omega) hmem
            rw [cell_fst_val (by omega)] at hlt
            omega
          · exact cell_col_ne (by omega : u + 1 < 2023) (by omega : u < 2023)
              (by omega : u + 1 ≠ u) hmem
        have hq := find?_eq_none_of_isPrefix_of_not_mem hpre hfind hbnot
        have hfree := not_mem_of_find?_eq_none hq
        exact ⟨hfree _ (List.mem_append.mpr (Or.inl (mem_blocks.mpr ⟨r, hru, Or.inl rfl⟩))),
          hfree _ (List.mem_append.mpr (Or.inl (mem_blocks.mpr ⟨r, hru, Or.inr rfl⟩)))⟩
      · have hpre : blocks u ++ [cell u u] <+: stair := blocks_prefix_blk_stair (by omega)
        have hbnot : b ∉ blocks u ++ [cell u u] := by
          rw [hb]
          intro hmem
          rw [List.mem_append, List.mem_singleton] at hmem
          rcases hmem with hmem | hmem
          · have hlt := row_val_lt_of_mem_blocks (n := u) (by omega) hmem
            rw [cell_fst_val (by omega)] at hlt
            omega
          · exact cell_col_ne (by omega : u + 1 < 2023) (by omega : u < 2023)
              (by omega : u + 1 ≠ u) hmem
        have hq := find?_eq_none_of_isPrefix_of_not_mem hpre hfind hbnot
        exact not_mem_of_find?_eq_none hq _ (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))

end Submission.Obl.left_edge_staircase

theorem Submission.left_edge_staircase : ∃ p : Imo2024P5.Path 2022, ∀ m : Imo2024P5.MonsterData 2022, (((1 : Fin 2024), (0 : Fin 2023)) : Imo2024P5.Cell 2022) ∈ Imo2024P5.MonsterData.monsterCells m → (Imo2024P5.Path.firstMonster p m = none ∨ (∃ u : ℕ, 2 ≤ u ∧ u ≤ 2022 ∧ Imo2024P5.Path.firstMonster p m = some ((Fin.ofNat 2024 u, Fin.ofNat 2023 u) : Imo2024P5.Cell 2022) ∧ (∀ r : ℕ, 1 ≤ r → r ≤ u - 1 → (((Fin.ofNat 2024 r), (Fin.ofNat 2023 r)) : Imo2024P5.Cell 2022) ∉ Imo2024P5.MonsterData.monsterCells m ∧ (((Fin.ofNat 2024 r), (Fin.ofNat 2023 (r + 1))) : Imo2024P5.Cell 2022) ∉ Imo2024P5.MonsterData.monsterCells m)) ∨ (∃ u : ℕ, 2 ≤ u ∧ u ≤ 2021 ∧ Imo2024P5.Path.firstMonster p m = some ((Fin.ofNat 2024 u, Fin.ofNat 2023 (u + 1)) : Imo2024P5.Cell 2022) ∧ (∀ r : ℕ, 1 ≤ r → r ≤ u - 1 → (((Fin.ofNat 2024 r), (Fin.ofNat 2023 r)) : Imo2024P5.Cell 2022) ∉ Imo2024P5.MonsterData.monsterCells m ∧ (((Fin.ofNat 2024 r), (Fin.ofNat 2023 (r + 1))) : Imo2024P5.Cell 2022) ∉ Imo2024P5.MonsterData.monsterCells m) ∧ (((Fin.ofNat 2024 u), (Fin.ofNat 2023 u)) : Imo2024P5.Cell 2022) ∉ Imo2024P5.MonsterData.monsterCells m)) := by
  exact Submission.Obl.left_edge_staircase.main
