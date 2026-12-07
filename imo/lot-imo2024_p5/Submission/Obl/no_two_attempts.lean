import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.no_two_attempts`

No strategy guarantees reaching the last row within two attempts: for every strategy there
is a monster placement under which both of its first two attempts meet a monster.

The first attempt of a strategy is deterministic (its observation is empty), so it is a fixed
path `P1`.  Its first cell in row `1` is some `x = (1, c0)`; placing a monster there makes all
of `P1`'s earlier cells monster-free (they lie in row 0), so the first observation is exactly
`x`.  The second attempt is then a fixed path `P2`.  If `P2` visits `x` we are done; otherwise
the first cell of `P2` in row `2` is `(2, c2)` with `c2 ≠ c0` and its predecessor in `P2` is
`(1, c2)`; placing monsters at `(1, c0)` and `(2, c2)` makes both attempts meet a monster.
-/

namespace Submission.Obl.no_two_attempts

open Imo2024P5

variable {N : ℕ}

/-! ### Rows of a chain of adjacent cells -/

lemma row_le_succ_of_adjacent {x y : Cell N} (h : Adjacent x y) :
    y.1.val ≤ x.1.val + 1 := by
  simp only [Adjacent, Nat.dist] at h
  omega

lemma succ_le_row_of_adjacent {x y : Cell N} (h : Adjacent x y) :
    x.1.val ≤ y.1.val + 1 := by
  simp only [Adjacent, Nat.dist] at h
  omega

lemma row_eq_of_adjacent_of_dist_eq_one {x y : Cell N} (h : Adjacent x y)
    (hrow : Nat.dist x.1.val y.1.val = 1) : x.2 = y.2 := by
  simp only [Adjacent, Nat.dist] at h hrow
  have h2 : x.2.val = y.2.val := by omega
  exact Fin.ext h2

lemma head?_eq_some_head {l : List (Cell N)} (h : l ≠ []) : l.head? = some (l.head h) := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => rfl

/-- A chain of adjacent cells whose head lies below `k` and which avoids row `k` never
reaches row `k`: all its rows are below `k`. -/
lemma lt_of_isChain_no_row : ∀ {l : List (Cell N)} {k : ℕ}, l.IsChain Adjacent →
    (∀ c, l.head? = some c → c.1.val < k) →
    (∀ c ∈ l, c.1.val ≠ k) → ∀ c ∈ l, c.1.val < k
  | [], k, _, _, _, c, hc => by simp at hc
  | a :: [], k, _, hhead, _, c, hc => by
      rw [List.mem_singleton] at hc
      rw [hc]
      exact hhead a rfl
  | a :: b :: t, k, hch, hhead, hno, c, hc => by
      have ha : a.1.val < k := hhead a rfl
      have hsplit := List.isChain_cons_cons.mp hch
      have hb : b.1.val < k := by
        have h1 : b.1.val ≤ a.1.val + 1 := row_le_succ_of_adjacent hsplit.1
        have h2 : b.1.val ≠ k := hno b (by simp)
        omega
      have hhead' : ∀ c, (b :: t).head? = some c → c.1.val < k := by
        intro c hc'
        rw [List.head?_cons, Option.some.injEq] at hc'
        rw [← hc']
        exact hb
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ha
      · exact lt_of_isChain_no_row hsplit.2 hhead'
          (fun c hc => hno c (List.mem_cons_of_mem a hc)) c hc

/-- The first cell of a chain (whose head lies in row `0` and whose last cell lies at or
beyond row `k`) that lies in row `k`; every previous cell lies below row `k`. -/
lemma exists_first_row {l : List (Cell N)} {k : ℕ} (hk : 0 < k) (hch : l.IsChain Adjacent)
    (hne : l ≠ []) (hhead : (l.head hne).1.val = 0) (hlast : k ≤ (l.getLast hne).1.val) :
    ∃ x as bs, l = as ++ x :: bs ∧ x.1.val = k ∧ (∀ a ∈ as, a.1.val < k) := by
  have hex : ∃ c ∈ l, c.1.val = k := by
    by_contra h
    push_neg at h
    have hlt := lt_of_isChain_no_row (l := l) (k := k) hch
      (fun c hc => by
        rw [head?_eq_some_head hne, Option.some.injEq] at hc
        rw [← hc]
        omega) h
    have := hlt _ (List.getLast_mem hne)
    omega
  obtain ⟨x, hx⟩ : ∃ x, l.find? (fun c => decide (c.1.val = k)) = some x := by
    have his : (l.find? (fun c => decide (c.1.val = k))).isSome := by
      rw [List.find?_isSome]
      obtain ⟨c, hc, h1⟩ := hex
      exact ⟨c, hc, by simp [h1]⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp his
    exact ⟨x, hx⟩
  obtain ⟨hx1, as, bs, hsplit, hno⟩ := List.find?_eq_some_iff_append.mp hx
  have hxrow : x.1.val = k := by simpa using hx1
  have hno' : ∀ a ∈ as, a.1.val ≠ k := by
    intro a ha
    have := hno a ha
    simpa using this
  have hprefix : as <+: l := hsplit ▸ List.prefix_append as (x :: bs)
  have hchAs : as.IsChain Adjacent := hch.prefix hprefix
  have hheadAs : ∀ c, as.head? = some c → c.1.val < k := by
    intro c hc
    have hl : l.head? = some c := by
      rw [hsplit, List.head?_append, hc]
      simp
    rw [head?_eq_some_head hne, Option.some.injEq] at hl
    rw [← hl]
    omega
  have hall : ∀ a ∈ as, a.1.val < k := by
    intro a ha
    exact lt_of_isChain_no_row (l := as) (k := k) hchAs hheadAs hno' a ha
  exact ⟨x, as, bs, hsplit, hxrow, hall⟩

/-! ### Monster cells -/

lemma mem_monsterCells_iff {m : MonsterData N} {c : Cell N} :
    c ∈ m.monsterCells ↔ ∃ (r : InteriorRow N), (r : Fin (N + 2)) = c.1 ∧ m r = c.2 := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r, congrArg Prod.fst hr, congrArg Prod.snd hr⟩
  · rintro ⟨r, h1, h2⟩
    have hrc : ((r : Fin (N + 2)), m r) = c := by rw [h1, h2]
    rw [← hrc]
    exact ⟨r, rfl⟩

lemma monsterCells_row_ge {m : MonsterData N} {c : Cell N} (h : c ∈ m.monsterCells) :
    1 ≤ c.1.val := by
  obtain ⟨r, h1, _⟩ := mem_monsterCells_iff.mp h
  rw [← h1]
  exact r.property.1

lemma monsterCells_row_le {m : MonsterData N} {c : Cell N} (h : c ∈ m.monsterCells) :
    c.1.val ≤ N := by
  obtain ⟨r, h1, _⟩ := mem_monsterCells_iff.mp h
  rw [← h1]
  exact r.property.2

lemma not_mem_monsterCells_of_row_zero {m : MonsterData N} {c : Cell N} (h : c.1.val = 0) :
    c ∉ m.monsterCells := by
  intro hc
  have := monsterCells_row_ge hc
  omega

/-- If the cells before `x` in a list are monster-free and `x` is a monster, then the first
monster on the list is `x`. -/
lemma firstMonster_eq_some {m : MonsterData N} {p : Path N} {x : Cell N}
    {as bs : List (Cell N)} (hsplit : p.cells = as ++ x :: bs)
    (hx : x ∈ m.monsterCells) (has : ∀ a ∈ as, a ∉ m.monsterCells) :
    p.firstMonster m = some x := by
  unfold Path.firstMonster
  rw [hsplit, List.find?_eq_some_iff_append]
  refine ⟨?_, as, bs, rfl, ?_⟩
  · simpa using hx
  · intro a ha
    simp [has a ha]

/-- A path that visits a monster meets a monster. -/
lemma firstMonster_ne_none_of_mem {m : MonsterData N} {p : Path N} {c : Cell N}
    (hc : c ∈ p.cells) (hm : c ∈ m.monsterCells) : p.firstMonster m ≠ none := by
  unfold Path.firstMonster
  intro h
  rw [List.find?_eq_none] at h
  exact h c hc (by simpa using hm)

/-! ### Rows as elements of `InteriorRow` -/

/-- The interior row `1`. -/
def rowOne (N : ℕ) (hN : 1 ≤ N) : InteriorRow N :=
  ⟨⟨1, by omega⟩, by
    rw [Set.mem_Icc]
    constructor <;> simp [Fin.le_def] <;> omega⟩

/-- The interior row `2`. -/
def rowTwo (N : ℕ) (hN : 2 ≤ N) : InteriorRow N :=
  ⟨⟨2, by omega⟩, by
    rw [Set.mem_Icc]
    constructor <;> simp [Fin.le_def] <;> omega⟩

@[simp] lemma val_rowOne (N : ℕ) (hN : 1 ≤ N) :
    ((rowOne N hN : InteriorRow N) : Fin (N + 2)).val = 1 := rfl

@[simp] lemma val_rowTwo (N : ℕ) (hN : 2 ≤ N) :
    ((rowTwo N hN : InteriorRow N) : Fin (N + 2)).val = 2 := rfl

/-! ### Monster placements with prescribed values -/

/-- The injection `InteriorRow N ↪ Fin (N+1)` sending row `r` to column `r - 1`. -/
def baseInj (N : ℕ) : InteriorRow N ↪ Fin (N + 1) where
  toFun r := ⟨r.val.val - 1, by
    have h1 : 1 ≤ r.val.val := r.property.1
    have h2 : r.val.val ≤ N := r.property.2
    omega⟩
  inj' r s h := by
    have h1 : 1 ≤ r.val.val := r.property.1
    have h2 : r.val.val ≤ N := r.property.2
    have h3 : 1 ≤ s.val.val := s.property.1
    have h4 : s.val.val ≤ N := s.property.2
    have h5 : r.val.val - 1 = s.val.val - 1 := congrArg Fin.val h
    have : r.val.val = s.val.val := by omega
    exact Subtype.ext (Fin.ext this)

lemma baseInj_val (N : ℕ) (r : InteriorRow N) : (baseInj N r).val = r.val.val - 1 := rfl

lemma baseInj_rowOne (N : ℕ) (hN : 1 ≤ N) : baseInj N (rowOne N hN) = 0 := by
  apply Fin.ext
  rw [baseInj_val]
  show (1 : ℕ) - 1 = (0 : Fin (N + 1)).val
  simp

lemma baseInj_rowTwo (N : ℕ) (hN : 2 ≤ N) : baseInj N (rowTwo N hN) = ⟨1, by omega⟩ := by
  apply Fin.ext
  rw [baseInj_val]
  show (2 : ℕ) - 1 = (⟨1, by omega⟩ : Fin (N + 1)).val
  simp

/-- A monster placement whose monster in row `1` is in column `c`. -/
lemma exists_monsterData_row1 (N : ℕ) (hN : 1 ≤ N) (c : Fin (N + 1)) :
    ∃ m : MonsterData N, m (rowOne N hN) = c := by
  let σ : Equiv.Perm (Fin (N + 1)) := Equiv.swap 0 c
  refine ⟨(baseInj N).trans σ.toEmbedding, ?_⟩
  show σ (baseInj N (rowOne N hN)) = c
  rw [baseInj_rowOne N hN]
  exact Equiv.swap_apply_left 0 c

/-- A monster placement whose monster in row `1` is in column `c₀` and whose monster in row
`2` is in column `c₁` (for distinct `c₀`, `c₁`). -/
lemma exists_monsterData_row1_row2 (N : ℕ) (hN : 2 ≤ N) {c₀ c₁ : Fin (N + 1)} (h : c₀ ≠ c₁) :
    ∃ m : MonsterData N, m (rowOne N (by omega)) = c₀ ∧ m (rowTwo N hN) = c₁ := by
  let one : Fin (N + 1) := ⟨1, by omega⟩
  have h1ne0 : one ≠ 0 := by
    intro hc
    have hv := congrArg Fin.val hc
    simp [one] at hv
  have h0ne1 : (0 : Fin (N + 1)) ≠ one := fun hc => h1ne0 hc.symm
  let τ : Equiv.Perm (Fin (N + 1)) := Equiv.swap 0 c₀
  let σ : Equiv.Perm (Fin (N + 1)) := (Equiv.swap (τ one) c₁) * τ
  have hτ0 : τ 0 = c₀ := Equiv.swap_apply_left 0 c₀
  have hτc : τ c₀ = 0 := Equiv.swap_apply_right 0 c₀
  have hτ1 : τ one ≠ c₀ := by
    by_cases h1 : one = c₀
    · rw [h1, hτc, ← h1]
      exact h0ne1
    · rw [show τ one = one from Equiv.swap_apply_of_ne_of_ne h1ne0 h1]
      exact h1
  refine ⟨(baseInj N).trans σ.toEmbedding, ?_, ?_⟩
  · show σ (baseInj N (rowOne N (by omega))) = c₀
    rw [baseInj_rowOne]
    show (Equiv.swap (τ one) c₁ * τ) 0 = c₀
    rw [Equiv.Perm.mul_apply, hτ0]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hτ1) h
  · show σ (baseInj N (rowTwo N hN)) = c₁
    rw [baseInj_rowTwo]
    show (Equiv.swap (τ one) c₁ * τ) one = c₁
    rw [Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_left (τ one) c₁

/-! ### The first two attempts of a strategy -/

lemma play_one (s : Strategy N) (m : MonsterData N) :
    s.play m 1 = fun _ => (s (s.play m 0)).firstMonster m := by
  rw [Strategy.play]
  exact Fin.snoc_zero _ _

lemma play_two_zero (s : Strategy N) (m : MonsterData N) :
    s.play m 2 0 = (s (s.play m 0)).firstMonster m := by
  have h : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
  rw [h, Strategy.play, Strategy.play]
  exact @Fin.snoc_castSucc 1 (fun _ => Option (Cell N)) _ _ _

lemma play_two_one (s : Strategy N) (m : MonsterData N) :
    s.play m 2 1 = (s (s.play m 1)).firstMonster m := by
  have h : (1 : Fin 2) = Fin.last 1 := rfl
  rw [h, Strategy.play]
  exact @Fin.snoc_last 1 (fun _ => Option (Cell N)) _ _

lemma winsIn_two_iff (s : Strategy N) (m : MonsterData N) :
    s.WinsIn m 2 ↔
      (s (s.play m 0)).firstMonster m = none ∨ (s (s.play m 1)).firstMonster m = none := by
  simp only [Strategy.WinsIn, Set.mem_range]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl (by rw [← play_two_zero]; exact hi)
    · exact Or.inr (by rw [← play_two_one]; exact hi)
  · rintro (h | h)
    · exact ⟨0, by rw [play_two_zero, h]⟩
    · exact ⟨1, by rw [play_two_one, h]⟩

end Submission.Obl.no_two_attempts

open Submission.Obl.no_two_attempts Imo2024P5 in
theorem Submission.no_two_attempts :
    ∀ s : Imo2024P5.Strategy 2022, ∃ m : Imo2024P5.MonsterData 2022,
      ¬ Imo2024P5.Strategy.WinsIn s m 2 := by
  intro s
  -- The path of the first attempt: its observation is empty, so it does not depend on the
  -- monster placement.
  let P1 : Path 2022 := s Fin.elim0
  have hP1eq : ∀ m : MonsterData 2022, s (s.play m 0) = P1 := fun m => rfl
  -- The first cell of `P1` in row `1`; all previous cells lie in row `0`.
  obtain ⟨x, as, bs, hsplit, hxrow, has0⟩ :=
    exists_first_row (l := P1.cells) (k := 1) (by omega) P1.valid_move_seq P1.nonempty
      (by rw [P1.head_first_row]; rfl)
      (by rw [P1.last_last_row]; simp)
  -- The path of the second attempt, given that the first observation is `x = (1, x.2)`.
  let P2 : Path 2022 := s (fun _ : Fin 1 => some x)
  -- Any monster placement with a monster at `(1, x.2)` makes `x` the first monster of `P1`,
  -- and hence makes the second attempt `P2`.
  have hxmem : ∀ m : MonsterData 2022, m (rowOne 2022 (by omega)) = x.2 →
      x ∈ m.monsterCells := by
    intro m hm
    apply mem_monsterCells_iff.mpr
    refine ⟨rowOne 2022 (by omega), ?_, hm⟩
    apply Fin.ext
    simp [hxrow]
  have hnotmem : ∀ m : MonsterData 2022, ∀ a ∈ as, a ∉ m.monsterCells := fun m a ha =>
    not_mem_monsterCells_of_row_zero (by have := has0 a ha; omega)
  have key : ∀ m : MonsterData 2022, m (rowOne 2022 (by omega)) = x.2 →
      P1.firstMonster m = some x ∧ s (s.play m 1) = P2 := by
    intro m hm
    have hfm : P1.firstMonster m = some x :=
      firstMonster_eq_some hsplit (hxmem m hm) (hnotmem m)
    refine ⟨hfm, ?_⟩
    have hplay1 : s.play m 1 = fun _ => some x := by
      rw [play_one, hP1eq m, hfm]
    show s (s.play m 1) = s (fun _ : Fin 1 => some x)
    rw [hplay1]
  by_cases hxP2 : x ∈ P2.cells
  · -- Case 1: the second attempt visits `x`; a monster there kills it.
    obtain ⟨m, hm⟩ := exists_monsterData_row1 2022 (by omega) x.2
    refine ⟨m, ?_⟩
    obtain ⟨hfm, hP2eq⟩ := key m hm
    rw [winsIn_two_iff]
    rintro (h | h)
    · rw [hP1eq m, hfm] at h
      exact absurd h (by simp)
    · rw [hP2eq] at h
      exact firstMonster_ne_none_of_mem hxP2 (hxmem m hm) h
  · -- Case 2: the second attempt avoids `x`; kill it in row `2`.
    obtain ⟨y, as2, bs2, hsplit2, hyrow, has2⟩ :=
      exists_first_row (l := P2.cells) (k := 2) (by omega) P2.valid_move_seq P2.nonempty
        (by rw [P2.head_first_row]; rfl)
        (by rw [P2.last_last_row]; simp)
    -- The cells before the first row-`2` cell form a nonempty prefix.
    have has2ne : as2 ≠ [] := by
      intro h0
      have hheadP : P2.cells.head? = some y := by
        rw [hsplit2, h0]
        rfl
      rw [head?_eq_some_head P2.nonempty, Option.some.injEq] at hheadP
      have hy0 : y.1.val = 0 := by
        rw [← hheadP, P2.head_first_row]
        rfl
      omega
    have hconcat : ∃ as2' : List (Cell 2022), ∃ z : Cell 2022, as2 = as2' ++ [z] := by
      rcases List.eq_nil_or_concat as2 with h | ⟨l', b, hb⟩
      · exact absurd h has2ne
      · exact ⟨l', b, by rw [hb, List.concat_eq_append]⟩
    obtain ⟨as2', z, has2eq⟩ := hconcat
    have hzmem : z ∈ as2 := by rw [has2eq]; simp
    have hzlt : z.1.val < 2 := has2 z hzmem
    have hsplit2' : P2.cells = as2' ++ z :: y :: bs2 := by
      rw [hsplit2, has2eq, List.append_assoc]
      rfl
    -- `z` is the cell immediately before `y` on the path.
    have hAdj : Adjacent z y := by
      have h2 : List.IsChain Adjacent (as2' ++ z :: y :: bs2) := hsplit2' ▸ P2.valid_move_seq
      exact (List.isChain_append_cons_cons.mp h2).2.1
    have hzrow : z.1.val = 1 := by
      have h1 : z.1.val ≤ y.1.val + 1 := succ_le_row_of_adjacent hAdj
      have h2 : y.1.val ≤ z.1.val + 1 := row_le_succ_of_adjacent hAdj
      omega
    have hzy : z.2 = y.2 :=
      row_eq_of_adjacent_of_dist_eq_one hAdj (by simp only [Nat.dist]; omega)
    -- `z` has row `1` and is on the second attempt, but `x` is not.
    have hzx : z ≠ x := by
      intro hzx
      apply hxP2
      rw [hsplit2', ← hzx]
      simp
    have hcx : z.2 ≠ x.2 := by
      intro hc
      apply hzx
      have : z = x := by
        apply Prod.ext
        · apply Fin.ext
          rw [hzrow, hxrow]
        · exact hc
      exact this
    have hyx : y.2 ≠ x.2 := fun hc => hcx (hzy.trans hc)
    -- Place a monster at `(1, x.2)` and at `(2, y.2)`.
    obtain ⟨m, hm1, hm2⟩ := exists_monsterData_row1_row2 2022 (by omega) hyx.symm
    have hymem : y ∈ m.monsterCells := by
      apply mem_monsterCells_iff.mpr
      refine ⟨rowTwo 2022 (by omega), ?_, hm2⟩
      apply Fin.ext
      simp [hyrow]
    have hymemP2 : y ∈ P2.cells := by
      rw [hsplit2']
      simp
    refine ⟨m, ?_⟩
    obtain ⟨hfm, hP2eq⟩ := key m hm1
    rw [winsIn_two_iff]
    rintro (h | h)
    · rw [hP1eq m, hfm] at h
      exact absurd h (by simp)
    · rw [hP2eq] at h
      exact firstMonster_ne_none_of_mem hymemP2 hymem h
