import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackMore.rigid_top_dec_card_vflags`

For a permutation board (a finset of `n` cells of the `n × n` board with no two in one row
and no two in one column) and a cut row `u` with `1 ≤ u ≤ n - 1`, every vertical flag of a
black cell on the side away from the cut is white, and there are exactly `n - 2` of them.

The proof does not use any chain: a permutation board has exactly one black cell per row
(the row projection is injective and there are `n` cells in `n` rows), so the black cells
sit one per row and one per column.  The vertical flag of the black cell `x` is the cell one
step vertically away from the cut; it exists exactly when the row of `x` is neither `0` nor
`n - 1`, because `1 ≤ u ≤ n - 1` guarantees that the step does not leave the board in
either direction.  Distinct black cells have distinct columns, so distinct flags.  Finally a
flag shares its column with a black cell but not its row, so by column uniqueness it cannot
be black.
-/

namespace Submission.Obl.FoolingSlackMore__rigid_top_dec_card_vflags

open Imo2025P6

attribute [local instance] Classical.propDecidable

variable {n : ℕ}

/-- The vertical-flag predicate of the frozen statement: `z` is the vertical neighbour of a
black cell `x`, on the side away from the cut row `u`. -/
abbrev IsVFlag {n : ℕ} (A : Finset (Point n)) (u : ℕ) (z : Point n) : Prop :=
  ∃ x ∈ A, x.2 = z.2 ∧
    ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))

/-- On a permutation board, every row carries a black cell. -/
theorem row_surj {n : ℕ} {A : Finset (Point n)} (hcard : A.card = n)
    (hrow : ∀ p ∈ A, ∀ q ∈ A, p.1.val = q.1.val → p = q) :
    ∀ r : Fin n, ∃ c : Fin n, (r, c) ∈ A := by
  intro r
  have hinj : Set.InjOn (fun p : Point n => p.1) (↑A : Set (Point n)) := by
    intro p hp q hq h
    exact hrow p hp q hq (congrArg Fin.val h)
  have hcard' : (A.image (fun p : Point n => p.1)).card = n := by
    rw [Finset.card_image_of_injOn hinj, hcard]
  have himage : A.image (fun p : Point n => p.1) = Finset.univ := by
    rw [← Finset.card_eq_iff_eq_univ, hcard']
    simp
  have hmem : r ∈ A.image (fun p : Point n => p.1) := by
    rw [himage]
    exact Finset.mem_univ r
  obtain ⟨p, hp, hpr⟩ := Finset.mem_image.mp hmem
  obtain ⟨r', c⟩ := p
  exact ⟨c, hpr ▸ hp⟩

/-- On a permutation board, the black cells whose row is neither the first nor the last
number `n - 2`. -/
theorem card_good {n : ℕ} {A : Finset (Point n)} (hn : 2 ≤ n) (hcard : A.card = n)
    (hrow : ∀ p ∈ A, ∀ q ∈ A, p.1.val = q.1.val → p = q) :
    (A.filter (fun x : Point n => x.1.val ≠ 0 ∧ x.1.val ≠ n - 1)).card = n - 2 := by
  classical
  have hn0 : 0 < n := by omega
  have hlt : n - 1 < n := by omega
  let r0 : Fin n := ⟨0, hn0⟩
  let rN : Fin n := ⟨n - 1, hlt⟩
  obtain ⟨c0, hx0A⟩ := row_surj hcard hrow r0
  obtain ⟨cN, hxNA⟩ := row_surj hcard hrow rN
  let x0 : Point n := (r0, c0)
  let xN : Point n := (rN, cN)
  have hx0mem : x0 ∈ A := hx0A
  have hxNmem : xN ∈ A := hxNA
  have hf0 : A.filter (fun x : Point n => x.1.val = 0) = {x0} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hxA, hxval⟩
      exact hrow x hxA x0 hx0mem (by simp [x0, r0, hxval])
    · rintro rfl
      exact ⟨hx0mem, by simp [x0, r0]⟩
  have hfN : A.filter (fun x : Point n => x.1.val = n - 1) = {xN} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hxA, hxval⟩
      exact hrow x hxA xN hxNmem (by simp [xN, rN, hxval])
    · rintro rfl
      exact ⟨hxNmem, by simp [xN, rN]⟩
  have hpair : x0 ≠ xN := by
    intro h
    have hval : (0 : ℕ) = n - 1 := by
      simpa [x0, xN, r0, rN] using congrArg (fun p : Point n => p.1.val) h
    omega
  have hbad :
      A.filter (fun x : Point n => ¬ (x.1.val ≠ 0 ∧ x.1.val ≠ n - 1)) = {x0, xN} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxA, hbad⟩
      by_cases h : x.1.val = 0
      · left
        exact hrow x hxA x0 hx0mem (by simp [x0, r0, h])
      · right
        have hN' : x.1.val = n - 1 := by
          by_contra hN''
          exact hbad ⟨h, hN''⟩
        exact hrow x hxA xN hxNmem (by simp [xN, rN, hN'])
    · rintro (rfl | rfl)
      · exact ⟨hx0mem, by simp [x0, r0]⟩
      · exact ⟨hxNmem, by simp [xN, rN]⟩
  have hcardbad :
      (A.filter (fun x : Point n => ¬ (x.1.val ≠ 0 ∧ x.1.val ≠ n - 1))).card = 2 := by
    rw [hbad, Finset.card_pair hpair]
  have hsplit := Finset.card_filter_add_card_filter_not (s := A)
    (p := fun x : Point n => x.1.val ≠ 0 ∧ x.1.val ≠ n - 1)
  rw [hcardbad, hcard] at hsplit
  omega

/-- The vertical flag of `x` away from the cut row `u`.  For `x` in the first or last row
(where no flag exists) the definition is junk. -/
noncomputable def flagCell (u : ℕ) (x : Point n) : Point n :=
  if h : x.1.val < u then (⟨x.1.val - 1, by have := x.1.isLt; omega⟩, x.2)
  else if h2 : x.1.val + 1 < n then (⟨x.1.val + 1, h2⟩, x.2)
  else x

theorem flagCell_row (u : ℕ) (x : Point n) : (flagCell u x).2 = x.2 := by
  unfold flagCell
  split_ifs <;> rfl

/-- For a black cell in a row that is neither the first nor the last, `flagCell` is indeed
its vertical flag. -/
theorem flagCell_isVFlag {n : ℕ} {A : Finset (Point n)} {u : ℕ} {x : Point n}
    (hxA : x ∈ A) (hx0 : x.1.val ≠ 0) (hxN : x.1.val ≠ n - 1) :
    IsVFlag A u (flagCell u x) := by
  classical
  have hpos : 1 ≤ x.1.val := Nat.pos_of_ne_zero hx0
  have hltn : x.1.val + 1 < n := by
    have hxlt := x.1.isLt
    by_contra hc
    have : x.1.val = n - 1 := by omega
    exact hxN this
  unfold IsVFlag
  by_cases hlt : x.1.val < u
  · refine ⟨x, hxA, ?_, Or.inl ⟨hlt, ?_⟩⟩
    · rw [flagCell_row]
    · unfold flagCell
      rw [dif_pos hlt]
      show x.1.val - 1 + 1 = x.1.val
      omega
  · have hge : u ≤ x.1.val := by omega
    refine ⟨x, hxA, ?_, Or.inr ⟨hge, ?_⟩⟩
    · rw [flagCell_row]
    · unfold flagCell
      rw [dif_neg hlt, dif_pos hltn]

/-- The vertical flag of a fixed black cell is unique: any cell satisfying the flag clause
for `x` is `flagCell u x`. -/
theorem eq_flagCell {n : ℕ} {u : ℕ} {x z : Point n}
    (hx0 : x.1.val ≠ 0) (hxN : x.1.val ≠ n - 1)
    (hz2 : x.2 = z.2)
    (hz : (x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨
      (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val)) :
    z = flagCell u x := by
  classical
  have hpos : 1 ≤ x.1.val := Nat.pos_of_ne_zero hx0
  have hltn : x.1.val + 1 < n := by
    have hxlt := x.1.isLt
    by_contra hc
    have : x.1.val = n - 1 := by omega
    exact hxN this
  have h2 : z.2 = (flagCell u x).2 := by rw [← hz2, flagCell_row]
  by_cases hlt : x.1.val < u
  · have hrow : z.1.val = x.1.val - 1 := by
      rcases hz with ⟨-, h⟩ | ⟨hge, -⟩
      · omega
      · omega
    have hfc : (flagCell u x).1.val = x.1.val - 1 := by
      unfold flagCell
      rw [dif_pos hlt]
    exact Prod.ext (Fin.ext (by rw [hrow, hfc])) h2
  · have hge : u ≤ x.1.val := by omega
    have hrow : z.1.val = x.1.val + 1 := by
      rcases hz with ⟨hlt', -⟩ | ⟨-, h⟩
      · omega
      · omega
    have hfc : (flagCell u x).1.val = x.1.val + 1 := by
      unfold flagCell
      rw [dif_neg hlt, dif_pos hltn]
    exact Prod.ext (Fin.ext (by rw [hrow, hfc])) h2

/-- The vertical-flag set is the image of the black cells in the inner rows under
`flagCell`. -/
theorem filter_eq_image {n : ℕ} {A : Finset (Point n)} {u : ℕ}
    (hu1 : 1 ≤ u) (hun : u ≤ n - 1) :
    Finset.univ.filter (IsVFlag A u)
      = (A.filter (fun x : Point n => x.1.val ≠ 0 ∧ x.1.val ≠ n - 1)).image (flagCell u) := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨-, hflag⟩ := Finset.mem_filter.mp hz
    obtain ⟨x, hxA, hx2, hclause⟩ := hflag
    have hx0 : x.1.val ≠ 0 := by
      rintro h0
      rcases hclause with ⟨hlt, hz1⟩ | ⟨hge, hz1⟩ <;> omega
    have hxN : x.1.val ≠ n - 1 := by
      rintro hN
      rcases hclause with ⟨hlt, hz1⟩ | ⟨hge, hz1⟩
      · omega
      · have hzlt := z.1.isLt
        omega
    refine Finset.mem_image.mpr ⟨x, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨hxA, hx0, hxN⟩
    · exact (eq_flagCell hx0 hxN hx2 hclause).symm
  · intro hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hxA, hx0, hxN⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, flagCell_isVFlag hxA hx0 hxN⟩

/-- A vertical flag is white: it shares its column with a black cell and differs from it in
the row. -/
theorem vflag_not_mem {n : ℕ} {A : Finset (Point n)} {u : ℕ} {z : Point n}
    (hcol : ∀ p ∈ A, ∀ q ∈ A, p.2.val = q.2.val → p = q)
    (hz : IsVFlag A u z) : z ∉ A := by
  intro hzA
  obtain ⟨x, hxA, hx2, hclause⟩ := hz
  have hxz : x = z := hcol x hxA z hzA (by rw [hx2])
  rcases hclause with ⟨-, h⟩ | ⟨-, h⟩
  · rw [hxz] at h
    omega
  · rw [hxz] at h
    omega

/-- The number of vertical flags is `n - 2`. -/
theorem card_vflag {n : ℕ} {A : Finset (Point n)} {u : ℕ} (hn : 2 ≤ n)
    (hcard : A.card = n)
    (hrow : ∀ p ∈ A, ∀ q ∈ A, p.1.val = q.1.val → p = q)
    (hcol : ∀ p ∈ A, ∀ q ∈ A, p.2.val = q.2.val → p = q)
    (hu1 : 1 ≤ u) (hun : u ≤ n - 1) :
    (Finset.univ.filter (IsVFlag A u)).card = n - 2 := by
  classical
  have hinj : Set.InjOn (flagCell (n := n) u)
      ↑(A.filter (fun x : Point n => x.1.val ≠ 0 ∧ x.1.val ≠ n - 1)) := by
    intro x hx y hy hxy
    obtain ⟨hxA, -, -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    obtain ⟨hyA, -, -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
    have hx2 : x.2 = y.2 := by
      have h1 : (flagCell u x).2 = x.2 := flagCell_row u x
      have h2 : (flagCell u y).2 = y.2 := flagCell_row u y
      rw [← h1, hxy, h2]
    exact hcol x hxA y hyA (by rw [hx2])
  calc (Finset.univ.filter (IsVFlag A u)).card
      = ((A.filter (fun x : Point n => x.1.val ≠ 0 ∧ x.1.val ≠ n - 1)).image
          (flagCell u)).card := by rw [filter_eq_image hu1 hun]
    _ = (A.filter (fun x : Point n => x.1.val ≠ 0 ∧ x.1.val ≠ n - 1)).card :=
          Finset.card_image_of_injOn hinj
    _ = n - 2 := card_good hn hcard hrow

end Submission.Obl.FoolingSlackMore__rigid_top_dec_card_vflags

open Submission.Obl.FoolingSlackMore__rigid_top_dec_card_vflags

theorem Submission.FoolingSlackMore.rigid_top_dec_card_vflags : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (u : ℕ), 1 ≤ u → u ≤ n - 1 → (∀ z : Imo2025P6.Point n, (∃ x ∈ all_black, x.2 = z.2 ∧ ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))) → z ∉ all_black) ∧ (Finset.univ.filter (fun z : Imo2025P6.Point n => (∃ x ∈ all_black, x.2 = z.2 ∧ ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))))).card = n - 2 := by
  intro n _ hn all_black hcard hrow hcol u hu1 hun
  classical
  constructor
  · intro z hz hzA
    exact vflag_not_mem hcol hz hzA
  · have h := card_vflag (A := all_black) (u := u) hn hcard hrow hcol hu1 hun
    exact h
