import Mathlib
import ChallengeDeps
import Submission.Lib.FoolingSlots
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackMore.rigid_top_dec_card_hflags`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.FoolingSlackMore__rigid_top_dec_card_hflags`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/FoolingSlackMore__rigid_top_dec_card_hflags/`
belong to this obligation.
-/

namespace Submission.Obl.FoolingSlackMore__rigid_top_dec_card_hflags

open Imo2025P6
open Submission.Lib.FoolingSlots (exists_black_col eq_of_mem_col exists_black_row eq_of_mem_row)

variable {n : ℕ}

/-- `z` is the horizontal flag of the black cell `x` away from the cut column `v`. -/
abbrev IsHFlag (B : Finset (Point n)) (v : ℕ) (z x : Point n) : Prop :=
  x ∈ B ∧ x.1 = z.1 ∧
    ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))

/-- `z` has a horizontal flag source. -/
abbrev HasHFlag (B : Finset (Point n)) (v : ℕ) (z : Point n) : Prop := ∃ x, IsHFlag B v z x

/-- The set of horizontal flags of a board. -/
abbrev flagSet (B : Finset (Point n)) (v : ℕ) : Finset (Point n) :=
  Finset.univ.filter (fun z => HasHFlag B v z)

/-- The black cells in a non-boundary column. -/
abbrev colGood (B : Finset (Point n)) : Finset (Point n) :=
  B.filter (fun x => x.2.val ≠ 0 ∧ x.2.val ≠ n - 1)

/-- The source of a flag is unique (the row contains one black cell). -/
lemma source_unique {B : Finset (Point n)}
    (hrow : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    {v : ℕ} {z x x' : Point n} (h : IsHFlag B v z x) (h' : IsHFlag B v z x') : x = x' := by
  obtain ⟨hxB, hx1, -⟩ := h
  obtain ⟨hx'B, hx'1, -⟩ := h'
  exact hrow x hxB x' hx'B (by rw [hx1, hx'1])

/-- A black cell determines at most one horizontal flag. -/
lemma flag_eq_of_same_source {B : Finset (Point n)} {v : ℕ} {z z' x : Point n}
    (h : IsHFlag B v z x) (h' : IsHFlag B v z' x) : z = z' := by
  obtain ⟨-, hx1, hd⟩ := h
  obtain ⟨-, hx1', hd'⟩ := h'
  have h1 : z.1 = z'.1 := by rw [← hx1, ← hx1']
  have h2 : z.2 = z'.2 := by
    rcases hd with ⟨hlt, he⟩ | ⟨hge, he⟩
    · rcases hd' with ⟨hlt', he'⟩ | ⟨hge', he'⟩
      · exact Fin.ext (by omega)
      · omega
    · rcases hd' with ⟨hlt', he'⟩ | ⟨hge', he'⟩
      · omega
      · exact Fin.ext (by omega)
  exact Prod.ext h1 h2

/-- The source of a horizontal flag is in a non-first column. -/
lemma source_col_ne_zero {B : Finset (Point n)} {v : ℕ} (hv1 : 1 ≤ v) {z x : Point n}
    (h : IsHFlag B v z x) : x.2.val ≠ 0 := by
  obtain ⟨-, -, hd⟩ := h
  have hx := x.2.isLt
  rcases hd with ⟨hlt, he⟩ | ⟨hge, he⟩ <;> omega

/-- The source of a horizontal flag is in a non-last column. -/
lemma source_col_ne_last {B : Finset (Point n)} {v : ℕ} (hv2 : v ≤ n - 1) {z x : Point n}
    (h : IsHFlag B v z x) : x.2.val ≠ n - 1 := by
  obtain ⟨-, -, hd⟩ := h
  have hz := z.2.isLt
  rcases hd with ⟨hlt, he⟩ | ⟨hge, he⟩ <;> omega

/-- A black cell in a non-boundary column has a horizontal flag. -/
lemma exists_flag_of_col {B : Finset (Point n)} {v : ℕ} {x : Point n}
    (hxB : x ∈ B) (h0 : x.2.val ≠ 0) (hlast : x.2.val ≠ n - 1) :
    ∃ z, IsHFlag B v z x := by
  have hxlt := x.2.isLt
  by_cases hlt : x.2.val < v
  · refine ⟨(x.1, (⟨x.2.val - 1, by omega⟩ : Fin n)), hxB, rfl, Or.inl ⟨hlt, ?_⟩⟩
    exact Nat.sub_add_cancel (by omega)
  · refine ⟨(x.1, (⟨x.2.val + 1, by omega⟩ : Fin n)), hxB, rfl, Or.inr ⟨by omega, rfl⟩⟩

/-- The number of horizontal flags is the number of black cells in non-boundary columns. -/
lemma flagSet_card_eq_colGood {B : Finset (Point n)} {v : ℕ}
    (hrow : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    (hv1 : 1 ≤ v) (hv2 : v ≤ n - 1) :
    (flagSet B v).card = (colGood B).card := by
  classical
  refine Finset.card_bij (fun z hz => Classical.choose (Finset.mem_filter.mp hz).2) ?_ ?_ ?_
  · intro z hz
    have hh : HasHFlag B v z := (Finset.mem_filter.mp hz).2
    have hspec : IsHFlag B v z (Classical.choose hh) := Classical.choose_spec hh
    exact Finset.mem_filter.mpr
      ⟨hspec.1, source_col_ne_zero hv1 hspec, source_col_ne_last hv2 hspec⟩
  · intro z1 hz1 z2 hz2 heq
    have hh1 : HasHFlag B v z1 := (Finset.mem_filter.mp hz1).2
    have hh2 : HasHFlag B v z2 := (Finset.mem_filter.mp hz2).2
    have hs1 : IsHFlag B v z1 (Classical.choose hh1) := Classical.choose_spec hh1
    have hs2 : IsHFlag B v z2 (Classical.choose hh2) := Classical.choose_spec hh2
    rw [← heq] at hs2
    exact flag_eq_of_same_source hs1 hs2
  · intro x hx
    have hxmem : x ∈ B := (Finset.mem_filter.mp hx).1
    have hx0 : x.2.val ≠ 0 := (Finset.mem_filter.mp hx).2.1
    have hxl : x.2.val ≠ n - 1 := (Finset.mem_filter.mp hx).2.2
    obtain ⟨z, hz⟩ := exists_flag_of_col hxmem hx0 hxl
    refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, ⟨x, hz⟩⟩, ?_⟩
    have hh : HasHFlag B v z := ⟨x, hz⟩
    have hs : IsHFlag B v z (Classical.choose hh) := Classical.choose_spec hh
    exact source_unique hrow hs hz

/-- A permutation board has exactly `n - 2` black cells in non-boundary columns. -/
lemma colGood_card {B : Finset (Point n)} [NeZero n]
    (hcard : B.card = n) (hcol : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q)
    (hn : 2 ≤ n) : (colGood B).card = n - 2 := by
  classical
  have hcol' : ∀ p ∈ B, ∀ q ∈ B, p.2 = q.2 → p = q :=
    fun p hp q hq h => hcol p hp q hq (congrArg Fin.val h)
  obtain ⟨r0, hz0⟩ := exists_black_col hcard hcol' (0 : Fin n)
  have hn1 : n - 1 < n := by omega
  obtain ⟨r1, hz1⟩ := exists_black_col hcard hcol' (⟨n - 1, hn1⟩ : Fin n)
  have hne : (r0, (0 : Fin n)) ≠ (r1, (⟨n - 1, hn1⟩ : Fin n)) := by
    intro h
    have h2 : (0 : Fin n) = (⟨n - 1, hn1⟩ : Fin n) := congrArg Prod.snd h
    have h3 : (0 : ℕ) = n - 1 := by
      have := congrArg Fin.val h2
      simpa using this
    omega
  have hfe : colGood B = (B.erase (r0, (0 : Fin n))).erase (r1, (⟨n - 1, hn1⟩ : Fin n)) := by
    ext x
    simp only [colGood, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hxB, hx0, hxl⟩
      refine ⟨?_, ?_, hxB⟩
      · intro hxz1
        exact hxl (by rw [hxz1])
      · intro hxz0
        exact hx0 (by simp [hxz0])
    · rintro ⟨hx1, hx0, hxB⟩
      refine ⟨hxB, ?_, ?_⟩
      · intro hv0
        exact hx0 (eq_of_mem_col hz0 hcol' hxB (Fin.ext (by simpa using hv0)))
      · intro hvl
        exact hx1 (eq_of_mem_col hz1 hcol' hxB (Fin.ext (by simpa using hvl)))
  rw [hfe]
  have h1 : ((B.erase (r0, (0 : Fin n))).erase (r1, (⟨n - 1, hn1⟩ : Fin n))).card
      = (B.erase (r0, (0 : Fin n))).card - 1 :=
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hz1⟩)
  rw [h1, Finset.card_erase_of_mem hz0, hcard]
  omega

end Submission.Obl.FoolingSlackMore__rigid_top_dec_card_hflags

theorem Submission.FoolingSlackMore.rigid_top_dec_card_hflags : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (v : ℕ), 1 ≤ v → v ≤ n - 1 → (∀ z : Imo2025P6.Point n, (∃ x ∈ all_black, x.1 = z.1 ∧ ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))) → z ∉ all_black) ∧ (Finset.univ.filter (fun z : Imo2025P6.Point n => (∃ x ∈ all_black, x.1 = z.1 ∧ ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))))).card = n - 2 := by
  intro n _ hn all_black hcard hrow hcol v hv1 hv2
  constructor
  · intro z hz hzB
    obtain ⟨x, hxB, hx1, hd⟩ := hz
    have hzx : z = x := hrow z hzB x hxB (by rw [← hx1])
    have h2v : z.2.val = x.2.val := congrArg (fun p : Imo2025P6.Point n => p.2.val) hzx
    rcases hd with ⟨hlt, he⟩ | ⟨hge, he⟩ <;> omega
  · have hfilter : (Finset.univ.filter (fun z : Imo2025P6.Point n => (∃ x ∈ all_black, x.1 = z.1 ∧ ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val)))))
        = Submission.Obl.FoolingSlackMore__rigid_top_dec_card_hflags.flagSet all_black v := by
      apply Finset.filter_congr
      intro z _
      exact Iff.rfl
    rw [hfilter]
    exact (Submission.Obl.FoolingSlackMore__rigid_top_dec_card_hflags.flagSet_card_eq_colGood hrow hv1 hv2).trans
      (Submission.Obl.FoolingSlackMore__rigid_top_dec_card_hflags.colGood_card hcard hcol hn)
