import Submission.Obl.FoolingTight__degree_exists.Hall

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# From Hall's condition to a degree set

Given a bijection `σ : α ≃ β` between finite linear orders of the same cardinality, the slot
graph has a perfect matching by `hall_cond_all`.  Reading the matched column slot of every row
slot as a cell produces a set `S` of `|α| + |β| - 2` white cells with the four degree
conditions.
-/

namespace Submission.Obl.FoolingTight__degree_exists
open Finset
attribute [local instance] rowSlotFintype colSlotFintype rowSlotDecEq colSlotDecEq

section Extract
variable {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
  [LinearOrder α] [LinearOrder β] [DecidableEq α] [DecidableEq β]
variable {σ : α ≃ β}

lemma adj_colL {r : {r : α // σ r ≠ sMin β}} {y : ColSlot σ} (h : Adj σ (Sum.inl r) y) :
    colOf σ y < σ r.1 := by
  cases y <;> simpa [Adj, colOf] using h.1

lemma adj_colR {r : {r : α // σ r ≠ sMax β}} {y : ColSlot σ} (h : Adj σ (Sum.inr r) y) :
    σ r.1 < colOf σ y := by
  cases y <;> simpa [Adj, colOf] using h.1

lemma adj_rowA {x : RowSlot σ} {c : {c : β // σ.symm c ≠ sMin α}} (h : Adj σ x (Sum.inl c)) :
    rowOf σ x < σ.symm c.1 := by
  cases x <;> simpa [Adj, rowOf] using h.2

lemma adj_rowB {x : RowSlot σ} {c : {c : β // σ.symm c ≠ sMax α}} (h : Adj σ x (Sum.inr c)) :
    σ.symm c.1 < rowOf σ x := by
  cases x <;> simpa [Adj, rowOf] using h.2

theorem exists_degree_set_abstract (hcard : Fintype.card α = Fintype.card β) :
    ∃ S : Finset (α × β),
      S.card = Fintype.card α + Fintype.card β - 2 ∧
      (∀ z ∈ S, z.2 ≠ σ z.1) ∧
      (∀ (r : α) (c : β), σ r = c → c ≠ sMin β → ∃! z ∈ S, z.1 = r ∧ z.2 < c) ∧
      (∀ (r : α) (c : β), σ r = c → c ≠ sMax β → ∃! z ∈ S, z.1 = r ∧ c < z.2) ∧
      (∀ (r : α) (c : β), σ r = c → r ≠ sMin α → ∃! z ∈ S, z.2 = c ∧ z.1 < r) ∧
      (∀ (r : α) (c : β), σ r = c → r ≠ sMax α → ∃! z ∈ S, z.2 = c ∧ r < z.1) := by
  classical
  have hall : ∀ X : Finset (RowSlot σ), X.card ≤ (X.biUnion (nbrs σ)).card :=
    hall_cond_all (Fintype.card α) α β rfl hcard.symm σ
  obtain ⟨f, hfinj, hfmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' (t := nbrs σ)).mp hall
  have hcard_slots : Fintype.card (RowSlot σ) = Fintype.card (ColSlot σ) := by
    rw [card_rowSlot, card_colSlot]
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_slots⟩
  have hfsurj := hfbij.2
  have hfadj : ∀ x, Adj σ x (f x) := fun x => (mem_nbrs σ x (f x)).mp (hfmem x)
  let cellOf : RowSlot σ → α × β := fun x => (rowOf σ x, colOf σ (f x))
  let S : Finset (α × β) := Finset.univ.image cellOf
  have hSmem : ∀ z, z ∈ S ↔ ∃ x, cellOf x = z := by
    intro z
    simp [S]
  have hcellinj : Function.Injective cellOf := by
    intro x x' h
    have hrow : rowOf σ x = rowOf σ x' := congrArg Prod.fst h
    have hcol : colOf σ (f x) = colOf σ (f x') := congrArg Prod.snd h
    cases x with
    | inl r =>
      cases x' with
      | inl r' =>
        have hrr : r.1 = r'.1 := hrow
        have : r = r' := Subtype.ext hrr
        rw [this]
      | inr r' =>
        exfalso
        have hrr : r.1 = r'.1 := hrow
        have h1 : colOf σ (f (Sum.inl r)) < σ r.1 := adj_colL (hfadj _)
        have h2 : σ r'.1 < colOf σ (f (Sum.inr r')) := adj_colR (hfadj _)
        rw [hcol, hrr] at h1
        exact absurd h1 (not_lt.mpr (le_of_lt h2))
    | inr r =>
      cases x' with
      | inl r' =>
        exfalso
        have hrr : r.1 = r'.1 := hrow
        have h1 : σ r.1 < colOf σ (f (Sum.inr r)) := adj_colR (hfadj _)
        have h2 : colOf σ (f (Sum.inl r')) < σ r'.1 := adj_colL (hfadj _)
        rw [hcol, hrr] at h1
        exact absurd h1 (not_lt.mpr (le_of_lt h2))
      | inr r' =>
        have hrr : r.1 = r'.1 := hrow
        have : r = r' := Subtype.ext hrr
        rw [this]
  have hScard : S.card = Fintype.card α + Fintype.card β - 2 := by
    show (Finset.univ.image cellOf).card = Fintype.card α + Fintype.card β - 2
    rw [Finset.card_image_of_injective _ hcellinj, Finset.card_univ, card_rowSlot]
  refine ⟨S, hScard, ?_, ?_, ?_, ?_, ?_⟩
  · -- whiteness
    intro z hz
    obtain ⟨x, rfl⟩ := (hSmem z).mp hz
    cases x with
    | inl r =>
      have h := adj_colL (hfadj (Sum.inl r))
      exact ne_of_lt h
    | inr r =>
      have h := adj_colR (hfadj (Sum.inr r))
      exact ne_of_gt h
  · -- one cell strictly left in each row
    intro r c hrc hcmin
    refine ⟨cellOf (Sum.inl ⟨r, by rw [hrc]; exact hcmin⟩), ⟨?_, rfl, ?_⟩, ?_⟩
    · exact (hSmem _).mpr ⟨_, rfl⟩
    · have h1 : colOf σ (f (Sum.inl ⟨r, by rw [hrc]; exact hcmin⟩)) < σ r :=
        adj_colL (hfadj (Sum.inl ⟨r, by rw [hrc]; exact hcmin⟩))
      exact h1.trans_eq hrc
    · intro z hz
      obtain ⟨hzS, hz1, hz2⟩ := hz
      obtain ⟨x, rfl⟩ := (hSmem z).mp hzS
      cases x with
      | inl r' =>
        have hrr : r'.1 = r := hz1
        exact congrArg cellOf (rowSlot_inl_congr hrr r'.2 (by rw [hrc]; exact hcmin))
      | inr r' =>
        exfalso
        have hrr : r'.1 = r := hz1
        have h1 : σ r'.1 < colOf σ (f (Sum.inr r')) := adj_colR (hfadj _)
        rw [hrr, hrc] at h1
        exact absurd hz2 (not_lt.mpr (le_of_lt h1))
  · -- one cell strictly right in each row
    intro r c hrc hcmax
    refine ⟨cellOf (Sum.inr ⟨r, by rw [hrc]; exact hcmax⟩), ⟨?_, rfl, ?_⟩, ?_⟩
    · exact (hSmem _).mpr ⟨_, rfl⟩
    · have h1 : σ r < colOf σ (f (Sum.inr ⟨r, by rw [hrc]; exact hcmax⟩)) :=
        adj_colR (hfadj (Sum.inr ⟨r, by rw [hrc]; exact hcmax⟩))
      exact lt_of_eq_of_lt hrc.symm h1
    · intro z hz
      obtain ⟨hzS, hz1, hz2⟩ := hz
      obtain ⟨x, rfl⟩ := (hSmem z).mp hzS
      cases x with
      | inl r' =>
        exfalso
        have hrr : r'.1 = r := hz1
        have h1 : colOf σ (f (Sum.inl r')) < σ r'.1 := adj_colL (hfadj _)
        rw [hrr, hrc] at h1
        exact absurd hz2 (not_lt.mpr (le_of_lt h1))
      | inr r' =>
        have hrr : r'.1 = r := hz1
        exact congrArg cellOf (rowSlot_inr_congr hrr r'.2 (by rw [hrc]; exact hcmax))
  · -- one cell strictly above in each column
    intro r c hrc hrmin
    have hcs : σ.symm c = r := by rw [← hrc, Equiv.symm_apply_apply]
    have hcmin : σ.symm c ≠ sMin α := by rw [hcs]; exact hrmin
    let y0 : ColSlot σ := Sum.inl ⟨c, hcmin⟩
    obtain ⟨x0, hx0⟩ := hfsurj y0
    refine ⟨cellOf x0, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact (hSmem _).mpr ⟨_, rfl⟩
    · show colOf σ (f x0) = c
      rw [hx0]
      rfl
    · have hadj : Adj σ x0 y0 := by rw [← hx0]; exact hfadj x0
      exact (adj_rowA hadj).trans_eq hcs
    · intro z hz
      obtain ⟨hzS, hz1, hz2⟩ := hz
      obtain ⟨x, rfl⟩ := (hSmem z).mp hzS
      have hz1' : colOf σ (f x) = c := hz1
      have hz2' : rowOf σ x < r := hz2
      cases hfx : f x with
      | inl c' =>
        have hc' : c'.1 = c := by rw [hfx] at hz1'; simpa [colOf] using hz1'
        have hc'eq : c' = ⟨c, hcmin⟩ := Subtype.ext hc'
        have hfx' : f x = y0 := by rw [hfx, hc'eq]
        have hxx0 : x = x0 := hfinj (hfx'.trans hx0.symm)
        rw [hxx0]
      | inr c' =>
        exfalso
        have hadj : Adj σ x (Sum.inr c') := by rw [← hfx]; exact hfadj x
        have hlt : σ.symm c'.1 < rowOf σ x := adj_rowB hadj
        have hc' : c'.1 = c := by rw [hfx] at hz1'; simpa [colOf] using hz1'
        rw [hc', hcs] at hlt
        exact absurd hz2' (not_lt.mpr (le_of_lt hlt))
  · -- one cell strictly below in each column
    intro r c hrc hrmax
    have hcs : σ.symm c = r := by rw [← hrc, Equiv.symm_apply_apply]
    have hcmax : σ.symm c ≠ sMax α := by rw [hcs]; exact hrmax
    let y0 : ColSlot σ := Sum.inr ⟨c, hcmax⟩
    obtain ⟨x0, hx0⟩ := hfsurj y0
    refine ⟨cellOf x0, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact (hSmem _).mpr ⟨_, rfl⟩
    · show colOf σ (f x0) = c
      rw [hx0]
      rfl
    · have hadj : Adj σ x0 y0 := by rw [← hx0]; exact hfadj x0
      show r < rowOf σ x0
      rw [← hcs]
      exact adj_rowB hadj
    · intro z hz
      obtain ⟨hzS, hz1, hz2⟩ := hz
      obtain ⟨x, rfl⟩ := (hSmem z).mp hzS
      have hz1' : colOf σ (f x) = c := hz1
      have hz2' : r < rowOf σ x := hz2
      cases hfx : f x with
      | inl c' =>
        exfalso
        have hadj : Adj σ x (Sum.inl c') := by rw [← hfx]; exact hfadj x
        have hlt : rowOf σ x < σ.symm c'.1 := adj_rowA hadj
        have hc' : c'.1 = c := by rw [hfx] at hz1'; simpa [colOf] using hz1'
        rw [hc', hcs] at hlt
        exact absurd hz2' (not_lt.mpr (le_of_lt hlt))
      | inr c' =>
        have hc' : c'.1 = c := by rw [hfx] at hz1'; simpa [colOf] using hz1'
        have hc'eq : c' = ⟨c, hcmax⟩ := Subtype.ext hc'
        have hfx' : f x = y0 := by rw [hfx, hc'eq]
        have hxx0 : x = x0 := hfinj (hfx'.trans hx0.symm)
        rw [hxx0]

end Extract

end Submission.Obl.FoolingTight__degree_exists
