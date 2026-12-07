import Submission.Obl.FoolingTight__degree_exists.Basic

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# Support lemmas for the slot-graph Hall induction

`pred`/`succ` in a finite linear order, the relation between the order of a subtype
`{x // x ≠ a}` and the ambient order, and the structure of the slots deleted by removing the
top row and its black column.
-/

namespace Submission.Obl.FoolingTight__degree_exists
open Finset
attribute [local instance] rowSlotFintype colSlotFintype rowSlotDecEq colSlotDecEq

section OrderTools
variable {γ : Type*} [LinearOrder γ] [Fintype γ] [Nonempty γ]

/-- The predecessor of `x` in a finite linear order, when `x` is not minimal. -/
noncomputable def sPred (x : γ) (h : x ≠ sMin γ) : γ :=
  (Finset.univ.filter (fun y => y < x)).max' (by
    obtain ⟨y, hy⟩ := exists_lt_of_ne_sMin h
    exact ⟨y, by simp [hy]⟩)

lemma sPred_lt (x : γ) (h : x ≠ sMin γ) : sPred x h < x := by
  unfold sPred
  rw [Finset.max'_lt_iff]
  intro y hy
  simpa using hy

lemma le_sPred (x : γ) (h : x ≠ sMin γ) {y : γ} (hy : y < x) : y ≤ sPred x h := by
  unfold sPred
  exact Finset.le_max' _ y (by simp [hy])

lemma eq_sPred_of (x : γ) (h : x ≠ sMin γ) {y : γ} (hy : y < x)
    (hno : ∀ z, y < z → ¬ z < x) : y = sPred x h := by
  refine le_antisymm (le_sPred x h hy) ?_
  by_contra hlt
  rw [not_le] at hlt
  exact hno (sPred x h) hlt (sPred_lt x h)

/-- The successor of `x` in a finite linear order, when `x` is not maximal. -/
noncomputable def sSucc (x : γ) (h : x ≠ sMax γ) : γ :=
  (Finset.univ.filter (fun y => x < y)).min' (by
    obtain ⟨y, hy⟩ := exists_gt_of_ne_sMax h
    exact ⟨y, by simp [hy]⟩)

lemma sSucc_gt (x : γ) (h : x ≠ sMax γ) : x < sSucc x h := by
  unfold sSucc
  rw [Finset.lt_min'_iff]
  intro y hy
  simpa using hy

lemma sSucc_le (x : γ) (h : x ≠ sMax γ) {y : γ} (hy : x < y) : sSucc x h ≤ y := by
  unfold sSucc
  exact Finset.min'_le _ y (by simp [hy])

lemma eq_sSucc_of (x : γ) (h : x ≠ sMax γ) {y : γ} (hy : x < y)
    (hno : ∀ z, x < z → ¬ z < y) : y = sSucc x h := by
  refine le_antisymm ?_ (sSucc_le x h hy)
  by_contra hlt
  rw [not_le] at hlt
  exact hno (sSucc x h) (sSucc_gt x h) hlt

/-- A finite linear order with at least two elements has distinct minimum and maximum. -/
lemma sMin_ne_sMax_of_two_le {γ : Type*} [LinearOrder γ] [Fintype γ] [Nonempty γ]
    (h : 2 ≤ Fintype.card γ) : sMin γ ≠ sMax γ := by
  intro heq
  have hsub : Subsingleton γ := ⟨fun a b => by
    have h1 : a ≤ b := by
      calc a ≤ sMax γ := le_sMax γ a
        _ = sMin γ := heq.symm
        _ ≤ b := sMin_le γ b
    have h2 : b ≤ a := by
      calc b ≤ sMax γ := le_sMax γ b
        _ = sMin γ := heq.symm
        _ ≤ a := sMin_le γ a
    exact le_antisymm h1 h2⟩
  have h1 : Fintype.card γ ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
  omega

end OrderTools

section SubtypeOrder
variable {α : Type*} [LinearOrder α] [Fintype α] [Nonempty α]

/-- A lower bound of the subtype `{x // x ≠ a}` that is in the subtype is the minimum. -/
lemma sMin_subtype_eq_of {a : α} [Nonempty {x : α // x ≠ a}] {y : α} (hy : y ≠ a)
    (h : ∀ x : α, x ≠ a → y ≤ x) : (sMin {x : α // x ≠ a}).1 = y := by
  have h1 : sMin {x : α // x ≠ a} ≤ (⟨y, hy⟩ : {x : α // x ≠ a}) := sMin_le _ _
  have h2 : (⟨y, hy⟩ : {x : α // x ≠ a}) ≤ sMin {x : α // x ≠ a} := by
    rw [Subtype.mk_le_mk]
    exact h (sMin {x : α // x ≠ a}).1 (sMin {x : α // x ≠ a}).2
  exact congrArg Subtype.val (le_antisymm h1 h2)

/-- An upper bound of the subtype `{x // x ≠ a}` that is in the subtype is the maximum. -/
lemma sMax_subtype_eq_of {a : α} [Nonempty {x : α // x ≠ a}] {y : α} (hy : y ≠ a)
    (h : ∀ x : α, x ≠ a → x ≤ y) : (sMax {x : α // x ≠ a}).1 = y := by
  have h1 : (⟨y, hy⟩ : {x : α // x ≠ a}) ≤ sMax {x : α // x ≠ a} := le_sMax _ _
  have h2 : sMax {x : α // x ≠ a} ≤ (⟨y, hy⟩ : {x : α // x ≠ a}) := by
    rw [Subtype.mk_le_mk]
    exact h (sMax {x : α // x ≠ a}).1 (sMax {x : α // x ≠ a}).2
  exact (congrArg Subtype.val (le_antisymm h1 h2)).symm

/-- If `a` is not the maximum, the maximum of `{x // x ≠ a}` is the maximum. -/
lemma sMax_subtype_ne_eq {a : α} (ha : a ≠ sMax α) [Nonempty {x : α // x ≠ a}] :
    (sMax {x : α // x ≠ a}).1 = sMax α := by
  refine sMax_subtype_eq_of (Ne.symm ha) ?_
  intro x _
  exact le_sMax α x

end SubtypeOrder

section SlotCongr
variable {α β : Type*} [LinearOrder α] [Fintype α] [Nonempty α]
  [LinearOrder β] [Fintype β] [Nonempty β]
variable {σ : α ≃ β}

lemma rowSlot_inl_congr {r r' : α} (h : r = r') (h1 : σ r ≠ sMin β) (h2 : σ r' ≠ sMin β) :
    (Sum.inl (⟨r, h1⟩ : {r : α // σ r ≠ sMin β}) : {r : α // σ r ≠ sMin β} ⊕
      {r : α // σ r ≠ sMax β}) = Sum.inl ⟨r', h2⟩ := by
  subst h
  exact congrArg Sum.inl (Subtype.ext rfl)

lemma rowSlot_inr_congr {r r' : α} (h : r = r') (h1 : σ r ≠ sMax β) (h2 : σ r' ≠ sMax β) :
    (Sum.inr (⟨r, h1⟩ : {r : α // σ r ≠ sMax β}) : {r : α // σ r ≠ sMin β} ⊕
      {r : α // σ r ≠ sMax β}) = Sum.inr ⟨r', h2⟩ := by
  subst h
  exact congrArg Sum.inr (Subtype.ext rfl)

end SlotCongr

end Submission.Obl.FoolingTight__degree_exists
