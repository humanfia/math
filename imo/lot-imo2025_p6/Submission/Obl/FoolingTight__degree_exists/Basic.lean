import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Submission.Obl.FoolingTight__degree_exists
open Finset

section Basic
variable {α β : Type*} [Fintype α] [Fintype β] [LinearOrder α] [LinearOrder β]
  [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β]

noncomputable def sMin (γ : Type*) [LinearOrder γ] [Fintype γ] [Nonempty γ] : γ :=
  Finset.univ.min' Finset.univ_nonempty

noncomputable def sMax (γ : Type*) [LinearOrder γ] [Fintype γ] [Nonempty γ] : γ :=
  Finset.univ.max' Finset.univ_nonempty

lemma sMin_le (γ : Type*) [LinearOrder γ] [Fintype γ] [Nonempty γ] (x : γ) : sMin γ ≤ x :=
  Finset.min'_le _ _ (Finset.mem_univ x)

lemma le_sMax (γ : Type*) [LinearOrder γ] [Fintype γ] [Nonempty γ] (x : γ) : x ≤ sMax γ :=
  Finset.le_max' _ _ (Finset.mem_univ x)

lemma exists_lt_of_ne_sMin {γ : Type*} [LinearOrder γ] [Fintype γ] [Nonempty γ]
    {x : γ} (h : x ≠ sMin γ) : ∃ y, y < x :=
  ⟨sMin γ, lt_of_le_of_ne (sMin_le γ x) (Ne.symm h)⟩

lemma exists_gt_of_ne_sMax {γ : Type*} [LinearOrder γ] [Fintype γ] [Nonempty γ]
    {x : γ} (h : x ≠ sMax γ) : ∃ y, x < y :=
  ⟨sMax γ, lt_of_le_of_ne (le_sMax γ x) h⟩

lemma ne_sMin_of_exists_lt {γ : Type*} [LinearOrder γ] [Fintype γ] [Nonempty γ]
    {x : γ} (h : ∃ y, y < x) : x ≠ sMin γ := by
  rintro rfl; obtain ⟨y, hy⟩ := h; exact not_lt_of_ge (sMin_le γ y) hy

lemma ne_sMax_of_exists_gt {γ : Type*} [LinearOrder γ] [Fintype γ] [Nonempty γ]
    {x : γ} (h : ∃ y, x < y) : x ≠ sMax γ := by
  rintro rfl; obtain ⟨y, hy⟩ := h; exact not_lt_of_ge (le_sMax γ y) hy

/-- row slots: left (σ r ≠ min) and right (σ r ≠ max) -/
noncomputable def RowSlot (σ : α ≃ β) : Type _ :=
  {r : α // σ r ≠ sMin β} ⊕ {r : α // σ r ≠ sMax β}

/-- column slots: above (τ c ≠ min) and below (τ c ≠ max) -/
noncomputable def ColSlot (σ : α ≃ β) : Type _ :=
  {c : β // σ.symm c ≠ sMin α} ⊕ {c : β // σ.symm c ≠ sMax α}

noncomputable abbrev rowSlotFintype (σ : α ≃ β) : Fintype (RowSlot σ) := by
  dsimp [RowSlot]; infer_instance

noncomputable abbrev colSlotFintype (σ : α ≃ β) : Fintype (ColSlot σ) := by
  dsimp [ColSlot]; infer_instance

noncomputable abbrev rowSlotDecEq (σ : α ≃ β) : DecidableEq (RowSlot σ) := by
  dsimp [RowSlot]; infer_instance

noncomputable abbrev colSlotDecEq (σ : α ≃ β) : DecidableEq (ColSlot σ) := by
  dsimp [ColSlot]; infer_instance

attribute [local instance] rowSlotFintype colSlotFintype rowSlotDecEq colSlotDecEq




/-- Adjacency: the cell `(r,c)` realises both slots. -/
def Adj (σ : α ≃ β) : RowSlot σ → ColSlot σ → Prop
  | Sum.inl r, Sum.inl c => c.1 < σ r.1 ∧ r.1 < σ.symm c.1
  | Sum.inl r, Sum.inr c => c.1 < σ r.1 ∧ σ.symm c.1 < r.1
  | Sum.inr r, Sum.inl c => σ r.1 < c.1 ∧ r.1 < σ.symm c.1
  | Sum.inr r, Sum.inr c => σ r.1 < c.1 ∧ σ.symm c.1 < r.1

noncomputable def nbrs (σ : α ≃ β) (x : RowSlot σ) : Finset (ColSlot σ) := by
  classical
  exact Finset.univ.filter (fun y => Adj σ x y)

lemma mem_nbrs (σ : α ≃ β) (x : RowSlot σ) (y : ColSlot σ) :
    y ∈ nbrs σ x ↔ Adj σ x y := by
  simp [nbrs]


end Basic

attribute [local instance] rowSlotFintype colSlotFintype rowSlotDecEq colSlotDecEq



section Cards
variable {α β : Type*} [Fintype α] [Fintype β] [LinearOrder α] [LinearOrder β]
  [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β]

lemma card_subtype_ne_sMin (σ : α ≃ β) :
    Fintype.card {r : α // σ r ≠ sMin β} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype_compl (fun r => σ r = sMin β)]
  have h1 : Fintype.card {r : α // σ r = sMin β} = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨σ.symm (sMin β), by simp⟩, ?_⟩
    rintro ⟨r, hr⟩
    apply Subtype.ext
    show r = σ.symm (sMin β)
    rw [← hr, Equiv.symm_apply_apply]
  omega

lemma card_subtype_ne_sMax (σ : α ≃ β) :
    Fintype.card {r : α // σ r ≠ sMax β} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype_compl (fun r => σ r = sMax β)]
  have h1 : Fintype.card {r : α // σ r = sMax β} = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨σ.symm (sMax β), by simp⟩, ?_⟩
    rintro ⟨r, hr⟩
    apply Subtype.ext
    show r = σ.symm (sMax β)
    rw [← hr, Equiv.symm_apply_apply]
  omega

lemma card_rowSlot (σ : α ≃ β) :
    Fintype.card (RowSlot σ) = Fintype.card α + Fintype.card β - 2 := by
  unfold RowSlot
  rw [Fintype.card_sum, card_subtype_ne_sMin σ, card_subtype_ne_sMax σ]
  have h : Fintype.card β = Fintype.card α := Fintype.card_congr σ.symm
  omega

lemma card_colSlot (σ : α ≃ β) :
    Fintype.card (ColSlot σ) = Fintype.card α + Fintype.card β - 2 := by
  unfold ColSlot
  rw [Fintype.card_sum, card_subtype_ne_sMin σ.symm, card_subtype_ne_sMax σ.symm]
  have h : Fintype.card β = Fintype.card α := Fintype.card_congr σ.symm
  omega

end Cards

/-- Hall's condition for the slot graph. -/
def HallStmt (n : ℕ) : Prop :=
  ∀ (α β : Type*) [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    [LinearOrder α] [LinearOrder β] [DecidableEq α] [DecidableEq β],
    Fintype.card α = n → Fintype.card β = n →
    ∀ (σ : α ≃ β) (X : Finset (RowSlot σ)), X.card ≤ (X.biUnion (nbrs σ)).card


section Induction
variable {α β : Type*} [Fintype α] [Fintype β] [LinearOrder α] [LinearOrder β]
  [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β]

variable (σ : α ≃ β)

/-- delete an element from a finite linear order; cardinality -/
lemma card_subtype_ne (a : α) : Fintype.card {r : α // r ≠ a} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype_compl (fun r => r = a)]
  have h1 : Fintype.card {r : α // r = a} = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨a, rfl⟩, by rintro ⟨r, hr⟩; exact Subtype.ext hr⟩
  omega

end Induction

section Ind2
variable {α β : Type*} [Fintype α] [Fintype β] [LinearOrder α] [LinearOrder β]
  [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β]

/-- the row of a row slot -/
def rowOf (σ : α ≃ β) : RowSlot σ → α
  | Sum.inl r => r.1
  | Sum.inr r => r.1

/-- the column of a column slot -/
def colOf (σ : α ≃ β) : ColSlot σ → β
  | Sum.inl c => c.1
  | Sum.inr c => c.1

/-- a row slot is kept when its row survives and its interval survives the column deletion -/
noncomputable def keep (σ : α ≃ β) (m0 : α) (c0 : β) (x : RowSlot σ) : Prop :=
  rowOf σ x ≠ m0 ∧ ∃ c : β, c ≠ c0 ∧
    (x.elim (fun r => c < σ r.1) (fun r => σ r.1 < c))

/-- deleting row `m0` and column `c0 = σ m0` from the board -/
noncomputable def restrictEquiv (σ : α ≃ β) (m0 : α) (c0 : β) (hc : c0 = σ m0) :
    {r : α // r ≠ m0} ≃ {c : β // c ≠ c0} where
  toFun r := ⟨σ r.1, by
    intro h
    exact r.2 (σ.injective (by rw [h]; exact hc))⟩
  invFun c := ⟨σ.symm c.1, by
    intro h
    apply c.2
    have h2 : σ (σ.symm c.1) = σ m0 := by rw [h]
    rw [σ.apply_symm_apply] at h2
    exact h2.trans hc.symm⟩
  left_inv r := by apply Subtype.ext; simp
  right_inv c := by apply Subtype.ext; simp

/-- the compressed row slot of a kept slot -/
noncomputable def compSlot (σ : α ≃ β) (m0 : α) (c0 : β) (hc : c0 = σ m0)
    [Nonempty {c : β // c ≠ c0}]
    (x : RowSlot σ) (h : keep σ m0 c0 x) : RowSlot (restrictEquiv σ m0 c0 hc) :=
  match x, h with
  | Sum.inl r, h =>
      Sum.inl ⟨⟨r.1, h.1⟩, by
        apply ne_sMin_of_exists_lt
        obtain ⟨c, hcne, hlt⟩ := h.2
        exact ⟨⟨c, hcne⟩, by
          show c < σ r.1
          exact hlt⟩⟩
  | Sum.inr r, h =>
      Sum.inr ⟨⟨r.1, h.1⟩, by
        apply ne_sMax_of_exists_gt
        obtain ⟨c, hcne, hlt⟩ := h.2
        exact ⟨⟨c, hcne⟩, by
          show σ r.1 < c
          exact hlt⟩⟩

end Ind2

section Step
variable {α β : Type*} [Fintype α] [Fintype β] [LinearOrder α] [LinearOrder β]
  [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β]

/-- the slots of X kept when deleting row m0 and column c0 -/
noncomputable def keepSet (σ : α ≃ β) (m0 : α) (c0 : β) (X : Finset (RowSlot σ)) :
    Finset (RowSlot σ) := by
  classical
  exact X.filter (fun x => keep σ m0 c0 x)

/-- the compressed selection -/
noncomputable def compSel (σ : α ≃ β) (m0 : α) (c0 : β) (hc : c0 = σ m0)
    [Nonempty {c : β // c ≠ c0}] (X : Finset (RowSlot σ)) :
    Finset (RowSlot (restrictEquiv σ m0 c0 hc)) := by
  classical
  exact (keepSet σ m0 c0 X).attach.image (fun x =>
    compSlot σ m0 c0 hc x.1 (Finset.mem_filter.mp x.2).2)

@[simp] lemma compSlot_rowOf (σ : α ≃ β) (m0 : α) (c0 : β) (hc : c0 = σ m0)
    [Nonempty {c : β // c ≠ c0}] (x : RowSlot σ) (h : keep σ m0 c0 x) :
    (rowOf (restrictEquiv σ m0 c0 hc) (compSlot σ m0 c0 hc x h)).1 = rowOf σ x := by
  cases x <;> rfl

lemma compSel_card (σ : α ≃ β) (m0 : α) (c0 : β) (hc : c0 = σ m0)
    [Nonempty {c : β // c ≠ c0}] (X : Finset (RowSlot σ)) :
    (compSel σ m0 c0 hc X).card = (keepSet σ m0 c0 X).card := by
  classical
  unfold compSel
  have hinj : Function.Injective
      (fun x : {x // x ∈ keepSet σ m0 c0 X} =>
        compSlot σ m0 c0 hc x.1 (Finset.mem_filter.mp x.2).2) := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ heq
    have hrow : rowOf σ x = rowOf σ y := by
      have h2 := congrArg (fun z => (rowOf (restrictEquiv σ m0 c0 hc) z).1) heq
      simpa using h2
    have hside : x = y := by
      cases x with
      | inl r =>
        cases y with
        | inl r' => exact congrArg Sum.inl (Subtype.ext hrow)
        | inr r' => cases heq
      | inr r =>
        cases y with
        | inl r' => cases heq
        | inr r' => exact congrArg Sum.inr (Subtype.ext hrow)
    exact Subtype.ext hside
  rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]

end Step
end Submission.Obl.FoolingTight__degree_exists
