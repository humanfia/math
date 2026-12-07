import Submission.Lib.RibbonPermutation.CycleSurgery

/-!
Generic cycle, component and genus-zero permutation bookkeeping.
Adapted from: here:o023
Original proofs written in this workspace by session x0081.
-/


set_option autoImplicit false

namespace Submission.Lib.RibbonPermutation

variable {D : Type*}

noncomputable local instance decidableMerge (p : Prop) : Decidable p := Classical.propDecidable p

/-- Add one identification to an equivalence relation. -/
def mergeSetoid (r : Setoid D) (a b : D) : Setoid D :=
  Relation.EqvGen.setoid (fun x y => r x y ∨ x = a ∧ y = b)

theorem mergeSetoid_of_rel (r : Setoid D) (a b : D) {x y : D} (h : r x y) :
    mergeSetoid r a b x y := Relation.EqvGen.rel _ _ (Or.inl h)

theorem mergeSetoid_pair (r : Setoid D) (a b : D) : mergeSetoid r a b a b :=
  Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)

/-- Identifying points already equivalent leaves the quotient unchanged. -/
theorem mergeSetoid_eq_of_rel (r : Setoid D) (a b : D) (h : r a b) :
    mergeSetoid r a b = r := by
  apply Setoid.ext
  intro x y
  constructor
  · intro hxy
    induction hxy with
    | rel x y hxy =>
      rcases hxy with hxy | ⟨rfl, rfl⟩
      · exact hxy
      · exact h
    | refl => exact r.refl _
    | symm x y hxy ih => exact r.symm ih
    | trans x y z hxy hyz ih₁ ih₂ => exact r.trans ih₁ ih₂
  · exact mergeSetoid_of_rel r a b

private noncomputable def collapseClass (r : Setoid D) (a b : D) (h : ¬ r a b)
    (z : Quotient r) : {z : Quotient r // z ≠ Quotient.mk r b} := by
  classical
  exact if hz : z = Quotient.mk r b then
    ⟨Quotient.mk r a, fun he => h (Quotient.exact he)⟩ else ⟨z, hz⟩

private theorem collapseClass_respects (r : Setoid D) (a b : D) (h : ¬ r a b)
    {x y : D} (hxy : mergeSetoid r a b x y) :
    collapseClass r a b h (Quotient.mk r x) =
      collapseClass r a b h (Quotient.mk r y) := by
  classical
  induction hxy with
  | rel x y hxy =>
    rcases hxy with hxy | ⟨hx, hy⟩
    · exact congrArg _ (Quotient.sound hxy)
    · subst x
      subst y
      apply Subtype.ext
      have hab : (Quotient.mk r a) ≠ Quotient.mk r b := fun he => h (Quotient.exact he)
      simp [collapseClass, hab]
  | refl => rfl
  | symm x y hxy ih => exact ih.symm
  | trans x y z hxy hyz ih₁ ih₂ => exact ih₁.trans ih₂

private theorem collapseClass_complete (r : Setoid D) (a b : D) (h : ¬ r a b)
    {x y : D}
    (hxy : collapseClass r a b h (Quotient.mk r x) =
      collapseClass r a b h (Quotient.mk r y)) :
    mergeSetoid r a b x y := by
  classical
  have hv := congrArg Subtype.val hxy
  dsimp only [collapseClass] at hv
  split_ifs at hv with hx hy hy
  · exact mergeSetoid_of_rel r a b
      (r.trans (Quotient.exact hx) (r.symm (Quotient.exact hy)))
  · exact (mergeSetoid r a b).trans
      (mergeSetoid_of_rel r a b (Quotient.exact hx))
      ((mergeSetoid r a b).trans ((mergeSetoid_pair r a b).symm)
        (mergeSetoid_of_rel r a b (Quotient.exact hv)))
  · exact (mergeSetoid r a b).trans
      (mergeSetoid_of_rel r a b (Quotient.exact hv))
      ((mergeSetoid r a b).trans (mergeSetoid_pair r a b)
        (mergeSetoid_of_rel r a b (r.symm (Quotient.exact hy))))
  · exact mergeSetoid_of_rel r a b (Quotient.exact hv)

/-- Merging two distinct classes removes one class and keeps every other class. -/
noncomputable def mergeClassesEquiv (r : Setoid D) (a b : D) (h : ¬ r a b) :
    Quotient (mergeSetoid r a b) ≃ {z : Quotient r // z ≠ Quotient.mk r b} :=
  Equiv.ofBijective (Quotient.lift (fun x => collapseClass r a b h (Quotient.mk r x))
    (fun _ _ hxy => collapseClass_respects r a b h hxy)) ⟨by
    intro x y
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y =>
        intro hxy
        exact Quotient.sound (collapseClass_complete r a b h hxy), by
    rintro ⟨z, hz⟩
    induction z using Quotient.inductionOn with
    | h x =>
      refine ⟨Quotient.mk _ x, ?_⟩
      apply Subtype.ext
      simp [collapseClass, hz]⟩

/-- The quotient count decreases by one when distinct classes are identified. -/
theorem card_mergeSetoid_of_not_rel [Finite D] (r : Setoid D) (a b : D)
    (h : ¬ r a b) :
    Nat.card (Quotient r) = Nat.card (Quotient (mergeSetoid r a b)) + 1 := by
  classical
  let := Fintype.ofFinite (Quotient r)
  have he := Nat.card_congr (Equiv.optionSubtypeNe (Quotient.mk r b))
  rw [Nat.card_eq_fintype_card, Fintype.card_option] at he
  rw [Nat.card_congr (mergeClassesEquiv r a b h), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  simpa only [Nat.card_eq_fintype_card] using he.symm

/-- Exact quotient count after adding one identification. -/
theorem card_mergeSetoid [Finite D] (r : Setoid D) (a b : D) :
    Nat.card (Quotient r) = Nat.card (Quotient (mergeSetoid r a b)) +
      if r a b then 0 else 1 := by
  classical
  split_ifs with h
  · rw [mergeSetoid_eq_of_rel r a b h, Nat.add_zero]
  · exact card_mergeSetoid_of_not_rel r a b h

end Submission.Lib.RibbonPermutation
