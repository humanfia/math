import Submission.Lib.RibbonPermutation.MergeClasses

/-!
Generic cycle, component and genus-zero permutation bookkeeping.
Adapted from: here:o023
Original proofs written in this workspace by session x0081.
-/


set_option autoImplicit false

namespace Submission.Lib.RibbonPermutation

variable {D : Type*}

/-- Inclusion of all points except `none` on equivalence classes. -/
def includeClass (r : Setoid (Option D)) (s : Setoid D)
    (hs : ∀ x y, s x y ↔ r (some x) (some y)) : Quotient s → Quotient r :=
  Quotient.map some (fun {x y} h => (hs x y).mp h)

theorem includeClass_injective (r : Setoid (Option D)) (s : Setoid D)
    (hs : ∀ x y, s x y ↔ r (some x) (some y)) :
    Function.Injective (includeClass r s hs) := by
  intro a b
  induction a using Quotient.inductionOn with
  | h x =>
    induction b using Quotient.inductionOn with
    | h y =>
      intro h
      exact Quotient.sound ((hs x y).mpr (Quotient.exact h))

/-- Removing a point attached to a remaining class preserves the quotient. -/
noncomputable def attachedQuotientEquiv (r : Setoid (Option D)) (s : Setoid D)
    (hs : ∀ x y, s x y ↔ r (some x) (some y)) (a : D) (ha : r none (some a)) :
    Quotient s ≃ Quotient r :=
  Equiv.ofBijective (includeClass r s hs) ⟨includeClass_injective r s hs, by
    intro z
    induction z using Quotient.inductionOn with
    | h z =>
      cases z with
      | none => exact ⟨Quotient.mk _ a, Quotient.sound (r.symm ha)⟩
      | some a => exact ⟨Quotient.mk _ a, rfl⟩⟩

/-- Removing an isolated point removes exactly one quotient class. -/
noncomputable def isolatedQuotientEquiv (r : Setoid (Option D)) (s : Setoid D)
    (hs : ∀ x y, s x y ↔ r (some x) (some y)) (hi : ∀ a, ¬ r none (some a)) :
    Option (Quotient s) ≃ Quotient r :=
  Equiv.ofBijective (fun z => z.elim (Quotient.mk _ none) (includeClass r s hs)) ⟨by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b =>
        induction b using Quotient.inductionOn with
        | h b => exact (hi b (Quotient.exact hab)).elim
    | some a =>
      cases b with
      | none =>
        induction a using Quotient.inductionOn with
        | h a => exact (hi a (r.symm (Quotient.exact hab))).elim
      | some b => exact congrArg some (includeClass_injective r s hs hab), by
    intro z
    induction z using Quotient.inductionOn with
    | h z =>
      cases z with
      | none => exact ⟨none, rfl⟩
      | some a => exact ⟨some (Quotient.mk _ a), rfl⟩⟩

theorem card_quotient_of_attached (r : Setoid (Option D)) (s : Setoid D)
    (hs : ∀ x y, s x y ↔ r (some x) (some y)) (a : D) (ha : r none (some a)) :
    Nat.card (Quotient s) = Nat.card (Quotient r) :=
  Nat.card_congr (attachedQuotientEquiv r s hs a ha)

theorem card_quotient_of_isolated [Finite D] (r : Setoid (Option D)) (s : Setoid D)
    (hs : ∀ x y, s x y ↔ r (some x) (some y)) (hi : ∀ a, ¬ r none (some a)) :
    Nat.card (Quotient r) = Nat.card (Quotient s) + 1 := by
  let := Fintype.ofFinite (Quotient s)
  rw [← Nat.card_congr (isolatedQuotientEquiv r s hs hi)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_option]

end Submission.Lib.RibbonPermutation
