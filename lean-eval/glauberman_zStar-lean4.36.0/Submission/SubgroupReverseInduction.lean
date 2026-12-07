import Submission.ConditionalFactorOrbitRemainderOrbitTrace

namespace Submission

theorem subgroup_natCard_lt_of_lt
    {G : Type} [Group G] [Finite G]
    {Q S : Subgroup G} (hQS : Q < S) :
    Nat.card Q < Nat.card S := by
  letI : Fintype Q := Fintype.ofFinite Q
  letI : Fintype S := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective
    (fun q : Q ↦ (⟨q, hQS.le q.property⟩ : S))
  · intro a b hab
    exact Subtype.ext (congrArg (fun z : S ↦ (z : G)) hab)
  · intro hsurjective
    apply hQS.ne
    apply le_antisymm hQS.le
    intro s hs
    obtain ⟨q, hq⟩ := hsurjective ⟨s, hs⟩
    have hval : (q : G) = s := congrArg (fun z : S ↦ (z : G)) hq
    rw [← hval]
    exact q.property

theorem strictSupergroupMeasure_lt
    {G : Type} [Group G] [Finite G]
    {Q S : Subgroup G} (hQS : Q < S) :
    Nat.card G - Nat.card S < Nat.card G - Nat.card Q := by
  have hcard : Nat.card Q < Nat.card S :=
    subgroup_natCard_lt_of_lt hQS
  have hle : Nat.card S ≤ Nat.card G := by
    letI : Fintype S := Fintype.ofFinite S
    letI : Fintype G := Fintype.ofFinite G
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective (fun s : S ↦ (s : G))
      Subtype.val_injective
  omega

theorem subgroup_strictSupergroup_induction
    {G : Type} [Group G] [Finite G]
    (P : Subgroup G → Prop)
    (step : ∀ Q : Subgroup G, (∀ S : Subgroup G, Q < S → P S) → P Q)
    (Q : Subgroup G) : P Q := by
  suffices h : ∀ n : ℕ, ∀ R : Subgroup G,
      Nat.card G - Nat.card R = n → P R by
    exact h (Nat.card G - Nat.card Q) Q rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n inductionHypothesis =>
      intro R hmeasure
      apply step R
      intro S hRS
      apply inductionHypothesis (Nat.card G - Nat.card S)
      · rw [← hmeasure]
        exact strictSupergroupMeasure_lt hRS
      · rfl

end Submission
