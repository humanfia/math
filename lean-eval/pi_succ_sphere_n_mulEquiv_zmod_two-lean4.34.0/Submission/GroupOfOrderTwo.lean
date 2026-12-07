import Mathlib.GroupTheory.SpecificGroups.Cyclic

noncomputable section

namespace Submission.GroupOfOrderTwo

/-- Any group with exactly two elements is multiplicatively isomorphic to
`ZMod 2`. -/
theorem nonempty_mulEquiv_zmod_two_of_natCard_eq_two
    {G : Type*} [Group G] (hcard : Nat.card G = 2) :
    Nonempty (G ≃* Multiplicative (ZMod 2)) := by
  have htarget : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    simp
  exact ⟨mulEquivOfPrimeCardEq (p := 2) hcard htarget⟩

end Submission.GroupOfOrderTwo
