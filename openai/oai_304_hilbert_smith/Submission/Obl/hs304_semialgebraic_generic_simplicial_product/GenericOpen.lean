import Mathlib

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

/-- Finitely many generic properties of open sets hold simultaneously when
each is preserved by further restriction. -/
theorem exists_open_all_finite_generic {B I : Type} [TopologicalSpace B] [Finite I]
    (Q : I → TopologicalSpace.Opens B → Prop)
    (hmono : ∀ i (U V : TopologicalSpace.Opens B), U ≤ V → Q i V → Q i U)
    (hgeneric : ∀ i (V : TopologicalSpace.Opens B), (V : Set B).Nonempty →
      ∃ W : TopologicalSpace.Opens B, W ≤ V ∧ (W : Set B).Nonempty ∧ Q i W)
    (V : TopologicalSpace.Opens B) (hV : (V : Set B).Nonempty) :
    ∃ W : TopologicalSpace.Opens B, W ≤ V ∧ (W : Set B).Nonempty ∧ ∀ i, Q i W := by
  classical
  let _ := Fintype.ofFinite I
  have aux (s : Finset I) : ∀ (V : TopologicalSpace.Opens B),
      (V : Set B).Nonempty → ∃ W : TopologicalSpace.Opens B,
        W ≤ V ∧ (W : Set B).Nonempty ∧ ∀ i ∈ s, Q i W := by
    induction s using Finset.induction_on with
    | empty => exact fun V hV => ⟨V, le_rfl, hV, by simp⟩
    | @insert i s hi ih =>
        intro V hV
        obtain ⟨U, hUV, hU, hiU⟩ := hgeneric i V hV
        obtain ⟨W, hWU, hW, hsW⟩ := ih U hU
        refine ⟨W, hWU.trans hUV, hW, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hmono j W U hWU hiU
        · exact hsW j hj
  obtain ⟨W, hWV, hW, hQ⟩ := aux Finset.univ V hV
  exact ⟨W, hWV, hW, fun i => hQ i (Finset.mem_univ i)⟩

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
