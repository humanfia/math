import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set Filter Topology

noncomputable section

/-- Finitely many continuous functions have constant zero/nonzero status on
some nonempty open inside any prescribed nonempty open. -/
theorem exists_open_constant_zero_status
    {X : Type*} [TopologicalSpace X] (n : ℕ) (g : Fin n → C(X, ℝ))
    (V : TopologicalSpace.Opens X) (hV : (V : Set X).Nonempty) :
    ∃ W : TopologicalSpace.Opens X, W ≤ V ∧ (W : Set X).Nonempty ∧
      ∀ i, (∀ x ∈ W, g i x = 0) ∨ (∀ x ∈ W, g i x ≠ 0) := by
  induction n with
  | zero => exact ⟨V, le_rfl, hV, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨U, hUV, hU, hstatus⟩ := ih (fun i => g i.castSucc)
    by_cases h : ∃ x ∈ U, g (Fin.last n) x ≠ 0
    · let W : TopologicalSpace.Opens X :=
        ⟨(U : Set X) ∩ {x | g (Fin.last n) x ≠ 0},
          U.isOpen.inter ((isClosed_eq (g (Fin.last n)).continuous continuous_const).isOpen_compl)⟩
      refine ⟨W, fun x hx => hUV hx.1, h, ?_⟩
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact Or.inr (fun x hx => hx.2)
      · exact (hstatus j).imp
          (fun hz x hx => hz x hx.1) (fun hn x hx => hn x hx.1)
    · refine ⟨U, hUV, hU, ?_⟩
      intro i
      refine Fin.lastCases ?_ (fun j => hstatus j) i
      exact Or.inl (fun x hx => by
        by_contra hn
        exact h ⟨x, hx, hn⟩)

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
