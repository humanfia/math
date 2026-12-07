import Submission.Obl.RankRibbonNullPairing.IndexedPairing

set_option autoImplicit false

theorem Submission.RankRibbonNullPairing :
    ∀ (n : ℕ) (W : List (Fin n × Bool)), FreeGroup.mk W = 1 →
    ∃ β : Equiv.Perm (Fin W.length), (∀ i, β (β i) = i) ∧
      (∀ i, β i ≠ i) ∧
      (∀ i, W.get (β i) = ((W.get i).1, !(W.get i).2)) ∧
      (∀ i j : Fin W.length, ¬ (i < j ∧ j < β i ∧ β i < β j)) := by
  intro n W hW
  exact Submission.Obl.RankRibbonNullPairing.IndexedPairing.exists_noncrossing_pairing W hW
