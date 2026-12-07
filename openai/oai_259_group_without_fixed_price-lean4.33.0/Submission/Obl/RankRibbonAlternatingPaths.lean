import Submission.Obl.RankRibbonAlternatingPaths.Basic

set_option autoImplicit false

theorem Submission.RankRibbonAlternatingPaths :
    ∀ (n D d : ℕ) (L : Fin D → Fin n × Bool) (β τ : Equiv.Perm (Fin D))
      (e : Fin d ↪ Fin D),
    (∀ x, β (β x) = x) →
    (∀ x, L (β x) = ((L x).1, !(L x).2)) →
    (∀ x, τ (τ x) = x) →
    (∀ x : Fin D, τ x = x ↔ ∃ i : Fin d, e i = x) →
    (∀ x, τ x ≠ x → L (τ x) = ((L x).1, !(L x).2)) →
    ∃ α : Equiv.Perm (Fin d), (∀ i, α (α i) = i) ∧
      (∀ i, α i ≠ i) ∧
      (∀ i, L (e (α i)) = ((L (e i)).1, !(L (e i)).2)) ∧
      (∀ i : Fin d, Relation.EqvGen
        (fun x y : Fin D => y = β x ∨ y = τ x) (e i) (e (α i))) := by
  intro n D d L β τ e hβ hβl hτ hfixed hτl
  exact Submission.Obl.RankRibbonAlternatingPaths.exists_endpoint_pairing
    d L β τ e hβ hβl hτ hfixed hτl
