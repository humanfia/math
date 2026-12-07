import Submission.Lib.RationalTwoIsogeny
import Submission.Obl.Mazur__no_stable_cyclic_subgroup
/-- An independent rational involution turns orders 10 and 12 into forbidden cyclic
isogeny degrees 20 and 24 on a two-isogenous curve. -/
theorem Submission.Mazur.exclude_mixed_two_orders : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (f : (ZMod 2 × ZMod n) →+ WeierstrassCurve.Affine.Point E),
    Function.Injective f → n ∉ ({10, 12} : Finset ℕ) := by
  classical
  intro E _ n f hf hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  obtain ⟨W, hW, P, hP, hstable⟩ :=
    Submission.Lib.RationalTwoIsogeny.cyclic_isogeny_from_independent_two
      (AlgebraicClosure ℚ) E n (by omega) (by omega) f hf
  apply Submission.Mazur.no_stable_cyclic_subgroup W P _ hstable
  rw [hP]
  rcases hn with rfl | rfl <;> decide
