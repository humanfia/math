import Mathlib
import Submission.Obl.iharm_three_point_second_variation.Bound
import Submission.Obl.iharm_three_point_second_variation.Hessian

/-!
# Glue for o040

The frozen statement follows from `secondVar_neg` (Bound.lean) and the calculus identity
`HessianIdentity`: at a triple with `zh 0 ≠ zh 1` the test is `C²` and its Hessian on the SR
direction equals `secondVar B P c h r` with `c` the midpoint, `h = zh 2 - c`, `r = ‖zh 0 - zh 1‖`.
-/

namespace Submission.Obl.iharm_three_point_second_variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The affine-plus-penalty test of the frozen statement. -/
noncomputable def testFn (B : E → ℝ) (P : E) : (Fin 3 → E) → ℝ := fun v =>
  inner ℝ P (v 0) + inner ℝ P (v 1) - 2 * inner ℝ P (v 2) +
    (B ((1 / 2 : ℝ) • (v 0 + v 1)) * (‖v 0 - v 1‖ - ‖v 0 - v 1‖ * Real.sqrt ‖v 0 - v 1‖ / 8) +
      ‖v 2 - (1 / 2 : ℝ) • (v 0 + v 1)‖ ^ 2 / ‖v 0 - v 1‖ ^ 2)

/-- The SR direction of the frozen statement: coefficients `1, 1, -1/2` times the Riesz
representatives of the coordinate partial derivatives. -/
noncomputable def srDir (Ψ : (Fin 3 → E) → ℝ) (zh : Fin 3 → E) : Fin 3 → E :=
  fun j => (if j = 2 then (-1 / 2 : ℝ) else 1) •
    (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y => Ψ (Function.update zh j y)) (zh j))

variable (E) in
/-- The calculus identity: `C²` and the Hessian on the SR direction is `secondVar`. -/
def HessianIdentity : Prop :=
  ∀ (B : E → ℝ), ContDiff ℝ 2 B → ∀ (P : E) (zh : Fin 3 → E), 0 < ‖zh 0 - zh 1‖ →
    ContDiffAt ℝ 2 (testFn B P) zh ∧
      fderiv ℝ (fderiv ℝ (testFn B P)) zh (srDir (testFn B P) zh) (srDir (testFn B P) zh) =
        secondVar B P ((1 / 2 : ℝ) • (zh 0 + zh 1)) (zh 2 - (1 / 2 : ℝ) • (zh 0 + zh 1))
          ‖zh 0 - zh 1‖

/-- The frozen statement, from the calculus identity. -/
theorem main_of_hessianIdentity [FiniteDimensional ℝ E] (hid : HessianIdentity E)
    (δ C : ℝ) (hδ : 0 < δ) (hC : 0 < C) (B : E → ℝ) (hB : ContDiff ℝ 2 B)
    (hBlow : ∀ z : E, δ / 2 ≤ B z) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (P : E) (zh : Fin 3 → E) (Ψ : (Fin 3 → E) → ℝ), Ψ = (fun v => inner ℝ P (v 0) + inner ℝ P (v 1) - 2 * inner ℝ P (v 2) + (B ((1 / 2 : ℝ) • (v 0 + v 1)) * (‖v 0 - v 1‖ - ‖v 0 - v 1‖ * Real.sqrt ‖v 0 - v 1‖ / 8) + ‖v 2 - (1 / 2 : ℝ) • (v 0 + v 1)‖ ^ 2 / ‖v 0 - v 1‖ ^ 2)) → ‖P‖ ≤ C → ‖((1 / 2 : ℝ) • (zh 0 + zh 1))‖ ≤ 1 / 2 → 0 < ‖zh 0 - zh 1‖ → ‖zh 0 - zh 1‖ < ρ → ‖zh 2 - ((1 / 2 : ℝ) • (zh 0 + zh 1))‖ ≤ C * ‖zh 0 - zh 1‖ ^ 2 → ContDiffAt ℝ 2 Ψ zh ∧ fderiv ℝ (fderiv ℝ Ψ) zh (fun j => (if j = 2 then (-1 / 2 : ℝ) else 1) • (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y => Ψ (Function.update zh j y)) (zh j))) (fun j => (if j = 2 then (-1 / 2 : ℝ) else 1) • (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y => Ψ (Function.update zh j y)) (zh j))) < 0 := by
  obtain ⟨ρ, hρ, hneg⟩ := secondVar_neg hδ hC hB hBlow
  refine ⟨ρ, hρ, ?_⟩
  intro P zh Ψ hΨ hP hc hr hrρ hh
  have hΨ' : Ψ = testFn B P := hΨ
  subst hΨ'
  obtain ⟨hcd, heq⟩ := hid B hB P zh hr
  refine ⟨hcd, ?_⟩
  change fderiv ℝ (fderiv ℝ (testFn B P)) zh (srDir (testFn B P) zh)
    (srDir (testFn B P) zh) < 0
  rw [heq]
  exact hneg _ _ _ _ hP hc hr hrρ hh

/-- The coordinate computation proves the calculus identity used in the assembly. -/
lemma hessianIdentity [FiniteDimensional ℝ E] : HessianIdentity E := by
  intro B hB P zh hr
  exact test_calculus P zh hB.contDiffAt (norm_pos_iff.mp hr)

end Submission.Obl.iharm_three_point_second_variation
