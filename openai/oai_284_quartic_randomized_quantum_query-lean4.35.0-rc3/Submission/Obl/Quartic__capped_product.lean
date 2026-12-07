import Submission.Obl.Quartic__capped_product.Bound
set_option linter.unusedVariables false

/-!
# `Submission.Quartic.capped_product`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Quartic__capped_product`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Quartic__capped_product/`
belong to this obligation.
-/

theorem Submission.Quartic.capped_product : ∀ (n r L : ℕ) (P : (Fin n → Bool) → Option Bool) (mu : (Fin n → Bool) → ℝ) (beta : ℝ), (∀ a, 0 ≤ mu a) → (∑ a, mu a) = 1 → 0 ≤ beta → beta ≤ 1 → (∀ T : QueryComplexity.DecisionTree n, T.depth ≤ L → (∑ a, if P a = some (T.eval a) then mu a else 0) ≤ beta) → ∀ (next : List Bool → Option (Fin r × Fin n)) (guess : List Bool → Fin r → Bool), ((fun (step : (Fin r → Fin n → Bool) → List Bool → List Bool) => (∀ (U : Fin r → Fin n → Bool) (h : Fin r), (∑ q ∈ Finset.range (r * L), if (next ((step U)^[q] [])).map Prod.fst = some h then 1 else 0) ≤ L) → (∑ U : Fin r → Fin n → Bool, (∏ h : Fin r, mu (U h)) * (if ∀ h : Fin r, P (U h) = some (guess ((step U)^[r * L] []) h) then (1 : ℝ) else 0)) ≤ beta ^ r) (fun U hist => match next hist with | none => hist | some (h, j) => hist ++ [U h j])) := by
  intro n r L P mu beta hmu hmass hb₀ hb₁ hhard next guess hcap
  classical
  change Submission.Obl.Quartic__capped_product.expectation P next guess (r * L) []
    (fun _ => mu) ≤ beta ^ r
  calc
    _ ≤ ∏ _ : Fin r, Submission.Obl.Quartic__capped_product.value P L mu := by
      exact Submission.Obl.Quartic__capped_product.adaptive_bound P next guess (r * L) []
        (fun _ => mu) (fun _ => L) (fun _ => hmu) (fun U _ h => hcap U h)
    _ ≤ ∏ _ : Fin r, beta := by
      apply Finset.prod_le_prod₀
      · intro h _
        exact Submission.Obl.Quartic__capped_product.value_nonneg P mu hmu L
      · intro h _
        apply Submission.Obl.Quartic__capped_product.value_le
        intro T hd
        exact hhard T hd
    _ = beta ^ r := by simp
