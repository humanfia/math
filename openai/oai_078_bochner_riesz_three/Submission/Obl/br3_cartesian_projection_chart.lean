import Mathlib
import ChallengeDeps
import Submission.Obl.br3_cartesian_projection_chart.Closure
import Submission.Obl.br3_cartesian_projection_chart.Chart
set_option linter.unusedVariables false

/-!
# `Submission.br3_cartesian_projection_chart`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_cartesian_projection_chart`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_cartesian_projection_chart/`
belong to this obligation.
-/

theorem Submission.br3_cartesian_projection_chart : ∀ t k : ℝ, 0 < t → t < 2 → 0 < k → k ≤ 1 → ∀ η D : ℝ, 0 < η → 0 < D → ∃ σ d : ℝ, 0 < σ ∧ 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ < d → ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), (∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ dist x y) → δ ^ (-t) ≤ (P.card : ℝ) → ∀ a0 a1 : ℝ, a0 ∈ Set.Icc (0 : ℝ) 1 → a1 ∈ Set.Icc (0 : ℝ) 1 → δ ^ σ ≤ |a1-a0| → ∀ R : Finset (EuclideanSpace ℝ (Fin 2)), R ⊆ P → (∀ b ∈ ({a0,a1} : Finset ℝ), ((R.image (fun x => δ * (Int.floor ((x 1-b*x 0)/δ) : ℝ))).card : ℝ) ≤ δ ^ (-t/2-σ) ∧ ∀ y r : ℝ, δ ≤ r → r ≤ 1 → (((R.image (fun x => δ * (Int.floor ((x 1-b*x 0)/δ) : ℝ))).filter (fun x => |x-y| ≤ r)).card : ℝ) ≤ δ ^ (-t/2-σ) * r ^ (k/16)) → ∀ T : Finset ℝ, T.Nonempty → (∀ a ∈ T, a ∈ Set.Icc (0 : ℝ) 1) → (∀ y r : ℝ, δ ≤ r → r ≤ 1 → ((T.filter (fun a => |a-y| ≤ r)).card : ℝ) ≤ δ ^ (-σ) * r ^ k * T.card) → ∀ F : ℝ → Finset (EuclideanSpace ℝ (Fin 2)), (∀ a ∈ T, F a ⊆ R ∧ δ ^ σ * P.card ≤ ((F a).card : ℝ) ∧ (((F a).image (fun x => ⌊(x 1-a*x 0)/δ⌋)).card : ℝ) < δ ^ (-t/2-σ)) → ∃ ρ : ℝ, 0 < ρ ∧ ρ < D ∧ ∃ A B C : Finset ℝ, C.Nonempty ∧ (∀ c ∈ C, c ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ U ∈ ({A,B} : Finset (Finset ℝ)), U.Nonempty ∧ (∀ x ∈ U, ∀ y ∈ U, x ≠ y → ρ ≤ |x-y|) ∧ ρ ^ (η-t/2) ≤ (U.card : ℝ) ∧ (U.card : ℝ) ≤ ρ ^ (-t/2-η)) ∧ (∀ U ∈ ({A,B,C} : Finset (Finset ℝ)), ∀ y r : ℝ, ρ ≤ r → r ≤ 1 → ((U.filter (fun x => |x-y| ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ (k/64) * U.card) ∧ ∃ G : ℝ → Finset (ℝ × ℝ), ∀ c ∈ C, G c ⊆ A.product B ∧ ρ ^ η * A.card * B.card ≤ ((G c).card : ℝ) ∧ (((G c).image (fun x => ⌊(x.1+c*x.2)/ρ⌋)).card : ℝ) < ρ ^ (-η) * A.card := by
  apply Submission.Obl.br3_cartesian_projection_chart.projection_chart_of_selection
  intro δ s M k hδ hs hs1 hk hk1 hM a₀ a₁ ha₀ ha₁ htrans T hT hTI hTnc
  exact Submission.Obl.br3_cartesian_projection_chart.chart_select
    hδ hs hs1 hk hk1 hM ha₀ ha₁ htrans T hT hTI hTnc
