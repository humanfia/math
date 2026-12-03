import Mathlib
import ChallengeDeps
import Submission.Obl.br3_restricted_root_packet_bounds.GramRows
import Submission.Obl.br3_restricted_root_packet_bounds.PhaseDerivatives
import Submission.Obl.br3_restricted_root_packet_bounds.RootGram
set_option linter.unusedVariables false

/-!
# `Submission.br3_restricted_root_packet_bounds`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_restricted_root_packet_bounds`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_restricted_root_packet_bounds/`
belong to this obligation.
-/

theorem Submission.br3_restricted_root_packet_bounds : ∀ R a₀ a₁ A : ℝ, 1 ≤ R → 0 < a₀ → 1 ≤ A → ∃ B : ℝ, 1 ≤ B ∧ ∀ lam : ℝ, 2 ≤ lam → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ (ζ : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))) (Φ : ℝ → (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry (fun c => Function.uncurry (Φ c))) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry ζ) → (∀ v p u w, inner ℝ (fderiv ℝ (ζ v) p u) w = inner ℝ u (fderiv ℝ (ζ v) p w)) → (∀ v p u, a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ∧ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ≤ a₁ * ‖u‖ ^ 2) → (∀ (k : ℕ) (q : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))), ‖iteratedFDeriv ℝ k (Function.uncurry (fun v => fderiv ℝ (ζ v))) q‖ ≤ A ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) → (∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x v, HasGradientAt (Φ c x) (ζ v (x - c • v)) v) → ∀ F : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet F → F ⊆ Metric.closedBall 0 R → ∀ f : (EuclideanSpace ℝ (Fin 2)) → ℂ, MeasureTheory.MemLp f 3 MeasureTheory.volume → (∀ v, ‖f v‖ ≤ F.indicator (fun _ => (1 : ℝ)) v) → ∀ s : ℝ, s = (MeasureTheory.volume F).toReal → MeasureTheory.MemLp f 2 MeasureTheory.volume ∧ MeasureTheory.eLpNorm f 2 MeasureTheory.volume ^ (3 : ℕ) ≤ ENNReal.ofReal (B * s) ∧ (∀ ρ : ℝ, ρ = lam ^ (-(1 : ℝ) / 2) → ∀ (n : ℕ) (V X : Fin n → (EuclideanSpace ℝ (Fin 2))) (ψ : Fin n → (EuclideanSpace ℝ (Fin 2)) → ℂ), (∀ i j, i ≠ j → ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖) → (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ i) ∧ (∀ v, ψ i v ≠ 0 → ‖v‖ ≤ 100) ∧ ∀ k v, ‖iteratedFDeriv ℝ k (ψ i) v‖ ≤ (100 : ℝ) ^ (k + 1) * (Nat.factorial k : ℝ) ^ 10) → ∀ m : Fin n → ℝ, (∀ i, m i = (ρ⁻¹ * ‖∫ v, Complex.exp (Complex.I * ((lam * Φ (1 / 2) (X i) v : ℝ) : ℂ)) * ψ i (ρ⁻¹ • (v - V i)) * f v‖) ^ 2) → (∑ i, m i) ≤ B * s ∧ ∀ b a : ℝ, 0 ≤ b → b ≤ a → a ≤ 1 / 2 → ∀ (U : (EuclideanSpace ℝ (Fin 2)) →ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 2))) (z : (EuclideanSpace ℝ (Fin 2))), (∀ i, |(U (V i - z)) 0| ≤ lam ^ (-b) ∧ |(U (V i - z)) 1| ≤ lam ^ (-a)) → (∑ i, m i) ≤ B * lam ^ (-(a + b))) := by
  intro R a₀ a₁ A hR ha₀ hA
  obtain ⟨D, hD, hGram⟩ :=
    Submission.Obl.br3_restricted_root_packet_bounds.exists_RootGramBound a₀ a₁ A ha₀ hA
  exact Submission.Obl.br3_restricted_root_packet_bounds.root_packet_bounds_of_gram
    R a₀ a₁ A D hD hGram
