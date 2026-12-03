import Mathlib
import ChallengeDeps
import Submission.Obl.br3_uniform_reference_root_windows.WindowPackage
set_option linter.unusedVariables false

/-!
# `Submission.br3_uniform_reference_root_windows`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_uniform_reference_root_windows`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_uniform_reference_root_windows/`
belong to this obligation.
-/

theorem Submission.br3_uniform_reference_root_windows : ∀ (χ : EuclideanSpace ℝ (Fin 2) → ℝ) (C : ℝ), 1 ≤ C → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → (∀ v, χ v ≠ 0 → ‖v‖ ≤ 2) → (∀ k v, ‖iteratedFDeriv ℝ k χ v‖ ≤ C ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) → ∀ A D : ℝ, 1 ≤ A → 2 ≤ D → ∃ (K : ℝ) (N : ℕ → ℝ), 1 ≤ K ∧ ∀ lam : ℝ, 2 ≤ lam → ∀ (ζ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (Φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry (fun c => Function.uncurry (Φ c))) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry ζ) → (∀ (k : ℕ) (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)), ‖iteratedFDeriv ℝ k (Function.uncurry (fun v => fderiv ℝ (ζ v))) q‖ ≤ A ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) → (∀ c ∈ Set.Icc 0 1, ∀ x v, HasGradientAt (Φ c x) (ζ v (x - c • v)) v) → ∀ ρ : ℝ, ρ = lam ^ (-(1 : ℝ) / 2) → ∀ V X : EuclideanSpace ℝ (Fin 2), ∃ η θ : EuclideanSpace ℝ (Fin 2) → ℂ, (∀ v, ((ρ⁻¹ : ℝ) : ℂ) * η (ρ⁻¹ • (v - V)) * Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) X v : ℝ) : ℂ))) = ((ρ⁻¹ : ℝ) : ℂ) * (χ (ρ⁻¹ • (v - (V))) : ℂ) * Complex.exp (-(Complex.I * ((lam * (Φ (1 / 2) 0 v) : ℝ) : ℂ))) * Complex.exp (-(Complex.I * ((lam * inner ℝ (ζ (V) ((X) - (1 / 2 : ℝ) • (V)) - ζ (V) (-(1 / 2 : ℝ) • (V))) (v - (V)) : ℝ) : ℂ)))) ∧ (‖X‖ ≤ D → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η ∧ (∀ v, η v ≠ 0 → ‖v‖ ≤ 2) ∧ (∀ k v, ‖iteratedFDeriv ℝ k η v‖ ≤ N k) ∧ (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ ∧ (∀ v, θ v ≠ 0 → ‖v‖ ≤ 100) ∧ ∀ k v, ‖iteratedFDeriv ℝ k θ v‖ ≤ (100 : ℝ) ^ (k + 1) * (Nat.factorial k : ℝ) ^ 10) ∧ (∀ f : EuclideanSpace ℝ (Fin 2) → ℂ, MeasureTheory.MemLp f 2 MeasureTheory.volume → ‖∫ v, starRingEnd ℂ (((ρ⁻¹ : ℝ) : ℂ) * (χ (ρ⁻¹ • (v - (V))) : ℂ) * Complex.exp (-(Complex.I * ((lam * (Φ (1 / 2) 0 v) : ℝ) : ℂ))) * Complex.exp (-(Complex.I * ((lam * inner ℝ (ζ (V) ((X) - (1 / 2 : ℝ) • (V)) - ζ (V) (-(1 / 2 : ℝ) • (V))) (v - (V)) : ℝ) : ℂ)))) * f v‖ ^ 2 ≤ K ^ 2 * ((ρ⁻¹ * ‖∫ v, Complex.exp (Complex.I * ((lam * Φ (1 / 2) X v : ℝ) : ℂ)) * θ (ρ⁻¹ • (v - V)) * f v‖) ^ 2))) := by
  intro χ C hC hχ hχs hχg A D hA hD
  obtain ⟨K, N, hK, h⟩ := Submission.Obl.br3_uniform_reference_root_windows.uniform_reference_root_windows
    χ C hC hχ hχs hχg A D hA (by linarith)
  refine ⟨K, N, hK, fun lam hlam ζ Φ _ hζ hAζ hgrad ρ hρ V X => ?_⟩
  obtain ⟨hid, hX⟩ := h lam hlam ζ Φ hζ hAζ hgrad ρ hρ V X
  refine ⟨Submission.Obl.br3_uniform_reference_root_windows.etaWin χ ζ Φ lam ρ V X,
    Submission.Obl.br3_uniform_reference_root_windows.thetaWin K χ ζ Φ lam ρ V X, hid,
    fun hXD => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hX hXD
  exact ⟨h1, h2, h3, h4, fun f _ => h5 f⟩
