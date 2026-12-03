/- Adapted from this LOT tree, o068, session x0258, commit 7c29a9b,
   Submission/Obl/br3_reference_modulation_exterior_square_tail/Glue.lean. -/
import Submission.Obl.br3_reference_modulation_exterior_square_tail.TailPacking

/-!
# From the single-atom estimate to the uniform finite-family tail

The only remaining analytic input is the single-atom estimate. The constants
in the summation depend only on data fixed before the frequency and the phase.
-/

namespace Submission.Obl.br3_reference_modulation_exterior_square_tail

set_option linter.unusedVariables false

/-- Assemble the exterior square tail from the individual atom bound. -/
theorem tail_of_atom_decay
    (hAtom : ∀ R S a₀ a₁ A : ℝ, 1 ≤ R → R ≤ S → 2 ≤ S → 0 < a₀ → 1 ≤ A → ∀ (χ : EuclideanSpace ℝ (Fin 2) → ℝ) (C : ℝ), 1 ≤ C → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → (∀ v, 0 ≤ χ v ∧ χ v ≤ 1) → (∀ v, χ v ≠ 0 → ‖v‖ ≤ 2) → (∀ k v, ‖iteratedFDeriv ℝ k (χ) v‖ ≤ C ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) → ∀ (M : ℕ → ℝ) (L : ℕ), ∃ D K : ℝ, S ≤ D ∧ 0 ≤ K ∧ ∀ lam : ℝ, 2 ≤ lam → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ (ζ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (Φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry (fun c => Function.uncurry (Φ c))) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry ζ) → (∀ v p u w, inner ℝ (fderiv ℝ (ζ v) p u) w = inner ℝ u (fderiv ℝ (ζ v) p w)) → (∀ v p u, a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ∧ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ≤ a₁ * ‖u‖ ^ 2) → (∀ (k : ℕ) (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)), ‖iteratedFDeriv ℝ k (Function.uncurry (fun v => fderiv ℝ (ζ v))) q‖ ≤ A ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) → (∀ c ∈ Set.Icc 0 1, ∀ x v, HasGradientAt (Φ c x) (ζ v (x - c • v)) v) → ∀ ρ : ℝ, ρ = lam ^ (-(1 : ℝ) / 2) → ∀ (V X : EuclideanSpace ℝ (Fin 2)), ‖V‖ ≤ S → D < ‖X‖ → ∀ (c : ℝ) (Y : EuclideanSpace ℝ (Fin 2)) (ψ : EuclideanSpace ℝ (Fin 2) → ℂ), c ∈ Set.Icc 0 1 → ‖Y‖ ≤ R → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → (∀ v, ψ v ≠ 0 → ‖v‖ ≤ R) → (∀ k v, ‖iteratedFDeriv ℝ k ψ v‖ ≤ M k) → ‖∫ v, Complex.exp (Complex.I * ((lam * Φ c Y v : ℝ) : ℂ)) * ψ v * (((ρ⁻¹ : ℝ) : ℂ) * (χ (ρ⁻¹ • (v - V)) : ℂ) * Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) 0 v : ℝ) : ℂ))) * Complex.exp (-(Complex.I * ((lam * inner ℝ (ζ (V) (X - (1 / 2 : ℝ) • V) - ζ (V) (-(1 / 2 : ℝ) • V)) (v - V) : ℝ) : ℂ))))‖ ≤ K * ρ ^ (L + 1) / ‖X‖ ^ L) :
    ∀ R S a₀ a₁ A : ℝ, 1 ≤ R → R ≤ S → 2 ≤ S → 0 < a₀ → 1 ≤ A → ∀ (χ : EuclideanSpace ℝ (Fin 2) → ℝ) (C : ℝ), 1 ≤ C → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → (∀ v, 0 ≤ χ v ∧ χ v ≤ 1) → (∀ v, χ v ≠ 0 → ‖v‖ ≤ 2) → (∀ k v, ‖iteratedFDeriv ℝ k (χ) v‖ ≤ C ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) → ∀ (J : ℕ) (M : ℕ → ℝ), 0 < J → ∃ D E : ℝ, S ≤ D ∧ 0 ≤ E ∧ ∀ lam : ℝ, 2 ≤ lam → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ (ζ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (Φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry (fun c => Function.uncurry (Φ c))) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry ζ) → (∀ v p u w, inner ℝ (fderiv ℝ (ζ v) p u) w = inner ℝ u (fderiv ℝ (ζ v) p w)) → (∀ v p u, a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ∧ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ≤ a₁ * ‖u‖ ^ 2) → (∀ (k : ℕ) (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)), ‖iteratedFDeriv ℝ k (Function.uncurry (fun v => fderiv ℝ (ζ v))) q‖ ≤ A ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) → (∀ c ∈ Set.Icc 0 1, ∀ x v, HasGradientAt (Φ c x) (ζ v (x - c • v)) v) → ∀ ρ : ℝ, ρ = lam ^ (-(1 : ℝ) / 2) → ∀ (n : ℕ) (V X : Fin n → EuclideanSpace ℝ (Fin 2)) (col : Fin n → Fin J), (∀ i j, i ≠ j → col i = col j → ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖) → (∀ i, ‖V i‖ ≤ S ∧ D < ‖X i‖) → ∀ (c : ℝ) (Y : EuclideanSpace ℝ (Fin 2)) (ψ : EuclideanSpace ℝ (Fin 2) → ℂ), c ∈ Set.Icc 0 1 → ‖Y‖ ≤ R → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → (∀ v, ψ v ≠ 0 → ‖v‖ ≤ R) → (∀ k v, ‖iteratedFDeriv ℝ k ψ v‖ ≤ M k) → (∑ i, ‖∫ v, Complex.exp (Complex.I * ((lam * Φ c Y v : ℝ) : ℂ)) * ψ v * (((ρ⁻¹ : ℝ) : ℂ) * (χ (ρ⁻¹ • (v - V i)) : ℂ) * Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) 0 v : ℝ) : ℂ))) * Complex.exp (-(Complex.I * ((lam * inner ℝ (ζ (V i) (X i - (1 / 2 : ℝ) • V i) - ζ (V i) (-(1 / 2 : ℝ) • V i)) (v - V i) : ℝ) : ℂ))))‖ ^ 2) ≤ (E * lam⁻¹ ^ 2) ^ 2 := by
  intro R S a₀ a₁ A hR hRS hS ha₀ hA χ C hC hχ hχ01 hχsupp hχjet J M hJ
  obtain ⟨D, K, hSD, hK, hdecay⟩ :=
    hAtom R S a₀ a₁ A hR hRS hS ha₀ hA χ C hC hχ hχ01 hχsupp hχjet M 5
  refine ⟨D, 32 * K * Real.sqrt (800 * (J : ℝ) * (8 * S + 2) ^ 2), hSD, by positivity, ?_⟩
  intro lam hlam σ hσ ζ Φ hΦ hζ hsym hdef hjet hgrad ρ hρ n V X col hsep hVX c Y ψ hc hY hψ hψsupp hψjet
  have hpoint (i : Fin n) : ‖∫ v, Complex.exp (Complex.I * ((lam * Φ c Y v : ℝ) : ℂ)) * ψ v * (((ρ⁻¹ : ℝ) : ℂ) * (χ (ρ⁻¹ • (v - V i)) : ℂ) * Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) 0 v : ℝ) : ℂ))) * Complex.exp (-(Complex.I * ((lam * inner ℝ (ζ (V i) (X i - (1 / 2 : ℝ) • V i) - ζ (V i) (-(1 / 2 : ℝ) • V i)) (v - V i) : ℝ) : ℂ))))‖ ≤ K * ρ ^ 6 / ‖X i‖ ^ 5 := by
    simpa using hdecay lam hlam σ hσ ζ Φ hΦ hζ hsym hdef hjet hgrad ρ hρ
      (V i) (X i) (hVX i).1 (hVX i).2 c Y ψ hc hY hψ hψsupp hψjet
  simpa using colored_square_sum_frequency_raw Finset.univ V X
    (fun i => ∫ v, Complex.exp (Complex.I * ((lam * Φ c Y v : ℝ) : ℂ)) * ψ v * (((ρ⁻¹ : ℝ) : ℂ) * (χ (ρ⁻¹ • (v - V i)) : ℂ) * Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) 0 v : ℝ) : ℂ))) * Complex.exp (-(Complex.I * ((lam * inner ℝ (ζ (V i) (X i - (1 / 2 : ℝ) • V i) - ζ (V i) (-(1 / 2 : ℝ) • V i)) (v - V i) : ℝ) : ℂ))))) hlam hρ (by linarith : 0 ≤ S) hK col
    (fun i _ j _ hij hcol => hsep i j hij hcol)
    (fun i _ => (hVX i).1) (fun i _ => by linarith [(hVX i).2]) (fun i _ => hpoint i)

end Submission.Obl.br3_reference_modulation_exterior_square_tail
