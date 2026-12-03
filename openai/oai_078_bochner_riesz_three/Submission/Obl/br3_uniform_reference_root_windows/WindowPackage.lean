import Submission.Obl.br3_uniform_reference_root_windows.WindowCanonical

/-!
# The window package

For a fixed window `χ` (jets `C^(k+1) (k!)³`, support radius two) and fixed `A`, `D`, the
constants `K = winScale C A D` and `N = jetConst C A D` are chosen before the frequency, the
phase and the sites. At every site `(V, X)` the windows `η = etaWin`, `θ = thetaWin K` satisfy
the exact atom identity, and on `‖X‖ ≤ D` the uniform jets, the canonical class of `θ` and the
comparison of the simple-atom coefficient with the canonical root pairing.
-/

open MeasureTheory Set Metric Filter
open scoped ContDiff Nat RealInnerProductSpace ComplexConjugate Topology

namespace Submission.Obl.br3_uniform_reference_root_windows

open Submission.Obl.br3_restricted_root_packet_bounds.GramDecay
open GramPhase Pair

/-- The simple-atom coefficient is a coefficient against the conjugate atom. -/
theorem integral_conj_simple_atom (χ : E2 → ℝ) (ζ : E2 → E2 → E2) (Φ : ℝ → E2 → E2 → ℝ)
    (lam : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (V X : E2) (f : E2 → ℂ) :
    ∫ v, starRingEnd ℂ (((ρ⁻¹ : ℝ) : ℂ) * (χ (ρ⁻¹ • (v - V)) : ℂ) *
        Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) 0 v : ℝ) : ℂ))) *
        Complex.exp (-(Complex.I * ((lam * inner ℝ (ζ V (X - (1 / 2 : ℝ) • V) -
          ζ V (-(1 / 2 : ℝ) • V)) (v - V) : ℝ) : ℂ)))) * f v =
      ∫ v, f v * conj (atom χ ζ Φ lam ρ V X v) := by
  congr 1
  funext v
  rw [← atom_eq χ ζ Φ lam hρ V X v]
  simp only [atom]
  ring

/-- **Uniform reference root windows** (the statement of o082, in this namespace). -/
theorem uniform_reference_root_windows (χ : E2 → ℝ) (C : ℝ) (hC : 1 ≤ C)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχs : ∀ v, χ v ≠ 0 → ‖v‖ ≤ 2)
    (hχg : ∀ k v, ‖iteratedFDeriv ℝ k (χ) v‖ ≤ C ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3)
    (A D : ℝ) (hA : 1 ≤ A) (hD : 0 ≤ D) :
    ∃ (K : ℝ) (N : ℕ → ℝ), 1 ≤ K ∧ ∀ lam : ℝ, 2 ≤ lam →
      ∀ (ζ : E2 → E2 → E2) (Φ : ℝ → E2 → E2 → ℝ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry ζ) →
      (∀ (k : ℕ) (q : E2 × E2),
        ‖iteratedFDeriv ℝ k (Function.uncurry (fun v => fderiv ℝ (ζ v))) q‖ ≤
          A ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) →
      (∀ c ∈ Set.Icc 0 1, ∀ x v, HasGradientAt (Φ c x) (ζ v (x - c • v)) v) →
      ∀ ρ : ℝ, ρ = lam ^ (-(1 : ℝ) / 2) → ∀ V X : E2,
      (∀ v, ((ρ⁻¹ : ℝ) : ℂ) * etaWin χ ζ Φ lam ρ V X (ρ⁻¹ • (v - V)) *
          Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) X v : ℝ) : ℂ))) =
        ((ρ⁻¹ : ℝ) : ℂ) * (χ (ρ⁻¹ • (v - V)) : ℂ) *
          Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) 0 v : ℝ) : ℂ))) *
          Complex.exp (-(Complex.I * ((lam * inner ℝ (ζ V (X - (1 / 2 : ℝ) • V) -
            ζ V (-(1 / 2 : ℝ) • V)) (v - V) : ℝ) : ℂ)))) ∧
      (‖X‖ ≤ D →
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (etaWin χ ζ Φ lam ρ V X) ∧
        (∀ v, etaWin χ ζ Φ lam ρ V X v ≠ 0 → ‖v‖ ≤ 2) ∧
        (∀ k v, ‖iteratedFDeriv ℝ k (etaWin χ ζ Φ lam ρ V X) v‖ ≤ N k) ∧
        (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (thetaWin K χ ζ Φ lam ρ V X) ∧
          (∀ v, thetaWin K χ ζ Φ lam ρ V X v ≠ 0 → ‖v‖ ≤ 100) ∧
          ∀ k v, ‖iteratedFDeriv ℝ k (thetaWin K χ ζ Φ lam ρ V X) v‖ ≤
            (100 : ℝ) ^ (k + 1) * (Nat.factorial k : ℝ) ^ 10) ∧
        (∀ f : E2 → ℂ,
          ‖∫ v, starRingEnd ℂ (((ρ⁻¹ : ℝ) : ℂ) * (χ (ρ⁻¹ • (v - V)) : ℂ) *
              Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) 0 v : ℝ) : ℂ))) *
              Complex.exp (-(Complex.I * ((lam * inner ℝ (ζ V (X - (1 / 2 : ℝ) • V) -
                ζ V (-(1 / 2 : ℝ) • V)) (v - V) : ℝ) : ℂ)))) * f v‖ ^ 2 ≤
            K ^ 2 * ((ρ⁻¹ * ‖∫ v, Complex.exp (Complex.I * ((lam * Φ (1 / 2) X v : ℝ) : ℂ)) *
              thetaWin K χ ζ Φ lam ρ V X (ρ⁻¹ • (v - V)) * f v‖) ^ 2))) := by
  have hC0 : 0 ≤ C := by linarith
  refine ⟨winScale C A D, jetConst C A D, one_le_winScale hC0 A D, ?_⟩
  intro lam hlam ζ Φ hζ hAζ hgrad ρ hρ V X
  obtain ⟨hρ0, hρ1, hlr⟩ := rho_facts hlam hρ
  refine ⟨fun v => atom_eq χ ζ Φ lam hρ0.ne' V X v, fun hX => ?_⟩
  refine ⟨contDiff_etaWin hχ hζ hgrad lam ρ V X, etaWin_support hχs lam ρ V X,
    fun k w => norm_iteratedFDeriv_etaWin_le hχ hχs hC hχg hζ hA hAζ hgrad hρ0 hρ1 hlr hD V X
      hX k w,
    ⟨contDiff_thetaWin _ hχ hζ hgrad lam ρ V X, thetaWin_support _ hχs lam ρ V X,
      fun k w => norm_iteratedFDeriv_thetaWin_canonical hχ hχs hC hχg hζ hA hAζ hgrad hρ0 hρ1
        hlr hD V X hX k w⟩, fun f => ?_⟩
  rw [integral_conj_simple_atom χ ζ Φ lam hρ0.ne' V X f]
  have h := norm_coeff_sq_le (χ := χ) (ζ := ζ) (Φ := Φ) (winScale_pos hC0 A D) hρ0 (1 : ℂ)
    (by rw [norm_one, one_mul]) f lam V X
  rwa [one_mul] at h

end Submission.Obl.br3_uniform_reference_root_windows
