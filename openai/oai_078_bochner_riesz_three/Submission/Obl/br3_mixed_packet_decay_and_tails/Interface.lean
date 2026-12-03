/- Adapted from this LOT tree, o083 session x0307, commit 82e536d,
   Submission/Obl/br3_intermediate_packet_decomposition/Interface.lean. Original attributions are retained below. -/
import Mathlib

/-!
# Named pieces of the frozen statement of o083, and the two analytic interfaces

`PhaseClass`, `Win`, `atom` and `test` are the four functions to which the frozen statement of
`Submission.br3_intermediate_packet_decomposition` is applied, written as definitions (they unfold
to exactly the frozen lambdas).

The proof is split into a construction (the Fourier frame, its windows, coefficients, cutoff and
count) and two analytic estimates, stated here as propositions:

* `MixedDecay`: a test of time `c` and scale `ρ ∈ [s, 1]` paired with one modulated root atom of
  scale `s = λ^(-1/2)` decays in the mismatch of their phase gradients at the atom's center;
* `TailBound`: the all-order transport tails of the frozen statement, for any finite separated
  family of atoms with uniform windows and any coefficients.
-/

open MeasureTheory

namespace Submission.Obl.br3_mixed_packet_decay_and_tails

/-- The plane. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The frozen phase class. -/
def PhaseClass (a₀ a₁ A σ : ℝ) (ζ : E2 → E2 → E2) (Φ : ℝ → E2 → E2 → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry (fun c => Function.uncurry (Φ c))) ∧
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry ζ) ∧
    (∀ v p u w, inner ℝ (fderiv ℝ (ζ v) p u) w = inner ℝ u (fderiv ℝ (ζ v) p w)) ∧
    (∀ v p u, a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ∧
      σ * inner ℝ (fderiv ℝ (ζ v) p u) u ≤ a₁ * ‖u‖ ^ 2) ∧
    (∀ (k : ℕ) (q : E2 × E2), ‖iteratedFDeriv ℝ k (Function.uncurry (fun v => fderiv ℝ (ζ v))) q‖ ≤
      A ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) ∧
    (∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x v, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)

/-- The frozen window class. -/
def Win (R : ℝ) (M : ℕ → ℝ) (ψ : E2 → ℂ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ (∀ v, ψ v ≠ 0 → ‖v‖ ≤ R) ∧
    ∀ k v, ‖iteratedFDeriv ℝ k ψ v‖ ≤ M k

/-- The frozen root atom. -/
noncomputable def atom (Φ : ℝ → E2 → E2 → ℝ) (lam s : ℝ) (V X : E2) (η : E2 → ℂ) (v : E2) : ℂ :=
  ((s⁻¹ : ℝ) : ℂ) * η (s⁻¹ • (v - V)) * Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) X v : ℝ) : ℂ)))

/-- The frozen test pairing. -/
noncomputable def test (Φ : ℝ → E2 → E2 → ℝ) (lam c ρ : ℝ) (V X : E2) (ψ f : E2 → ℂ) : ℂ :=
  ((ρ⁻¹ : ℝ) : ℂ) * ∫ v, Complex.exp (Complex.I * ((lam * Φ c X v : ℝ) : ℂ)) * ψ (ρ⁻¹ • (v - V)) * f v

/-- A root atom of scale `s` with an extra plane-wave modulation of frequency `ξ` at its center. -/
noncomputable def modAtom (Φ : ℝ → E2 → E2 → ℝ) (lam s : ℝ) (V X ξ : E2) (w : E2 → ℂ)
    (v : E2) : ℂ :=
  ((s⁻¹ : ℝ) : ℂ) * w (s⁻¹ • (v - V)) * Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) X v : ℝ) : ℂ))) *
    Complex.exp (-(Complex.I * ((lam * inner ℝ ξ (v - V) : ℝ) : ℂ)))

/-- **Mixed pairing decay** (interface). A test of time `c`, scale `ρ ∈ [s, 1]`, center `W` and
position `Y` against one modulated root atom decays in the mismatch
`s⁻¹ |ζ(V, Y - c V) - ζ(V, X - V/2) - ξ|` of the phase gradients at the atom's center. All
constants precede `λ`, the phase, the points, the windows and `ξ`. -/
def MixedDecay : Prop :=
  ∀ (a₀ A R D r₀ : ℝ) (M B : ℕ → ℝ) (K : ℕ), 0 < a₀ → 1 ≤ A → 1 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
    ∀ lam : ℝ, 2 ≤ lam → ∀ (a₁ σ : ℝ) (ζ : E2 → E2 → E2) (Φ : ℝ → E2 → E2 → ℝ),
    (σ = 1 ∨ σ = -1) → PhaseClass a₀ a₁ A σ ζ Φ → ∀ s : ℝ, s = lam ^ (-(1 : ℝ) / 2) →
    ∀ c ρ : ℝ, c ∈ Set.Icc (0 : ℝ) 1 → s ≤ ρ → ρ ≤ 1 →
    ∀ (W Y V X ξ : E2) (ψ w : E2 → ℂ), ‖W‖ ≤ R → ‖Y‖ ≤ R → ‖X‖ ≤ D → Win R M ψ → Win r₀ B w →
      ‖test Φ lam c ρ W Y ψ (modAtom Φ lam s V X ξ w)‖ ≤
        C * (s / ρ) * ((1 + s⁻¹ * ‖ζ V (Y - c • V) - ζ V (X - (1 / 2 : ℝ) • V) - ξ‖)⁻¹) ^ K

/-- **All-order transport tails** (interface), exactly clause 7b of the frozen statement for any
finite colour-separated family with uniform windows and arbitrary coefficients, with the `L²`
norm of the input replaced by the `ℓ²` norm of the coefficients. -/
def TailBound : Prop :=
  ∀ (a₀ A R D : ℝ) (M B : ℕ → ℝ) (J : ℕ), 0 < a₀ → 1 ≤ A → 1 ≤ R → ∀ k : ℕ, ∃ H : ℝ, 0 ≤ H ∧
    ∀ lam : ℝ, 2 ≤ lam → ∀ (a₁ σ : ℝ) (ζ : E2 → E2 → E2) (Φ : ℝ → E2 → E2 → ℝ),
    (σ = 1 ∨ σ = -1) → PhaseClass a₀ a₁ A σ ζ Φ → ∀ s : ℝ, s = lam ^ (-(1 : ℝ) / 2) →
    ∀ (n : ℕ) (V X : Fin n → E2) (η : Fin n → E2 → ℂ) (co : Fin n → ℂ) (col : Fin n → Fin J),
    (∀ i j, i ≠ j → col i = col j → s ≤ ‖V i - V j‖ ∨ s ≤ ‖X i - X j‖) →
    (∀ i, ‖V i‖ ≤ D ∧ ‖X i‖ ≤ D ∧ Win 4 B (η i)) →
    ∀ (c ρ : ℝ) (W Y : E2) (ψ : E2 → ℂ), c ∈ Set.Icc (0 : ℝ) 1 → s ≤ ρ → ρ ≤ 1 →
      ‖W‖ ≤ R → ‖Y‖ ≤ R → Win R M ψ → ∀ (F : Finset (Fin n)) (T : ℝ), 2 ≤ T →
      ‖test Φ lam c ρ W Y ψ (fun v => ∑ i ∈ F.filter (fun i => T * s ≤ ‖Y - X i - (c - 1 / 2) • V i‖),
          co i * atom Φ lam s (V i) (X i) (η i) v)‖ ≤
        H * T ^ (-((k : ℝ) + 1)) * Real.sqrt (∑ i, ‖co i‖ ^ 2)

end Submission.Obl.br3_mixed_packet_decay_and_tails
