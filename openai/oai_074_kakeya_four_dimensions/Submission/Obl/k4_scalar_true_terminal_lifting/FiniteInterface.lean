import Submission.Obl.k4_scalar_true_terminal_lifting.Interface
import Submission.Obl.k4_scalar_true_atlas_terminal_lists.Monotonicity

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Submission.Obl.k4_scalar_true_terminal_lifting

open MeasureTheory Filter
open Submission.Obl.k4_scalar_linear_critical_extremizers.Split

abbrev RawChartData := k4_scalar_true_atlas_terminal_lists.RawChartData
abbrev RawChart := k4_scalar_true_atlas_terminal_lists.RawChart

/-- Only the finite probability and time-support facts used in composition. -/
def SampleValid (p : Code) (k : ℕ) : Prop :=
  2 ≤ N p k ∧ ∀ a : Fin (W p k), 0 ≤ ω p k a ∧
    IsProbabilityMeasure (ν p k a) ∧ MeasurableSet (E p k a) ∧
    E p k a ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) 1

theorem sample_valid_of_exact {p : Code} (hp : Exact p) (k : ℕ) : SampleValid p k := by
  refine ⟨hp.1.1 k, fun a => ?_⟩
  have ha := (hp.2.1 k).2.2.2.1 a
  exact ⟨(hp.2.1 k).2.1 a, ha.1, ha.2.2.2.1, ha.2.2.2.2.1⟩

/-- A finite geometric composition step. The density comparison is an explicit
input, and no observation lists are required or produced. The complexity is
chosen before either small loss or either sample is chosen. -/
def FiniteRawComposition : Prop :=
  ∀ H : ℝ, 0 ≤ H → ∀ B₀ B₁ : ℕ, 1 ≤ B₀ → 1 ≤ B₁ →
    ∃ B₂ : ℕ, 1 ≤ B₂ ∧
    ∀ (p q : Code) (l k : ℕ) (r h₀ ε δ : ℝ),
      SampleValid p l → SampleValid q k → N q k = N p l → 0 ≤ r → L q = L p - r →
      0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 → 2 ≤ N q k ^ ε → h₀ ≤ H →
    ∀ (T : ℕ) (γ : Fin (W q k) → Fin (W p l))
      (j : Fin (W q k) → Fin (2 ^ T))
      (A : Fin (W q k) → Set (ℕ × (Fin 5 → ℝ)))
      (C : Fin (W q k) → Set ((ℕ × (Fin 5 → ℝ)) × ℝ))
      (u v J : Fin (W q k) → ℝ)
      (P : Fin (W q k) → MvPolynomial (Fin 2) ℝ)
      (θ : Fin (W q k) → (ℕ × (Fin 5 → ℝ)) → (ℕ × (Fin 5 → ℝ))),
      RawChartData p B₀ r r h₀ ε false l T (W q k) γ j A C u v J P →
      (∀ i, Measurable (θ i) ∧ (∀ a, (θ i a).1 = a.1) ∧
        (∀ a t, y (θ i a) ((t - (j i : ℕ) * ((2 : ℝ) ^ T)⁻¹) / ((2 : ℝ) ^ T)⁻¹) =
          (y a t - u i - t * v i) / J i) ∧
        (∀ a t, x (θ i a) ((t - (j i : ℕ) * ((2 : ℝ) ^ T)⁻¹) / ((2 : ℝ) ^ T)⁻¹) =
          (x a t - MvPolynomial.eval ![t, y a t] (P i)) / N p l ^ (-r)) ∧
        ν q k i = (ν p l (γ i) (A i))⁻¹ •
          Measure.map (θ i) ((ν p l (γ i)).restrict (A i)) ∧
        mu q k i = (ENNReal.ofReal (((2 : ℝ) ^ T)⁻¹) * ν p l (γ i) (A i))⁻¹ •
          Measure.map (fun z => (θ i z.1,
            (z.2 - (j i : ℕ) * ((2 : ℝ) ^ T)⁻¹) / ((2 : ℝ) ^ T)⁻¹))
            ((mu p l (γ i)).restrict (C i))) →
      ((fun Z : ℝ => 0 < Z ∧ ∀ i, ω q k i =
          (ω p l (γ i) * ((2 : ℝ) ^ T)⁻¹ * (ν p l (γ i) (A i)).toReal) / Z)
        (∑ i : Fin (W q k), ω p l (γ i) * ((2 : ℝ) ^ T)⁻¹ *
          (ν p l (γ i) (A i)).toReal)) →
      (∑ i : Fin (W q k),
        @ite ENNReal
          (ν p l (γ i) (A i) < ENNReal.ofReal (N q k ^ (f q (L q) - f p (L p) - δ) * J i))
          (Classical.propDecidable _)
          (ENNReal.ofReal (ω q k i) * mu q k i Set.univ) 0) ≤
        ENNReal.ofReal ((N q k ^ (-ε)) / 2) →
      ∀ h₁ : ℝ, RawChart q B₁ (L q) (L q) h₁ ε true k →
        RawChart p B₂ (L p) (L p) (h₀ + h₁) (8 * (ε + δ)) true l

end Submission.Obl.k4_scalar_true_terminal_lifting
