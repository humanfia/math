/- Adapted from this LOT tree, o092, session x0317, commit 9697971769c3.
   Original file: Submission/Obl/k4_scalar_tangent_isotropic_improvement/ScalarPhysicalPreparation.lean -/
import Submission.Obl.k4_scalar_grid_parameter_preparation.PhysicalGridCertificate

/-! Shared physical support, stable mass floors and hereditary counts. -/

namespace Submission.Obl.k4_scalar_grid_parameter_preparation

noncomputable section

open Set MeasureTheory Filter
open scoped Classical BigOperators ENNReal

theorem exists_scalar_physical_preparation {X : Type*} [MeasurableSpace X]
    (N K : ℕ → ℝ) (hN : ∀ k, 2 ≤ N k) (hNt : Tendsto N atTop atTop)
    (hK : (∀ k, 1 ≤ K k) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, K k ≤ N k ^ ε)
    (W : ℕ → ℕ) (a : X → Fin 5 → ℝ) (ha : Measurable a)
    (ν : (k : ℕ) → Fin (W k) → Measure X)
    (ρ : (k : ℕ) → Fin (W k) → Measure (X × ℝ))
    (π : (k : ℕ) → Fin (W k) → Measure ℝ)
    (E₀ : (k : ℕ) → Fin (W k) → Set (X × ℝ)) (d S : ℝ) (hS : 0 < S)
    (hbase : ∀ k g, IsProbabilityMeasure (ν k g) ∧ MeasurableSet (E₀ k g) ∧
      ∀ p ∈ E₀ k g, p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ e, |a p.1 e| ≤ K k)
    (hfinite : ∀ k g, IsFiniteMeasure (ρ k g))
    (hcaps : ∀ R : ℝ, 1 < R → ∀ᶠ k in atTop, ScalarOriginalCapsAt N K W ρ π a d S R k)
    (hpure : ∀ R : ℝ, 1 < R → ∀ᶠ k in atTop, ∀ g r, R⁻¹ ≤ r → r ≤ R → ∀ q,
      ρ k g {p | physicalScalarGridTag (N k ^ (-r)) (scalarPacketPosition a p) = q} ≤
        ENNReal.ofReal (K k * N k ^ (-((2 + d) * r))))
    (hpackets : ∀ R : ℝ, 1 < R → ∀ᶠ k in atTop, ScalarPacketSequenceAt N K W ν ρ a d R k) :
    ∃ (H : ℕ → ℝ) (M : ℕ → ℕ) (E : (k : ℕ) → Fin (W k) → Set (X × ℝ)),
      ((∀ k, 1 ≤ H k) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, H k ≤ N k ^ ε) ∧
      (∀ k, 1 ≤ M k ∧ N k ^ (1 / (M k : ℝ)) ≤ H k) ∧
      (∀ k g, MeasurableSet (E k g) ∧ E k g ⊆ E₀ k g) ∧
      (∀ᶠ k in atTop, ∀ g, ρ k g (E₀ k g \ E k g) ≤ ENNReal.ofReal (2 / (100 * K k))) ∧
      ∀ R : ℝ, 1 < R → ∀ᶠ k in atTop, ∀ (g : Fin (W k)) (r : ℝ),
        R⁻¹ ≤ r → r ≤ R → (∃ m : ℕ, r = (m : ℝ) / (M k : ℝ)) →
        (physicalScalarGridTag (N k ^ (-r)) '' (scalarPacketPosition a '' E k g)).Finite ∧
        ((physicalScalarGridTag (N k ^ (-r)) '' (scalarPacketPosition a '' E k g)).ncard : ℝ) ≤
          H k * N k ^ ((2 + d) * r) ∧
        (∀ p ∈ E k g, ENNReal.ofReal (N k ^ (-((2 + d) * r)) / H k) ≤
          ρ k g (E k g ∩ {p' | physicalScalarGridTag (N k ^ (-r)) (scalarPacketPosition a p') =
            physicalScalarGridTag (N k ^ (-r)) (scalarPacketPosition a p)})) ∧
        ∀ r₀ : ℝ, R⁻¹ ≤ r₀ → r₀ ≤ r → (∃ m : ℕ, r₀ = (m : ℝ) / (M k : ℝ)) →
          ∀ (Z : Set (X × ℝ)), Z ⊆ E k g → ∀ q₀ : Fin 3 → ℤ,
            {q : Fin 3 → ℤ | (ρ k g).restrict Z {p |
              physicalScalarGridTag (N k ^ (-r)) (scalarPacketPosition a p) = q ∧
              physicalScalarGridTag (N k ^ (-r₀)) (scalarPacketPosition a p) = q₀} ≠ 0}.Finite ∧
            ({q : Fin 3 → ℤ | (ρ k g).restrict Z {p |
              physicalScalarGridTag (N k ^ (-r)) (scalarPacketPosition a p) = q ∧
              physicalScalarGridTag (N k ^ (-r₀)) (scalarPacketPosition a p) = q₀} ≠ 0}.ncard : ℝ) ≤
                H k * N k ^ ((2 + d) * (r - r₀)) := by
  obtain ⟨H,M,E,hH,hM,hE,hloss,hcounts,hgrid⟩ :=
    exists_scalar_physical_preparation_on_grid N K hN hNt hK W a ha ν ρ π E₀ d S hS
      hbase hfinite hcaps hpure hpackets
  exact ⟨H,M,E,hH,hM,hE,hloss,hcounts⟩

end

end Submission.Obl.k4_scalar_grid_parameter_preparation
