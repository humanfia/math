import Mathlib

namespace Submission.Obl.k4_contact_shifted_quadratic_candidates

open Set MeasureTheory
open scoped ENNReal

noncomputable section

/-- A retained incidence floor relative to an ORIGINAL assignment implies
a prior floor for the refined trajectory set. Neither prior is conditioned. -/
theorem original_prior_floor_of_incidence_floor
    {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (μ ρ : Measure (α × ℝ)) {K s q : ℝ} (hK : 0 < K) (hq : 0 < q)
    (hμ : μ ≤ ENNReal.ofReal K • ν.prod volume) (hρ : ρ ≤ μ)
    (A S : Set α) (F : Set (α × ℝ))
    (hsub : F ⊆ S ×ˢ Icc s (s + q)) (lam : ℝ≥0∞)
    (hfloor : (lam * ENNReal.ofReal q) * ν A ≤ ρ F) :
    (ENNReal.ofReal K⁻¹ * lam) * ν A ≤ ν S := by
  have hunit (x : ℝ) (hx : 0 < x) :
      ENNReal.ofReal x * ENNReal.ofReal x⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hx.le, mul_inv_cancel₀ hx.ne', ENNReal.ofReal_one]
  have hcap : ρ F ≤ (ENNReal.ofReal K * ENNReal.ofReal q) * ν S := by
    calc
      ρ F ≤ (ENNReal.ofReal K • ν.prod volume) F := (hρ.trans hμ) _
      _ ≤ (ENNReal.ofReal K • ν.prod volume) (S ×ˢ Icc s (s + q)) := measure_mono hsub
      _ = _ := by
        rw [Measure.smul_apply, smul_eq_mul, Measure.prod_prod, Real.volume_Icc]
        have heq : s + q - s = q := by ring
        rw [heq]
        ring
  calc
    _ = ((lam * ENNReal.ofReal q) * ν A) *
        (ENNReal.ofReal q⁻¹ * ENNReal.ofReal K⁻¹) := by
      calc
        _ = (ENNReal.ofReal K⁻¹ * lam) * ν A *
            (ENNReal.ofReal q * ENNReal.ofReal q⁻¹) := by rw [hunit q hq, mul_one]
        _ = _ := by ring
    _ ≤ ((ENNReal.ofReal K * ENNReal.ofReal q) * ν S) *
        (ENNReal.ofReal q⁻¹ * ENNReal.ofReal K⁻¹) :=
      mul_le_mul' (hfloor.trans hcap) le_rfl
    _ = ν S := by
      calc
        _ = ν S * (ENNReal.ofReal K * ENNReal.ofReal K⁻¹) *
            (ENNReal.ofReal q * ENNReal.ofReal q⁻¹) := by ring
        _ = _ := by rw [hunit K hK, hunit q hq, mul_one, mul_one]

/-- The original palette numerator survives a trajectory refinement once
its original-prior comparison has been restored. -/
theorem refined_label_palette_cap
    {α V : Type*} [MeasurableSpace α] [MeasurableSpace V]
    (μ ρ : Measure (α × ℝ)) (hρ : ρ ≤ μ) (ν : Measure α) (π : Measure V)
    (control : α × ℝ → V) (A B S : Set α) (J : Set ℝ)
    (hSB : S ⊆ B) (K q L : ℝ≥0∞) (hprior : ν A ≤ L * ν S)
    (hcap : ∀ W : Set V, μ {p | p ∈ B ×ˢ J ∧ control p ∈ W} ≤
      (K * q) * ν A * π W) :
    ∀ W : Set V, ρ {p | p ∈ S ×ˢ J ∧ control p ∈ W} ≤
      ((K * L) * q) * ν S * π W := by
  intro W
  calc
    _ ≤ μ {p | p ∈ B ×ˢ J ∧ control p ∈ W} := by
      apply (hρ _).trans
      exact measure_mono (fun p hp => ⟨⟨hSB hp.1.1, hp.1.2⟩, hp.2⟩)
    _ ≤ (K * q) * ν A * π W := hcap W
    _ ≤ (K * q) * (L * ν S) * π W := by gcongr
    _ = _ := by ring

end

end Submission.Obl.k4_contact_shifted_quadratic_candidates
