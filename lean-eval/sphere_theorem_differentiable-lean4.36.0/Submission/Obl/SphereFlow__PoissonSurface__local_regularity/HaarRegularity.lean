import Submission.Obl.SphereFlow__PoissonSurface__local_regularity.EuclideanRegularity

open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace Submission.Obl.SphereFlow__PoissonSurface__local_regularity

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time

/-- Changing the normalization of Haar measure preserves the weak equation
and the smooth almost-everywhere representative. -/
theorem local_regularity_R2_haar (ν : Measure R2) [ν.IsAddHaarMeasure]
    {U : Set R2} (hU : IsOpen U) {A : R2 → (R2 →L[ℝ] ℝ) →L[ℝ] R2}
    {u F : R2 → ℝ} {G : R2 → R2 →L[ℝ] ℝ}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A U)
    (hpos : ∀ y ∈ U, ∀ ℓ : R2 →L[ℝ] ℝ, ℓ ≠ 0 → 0 < ℓ (A y ℓ))
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hu : ∀ K : Set R2, IsCompact K → K ⊆ U → MemLp u 2 (ν.restrict K))
    (hG : ∀ K : Set R2, IsCompact K → K ⊆ U → MemLp G 2 (ν.restrict K))
    (hgrad : HasWeakGradientOn ν U u G)
    (hdiv : HasWeakDivergenceOn ν U (fun y => A y (G y)) F) :
    ∃ w : R2 → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) w U ∧ u =ᵐ[ν.restrict U] w := by
  let c := addHaarScalarFactor ν (volume : Measure R2)
  have hc : c ≠ 0 := (addHaarScalarFactor_pos_of_isAddHaarMeasure ν volume).ne'
  have hcR : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hc
  have hν : ν = c • (volume : Measure R2) := isAddLeftInvariant_eq_smul ν volume
  have hvol : (volume : Measure R2) = addHaarScalarFactor volume ν • ν :=
    isAddLeftInvariant_eq_smul volume ν
  have hu' (K : Set R2) (hK : IsCompact K) (hKU : K ⊆ U) : MemLp u 2 (volume.restrict K) := by
    rw [hvol, Measure.restrict_smul]
    exact (hu K hK hKU).smul_measure (c := (addHaarScalarFactor volume ν : ℝ≥0∞)) ENNReal.coe_ne_top
  have hG' (K : Set R2) (hK : IsCompact K) (hKU : K ⊆ U) : MemLp G 2 (volume.restrict K) := by
    rw [hvol, Measure.restrict_smul]
    exact (hG K hK hKU).smul_measure (c := (addHaarScalarFactor volume ν : ℝ≥0∞)) ENNReal.coe_ne_top
  have hgrad' : HasWeakGradientOn volume U u G := by
    intro ψ hψ hψc hψU v
    have hh := hgrad ψ hψ hψc hψU v
    rw [hν] at hh
    simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, ← mul_neg] at hh
    exact (mul_left_cancel₀ hcR) hh
  have hdiv' : HasWeakDivergenceOn volume U (fun y => A y (G y)) F := by
    intro ψ hψ hψc hψU
    have hh := hdiv ψ hψ hψc hψU
    rw [hν] at hh
    simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, ← mul_neg] at hh
    exact (mul_left_cancel₀ hcR) hh
  obtain ⟨w, hw, hae⟩ := local_regularity_R2 hU hA hpos hF hu' hG' hgrad' hdiv'
  refine ⟨w, hw, ?_⟩
  rw [hν, Measure.restrict_smul]
  exact ae_smul_measure hae c

end Submission.Obl.SphereFlow__PoissonSurface__local_regularity
