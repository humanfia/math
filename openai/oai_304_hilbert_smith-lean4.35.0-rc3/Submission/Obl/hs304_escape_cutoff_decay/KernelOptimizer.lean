import Submission.Obl.hs304_escape_cutoff_decay.L2Euler
import Submission.Obl.hs304_escape_cutoff_decay.QuadraticMaximizer
import Submission.Obl.hs304_escape_cutoff_decay.L2KernelBound

namespace Submission.Obl.hs304_escape_cutoff_decay

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- The compact variational construction produces a probability density
whose energy exceeds one half and which satisfies the Euler equation. -/
theorem exists_probability_kernel_optimizer
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (hcompact : IsCompactOperator T)
    (hsym : ∀ u v : Lp ℝ 2 μ, ⟪u, T v⟫_ℝ = ⟪T u, v⟫_ℝ)
    (lam : ℝ) (hlam : 0 < lam)
    (hbound : ∀ u ∈ probabilityDensities μ, ⟪u, T u⟫_ℝ ≤ 1)
    (htrial : ∃ u ∈ probabilityDensities μ, 1 / 2 < kernelEnergy T lam u) :
    ∃ u ∈ probabilityDensities μ,
      1 / 2 < kernelEnergy T lam u ∧
      (∀ w ∈ probabilityDensities μ, kernelEnergy T lam w ≤ kernelEnergy T lam u) ∧
      (∀ᵐ x ∂μ, u x = max ((T u) x - kernelEnergy T lam u) 0 / lam) := by
  have heq (u : Lp ℝ 2 μ) : kernelEnergy T lam u = quadJ T lam u :=
    kernelEnergy_eq_norm_sq T lam u
  obtain ⟨u₀, hu₀, hpos⟩ := htrial
  have hne : ∃ u ∈ probabilityDensities μ, 0 < quadJ T lam u := by
    refine ⟨u₀, hu₀, ?_⟩
    rw [← heq]
    linarith
  obtain ⟨u, hu, hmax⟩ := exists_isMaxOn_quadJ T hcompact (probabilityDensities μ)
    (probabilityDensities_convex μ) (probabilityDensities_isClosed μ) lam hlam hbound hne
  have hmaxE : ∀ w ∈ probabilityDensities μ,
      kernelEnergy T lam w ≤ kernelEnergy T lam u := by
    intro w hw
    simpa only [heq] using hmax w hw
  refine ⟨u, hu, hpos.trans_le (hmaxE u₀ hu₀), hmaxE, ?_⟩
  exact L2_kernelEnergy_positive_part μ T hsym lam hlam u hu hmaxE

/-- The optimizer package for a bounded multiplicative-convolution kernel,
with its probability energy bound supplied by the integral formula. -/
theorem exists_convolution_kernel_optimizer
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [IsFiniteMeasure ν]
    (v : G → ℝ) (hv : Continuous v) (hvbound : ∀ z, |v z| ≤ 1)
    (T : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) (hcompact : IsCompactOperator T)
    (hsym : ∀ u w : Lp ℝ 2 ν, ⟪u, T w⟫_ℝ = ⟪T u, w⟫_ℝ)
    (hformula : ∀ u : Lp ℝ 2 ν, T u =ᵐ[ν] fun x => ∫ t, u t * v (t⁻¹ * x) ∂ν)
    (lam : ℝ) (hlam : 0 < lam)
    (htrial : ∃ u ∈ probabilityDensities ν, 1 / 2 < kernelEnergy T lam u) :
    ∃ u ∈ probabilityDensities ν,
      1 / 2 < kernelEnergy T lam u ∧
      (∀ w ∈ probabilityDensities ν, kernelEnergy T lam w ≤ kernelEnergy T lam u) ∧
      (∀ᵐ x ∂ν, u x = max ((T u) x - kernelEnergy T lam u) 0 / lam) := by
  apply exists_probability_kernel_optimizer ν T hcompact hsym lam hlam ?_ htrial
  intro u hu
  exact L2_convolution_quadratic_le_one ν v hv hvbound T hformula u hu.1 hu.2

end Submission.Obl.hs304_escape_cutoff_decay
