import Submission.Obl.SphereFlow__PoissonSurface__weak_solution.LpTools

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Submission.Obl.SphereFlow__PoissonSurface__weak_solution

section Density

variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)

/-- A positive lower bound for a density on `K` bounds ordinary measure on
`K` by a multiple of the weighted measure on the larger chart target. -/
lemma restrict_le_density_mul {K T : Set Y} (hK : MeasurableSet K) (hKT : K ⊆ T)
    (ρ : Y → ℝ) {c : ℝ} (hc : 0 < c) (hρ : ∀ y ∈ K, c ≤ ρ y) :
    ν.restrict K ≤ (((Real.toNNReal c)⁻¹ : ℝ≥0) : ℝ≥0∞) •
      (ν.restrict T).withDensity (fun y => ENNReal.ofReal (ρ y)) := by
  have hpos : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hconst : ENNReal.ofReal c • ν.restrict K ≤
      (ν.restrict K).withDensity (fun y => ENNReal.ofReal (ρ y)) := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hK] with y hy
    exact ENNReal.ofReal_le_ofReal (hρ y hy)
  have hrest : (ν.restrict K).withDensity (fun y => ENNReal.ofReal (ρ y)) ≤
      (ν.restrict T).withDensity (fun y => ENNReal.ofReal (ρ y)) := by
    rw [← Measure.restrict_restrict_of_subset hKT, ← restrict_withDensity hK]
    exact Measure.restrict_le_self
  have hh := smul_le_smul_left (ENNReal.ofReal c)⁻¹ (hconst.trans hrest)
  have hc' : Real.toNNReal c ≠ 0 := by simpa using hpos
  rw [smul_smul, ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top, one_smul] at hh
  simpa only [ENNReal.coe_inv hc', ENNReal.ofReal] using hh

end Density

section Charts

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

/-- The inverse chart pushes the coordinate density back to the source measure. -/
lemma chart_map_symm (φ : PartialEquiv X Y) (hS : MeasurableSet φ.source)
    (hφ : AEMeasurable φ (μ.restrict φ.source))
    (hψ : AEMeasurable φ.symm (ν.restrict φ.target)) (ρ : Y → ℝ≥0∞)
    (hmap : Measure.map φ (μ.restrict φ.source) = (ν.restrict φ.target).withDensity ρ) :
    Measure.map φ.symm ((ν.restrict φ.target).withDensity ρ) = μ.restrict φ.source := by
  have hψ' := hψ.mono_ac (withDensity_absolutelyContinuous (ν.restrict φ.target) ρ)
  rw [← hmap] at hψ' ⊢
  rw [hψ'.map_map_of_aemeasurable hφ]
  calc
    Measure.map (φ.symm ∘ φ) (μ.restrict φ.source) = Measure.map id (μ.restrict φ.source) := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem hS] with x hx
      exact φ.left_inv hx
    _ = μ.restrict φ.source := Measure.map_id

/-- The inverse of a chart with positive continuous density has bounded
pushforward density on every compact subset of its target. -/
lemma chart_inverse_local_domination [TopologicalSpace Y] [T2Space Y] [BorelSpace Y]
    (φ : PartialEquiv X Y) (hS : MeasurableSet φ.source)
    (hφ : AEMeasurable φ (μ.restrict φ.source))
    (hψ : AEMeasurable φ.symm (ν.restrict φ.target)) (ρ : Y → ℝ)
    (hρ : ContinuousOn ρ φ.target) (hρpos : ∀ y ∈ φ.target, 0 < ρ y)
    (hmap : Measure.map φ (μ.restrict φ.source) =
      (ν.restrict φ.target).withDensity (fun y => ENNReal.ofReal (ρ y)))
    {K : Set Y} (hK : IsCompact K) (hKT : K ⊆ φ.target) :
    ∃ c : ℝ≥0, Measure.map φ.symm (ν.restrict K) ≤ (c : ℝ≥0∞) • μ := by
  obtain ⟨r, hr, hbound⟩ := hK.exists_forall_le' (hρ.mono hKT)
    (fun y hy => hρpos y (hKT hy))
  let c : ℝ≥0 := (Real.toNNReal r)⁻¹
  refine ⟨c, ?_⟩
  have hdom := restrict_le_density_mul ν hK.measurableSet hKT ρ hr hbound
  have hψ' := hψ.mono_ac (withDensity_absolutelyContinuous (ν.restrict φ.target)
    (fun y => ENNReal.ofReal (ρ y)))
  have h := Measure.map_mono_of_aemeasurable hdom (hψ'.smul_measure (c : ℝ≥0∞))
  rw [Measure.map_smul _ hψ', chart_map_symm φ hS hφ hψ _ hmap] at h
  exact h.trans (smul_le_smul_left _ Measure.restrict_le_self)

end Charts

end Submission.Obl.SphereFlow__PoissonSurface__weak_solution
