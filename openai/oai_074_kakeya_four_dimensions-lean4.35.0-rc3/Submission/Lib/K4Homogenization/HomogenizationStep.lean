/-
Adapted from: here:o018
-/
import Submission.Lib.K4Homogenization.DensityOperations
import Submission.Lib.K4Homogenization.DensitySelection

/-! Simultaneous selection of finitely many observation densities, including the
exceptional mass after restricting the actual incidence event. -/

open MeasureTheory Set
open scoped ENNReal

namespace Submission.Lib.K4Homogenization

/-- The finite analytic step of homogenization. The output controls the current restricted
densities, rather than treating the old preselection densities as unchanged. -/
theorem finite_observation_density_selection (k : ℕ) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ N₀ : ℝ, 2 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ (Ω : Type*) (β : Fin k → Type*) [MeasurableSpace Ω] [∀ i, MeasurableSpace (β i)]
        (ν : Measure Ω) (μ : ∀ i, Measure (β i))
        (obs : ∀ i, Ω → β i) (f : ∀ i, β i → ℝ) (F : Set Ω),
        (∀ i, Measurable (obs i)) → (∀ i, Measurable (f i)) → MeasurableSet F →
        (∀ i, ν.map (obs i) = (μ i).withDensity (fun x => ENNReal.ofReal (f i x))) →
        (∀ x ∈ F, ∀ i, N ^ (-C) ≤ f i (obs i x) ∧ f i (obs i x) ≤ N ^ C) →
        ∃ (lam : Fin k → ℝ) (Z : Set Ω),
          MeasurableSet Z ∧ Z ⊆ F ∧
          (∀ i, N ^ (-C) / 2 ≤ lam i ∧ lam i ≤ N ^ C / 2) ∧
          (∀ x ∈ Z, ∀ i, lam i ≤ f i (obs i x) ∧ f i (obs i x) ≤ 2 * lam i) ∧
          ν F ≤ ENNReal.ofReal (N ^ ε) * ν Z ∧
          ∀ (e : ℝ≥0∞) (g : ∀ i, β i → ℝ≥0∞),
            (∀ i, Measurable (g i)) →
            (∀ i, (ν.restrict Z).map (obs i) = (μ i).withDensity (g i)) →
            ν.restrict Z {x | ∃ i, g i (obs i x) < e * ENNReal.ofReal (lam i)} ≤
              e * (k : ℝ≥0∞) * ν univ := by
  obtain ⟨N₀, hN₀, hselect⟩ := finite_density_selection k hC hε
  refine ⟨N₀, hN₀, ?_⟩
  intro N hN Ω β _ _ ν μ obs f F hobs hf hF hold hbounds
  obtain ⟨lam, Z, hZ, hZF, hlam, hfit, hmass⟩ := hselect N hN Ω ν
    (fun i x => f i (obs i x)) F (fun i => (hf i).comp (hobs i)) hF hbounds
  refine ⟨lam, Z, hZ, hZF, hlam, hfit, hmass, ?_⟩
  intro e g hg hnew
  let Bad := {x : Ω | ∃ i, g i (obs i x) < e * ENNReal.ofReal (lam i)}
  let U := ⋃ i, (obs i) ⁻¹' lowDensity e (fun x => ENNReal.ofReal (f i x)) (g i)
  have hBad : MeasurableSet Bad := by
    have heq : Bad = ⋃ i, {x | g i (obs i x) < e * ENNReal.ofReal (lam i)} := by
      ext x
      simp [Bad]
    rw [heq]
    exact MeasurableSet.iUnion fun i => measurableSet_lt ((hg i).comp (hobs i)) measurable_const
  have hU : MeasurableSet U := MeasurableSet.iUnion fun i =>
    (measurableSet_lowDensity e (hf i).ennreal_ofReal (hg i)).preimage (hobs i)
  have hcover : Bad ∩ Z ⊆ U ∩ Z := by
    rintro x ⟨⟨i, hgi⟩, hxZ⟩
    refine ⟨mem_iUnion.mpr ⟨i, ?_⟩, hxZ⟩
    have hle : e * ENNReal.ofReal (lam i) ≤ e * ENNReal.ofReal (f i (obs i x)) := by
      gcongr
      exact (hfit x hxZ i).1
    exact hgi.trans_le hle
  calc
    ν.restrict Z Bad ≤ ν.restrict Z U := by
      rw [Measure.restrict_apply hBad, Measure.restrict_apply hU]
      exact measure_mono hcover
    _ ≤ e * (k : ℝ≥0∞) * ν univ := by
      simpa only [U, Fintype.card_fin] using observations_lowDensity_mass
        ν μ Z obs hobs e (fun i x => ENNReal.ofReal (f i x)) g
          (fun i => (hf i).ennreal_ofReal) hg hold hnew

end Submission.Lib.K4Homogenization
