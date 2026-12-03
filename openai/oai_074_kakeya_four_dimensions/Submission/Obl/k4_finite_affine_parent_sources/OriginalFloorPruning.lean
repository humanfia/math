-- Adapted from o232 (k4_finite_positive_prepared_models), session branches merged: x0891 1eea2098, x0807 96b53fe0, x0812 ed32fd12, x0923 e804508c; namespace and module path renamed to k4_finite_affine_parent_sources.
import Submission.Obl.k4_finite_affine_parent_sources.ActiveLabels
import Submission.Obl.k4_finite_affine_parent_sources.IncidenceFloors
import Submission.Obl.k4_true_forest_own_depth_preparation.LayerSums
import Submission.Obl.k4_native_calibrated_homogeneous_remainder.TypicalOperations
import Submission.Obl.k4_paired_test_normalization.TaggedPairs

namespace Submission.Obl.k4_finite_affine_parent_sources

open MeasureTheory Set
open scoped Classical

noncomputable section

/-- Every active original label can be given a floor relative to its FULL
assignment and old time block, simultaneously at all finite path levels.
The cost is `m*τ` in original weighted incidence mass, with no factor from
the number of labels and no renormalization of any world prior. -/
theorem prune_original_label_floors
    {W m Mp Dp : ℕ} {p : PathData W} {ℓ Nk L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid ℓ Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ)
    (hν : ∀ w, IsProbabilityMeasure (ν w))
    (hω₀ : ∀ w, 0 ≤ ω w) (hω : ∑ w, ω w = 1)
    (H : Fin W → Set Incidence) (hHm : ∀ w, MeasurableSet (H w))
    (hHunit : ∀ w, H w ⊆ univ ×ˢ Icc (0 : ℝ) 1)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ H' : Fin W → Set Incidence,
      (∀ w, MeasurableSet (H' w) ∧ H' w ⊆ H w) ∧
      (∑ w, ENNReal.ofReal (ω w) * (ν w).prod volume (H w)).toReal - (m : ℝ) * τ ≤
        (∑ w, ENNReal.ofReal (ω w) * (ν w).prod volume (H' w)).toReal ∧
      ∀ b, 0 < ω (p.world b) → (H' (p.world b) ∩ p.counted b).Nonempty →
        τ * ((ν (p.world b)).prod volume).real (p.packet b) ≤
          ((ν (p.world b)).prod volume).real (H' (p.world b) ∩ p.counted b) := by
  classical
  let laws : Fin W → Measure Incidence := fun w => ((ν w).prod volume).restrict (H w)
  let μ : Measure (Fin W × Incidence) :=
    Submission.Obl.k4_native_calibrated_homogeneous_remainder.worldLaw
      (fun w => ENNReal.ofReal (ω w)) laws
  have hμone : μ univ ≤ 1 := by
    apply Submission.Obl.k4_native_calibrated_homogeneous_remainder.worldLaw_mass_le_one
    · rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => hω₀ w), hω]
      simp
    · intro w
      let := hν w
      change ((ν w).prod volume).restrict (H w) univ ≤ 1
      rw [Measure.restrict_apply_univ]
      calc
        _ ≤ (ν w).prod volume (univ ×ˢ Icc (0 : ℝ) 1) := measure_mono (hHunit w)
        _ = 1 := by rw [Measure.prod_prod]; simp
  letI : IsFiniteMeasure μ := ⟨lt_of_le_of_lt hμone (by simp)⟩
  let mass : Fin p.C → ENNReal := fun b => ENNReal.ofReal (ω (p.world b)) *
    (ν (p.world b)).prod volume (p.packet b)
  have hbudget : (∑ b, mass b) ≤ (m : ENNReal) := by
    simpa only [mul_one] using
      Submission.Obl.k4_true_forest_own_depth_preparation.sum_le_depth_mul
        p.lev (fun b => hp.label_level b) mass 1
        (fun i _ => hp.assignment_time_budget hν hω₀ hω i)
  have hsumfin : (∑ b, mass b) ≠ ⊤ := ne_top_of_le_ne_top (by simp) hbudget
  have hmassfin (b : Fin p.C) : mass b ≠ ⊤ :=
    (ENNReal.sum_ne_top.mp hsumfin) b (Finset.mem_univ b)
  have hbudgetreal : (∑ b, (mass b).toReal) ≤ (m : ℝ) := by
    rw [← ENNReal.toReal_sum (fun b _ => hmassfin b)]
    exact (ENNReal.toReal_mono (by simp) hbudget).trans_eq (by simp)
  let cells : Fin p.C → Set (Fin W × Incidence) := fun b => {p.world b} ×ˢ p.counted b
  have hcells (b : Fin p.C) : MeasurableSet (cells b) :=
    (measurableSet_singleton _).prod (hp.counted_measurable b)
  let threshold : Fin p.C → ℝ := fun b => τ * (mass b).toReal
  have hthreshold (b : Fin p.C) : 0 ≤ threshold b := mul_nonneg hτ ENNReal.toReal_nonneg
  obtain ⟨D, hDm, -, hDmass, hDfloor⟩ := exists_simultaneous_incidence_floors
    μ univ MeasurableSet.univ cells hcells threshold hthreshold
  let H' : Fin W → Set Incidence := fun w => H w ∩ (fun z : Incidence => (w, z)) ⁻¹' D
  have hH'm (w : Fin W) : MeasurableSet (H' w) :=
    (hHm w).inter (hDm.preimage (measurable_const.prodMk measurable_id))
  have hμD : μ D = ∑ w, ENNReal.ofReal (ω w) * (ν w).prod volume (H' w) := by
    rw [Submission.Obl.k4_native_calibrated_homogeneous_remainder.worldLaw_apply]
    apply Finset.sum_congr rfl
    intro w _
    rw [show laws w {z | (w, z) ∈ D} = (ν w).prod volume (H' w) by
      change ((ν w).prod volume).restrict (H w) {z | (w, z) ∈ D} = _
      have hpre : MeasurableSet {z : Incidence | (w, z) ∈ D} :=
        hDm.preimage (measurable_const.prodMk measurable_id)
      rw [Measure.restrict_apply hpre]
      congr 1
      exact inter_comm _ _]
  have hμU : μ univ = ∑ w, ENNReal.ofReal (ω w) * (ν w).prod volume (H w) := by
    rw [Submission.Obl.k4_native_calibrated_homogeneous_remainder.worldLaw_univ]
    simp only [laws, Measure.restrict_apply_univ]
  refine ⟨H', fun w => ⟨hH'm w, inter_subset_left⟩, ?_, ?_⟩
  · have hth : (∑ b, threshold b) ≤ (m : ℝ) * τ := by
      dsimp only [threshold]
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hbudgetreal hτ).trans_eq (mul_comm _ _)
    rw [measureReal_def, hμU, measureReal_def, hμD] at hDmass
    linarith
  · intro b hωpos hne
    have hneD : (D ∩ cells b).Nonempty := by
      obtain ⟨z, hz, hzF⟩ := hne
      exact ⟨(p.world b, z), hz.2, rfl, hzF⟩
    have hfloor := hDfloor b hneD
    have hset : D ∩ cells b = {p.world b} ×ˢ
        ((fun z : Incidence => (p.world b, z)) ⁻¹' D ∩ p.counted b) := by
      ext z
      simp only [cells, mem_inter_iff, mem_prod, mem_singleton_iff, mem_preimage]
      constructor
      · rintro ⟨hzD, hzw, hzF⟩
        exact ⟨hzw, by simpa only [← hzw] using hzD, hzF⟩
      · rintro ⟨hzw, hzD, hzF⟩
        exact ⟨by simpa only [← hzw] using hzD, hzw, hzF⟩
    have hslicem : MeasurableSet (((fun z : Incidence => (p.world b, z)) ⁻¹' D) ∩ p.counted b) :=
      (hDm.preimage (measurable_const.prodMk measurable_id)).inter (hp.counted_measurable b)
    have hslice : μ (D ∩ cells b) = ENNReal.ofReal (ω (p.world b)) *
        (ν (p.world b)).prod volume (H' (p.world b) ∩ p.counted b) := by
      rw [hset]
      change Submission.Obl.k4_paired_test_normalization.taggedPairMeasure laws ω _ = _
      rw [Submission.Obl.k4_paired_test_normalization.taggedPairMeasure_slice laws ω _ hslicem]
      simp only [laws, Measure.restrict_apply hslicem]
      have heq : (((fun z : Incidence => (p.world b, z)) ⁻¹' D ∩ p.counted b) ∩ H (p.world b)) =
          H' (p.world b) ∩ p.counted b := by
        ext z
        simp only [H', mem_inter_iff, mem_preimage]
        tauto
      rw [heq]
    change τ * (mass b).toReal ≤ (μ (D ∩ cells b)).toReal at hfloor
    rw [hslice] at hfloor
    simp only [mass, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hω₀ _)] at hfloor
    have hfloor' : ω (p.world b) * (τ * ((ν (p.world b)).prod volume).real (p.packet b)) ≤
        ω (p.world b) * ((ν (p.world b)).prod volume).real
          (H' (p.world b) ∩ p.counted b) := by
      simpa only [measureReal_def, mul_left_comm τ] using hfloor
    exact (mul_le_mul_iff_right₀ hωpos).mp hfloor'

end

end Submission.Obl.k4_finite_affine_parent_sources
