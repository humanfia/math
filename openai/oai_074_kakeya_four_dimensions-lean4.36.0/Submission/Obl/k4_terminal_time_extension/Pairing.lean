import Mathlib

/-!
Two independent original time samples, retained without normalization.
This is the sampling construction at the start of the supplied paper's
Lemma 3.5.  Its marginals stay below the original selected incidence law.
-/

namespace Submission.Obl.k4_terminal_time_extension

open MeasureTheory Set
open scoped ENNReal

variable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]

/-- Both samples belong to the original incidence selection. -/
def pairedSet (E : Set (X × T)) : Set (X × (T × T)) :=
  {p | (p.1, p.2.1) ∈ E ∧ (p.1, p.2.2) ∈ E}

/-- The successful pair law, retaining the original trajectory and time priors. -/
noncomputable def pairedLaw (ν : Measure X) (ρ : Measure T) (E : Set (X × T)) :
    Measure (X × (T × T)) :=
  (ν.prod (ρ.prod ρ)).restrict (pairedSet E)

/-- First incidence projection. -/
def firstIncidence (p : X × (T × T)) : X × T := (p.1, p.2.1)

/-- Second incidence projection. -/
def secondIncidence (p : X × (T × T)) : X × T := (p.1, p.2.2)

theorem measurable_firstIncidence : Measurable (firstIncidence : X × (T × T) → X × T) :=
  measurable_fst.prodMk measurable_snd.fst

theorem measurable_secondIncidence : Measurable (secondIncidence : X × (T × T) → X × T) :=
  measurable_fst.prodMk measurable_snd.snd

theorem measurableSet_pairedSet {E : Set (X × T)} (hE : MeasurableSet E) :
    MeasurableSet (pairedSet E) :=
  (hE.preimage measurable_firstIncidence).inter (hE.preimage measurable_secondIncidence)

/-- The retained pair mass is the second moment of the original selected time fraction. -/
theorem pairedLaw_mass (ν : Measure X) (ρ : Measure T) [SFinite ρ]
    {E : Set (X × T)} (hE : MeasurableSet E) :
    pairedLaw ν ρ E univ = ∫⁻ x, (ρ (Prod.mk x ⁻¹' E)) ^ 2 ∂ν := by
  rw [pairedLaw, Measure.restrict_apply_univ, Measure.prod_apply (measurableSet_pairedSet hE)]
  apply lintegral_congr
  intro x
  change (ρ.prod ρ) ((Prod.mk x ⁻¹' E) ×ˢ (Prod.mk x ⁻¹' E)) = _
  rw [Measure.prod_prod, pow_two]

/-- A first-time marginal of the unnormalized pair law is dominated by the
original selected law.  Later restrictions of the pair law preserve this bound. -/
theorem pairedLaw_first_le (ν : Measure X) (ρ : Measure T) [IsProbabilityMeasure ρ]
    {E : Set (X × T)} (hE : MeasurableSet E) :
    (pairedLaw ν ρ E).map firstIncidence ≤ (ν.prod ρ).restrict E := by
  apply Measure.le_iff.mpr
  intro C hC
  rw [Measure.map_apply measurable_firstIncidence hC,
    pairedLaw, Measure.restrict_apply (hC.preimage measurable_firstIncidence),
    Measure.restrict_apply hC,
    Measure.prod_apply ((hC.preimage measurable_firstIncidence).inter (measurableSet_pairedSet hE)),
    Measure.prod_apply (hC.inter hE)]
  apply lintegral_mono
  intro x
  dsimp only
  have heq : Prod.mk x ⁻¹' (firstIncidence ⁻¹' C ∩ pairedSet E) =
      (Prod.mk x ⁻¹' (C ∩ E)) ×ˢ (Prod.mk x ⁻¹' E) := by
    ext p
    simp only [firstIncidence, pairedSet, mem_preimage, mem_inter_iff,
      mem_ofPred_eq, mem_prod]
    tauto
  rw [heq, Measure.prod_prod]
  exact mul_le_of_le_one_right' (prob_le_one)

/-- The same domination for the second sample. -/
theorem pairedLaw_second_le (ν : Measure X) (ρ : Measure T) [IsProbabilityMeasure ρ]
    {E : Set (X × T)} (hE : MeasurableSet E) :
    (pairedLaw ν ρ E).map secondIncidence ≤ (ν.prod ρ).restrict E := by
  apply Measure.le_iff.mpr
  intro C hC
  rw [Measure.map_apply measurable_secondIncidence hC,
    pairedLaw, Measure.restrict_apply (hC.preimage measurable_secondIncidence),
    Measure.restrict_apply hC,
    Measure.prod_apply ((hC.preimage measurable_secondIncidence).inter (measurableSet_pairedSet hE)),
    Measure.prod_apply (hC.inter hE)]
  apply lintegral_mono
  intro x
  dsimp only
  have heq : Prod.mk x ⁻¹' (secondIncidence ⁻¹' C ∩ pairedSet E) =
      (Prod.mk x ⁻¹' E) ×ˢ (Prod.mk x ⁻¹' (C ∩ E)) := by
    ext p
    simp only [secondIncidence, pairedSet, mem_preimage, mem_inter_iff,
      mem_ofPred_eq, mem_prod]
    tauto
  rw [heq, Measure.prod_prod]
  exact mul_le_of_le_one_left' (prob_le_one)

/-- Jensen's lower bound, in extended nonnegative reals. -/
theorem sq_lintegral_le_lintegral_sq (ν : Measure X) [IsProbabilityMeasure ν]
    (f : X → ℝ≥0∞) (hf : AEMeasurable f ν) :
    (∫⁻ x, f x ∂ν) ^ 2 ≤ ∫⁻ x, f x ^ 2 ∂ν := by
  have hp : (2 : ℝ).HolderConjugate 2 := by constructor <;> norm_num
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hp hf
    (aemeasurable_const : AEMeasurable (fun _ : X => (1 : ℝ≥0∞)) ν)
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
    measure_univ, mul_one] at hh
  have hs := pow_le_pow_left' hh 2
  simp only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hs
  norm_num only [Nat.cast_ofNat, one_div, inv_mul_cancel₀, ENNReal.rpow_one] at hs
  simpa only [ENNReal.rpow_two] using hs

/-- Selecting twice loses at most the square of the original mass. -/
theorem selectedMass_sq_le_pairedMass (ν : Measure X) (ρ : Measure T)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {E : Set (X × T)} (hE : MeasurableSet E) :
    ((ν.prod ρ) E) ^ 2 ≤ pairedLaw ν ρ E univ := by
  rw [pairedLaw_mass ν ρ hE, Measure.prod_apply hE]
  exact sq_lintegral_le_lintegral_sq ν _
    (measurable_measure_prodMk_left hE).aemeasurable

end Submission.Obl.k4_terminal_time_extension
