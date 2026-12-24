import Submission.Obl.FixedPriceConstruction.Bernoulli
import Mathlib.Analysis.SpecificLimits.Basic

namespace Submission.Obl.FixedPriceConstruction

open MeasureTheory Filter Set

theorem product_all_coords_null {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (S : Set X)
    (hS : MeasurableSet S) (hμS : μ S < 1) :
    Measure.infinitePi (fun _ : ℕ => μ) {x : ℕ → X | ∀ n, x n ∈ S} = 0 := by
  have hset : {x : ℕ → X | ∀ n, x n ∈ S} = Set.univ.pi (fun _ : ℕ => S) := by
    ext x
    exact ⟨fun hx i _ => hx i, fun hx i => hx i (mem_univ i)⟩
  rw [hset, Measure.infinitePi_pi_univ _ (fun _ => hS),
    ENNReal.tprod_eq_iInf_prod (fun _ => hμS.le)]
  apply le_antisymm _ bot_le
  apply ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hμS)
  intro n
  exact iInf_le_of_le (Finset.range n) (by simp)

variable (Γ : Type*) [Group Γ]

/-- Points that never see the small coordinate interval along the stable-letter orbit. -/
def noMarker (t : Γ) (p : unitInterval) : Set (Γ → unitInterval) :=
  {x | ∀ n : ℤ, p ≤ x (t ^ n)}

def bernoulliMarker (t : Γ) (p : unitInterval) : Set (Γ → unitInterval) :=
  {x | x 1 < p} ∪ noMarker Γ t p

theorem noMarker_measurable (t : Γ) (p : unitInterval) : MeasurableSet (noMarker Γ t p) := by
  simp only [noMarker, Set.ofPred_forall]
  exact MeasurableSet.iInter (fun n : ℤ =>
    measurableSet_le measurable_const (measurable_pi_apply (t ^ n)))

theorem noMarker_null (t : Γ) (ht : Function.Injective (fun n : ℤ => t ^ n))
    (p : unitInterval) (hp : 0 < (p : ℝ)) : bernoulliMeasure Γ (noMarker Γ t p) = 0 := by
  have hf : Function.Injective (fun n : ℕ => t ^ (n : ℤ)) :=
    ht.comp Int.ofNat_injective
  have hfmp : MeasurePreserving (fun (x : Γ → unitInterval) (n : ℕ) => x (t ^ (n : ℤ)))
      (bernoulliMeasure Γ)
      (Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))) :=
    ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj hf⟩
  have hnull : Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))
      {x : ℕ → unitInterval | ∀ n, p ≤ x n} = 0 := by
    apply product_all_coords_null (volume : Measure unitInterval) (Ici p) measurableSet_Ici
    rw [unitInterval.volume_Ici, ENNReal.ofReal_lt_one]
    linarith
  have hsub : noMarker Γ t p ⊆ (fun (x : Γ → unitInterval) (n : ℕ) => x (t ^ (n : ℤ))) ⁻¹'
      {x : ℕ → unitInterval | ∀ n, p ≤ x n} := by
    intro x hx n
    exact hx (n : ℤ)
  exact measure_mono_null hsub (hfmp.preimage_null hnull)

theorem bernoulliMarker_measurable (t : Γ) (p : unitInterval) :
    MeasurableSet (bernoulliMarker Γ t p) :=
  (measurableSet_lt (measurable_pi_apply 1) measurable_const).union
    (noMarker_measurable Γ t p)

theorem bernoulliMarker_measure (t : Γ) (ht : Function.Injective (fun n : ℤ => t ^ n))
    (p : unitInterval) (hp : 0 < (p : ℝ)) :
    bernoulliMeasure Γ (bernoulliMarker Γ t p) = ENNReal.ofReal (p : ℝ) := by
  have hsmall : bernoulliMeasure Γ {x : Γ → unitInterval | x 1 < p} =
      ENNReal.ofReal (p : ℝ) := by
    exact ((measurePreserving_eval_infinitePi
      (fun _ : Γ => (volume : Measure unitInterval)) 1).measure_preimage
        measurableSet_Iio.nullMeasurableSet).trans (unitInterval.volume_Iio p)
  apply le_antisymm
  · calc
      bernoulliMeasure Γ (bernoulliMarker Γ t p) ≤
          bernoulliMeasure Γ {x : Γ → unitInterval | x 1 < p} +
          bernoulliMeasure Γ (noMarker Γ t p) := measure_union_le _ _
      _ = ENNReal.ofReal (p : ℝ) := by rw [noMarker_null Γ t ht p hp, hsmall, add_zero]
  · rw [← hsmall]
    exact measure_mono subset_union_left

section Action

local instance : MulAction Γ (Γ → unitInterval) := bernoulliAction Γ

theorem bernoulliMarker_meets_orbit (t : Γ) (p : unitInterval) (x : Γ → unitInterval) :
    ∃ n : ℤ, t ^ n • x ∈ bernoulliMarker Γ t p := by
  classical
  by_cases hx : x ∈ noMarker Γ t p
  · refine ⟨0, ?_⟩
    rw [zpow_zero, one_smul]
    exact Or.inr hx
  · have hex : ∃ n : ℤ, x (t ^ n) < p := by
      simpa only [noMarker, Set.mem_ofPred_eq, not_forall, not_le] using hx
    obtain ⟨n, hn⟩ := hex
    refine ⟨-n, Or.inl ?_⟩
    change x ((t ^ (-n))⁻¹ * 1) < p
    simpa only [zpow_neg, inv_inv, mul_one] using hn

end Action

end Submission.Obl.FixedPriceConstruction
