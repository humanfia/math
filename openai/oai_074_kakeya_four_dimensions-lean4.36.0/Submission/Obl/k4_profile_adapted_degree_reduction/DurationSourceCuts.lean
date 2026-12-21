import Submission.Obl.k4_initial_horizon_bound.Duration

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Obl.k4_initial_horizon_bound

noncomputable section

def durationLines {X : Type*} (S : Set (X × ℝ)) (threshold : ENNReal) : Set X :=
  {l | threshold ≤ incidenceDuration S l}

def durationCut {X : Type*} (S : Set (X × ℝ)) (threshold : ENNReal) : Set (X × ℝ) :=
  S ∩ Prod.fst ⁻¹' durationLines S threshold

theorem durationLines_measurable {X : Type*} [MeasurableSpace X]
    {S : Set (X × ℝ)} (hS : MeasurableSet S) (threshold : ENNReal) :
    MeasurableSet (durationLines S threshold) :=
  measurableSet_le measurable_const (measurable_incidenceDuration hS)

theorem durationCut_measurable {X : Type*} [MeasurableSpace X]
    {S : Set (X × ℝ)} (hS : MeasurableSet S) (threshold : ENNReal) :
    MeasurableSet (durationCut S threshold) :=
  hS.inter ((durationLines_measurable hS threshold).preimage measurable_fst)

/-- Short original lines are charged to the SAME assigned prior, which may
be one member of an arbitrarily large fine intercept partition. -/
theorem durationCut_omitted_mass_le {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SFinite ν] {S : Set (X × ℝ)} {A : Set X}
    (hS : MeasurableSet S) (hA : MeasurableSet A) (hSA : S ⊆ Prod.fst ⁻¹' A)
    (threshold : ENNReal) :
    (ν.prod volume) (S \ durationCut S threshold) ≤ threshold*ν A := by
  let Short : Set X := {l | incidenceDuration S l < threshold}
  have hShort : MeasurableSet Short :=
    measurableSet_lt (measurable_incidenceDuration hS) measurable_const
  have heq : S \ durationCut S threshold = S ∩ (Short ×ˢ univ) := by
    ext x
    simp only [durationCut,durationLines,Short,mem_sdiff,mem_inter_iff,mem_preimage,
      mem_setOf_eq,mem_prod,mem_univ,and_true,not_and,not_le]
    tauto
  have hprod : (ν.restrict A).prod (volume : Measure ℝ) = (ν.prod volume).restrict (A ×ˢ (univ : Set ℝ)) := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  have hh := short_duration_mass_le (ν.restrict A) hS threshold
  rw [duration_withDensity_apply (ν.restrict A) hS hShort,hprod,
    Measure.restrict_apply (hS.inter (hShort.prod MeasurableSet.univ)),
    inter_eq_left.mpr (show S ∩ (Short ×ˢ univ) ⊆ A ×ˢ univ from
      fun x hx => ⟨hSA hx.1,mem_univ _⟩),Measure.restrict_apply_univ] at hh
  rw [heq]
  exact hh

/-- Retained original duration controls its actual contributing prior
before any cell cleanup or group selection. -/
theorem durationCut_prior_floor {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SFinite ν] {S : Set (X × ℝ)}
    (hS : MeasurableSet S) (threshold : ENNReal) :
    threshold*ν (durationLines S threshold) ≤ (ν.prod volume) (durationCut S threshold) := by
  have hLong := durationLines_measurable hS threshold
  have hh := retained_duration_prior_bound ν hS hLong MeasurableSet.univ threshold
    (fun l hl => hl.1)
  rw [Measure.restrict_univ,duration_withDensity_apply ν hS hLong] at hh
  have heq : S ∩ (durationLines S threshold ×ˢ univ) = durationCut S threshold := by
    ext x
    simp [durationCut]
  rwa [heq] at hh

/-- Summing duration omissions uses ONLY the original prior budget, never
an ambient group cardinality. -/
theorem weighted_duration_omission_le {I X : Type*} [Fintype I] [MeasurableSpace X]
    (ν : I → Measure X) [∀ i, SFinite (ν i)] (w : I → ENNReal)
    (S : I → Set (X × ℝ)) (A : I → Set X)
    (hS : ∀ i, MeasurableSet (S i)) (hA : ∀ i, MeasurableSet (A i))
    (hSA : ∀ i, S i ⊆ Prod.fst ⁻¹' A i)
    {h loss : ENNReal} (hprior : (∑ i, w i*(h*ν i (A i))) ≤ 1) :
    (∑ i, w i*((ν i).prod volume) (S i \ durationCut (S i) (loss*h))) ≤ loss := by
  calc
    _ ≤ ∑ i, w i*((loss*h)*ν i (A i)) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul' le_rfl
        (durationCut_omitted_mass_le (ν i) (hS i) (hA i) (hSA i) (loss*h)))
    _ = loss*(∑ i, w i*(h*ν i (A i))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ loss*1 := mul_le_mul' le_rfl hprior
    _ = loss := mul_one _

end
end Submission.Obl.k4_profile_adapted_degree_reduction
