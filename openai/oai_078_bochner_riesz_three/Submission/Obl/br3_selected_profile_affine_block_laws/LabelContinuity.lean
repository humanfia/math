/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/LabelContinuity.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/LabelContinuity.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/LabelContinuity.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.LabelPrefixes

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

section

variable {Ω T D0 D1 E0 E1 : Type*}
  [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]
  [Fintype D0] [MeasurableSpace D0] [MeasurableSingletonClass D0]
  [Fintype D1] [MeasurableSpace D1] [MeasurableSingletonClass D1]
  [Fintype E0] [MeasurableSpace E0] [MeasurableSingletonClass E0]
  [Fintype E1] [MeasurableSpace E1] [MeasurableSingletonClass E1]

/-- Advancing nested labels costs their conditional entropy plus the two
physical-frame recovery errors, on the same original probability law. -/
lemma full_observation_label_increment_bounds (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → T) (oldData : Ω → D0) (newData : Ω → D1)
    (oldLabel : Ω → E0) (newLabel : Ω → E1)
    (hnest : Function.FactorsThrough oldLabel newLabel) {cap err0 err1 : ℝ}
    (hcap : conditional μ newLabel oldLabel ≤ cap)
    (hback : conditional μ oldData (fun ω => (newData ω, newLabel ω)) ≤ err0)
    (hforward : conditional μ newData (fun ω => (oldData ω, newLabel ω)) ≤ err1) :
    -err0 ≤ mutualInformation μ particle (fun ω => (newData ω, newLabel ω)) -
        mutualInformation μ particle (fun ω => (oldData ω, oldLabel ω)) ∧
      mutualInformation μ particle (fun ω => (newData ω, newLabel ω)) -
        mutualInformation μ particle (fun ω => (oldData ω, oldLabel ω)) ≤ cap + err1 := by
  let oldObs := fun ω => (oldData ω, oldLabel ω)
  let newObs := fun ω => (newData ω, newLabel ω)
  let : Nonempty E0 := ⟨oldLabel (Classical.choice inferInstance)⟩
  have hz : conditional μ oldLabel newObs = 0 := by
    apply conditional_eq_zero_of_factorsThrough μ _ _ Measurable.of_discrete
    intro ω ω' h
    exact hnest (congrArg Prod.snd h)
  have hold : conditional μ oldObs newObs ≤ err0 := by
    have hc := conditional_chain μ
      (Measurable.of_discrete : Measurable oldData)
      (Measurable.of_discrete : Measurable oldLabel)
      (Measurable.of_discrete : Measurable newObs)
    have hm := conditional_monotone μ
      (Measurable.of_discrete : Measurable oldData)
      (Measurable.of_discrete : Measurable oldLabel)
      (Measurable.of_discrete : Measurable newObs)
    rw [hz] at hc
    change conditional μ oldObs newObs = _ at hc
    change conditional μ oldData newObs ≤ err0 at hback
    linarith
  have hnew : conditional μ newObs oldObs ≤ cap + err1 := by
    have hc := conditional_chain μ
      (Measurable.of_discrete : Measurable newData)
      (Measurable.of_discrete : Measurable newLabel)
      (Measurable.of_discrete : Measurable oldObs)
    have hl := conditional_antitone_of_factorsThrough μ newLabel oldLabel oldObs (by
      intro ω ω' h
      exact congrArg Prod.snd h)
    have hd := conditional_antitone_of_factorsThrough μ newData
      (fun ω => (oldData ω, newLabel ω)) (fun ω => (newLabel ω, oldObs ω)) (by
        intro ω ω' h
        exact Prod.ext (congrArg (fun q => q.2.1) h) (congrArg Prod.fst h))
    change conditional μ newObs oldObs = _ at hc
    linarith
  have h0 := mutual_information_comparison μ particle oldObs newObs
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  have h1 := mutual_information_comparison μ particle newObs oldObs
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  constructor <;> linarith

end

section MatchedClock

variable {Ω T : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]

/-- The label-coordinate modulus for actual matched prefix observations.
Only the physical frame recovery hypotheses remain for geometry to supply. -/
lemma finiteObservationDepthProfile_label_increment (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → T) {d : ℕ} {ρ m a b err : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hm : 0 ≤ m) (hab : a ≤ b)
    (time normal : Ω → ℝ) (oldData newData : Ω → Fin d → ℝ) (L : Fin d → ℝ)
    (hback : conditional μ (finiteGridTag (dataDepthGrid ρ L oldData))
      (fun ω => (finiteGridTag (dataDepthGrid ρ L newData) ω,
        finiteGridTag (matchedLabelGrid ρ m b time normal) ω)) ≤ err)
    (hforward : conditional μ (finiteGridTag (dataDepthGrid ρ L newData))
      (fun ω => (finiteGridTag (dataDepthGrid ρ L oldData) ω,
        finiteGridTag (matchedLabelGrid ρ m b time normal) ω)) ≤ err) :
    -err / Real.log (1 / ρ) ≤
      finiteObservationDepthProfile μ particle (finiteGridTag (matchedLabelGrid ρ m b time normal))
          ρ newData L -
        finiteObservationDepthProfile μ particle (finiteGridTag (matchedLabelGrid ρ m a time normal))
          ρ oldData L ∧
      finiteObservationDepthProfile μ particle (finiteGridTag (matchedLabelGrid ρ m b time normal))
          ρ newData L -
        finiteObservationDepthProfile μ particle (finiteGridTag (matchedLabelGrid ρ m a time normal))
          ρ oldData L ≤
        (1 + m) * (b - a) + (2 * Real.log 2 + err) / Real.log (1 / ρ) := by
  have hℓ : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hh := full_observation_label_increment_bounds μ particle
    (finiteGridTag (dataDepthGrid ρ L oldData)) (finiteGridTag (dataDepthGrid ρ L newData))
    (finiteGridTag (matchedLabelGrid ρ m a time normal))
    (finiteGridTag (matchedLabelGrid ρ m b time normal))
    (matchedLabelGrid_factors hρ hρ1.le hm hab time normal)
    (matchedLabelGrid_conditional_capacity μ hρ hρ1 hm hab time normal) hback hforward
  unfold finiteObservationDepthProfile
  rw [← sub_div]
  constructor
  · exact div_le_div_of_nonneg_right hh.1 hℓ.le
  · apply (div_le_iff₀ hℓ).mpr
    calc
      _ ≤ (1 + m) * (b - a) * Real.log (1 / ρ) + 2 * Real.log 2 + err := hh.2
      _ = _ := by field_simp [hℓ.ne'] <;> ring

end MatchedClock

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
