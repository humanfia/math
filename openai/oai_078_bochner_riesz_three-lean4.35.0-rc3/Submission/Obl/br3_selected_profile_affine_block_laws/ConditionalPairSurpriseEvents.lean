/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/ConditionalPairSurpriseEvents.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 4f318fa8331db569ae5f96df32cb75d5695cb7c0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ConditionalPairSurpriseEvents.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit da27b5af5206a058c799239a7ad1481cef0c0847.
Source: Submission/Obl/br3_transport_of_cap_bounds/ConditionalPairSurpriseEvents.lean.
Relocated into o080 PhysicalProfile; prior provenance retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ConditionalPairRawSurprise
import Submission.Lib.BR3Homogenization.ObservationHomogenization

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3FiniteCore (setMass)
open scoped Classical

variable {Ω J ι : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J]
  [Fintype ι] {Parent Child : ι → Type*}
  [∀ j, Fintype (Parent j)] [∀ j, DecidableEq (Child j)] {np nl : ℕ}

/-- The common prefix event is defined entirely on the canonical pair
and its ORIGINAL conditional law. No exact source-particle parent occurs
in this event. -/
noncomputable def conditionalPairSurpriseEvent (p : Ω → ℝ)
    (base : Ω → J) (particle : Ω → Fin np) (label : Ω → Fin nl) (ε : ℝ)
    (parent : ∀ j, Fin np × Fin nl → Parent j) (child : ∀ j, Fin np × Fin nl → Child j)
    (center tolerance : ι → ℝ) (e : J) : Finset (Fin np × Fin nl) :=
  univ.filter fun u => ∀ j, |rawObservationSurprise ε
    (Function.uncurry (completeFiberTable p base particle label e))
      (parent j) (child j) u - center j| ≤ tolerance j

theorem conditionalPairSurpriseEvent_at_source (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (base : Ω → J) (particle : Ω → Fin np) (label : Ω → Fin nl) (ε : ℝ)
    (parent : ∀ j, Fin np × Fin nl → Parent j) (child : ∀ j, Fin np × Fin nl → Child j)
    (center tolerance : ι → ℝ) (ω : Ω) (hω : 0 < p ω) :
    (particle ω, label ω) ∈ conditionalPairSurpriseEvent p base particle label ε parent child center tolerance (base ω) ↔
      ∀ j, |rawObservationSurprise ε p (fun v => (base v, parent j (particle v, label v)))
        (fun v => child j (particle v, label v)) ω - center j| ≤ tolerance j := by
  simp only [conditionalPairSurpriseEvent, mem_filter, mem_univ, true_and]
  apply forall_congr'
  intro j
  rw [completeFiberTable_rawSurprise_at_source p hp base particle label (parent j) (child j) ε ω hω]

/-- Original sampled-surprise tails control the failure of the SINGLE
pair-measurable event BEFORE any coarse cell or core is selected. -/
theorem conditionalPairSurpriseEvent_mass_lower (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (base : Ω → J) (particle : Ω → Fin np) (label : Ω → Fin nl) (ε : ℝ)
    (parent : ∀ j, Fin np × Fin nl → Parent j) (child : ∀ j, Fin np × Fin nl → Child j)
    (center tolerance error : ι → ℝ)
    (herror : ∀ j, (∑ ω, if tolerance j < |rawObservationSurprise ε p
      (fun v => (base v, parent j (particle v, label v)))
        (fun v => child j (particle v, label v)) ω - center j| then p ω else 0) ≤ error j) :
    1 - ∑ j, error j ≤ setMass p (univ.filter (fun ω => (particle ω, label ω) ∈
      conditionalPairSurpriseEvent p base particle label ε parent child center tolerance (base ω))) := by
  let good := fun ω => (particle ω, label ω) ∈
    conditionalPairSurpriseEvent p base particle label ε parent child center tolerance (base ω)
  let bad := fun j ω => tolerance j < |rawObservationSurprise ε p
    (fun v => (base v, parent j (particle v, label v)))
      (fun v => child j (particle v, label v)) ω - center j|
  have hbad : 1 - setMass p (univ.filter good) = ∑ ω, if ∃ j, bad j ω then p ω else 0 := by
    rw [finiteCore_setMass_eq_indicator, ← hp1, ← sum_sub_distrib]
    apply sum_congr rfl
    intro ω _
    rcases (hp ω).eq_or_lt with hz | hpos
    · simp only [← hz, ite_self, sub_self]
    · have hg : good ω ↔ ∀ j, ¬bad j ω := by
        simpa only [good, bad, not_lt] using conditionalPairSurpriseEvent_at_source p hp base particle label ε
          parent child center tolerance ω hpos
      by_cases hall : ∀ j, ¬bad j ω
      · simp only [mem_filter, mem_univ, true_and, hg.mpr hall, ite_true, sub_self,
          not_exists.mpr hall, ite_false]
      · have hng : ¬good ω := fun h => hall (hg.mp h)
        have hb : ∃ j, bad j ω := by simpa only [not_forall, not_not] using hall
        simp only [mem_filter, mem_univ, true_and, hng, ite_false, sub_zero, hb, ite_true]
  have hu := Submission.Lib.BR3Homogenization.ObservationHomogenization.finite_union_mass_le p hp bad
  have hsum := sum_le_sum (s := univ) (fun j _ => herror j)
  have hbound : 1 - setMass p (univ.filter good) ≤ ∑ j, error j := by
    rw [hbad]
    exact hu.trans hsum
  linarith only [hbound]

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
