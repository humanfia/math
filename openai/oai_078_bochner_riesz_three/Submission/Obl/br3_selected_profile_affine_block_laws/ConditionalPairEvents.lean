/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/ConditionalPairEvents.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 4f318fa8331db569ae5f96df32cb75d5695cb7c0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ConditionalPairEvents.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 8690ffb1ec3ec3377ca7f4b89b5c7094ac264d80.
Source: Submission/Obl/br3_transport_of_cap_bounds/ConditionalPairEvents.lean.
Relocated into o080 PhysicalProfile; prior provenance retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ConditionalBlockInformation

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3PacketScore (pushTable)
open Submission.Lib.BR3FiniteCore (setMass)
open scoped Classical

variable {Ω J : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J] {np nl : ℕ}

/-- Pushforward expectations agree exactly, including functions of BOTH
canonical variables. -/
theorem observationTransportTable_pair_expectation (p : Ω → ℝ)
    (particle : Ω → Fin np) (label : Ω → Fin nl) (F : Fin np × Fin nl → ℝ) :
    (∑ u : Fin np × Fin nl, Function.uncurry (observationTransportTable p particle label) u * F u) =
      ∑ ω, p ω * F (particle ω, label ω) := by
  let φ := fun ω => (particle ω, label ω)
  calc
    _ = ∑ u, pushTable p φ u * F u := by
      apply sum_congr rfl
      rintro ⟨P, θ⟩ _
      rfl
    _ = ∑ u, fiberMass p φ u * F u := by
      simp_rw [Submission.Lib.BR3ApertureCoherence.pushTable_eq_fiberMass]
    _ = _ := fiber_sum_mul p φ F

/-- The exact original expectation of arbitrary cell-dependent canonical
functions. The selected coarse cell may have arbitrarily small mass. -/
theorem completeFiberTable_pair_expectation (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (base : Ω → J) (particle : Ω → Fin np) (label : Ω → Fin nl)
    (F : J → Fin np × Fin nl → ℝ) :
    (∑ e, fiberMass p base e * ∑ u : Fin np × Fin nl,
      Function.uncurry (completeFiberTable p base particle label e) u * F e u) =
      ∑ ω, p ω * F (base ω) (particle ω, label ω) := by
  have hpoint (e : J) := observationTransportTable_pair_expectation
    (completeFiberLaw p base e) particle label (F e)
  simp only [completeFiberTable, hpoint, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  simp only [← mul_assoc, ← completeFiberLaw_information_joint p hp base]
  rw [sum_eq_single (base ω)]
  · simp only [ite_true]
  · intro e _ hne
    simp only [Ne.symm hne, ite_false, zero_mul]
  · intro h
    exact (h (mem_univ _)).elim

/-- Cell-dependent good events are pulled back through the SAME canonical
pair. Their averaged conditional mass is their ORIGINAL sample mass. -/
theorem completeFiberTable_event_mass_average (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (base : Ω → J) (particle : Ω → Fin np) (label : Ω → Fin nl)
    (H : J → Finset (Fin np × Fin nl)) :
    (∑ e, fiberMass p base e * setMass (Function.uncurry (completeFiberTable p base particle label e)) (H e)) =
      setMass p (univ.filter (fun ω => (particle ω, label ω) ∈ H (base ω))) := by
  have h := completeFiberTable_pair_expectation p hp base particle label
    (fun e u => if u ∈ H e then (1 : ℝ) else 0)
  have hmass (e : J) : setMass (Function.uncurry (completeFiberTable p base particle label e)) (H e) =
      ∑ u, if u ∈ H e then Function.uncurry (completeFiberTable p base particle label e) u else 0 := by
    rw [finiteCore_setMass_eq_indicator]
    apply sum_congr rfl
    intro u _
    by_cases hu : u ∈ H e <;> simp only [hu, ite_true, ite_false]
  simp only [hmass, finiteCore_setMass_eq_indicator, mem_filter, mem_univ, true_and]
  simpa only [mul_ite, mul_one, mul_zero] using h

/-- Averaged failure probability is charged before any cell is selected. -/
theorem completeFiberTable_failure_mass_average (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (base : Ω → J) (particle : Ω → Fin np) (label : Ω → Fin nl)
    (H : J → Finset (Fin np × Fin nl)) :
    (∑ e, fiberMass p base e * (1 - setMass (Function.uncurry (completeFiberTable p base particle label e)) (H e))) =
      1 - setMass p (univ.filter (fun ω => (particle ω, label ω) ∈ H (base ω))) := by
  simp only [mul_sub, mul_one, sum_sub_distrib, fiberMass_sum, hp1,
    completeFiberTable_event_mass_average p hp base particle label H]

lemma completeFiberTable_setMass_le_one (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (base : Ω → J) (particle : Ω → Fin np) (label : Ω → Fin nl)
    (e : J) (H : Finset (Fin np × Fin nl)) :
    setMass (Function.uncurry (completeFiberTable p base particle label e)) H ≤ 1 := by
  have hq := observationTransportTable_nonneg (completeFiberLaw p base e)
    (completeFiberLaw_nonneg p hp base e) particle label
  have hq1 := observationTransportTable_prob (completeFiberLaw p base e)
    (completeFiberLaw_prob p hp1 base e) particle label
  calc
    _ ≤ ∑ u : Fin np × Fin nl, Function.uncurry (completeFiberTable p base particle label e) u :=
      sum_le_univ_sum_of_nonneg (fun u => hq u.1 u.2)
    _ = 1 := by simpa only [completeFiberTable, Fintype.sum_prod_type, Function.uncurry_apply_pair] using hq1

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
