/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/PhysicalScalarParentEntropy.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 4f318fa8331db569ae5f96df32cb75d5695cb7c0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/PhysicalScalarParentEntropy.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalObservationAlphabet
import Submission.Obl.br3_selected_profile_affine_block_laws.AngularScoreSplitting
import Submission.Obl.br3_selected_profile_affine_block_laws.TupleRecovery

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- Once the exact particle is given, a full physical parent records
exactly the two original scalar prefixes in its matched label. -/
theorem particle_physicalGrid_eq_iff (ρ m v : ℝ) (L : Fin 4 → ℝ)
    (time normal : Ω → ℝ) (particle : Ω → Fin n) (V A : Fin n → ℂ)
    (ω ω' : Ω) :
    (particle ω', physicalGridObservation ρ m v L time normal particle V A ω') =
      (particle ω, physicalGridObservation ρ m v L time normal particle V A ω) ↔
      particle ω' = particle ω ∧
        scalarDepthBin ρ v (time ω') = scalarDepthBin ρ v (time ω) ∧
        scalarDepthBin ρ (m * v) (normal ω') = scalarDepthBin ρ (m * v) (normal ω) := by
  have hlabel : finiteGridTag (matchedLabelGrid ρ m v time normal) ω' =
      finiteGridTag (matchedLabelGrid ρ m v time normal) ω ↔
      scalarDepthBin ρ v (time ω') = scalarDepthBin ρ v (time ω) ∧
        scalarDepthBin ρ (m * v) (normal ω') = scalarDepthBin ρ (m * v) (normal ω) := by
    simp only [finiteGridTag, Subtype.mk.injEq, matchedLabelGrid, dataDepthGrid,
      funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, hlabel.mp (congrArg (fun x => x.2.2) h)⟩
  · rintro ⟨hT, hC, hR⟩
    have hL := hlabel.mpr ⟨hC, hR⟩
    have hdata := matchedPrefixData_factors ρ m v particle V A time normal (Prod.ext hT hL)
    apply Prod.ext hT
    apply Prod.ext _ hL
    apply Subtype.ext
    exact congrArg (fun z => fun k => scalarDepthBin ρ (L k) (z k)) hdata

variable {X : Type*} [DecidableEq X]

theorem condEnt_particle_physicalGrid_eq (p : Ω → ℝ) (ρ m v : ℝ) (L : Fin 4 → ℝ)
    (time normal : Ω → ℝ) (particle : Ω → Fin n) (V A : Fin n → ℂ) (child : Ω → X) :
    Obs.condEnt p child
        (fun ω => (particle ω, physicalGridObservation ρ m v L time normal particle V A ω)) =
      Obs.condEnt p child (fun ω =>
        ((particle ω, scalarDepthBin ρ v (time ω)), scalarDepthBin ρ (m * v) (normal ω))) := by
  apply Obs.condEnt_congr
  · intro _ _
    rfl
  · intro ω ω'
    rw [particle_physicalGrid_eq_iff]
    simp only [Prod.mk.injEq, and_assoc]

/-- Revealing the full physical parent costs, beyond the earlier time
and exact particle, only the remaining normal-prefix uncertainty. -/
theorem scalar_condEnt_physical_parent_lower (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (ρ m v : ℝ) (L : Fin 4 → ℝ) (time normal : Ω → ℝ)
    (particle : Ω → Fin n) (V A : Fin n → ℂ) (child : Ω → X) :
    Obs.condEnt p child (fun ω => (particle ω, scalarDepthBin ρ v (time ω))) ≤
      Obs.condEnt p child (physicalGridObservation ρ m v L time normal particle V A) +
        Obs.condEnt p (fun ω => scalarDepthBin ρ (m * v) (normal ω))
          (fun ω => (particle ω, scalarDepthBin ρ v (time ω))) := by
  have h := conditional_time_localization_le p hp
    (fun ω => (particle ω, scalarDepthBin ρ v (time ω))) child
    (fun ω => scalarDepthBin ρ (m * v) (normal ω))
  rw [← condEnt_particle_physicalGrid_eq p ρ m v L time normal particle V A child] at h
  have hmono := obs_condEnt_le_of_base_factor p hp hp1 child
    (physicalGridObservation ρ m v L time normal particle V A)
    (fun ω => (particle ω, physicalGridObservation ρ m v L time normal particle V A ω))
    (fun _ _ hh => congrArg Prod.snd hh)
  linarith only [h, hmono]

/-- The same comparison with the exact particle retained in the parent.
This form identifies the selected scalar exponent with its earlier-time
conditional entropy up to the vanishing normal prediction cost. -/
theorem scalar_condEnt_particle_physical_parent_bounds (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (ρ m v : ℝ) (L : Fin 4 → ℝ) (time normal : Ω → ℝ)
    (particle : Ω → Fin n) (V A : Fin n → ℂ) (child : Ω → X) :
    let old := fun ω => (particle ω, scalarDepthBin ρ v (time ω))
    let parent := fun ω => (particle ω,
      physicalGridObservation ρ m v L time normal particle V A ω)
    Obs.condEnt p child old -
        Obs.condEnt p (fun ω => scalarDepthBin ρ (m * v) (normal ω)) old ≤
      Obs.condEnt p child parent ∧
      Obs.condEnt p child parent ≤ Obs.condEnt p child old := by
  intro old parent
  rw [condEnt_particle_physicalGrid_eq]
  have h := conditional_time_localization_le p hp old child
    (fun ω => scalarDepthBin ρ (m * v) (normal ω))
  exact ⟨by linarith only [h], obs_condEnt_le_of_base_factor p hp hp1 child old
    (fun ω => (old ω, scalarDepthBin ρ (m * v) (normal ω)))
    (fun _ _ hh => congrArg Prod.fst hh)⟩

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
