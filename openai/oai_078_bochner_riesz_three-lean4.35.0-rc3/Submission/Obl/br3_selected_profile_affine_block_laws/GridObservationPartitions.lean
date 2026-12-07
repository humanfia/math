/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/GridObservationPartitions.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalTupleRecovery

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open scoped Classical

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- Raw grid values have a depth-independent codomain. Their equality
can be rewritten without transporting finite-image alphabets. -/
noncomputable def physicalRawObservation (ρ m v : ℝ) (L : Fin 4 → ℝ)
    (time normal : Ω → ℝ) (particle : Ω → Fin n) (V A : Fin n → ℂ) (ω : Ω) :
    (Fin 4 → ℤ) × (Fin 2 → ℤ) :=
  (dataDepthGrid ρ L (matchedPrefixData ρ m v time normal (V ∘ particle) (A ∘ particle)) ω,
    matchedLabelGrid ρ m v time normal ω)

theorem physicalGridObservation_eq_iff_raw (ρ m v : ℝ) (L : Fin 4 → ℝ)
    (time normal : Ω → ℝ) (particle : Ω → Fin n) (V A : Fin n → ℂ) (ω ω' : Ω) :
    physicalGridObservation ρ m v L time normal particle V A ω' =
      physicalGridObservation ρ m v L time normal particle V A ω ↔
    physicalRawObservation ρ m v L time normal particle V A ω' =
      physicalRawObservation ρ m v L time normal particle V A ω := by
  simp only [physicalGridObservation, physicalRawObservation, Prod.mk.injEq, finiteGridTag,
    Subtype.mk.injEq]

theorem physicalTupleObservation_eq_iff_raw {k : ℕ} (ρ m : ℝ)
    (v : Fin k → ℝ) (L : Fin k → Fin 4 → ℝ)
    (time normal : Ω → ℝ) (particle : Ω → Fin n) (V A : Fin n → ℂ) (ω ω' : Ω) :
    physicalTupleObservation ρ m k v L time normal particle V A ω' =
      physicalTupleObservation ρ m k v L time normal particle V A ω ↔
    ∀ j, physicalRawObservation ρ m (v j) (L j) time normal particle V A ω' =
      physicalRawObservation ρ m (v j) (L j) time normal particle V A ω := by
  simp only [physicalTupleObservation, funext_iff, physicalGridObservation_eq_iff_raw]

theorem physicalTupleAt_eq_iff_raw {k : ℕ} (ρ m : ℝ) (Q : Fin k → Fin 5 → ℝ)
    (time normal : Ω → ℝ) (particle : Ω → Fin n) (V A : Fin n → ℂ) (ω ω' : Ω) :
    physicalTupleAt ρ m Q time normal particle V A ω' =
      physicalTupleAt ρ m Q time normal particle V A ω ↔
    ∀ j, physicalRawObservation ρ m (Q j (Fin.last 4)) (fun c => Q j c.castSucc)
      time normal particle V A ω' =
      physicalRawObservation ρ m (Q j (Fin.last 4)) (fun c => Q j c.castSucc)
        time normal particle V A ω := by
  simp only [physicalTupleAt, funext_iff, physicalGridObservation_eq_iff_raw]

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
