/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/HomogeneousScalarPullback.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousPhysicalPullback
import Submission.Obl.br3_selected_profile_affine_block_laws.ScalarObservationAlphabet

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Filter Topology
open Submission.Lib.BR3Homogenization.ProfileSelection
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical

/-- Real physical parents and independent scalar children transport
through arbitrary source extensions using the whole extension's OWN
finite-image alphabets. No surjectivity or support hypothesis is needed. -/
theorem physical_scalar_homogeneous_of_push {Ω Ψ : ℕ → Type*}
    [∀ n, Fintype (Ω n)] [∀ n, Fintype (Ψ n)] {N : ℕ → ℕ}
    (ρ depth : ℕ → ℝ) (p : ∀ n, Ω n → ℝ) (f : ∀ n, Ω n → Ψ n)
    (particle : ∀ n, Ψ n → Fin (N n)) (V A : ∀ n, Fin (N n) → ℂ)
    (time normal value : ∀ n, Ψ n → ℝ) {m : ℝ} {kp : ℕ} (flag : Bool)
    (Qp : Fin kp → Fin 5 → ℝ) {a : ℝ}
    (H : Homogeneous ρ (fun n => Obs.push (p n) (f n))
      (fun n => physicalParentAt (ρ n) m flag Qp (time n) (normal n) (particle n) (V n) (A n))
      (fun n => scalarGridObservation (ρ n) (depth n) (value n)) a) :
    Homogeneous ρ p
      (fun n => physicalParentAt (ρ n) m flag Qp (time n ∘ f n) (normal n ∘ f n)
        (particle n ∘ f n) (V n) (A n))
      (fun n => scalarGridObservation (ρ n) (depth n) (value n ∘ f n)) a := by
  have hh := homogeneous_of_push ρ p f
    (fun n => physicalParentAt (ρ n) m flag Qp (time n) (normal n) (particle n) (V n) (A n))
    (fun n => scalarGridObservation (ρ n) (depth n) (value n)) H
  refine homogeneous_congr_partitions _ _ _ _ _ _ ?_ ?_ hh
  · intro n ω ω'
    dsimp only [Function.comp_def, physicalParentAt]
    simp only [Prod.mk.injEq, physicalTupleAt_eq_iff_raw, physicalRawObservation_comp]
    rfl
  · intro n ω ω'
    dsimp only [Function.comp_def]
    simp only [scalarGridObservation_eq_iff]

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
