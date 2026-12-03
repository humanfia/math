/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/HomogeneousPhysicalPullback.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousPullback
import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousCongruence
import Submission.Obl.br3_selected_profile_affine_block_laws.GridObservationPartitions
import Submission.Obl.br3_selected_profile_affine_block_laws.DensePhysicalApprox

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Filter Topology
open Submission.Lib.BR3Homogenization.ProfileSelection
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical

theorem physicalRawObservation_comp {Ω Ψ : Type*} [Fintype Ω] [Fintype Ψ] {n : ℕ}
    (f : Ω → Ψ) (ρ m v : ℝ) (L : Fin 4 → ℝ) (time normal : Ψ → ℝ)
    (particle : Ψ → Fin n) (V A : Fin n → ℂ) (ω : Ω) :
    physicalRawObservation ρ m v L time normal particle V A (f ω) =
      physicalRawObservation ρ m v L (time ∘ f) (normal ∘ f) (particle ∘ f) V A ω := rfl

/-- Exact source-extension transport for arbitrary real physical tests.
The target uses its OWN finite grid images on the whole extended sample,
so no surjectivity of the source map or unused-alphabet assumption occurs. -/
theorem physical_homogeneous_of_push {Ω Ψ : ℕ → Type*}
    [∀ n, Fintype (Ω n)] [∀ n, Fintype (Ψ n)] {N : ℕ → ℕ}
    (ρ : ℕ → ℝ) (p : ∀ n, Ω n → ℝ) (f : ∀ n, Ω n → Ψ n)
    (particle : ∀ n, Ψ n → Fin (N n)) (V A : ∀ n, Fin (N n) → ℂ)
    (time normal : ∀ n, Ψ n → ℝ) {m : ℝ} {kp kc : ℕ} (flag : Bool)
    (Qp : Fin kp → Fin 5 → ℝ) (Qc : Fin kc → Fin 5 → ℝ) {a : ℝ}
    (H : Homogeneous ρ (fun n => Obs.push (p n) (f n))
      (fun n => physicalParentAt (ρ n) m flag Qp (time n) (normal n) (particle n) (V n) (A n))
      (fun n => physicalTupleAt (ρ n) m Qc (time n) (normal n) (particle n) (V n) (A n)) a) :
    Homogeneous ρ p
      (fun n => physicalParentAt (ρ n) m flag Qp (time n ∘ f n) (normal n ∘ f n)
        (particle n ∘ f n) (V n) (A n))
      (fun n => physicalTupleAt (ρ n) m Qc (time n ∘ f n) (normal n ∘ f n)
        (particle n ∘ f n) (V n) (A n)) a := by
  have hh := homogeneous_of_push ρ p f
    (fun n => physicalParentAt (ρ n) m flag Qp (time n) (normal n) (particle n) (V n) (A n))
    (fun n => physicalTupleAt (ρ n) m Qc (time n) (normal n) (particle n) (V n) (A n)) H
  refine homogeneous_congr_partitions _ _ _ _ _ _ ?_ ?_ hh
  · intro n ω ω'
    dsimp only [Function.comp_def, physicalParentAt]
    simp only [Prod.mk.injEq, physicalTupleAt_eq_iff_raw, physicalRawObservation_comp]
    rfl
  · intro n ω ω'
    dsimp only [Function.comp_def]
    simp only [physicalTupleAt_eq_iff_raw, physicalRawObservation_comp]
    rfl

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
