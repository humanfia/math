import Submission.Lib.BR3Homogenization.FiniteObservations
import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsEntropy

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset
open Submission.Lib.BR3Homogenization
open Submission.Obl.br3_isotropic_uniform_rate_gap

theorem informationFiberMass_eq_transport {Ω S : Type*} [Fintype Ω] [DecidableEq S]
    (p : Ω → ℝ) (X : Ω → S) (s : S) :
    Submission.Lib.BR3PacketFinite.Information.fiberMass p X s =
      Submission.Lib.BR3Transport.fiberMass p X s := by
  classical
  unfold Submission.Lib.BR3PacketFinite.Information.fiberMass Submission.Lib.BR3Transport.fiberMass
  apply sum_congr rfl
  intro ω _
  by_cases h : X ω = s <;> simp [h]

/-- The table and finite-observation APIs use the same conditional entropy,
with their two observation arguments in opposite order. -/
theorem observation_entropy_eq_condEnt {Ω α β : Type*}
    [Fintype Ω] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (Y : Ω → β) :
    FiniteObservations.entropy p X Y = Obs.condEnt p Y X := by
  classical
  unfold FiniteObservations.entropy
  rw [FiniteConditioning.conditionalEntropy_eq_sum (FiniteObservations.table_nonneg hp X Y),
    FiniteObservations.table_expectation]
  unfold Obs.condEnt
  rw [Obs.ent_pair_comm p Y X]
  unfold Obs.ent
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro ω _
  rw [FiniteObservations.table_row]
  simp only [FiniteObservations.table, informationFiberMass_eq_transport]
  ring

end Submission.Obl.br3_affine_block_law_closure_rules
