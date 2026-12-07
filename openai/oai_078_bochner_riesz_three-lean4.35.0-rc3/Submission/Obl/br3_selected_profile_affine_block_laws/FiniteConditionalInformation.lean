/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/FiniteConditionalInformation.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/FiniteConditionalInformation.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 50d9ef21321ffbd83252e32dedb364ddc289bf54.
Source: Submission/Obl/br3_transport_of_cap_bounds/FiniteConditionalInformation.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsEntropy
import Submission.Lib.BR3PacketFinite.InformationRepayment
import Submission.Lib.BR3PacketFinite.CoarseLabels

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory
open Submission.Obl.br3_isotropic_uniform_rate_gap
open Submission.Lib.BR3Transport (fiberMass)
open Submission.Lib.BR3PacketFinite.Information
  (entropy conditional mutualInformation information tableMeasure entropy_table_expectation information_eq_conditional)
open scoped Classical

variable {Ω S T U : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [Fintype T] [DecidableEq T] [MeasurableSpace T] [MeasurableSingletonClass T]
  [Fintype U] [DecidableEq U] [MeasurableSpace U] [MeasurableSingletonClass U]

/-- Bridge the accepted finite-weight entropy and measure entropy APIs. -/
lemma finite_entropy_eq_obs (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (X : Ω → S) : entropy (tableMeasure p) X = Obs.ent p X := by
  rw [entropy_table_expectation p hp hp1]
  simp only [Obs.ent, mul_neg, sum_neg_distrib,
    Submission.Lib.BR3PacketFinite.Information.fiberMass, Submission.Lib.BR3Transport.fiberMass]
  congr 1
  apply sum_congr rfl
  intro ω _
  apply congrArg (fun x : ℝ => p ω * Real.log x)
  apply sum_congr rfl
  intro v _
  by_cases hv : X v = X ω <;> simp [hv]

lemma finite_conditional_eq_obs (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (X : Ω → S) (Y : Ω → T) : conditional (tableMeasure p) X Y = Obs.condEnt p X Y := by
  unfold conditional Obs.condEnt
  rw [finite_entropy_eq_obs p hp hp1, finite_entropy_eq_obs p hp hp1]

lemma finite_mutual_eq_obs (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (X : Ω → S) (Y : Ω → T) : mutualInformation (tableMeasure p) X Y = Obs.mutInf p X Y := by
  unfold mutualInformation Obs.mutInf
  rw [finite_entropy_eq_obs p hp hp1, finite_entropy_eq_obs p hp hp1, finite_entropy_eq_obs p hp hp1]

/-- Conditioning on an actual finite tag is exactly averaging the conditional
entropies on its original fibers. Zero-mass fibers contribute zero. -/
theorem conditional_eq_fiber_mean (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (X : Ω → S) (Y : Ω → T) (J : Ω → U) :
    conditional (tableMeasure p) X (fun ω => (Y ω, J ω)) =
      ∑ j ∈ univ.image J, fiberMass p J j * conditional (tableMeasure (Obs.condLaw p J j)) X Y := by
  rw [finite_conditional_eq_obs p hp hp1, Obs.condEnt_pair_eq_sum_condLaw hp X Y J]
  apply sum_congr rfl
  intro j _
  by_cases hj : fiberMass p J j = 0
  · rw [hj, zero_mul, zero_mul]
  · rw [finite_conditional_eq_obs (Obs.condLaw p J j)
      (Obs.condLaw_nonneg hp J j) (Obs.sum_condLaw J hj)]

/-- Conditional particle information is exactly the average mutual information
on the same actual tag fibers, even with an arbitrary number of null rows. -/
theorem information_eq_fiber_mean (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (X : Ω → S) (Y : Ω → T) (J : Ω → U) :
    information (tableMeasure p) X Y J =
      ∑ j ∈ univ.image J, fiberMass p J j * mutualInformation (tableMeasure (Obs.condLaw p J j)) X Y := by
  rw [information_eq_conditional, finite_conditional_eq_obs p hp hp1,
    finite_conditional_eq_obs p hp hp1, Obs.condEnt_eq_sum_condLaw hp,
    Obs.condEnt_pair_eq_sum_condLaw hp X Y J, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [← mul_sub]
  by_cases hj : fiberMass p J j = 0
  · rw [hj, zero_mul, zero_mul]
  · rw [finite_mutual_eq_obs (Obs.condLaw p J j)
      (Obs.condLaw_nonneg hp J j) (Obs.sum_condLaw J hj)]
    unfold Obs.condEnt Obs.mutInf
    ring

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
