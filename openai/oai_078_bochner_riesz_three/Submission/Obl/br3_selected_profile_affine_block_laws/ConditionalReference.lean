/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ConditionalReference.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CrossTimeCoherence
import Submission.Obl.br3_selected_profile_affine_block_laws.ReferenceInformation

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter
open Submission.Lib.BR3Transport
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped KernelReference Classical

namespace SupportedFinitePartition

theorem law_eq_condLaw {Ω J : Type*} [Fintype Ω] [Fintype J] [DecidableEq J]
    {p : Ω → ℝ} {tag : Ω → J} (Q : SupportedFinitePartition p tag) (j : J)
    (hj : 0 < fiberMass p tag j) : Q.law j = Obs.condLaw p tag j := by
  funext ω
  have hf := Q.factor ω j
  rw [← transport_fiberMass_eq_information p tag j] at hf
  unfold Obs.condLaw
  by_cases hω : tag ω = j
  · simp only [hω, ite_true] at hf ⊢
    apply (eq_div_iff hj.ne').mpr
    simpa only [mul_comm] using hf.symm
  · simp only [hω, ite_false] at hf ⊢
    exact (mul_eq_zero.mp hf.symm).resolve_left hj.ne'

end SupportedFinitePartition

namespace KernelPairReference

variable {Ω : Type} [Fintype Ω] {n : ℕ} {p : Ω → ℝ}
  {particle : Ω → Fin n} {rawTime : Ω → ℝ} {N : ℕ}
  {Left Right : Type} [Fintype Right] [DecidableEq Left] [DecidableEq Right]
  {earlier : Ω → Left} {later : Ω → Right}
  (R : KernelPairReference p particle rawTime N earlier later)

/-- Every actual positive restriction pays its exact inverse mass in
the ORIGINAL product-reference density. Forgetting the prefix costs only
the conditional entropy of the CURRENT time statistic. -/
theorem conditioned_information_le {J C : Type} [DecidableEq J] [DecidableEq C]
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (tag : Ω → J) (j : J) (hj : 0 < fiberMass p tag j)
    (time : Ω → C)
    (htime : SamePositivePartition p time (fun ω => dyadicTimeCell N (rawTime ω))) :
    Obs.condMutInf (Obs.condLaw p tag j) earlier later particle ≤
      Obs.condEnt (Obs.condLaw p tag j) time particle + Real.log R.density +
        Real.log (1 / fiberMass p tag j) := by
  let q := Obs.condLaw p tag j
  have hq : ∀ ω, 0 ≤ q ω := Obs.condLaw_nonneg hp tag j
  have hq1 : ∑ ω, q ω = 1 := Obs.sum_condLaw tag hj.ne'
  let Rq : KernelPairReference q particle rawTime N earlier later :=
    KernelPairReference.condition R hp tag j
  have hdep := KernelPairReference.dependence_le_log Rq hq hq1
  have hpref := obs_condMutInf_le_prefix_entropy hq hq1 earlier later particle
    (fun ω => dyadicTimeCell N (rawTime ω))
  have hpart : SamePositivePartition q time (fun ω => dyadicTimeCell N (rawTime ω)) := by
    intro ω ω' hω hω'
    exact htime ω ω' (conditional_law_support p hp tag j ω hω)
      (conditional_law_support p hp tag j ω' hω')
  have heq := obs_condEnt_congr_positive_partitions hq time
    (fun ω => dyadicTimeCell N (rawTime ω)) particle particle hpart (fun _ _ _ _ => Iff.rfl)
  rw [← heq] at hpref
  have hpos : 0 < R.density := lt_of_lt_of_le zero_lt_one (R.toKernelReference.one_le_density hp hp1)
  have hlog : Real.log (R.density / fiberMass p tag j) =
      Real.log R.density + Real.log (1 / fiberMass p tag j) := by
    rw [Real.log_div hpos.ne' hj.ne']
    simp only [one_div, Real.log_inv]
    ring
  change Obs.condMutInf q earlier later (fun ω => (particle ω, dyadicTimeCell N (rawTime ω))) ≤
    Real.log (R.density / fiberMass p tag j) at hdep
  rw [hlog] at hdep
  linarith only [hpref, hdep]

end KernelPairReference

end Submission.Obl.br3_selected_profile_affine_block_laws
