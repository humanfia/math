/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AnglePrediction.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ObservedCoherenceEntropy
import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsCongruence
import Submission.Obl.br3_selected_profile_affine_block_laws.AnglePrefixAlphabet
import Submission.Lib.BR3DepthProfiles.PrecisionDiagonal

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Obl.br3_fixed_shape_cap_standardization (gridIndex)
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- Agreement of the two ACTUAL conditional normal replicas gives zero
normal-prefix entropy rate. The raw aperture alphabet is unrestricted;
only the actual grid-prefix alphabet enters the entropy-error estimate. -/
theorem normal_prefix_entropy_tendsto_zero_of_copies
    {I : ℕ → Type*} [∀ l, Fintype (I l)] [∀ l, DecidableEq (I l)]
    (m : ℕ → ℕ) (p : ∀ l, I l → Fin (m l) → ℝ)
    (hp : ∀ l i j, 0 ≤ p l i j) (hp1 : ∀ l, (∑ i, ∑ j, p l i j) = 1)
    (R : ∀ l, Fin (m l) → ℂ) (hR : ∀ l j, ‖R l j‖ = 1)
    (ρ d : ℕ → ℝ) {K : ℝ} (hρ : ∀ l, 0 < ρ l) (hρ1 : ∀ l, ρ l < 1)
    (hρlim : Tendsto ρ atTop (𝓝 0)) (hd : ∀ l, 0 ≤ d l) (hdK : ∀ l, d l ≤ K)
    (hell : ∀ l, 1 ≤ Real.log (1 / ρ l))
    (hcopies : Tendsto (fun l => ∑ i, ∑ j, ∑ k,
      if |(R l j * star (R l k)).im| ≤ (ρ l) ^ (d l) then
        p l i j * p l i k / (∑ q, p l i q) else 0) atTop (𝓝 1)) :
    Tendsto (fun l => Obs.condEnt (Function.uncurry (p l))
      (fun q => gridIndex (16 * (ρ l) ^ (d l)) (R l q.2)) Prod.fst / Real.log (1 / ρ l))
      atTop (𝓝 0) := by
  classical
  letI : ∀ l, Nonempty (Fin (m l)) := fun l => by
    by_contra h
    letI : IsEmpty (Fin (m l)) := not_nonempty_iff.mp h
    have hh := hp1 l
    simp only [Finset.univ_eq_empty, sum_empty, sum_const_zero] at hh
    exact zero_ne_one hh
  let near := fun l j k => |(R l j * star (R l k)).im| ≤ (ρ l) ^ (d l)
  have hh := conditional_observed_entropy_tendsto_zero_of_copy_agreement p hp hp1
    (fun l => anglePrefixValue ((ρ l) ^ (d l)) (R l)) near 242 (by norm_num)
    (fun l j => anglePrefixValue_near_card (Real.rpow_pos_of_pos (hρ l) (d l)) (R l) (hR l) j)
    (fun l => Real.log (1 / ρ l)) (fun l => lt_of_lt_of_le zero_lt_one (hell l))
    (Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hρlim) (Real.log 16 + 2 * K)
    (fun l => anglePrefixAlphabet_log_card (hρ l) (hρ1 l) (hd l) (hdK l) (hell l) (R l) (hR l)) hcopies
  convert hh using 1
  funext l
  congr 1
  apply Obs.condEnt_congr
  · intro q q'
    constructor
    · exact fun h => Subtype.ext h
    · exact fun h => congrArg Subtype.val h
  · intro q q'
    rfl

end Submission.Obl.br3_selected_profile_affine_block_laws
