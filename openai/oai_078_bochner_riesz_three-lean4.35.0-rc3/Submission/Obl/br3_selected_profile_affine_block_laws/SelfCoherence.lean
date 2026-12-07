/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/SelfCoherence.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.SelfReplica
import Submission.Obl.br3_selected_profile_affine_block_laws.AnglePrediction

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- Actual conditional normal replicas of a saturated aperture agree at
every fixed depth below its limiting aspect. All replica and conditioned
band dependence hypotheses are constructed from the original table. -/
theorem self_replica_angle_event_tendsto_zero {γ β K τ E ξ e₀ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ) (hτK : τ ≤ K)
    (hξ : 0 < ξ) (hwidth : E + ξ < e₀)
    (hgain : 0 < 2 * γ * (e₀ - E) - (1 + γ) * ξ)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    (ρ T Hor B A : ℕ → ℝ) (F : ∀ l, ApertureTable γ (ρ l) (T l) (Hor l) (B l) (A l))
    (hρ : ∀ l, 0 < ρ l) (hρ1 : ∀ l, ρ l < 1) (hρlim : Tendsto ρ atTop (𝓝 0))
    (hasp : Tendsto (fun l => A l - B l) atTop (𝓝 e₀))
    (hshape : ∀ l, 0 ≤ B l ∧ B l ≤ A l ∧ A l + T l ≤ Hor l ∧ Hor l ≤ K)
    (htime : ∀ l, τ ≤ T l)
    (hnorm : ∀ l i, ‖(F l).V i‖ ≤ 2 ∧ ‖(F l).A₀ i‖ ≤ 2)
    (hdef : Tendsto (fun l => (F l).level + β * T l - (F l).score) atTop (𝓝 0)) :
    Tendsto (fun l => ∑ ω : SelfReplicaSample (F l),
      if (ρ l) ^ E ≤ |((F l).r ω.2 / (F l).r ω.1.2).im| then selfReplicaLaw (F l) ω else 0)
      atTop (𝓝 0) := by
  let P := fun l => selfReplicaPair (F l) (hρ l) (hshape l).1 (hshape l).2.1 (hshape l).2.2.1 (hnorm l)
  have hleft : Tendsto (fun l => (P l).level + β * T l - (P l).leftScore) atTop (𝓝 0) := by
    simpa only [P, selfReplicaPair_leftScore, selfReplicaPair_level] using hdef
  have hright : Tendsto (fun l => (P l).level + β * T l - (P l).rightScore) atTop (𝓝 0) := by
    simpa only [P, selfReplicaPair_rightScore, selfReplicaPair_level] using hdef
  have herror : Tendsto (fun l => (0 : ℝ) / Real.log (1 / ρ l)) atTop (𝓝 0) := by
    simp only [zero_div]
    exact tendsto_const_nhds
  have hh := PhysicalCoherencePair.angle_event_tendsto_zero hγ hγ1 hτ hτK hξ hwidth hgain Hbase
    ρ B (fun l => A l - B l) T Hor (fun _ => 0) P hρ hρ1 hρlim hasp
    (fun l => ⟨htime l, by linarith [(hshape l).1, (hshape l).2.1, (hshape l).2.2.1], (hshape l).2.2.2⟩)
    hleft hright herror (fun l j hj => by
      simpa only [P, selfReplicaPair_law, zero_add] using selfReplicaPair_condition_dependence (F l) (hρ l) (hρ1 l)
        (hshape l).1 (hshape l).2.1 (hshape l).2.2.1 (hnorm l) ((P l).angleTag E ξ) (some j) hj)
  exact hh

lemma complex_sine_abs_symm (u v : ℂ) : |(u * star v).im| = |(v * star u).im| := by
  have hh : (u * star v).im = -(v * star u).im := by
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [hh, abs_neg]

/-- The actual two-copy near probability tends to one at every bounded
prefix depth strictly below the limiting aperture aspect. -/
theorem self_replica_near_tendsto_one {γ β K τ e₀ d₀ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ) (hτK : τ ≤ K) (hd₀ : d₀ < e₀)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    (ρ T Hor B A D : ℕ → ℝ) (F : ∀ l, ApertureTable γ (ρ l) (T l) (Hor l) (B l) (A l))
    (hρ : ∀ l, 0 < ρ l) (hρ1 : ∀ l, ρ l < 1) (hρlim : Tendsto ρ atTop (𝓝 0))
    (hasp : Tendsto (fun l => A l - B l) atTop (𝓝 e₀))
    (hdepth : Tendsto D atTop (𝓝 d₀))
    (hshape : ∀ l, 0 ≤ B l ∧ B l ≤ A l ∧ A l + T l ≤ Hor l ∧ Hor l ≤ K)
    (htime : ∀ l, τ ≤ T l)
    (hnorm : ∀ l i, ‖(F l).V i‖ ≤ 2 ∧ ‖(F l).A₀ i‖ ≤ 2)
    (hdef : Tendsto (fun l => (F l).level + β * T l - (F l).score) atTop (𝓝 0)) :
    Tendsto (fun l => ∑ ω : SelfReplicaSample (F l),
      if |((F l).r ω.1.2 * star ((F l).r ω.2)).im| ≤ (ρ l) ^ D l then selfReplicaLaw (F l) ω else 0)
      atTop (𝓝 1) := by
  let E := (d₀ + e₀) / 2
  have hdE : d₀ < E := by dsimp [E]; linarith
  have hEe : E < e₀ := by dsimp [E]; linarith
  let ξ := min ((e₀ - E) / 2) (γ * (e₀ - E) / (1 + γ))
  have hξ : 0 < ξ := lt_min (by positivity) (div_pos (mul_pos hγ (sub_pos.mpr hEe)) (by linarith))
  have hwidth : E + ξ < e₀ := by
    have hh : ξ ≤ (e₀ - E) / 2 := min_le_left _ _
    linarith
  have hgain : 0 < 2 * γ * (e₀ - E) - (1 + γ) * ξ := by
    have hh : ξ ≤ γ * (e₀ - E) / (1 + γ) := min_le_right _ _
    have hm := (le_div_iff₀ (show 0 < 1 + γ by linarith)).mp hh
    nlinarith [mul_pos hγ (sub_pos.mpr hEe)]
  have hbad := self_replica_angle_event_tendsto_zero hγ hγ1 hτ hτK hξ hwidth hgain Hbase
    ρ T Hor B A F hρ hρ1 hρlim hasp hshape htime hnorm hdef
  have hD := (hdepth.eventually (gt_mem_nhds hdE)).mono fun l hl => hl.le
  have hsine (l : ℕ) (ω : SelfReplicaSample (F l)) :
      |((F l).r ω.1.2 * star ((F l).r ω.2)).im| = |((F l).r ω.2 / (F l).r ω.1.2).im| := by
    let P := selfReplicaPair (F l) (hρ l) (hshape l).1 (hshape l).2.1 (hshape l).2.2.1 (hnorm l)
    exact (complex_sine_abs_symm _ _).trans (P.angleSine_eq_star ω).symm
  have hp (l : ℕ) (ω : SelfReplicaSample (F l)) : 0 ≤ selfReplicaLaw (F l) ω :=
    Submission.Lib.BR3ApertureCoherence.sharedTimeReplicaLaw_nonneg
      (F l).p (apertureTimeCode (F l)) (F l).nonneg ω
  have hp1 (l : ℕ) : ∑ ω, selfReplicaLaw (F l) ω = 1 :=
    Submission.Lib.BR3ApertureCoherence.sharedTimeReplicaLaw_probability
      (F l).p (apertureTimeCode (F l)) (F l).nonneg (F l).prob
  have hupper (l : ℕ) : (∑ ω : SelfReplicaSample (F l),
      if |((F l).r ω.1.2 * star ((F l).r ω.2)).im| ≤ (ρ l) ^ D l then selfReplicaLaw (F l) ω else 0) ≤ 1 := by
    rw [← hp1 l]
    apply sum_le_sum
    intro ω _
    split_ifs
    · exact le_rfl
    · exact hp l ω
  have hlower : ∀ᶠ l in atTop, 1 - (∑ ω : SelfReplicaSample (F l),
      if (ρ l) ^ E ≤ |((F l).r ω.2 / (F l).r ω.1.2).im| then selfReplicaLaw (F l) ω else 0) ≤
      ∑ ω : SelfReplicaSample (F l),
        if |((F l).r ω.1.2 * star ((F l).r ω.2)).im| ≤ (ρ l) ^ D l then selfReplicaLaw (F l) ω else 0 := by
    filter_upwards [hD] with l hl
    have hpow := Real.rpow_le_rpow_of_exponent_ge (hρ l) (hρ1 l).le hl
    have hs : (∑ ω : SelfReplicaSample (F l), selfReplicaLaw (F l) ω) ≤
        ∑ ω, ((if |((F l).r ω.1.2 * star ((F l).r ω.2)).im| ≤ (ρ l) ^ D l then selfReplicaLaw (F l) ω else 0) +
          (if (ρ l) ^ E ≤ |((F l).r ω.2 / (F l).r ω.1.2).im| then selfReplicaLaw (F l) ω else 0)) := by
      apply sum_le_sum
      intro ω _
      by_cases hn : |((F l).r ω.1.2 * star ((F l).r ω.2)).im| ≤ (ρ l) ^ D l
      · simp only [hn, ite_true]
        split_ifs <;> linarith [hp l ω]
      · have hb : (ρ l) ^ E ≤ |((F l).r ω.2 / (F l).r ω.1.2).im| := by
          rw [← hsine l ω]
          exact hpow.trans (le_of_not_ge hn)
        simp only [hn, hb, ite_false, ite_true, zero_add]
        exact le_rfl
    rw [hp1, sum_add_distrib] at hs
    linarith only [hs]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun l => 1 - (∑ ω : SelfReplicaSample (F l),
      if (ρ l) ^ E ≤ |((F l).r ω.2 / (F l).r ω.1.2).im| then selfReplicaLaw (F l) ω else 0)) atTop (𝓝 1) by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hbad)
    tendsto_const_nhds hlower (Filter.Eventually.of_forall hupper)

end Submission.Obl.br3_selected_profile_affine_block_laws
