/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ScalarPrefixCapacity.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ScalarPrefixCapacity.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ScalarPrefixes
import Submission.Obl.br3_selected_profile_affine_block_laws.EntropyBridge
import Submission.Lib.BR3DepthProfiles.PrecisionDiagonal

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical

theorem scalar_prefix_refinement_cost {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (f : Ω → ℝ) {ρ a b : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hab : a ≤ b) :
    Obs.condEnt p (fun ω => scalarDepthBin ρ b (f ω)) (fun ω => scalarDepthBin ρ a (f ω)) ≤
      (b - a) * Real.log (1 / ρ) + Real.log 2 := by
  let N := 2 ^ (parameterDepthLevel ρ b - parameterDepthLevel ρ a)
  have hcard (ω : Ω) (_hω : 0 < p ω) :
      (((univ.filter (fun v => 0 < p v ∧ scalarDepthBin ρ a (f v) = scalarDepthBin ρ a (f ω))).image
        (fun v => scalarDepthBin ρ b (f v))).card : ℝ) ≤ (N : ℝ) := by
    have hc : ((univ.filter (fun v => 0 < p v ∧ scalarDepthBin ρ a (f v) = scalarDepthBin ρ a (f ω))).image
        (fun v => scalarDepthBin ρ b (f v))).card ≤ N := by
      apply le_trans (card_le_card ?_)
        (scalarDepthBin_children_card_le univ f hρ hρ1 hab (scalarDepthBin ρ a (f ω)))
      apply image_subset_image
      intro v hv
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.2⟩
    exact_mod_cast hc
  have hh := Obs.condEnt_le_log_of_card hp
    (fun ω => scalarDepthBin ρ b (f ω)) (fun ω => scalarDepthBin ρ a (f ω)) hcard
  rw [hp1, mul_one] at hh
  exact hh.trans (scalarDepthBin_log_capacity hρ hρ1 hab)

theorem scalar_prefix_condEnt_increment {Ω J : Type*} [Fintype Ω] [DecidableEq J]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (f : Ω → ℝ) (base : Ω → J) {ρ a b : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hab : a ≤ b) :
    Obs.condEnt p (fun ω => scalarDepthBin ρ b (f ω)) base -
      Obs.condEnt p (fun ω => scalarDepthBin ρ a (f ω)) base ≤
      (b - a) * Real.log (1 / ρ) + Real.log 2 :=
  (Obs.condEnt_sub_condEnt_le hp hp1 base
    (fun ω => scalarDepthBin ρ a (f ω)) (fun ω => scalarDepthBin ρ b (f ω))).trans
      (scalar_prefix_refinement_cost p hp hp1 f hρ hρ1 hab)

/-- Zero prediction cost at every strict subdepth extends to the full
limiting depth, including varying requested depths on the SAME laws. -/
theorem scalar_prefix_full_depth_of_subdepths
    {Ω J : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, DecidableEq (J n)]
    (p : ∀ n, Ω n → ℝ) (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (f : ∀ n, Ω n → ℝ) (base : ∀ n, Ω n → J n) (ρ d : ℕ → ℝ) {D : ℝ}
    (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n < 1) (hρlim : Tendsto ρ atTop (𝓝 0))
    (hD : 0 < D) (hd : Tendsto d atTop (𝓝 D))
    (hsub : ∀ a : ℝ, 0 ≤ a → a < D →
      Tendsto (fun n => Obs.condEnt (p n) (fun ω => scalarDepthBin (ρ n) a (f n ω)) (base n) /
        Real.log (1 / ρ n)) atTop (𝓝 0)) :
    Tendsto (fun n => Obs.condEnt (p n) (fun ω => scalarDepthBin (ρ n) (d n) (f n ω)) (base n) /
      Real.log (1 / ρ n)) atTop (𝓝 0) := by
  let ell := fun n => Real.log (1 / ρ n)
  have hell (n : ℕ) : 0 < ell n := Real.log_pos ((one_lt_div (hρ n)).mpr (hρ1 n))
  have hcost : Tendsto (fun n => Real.log 2 / ell n) atTop (𝓝 0) :=
    (Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hρlim).const_div_atTop (Real.log 2)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le
      (div_nonneg (Obs.condEnt_nonneg (hp n) _ _) (hell n).le)
  · intro ε hε
    let δ := min (D / 2) (ε / 4)
    have hδ : 0 < δ := lt_min (half_pos hD) (by positivity)
    have hδD : δ ≤ D / 2 := min_le_left _ _
    have hδε : δ ≤ ε / 4 := min_le_right _ _
    let a := D - δ
    have ha : 0 ≤ a := by dsimp only [a]; linarith only [hδD, hD]
    have haD : a < D := by dsimp only [a]; linarith only [hδ]
    have hupperlim : Tendsto (fun n =>
        Obs.condEnt (p n) (fun ω => scalarDepthBin (ρ n) a (f n ω)) (base n) / ell n +
          (d n - a) + Real.log 2 / ell n) atTop (𝓝 δ) := by
      have hh := ((hsub a ha haD).add (hd.sub_const a)).add hcost
      simpa only [a, sub_sub_cancel, zero_add, add_zero] using hh
    have hsmall := hupperlim.eventually (gt_mem_nhds (show δ < ε by linarith only [hδε, hε]))
    have hdeep := hd.eventually (lt_mem_nhds haD)
    filter_upwards [hsmall, hdeep] with n hn hna
    have hh := div_le_div_of_nonneg_right (scalar_prefix_condEnt_increment
      (p n) (hp n) (hp1 n) (f n) (base n) (hρ n) (hρ1 n).le hna.le) (hell n).le
    rw [sub_div, add_div, mul_div_cancel_right₀ _ (hell n).ne'] at hh
    change _ < ε
    linarith only [hh, hn]

end Submission.Obl.br3_selected_profile_affine_block_laws
