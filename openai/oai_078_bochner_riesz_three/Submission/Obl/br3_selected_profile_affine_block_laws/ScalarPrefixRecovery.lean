/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/ScalarPrefixRecovery.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ScalarPrefixRecovery.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ScalarPrefixCapacity

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical

/-- The exact scalar tree recovers coarser prefixes without cost, and
arbitrary depth changes cost only their positive depth increment. -/
theorem scalar_prefix_recovery_cost {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (f : Ω → ℝ) {ρ a b : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    Obs.condEnt p (fun ω => scalarDepthBin ρ b (f ω)) (fun ω => scalarDepthBin ρ a (f ω)) ≤
      max 0 (b - a) * Real.log (1 / ρ) + Real.log 2 := by
  by_cases hab : a ≤ b
  · simpa only [max_eq_right (sub_nonneg.mpr hab)] using
      scalar_prefix_refinement_cost p hp hp1 f hρ hρ1 hab
  · have hba : b ≤ a := (lt_of_not_ge hab).le
    have he : Obs.ent p (fun ω => (scalarDepthBin ρ b (f ω), scalarDepthBin ρ a (f ω))) =
        Obs.ent p (fun ω => scalarDepthBin ρ a (f ω)) := by
      apply Obs.ent_congr
      intro ω ω'
      simp only [Prod.mk.injEq]
      exact ⟨And.right, fun h => ⟨scalarDepthBin_nesting hρ hρ1 hba h, h⟩⟩
    unfold Obs.condEnt
    rw [he, sub_self, max_eq_left (sub_nonpos.mpr hba), zero_mul, zero_add]
    exact Real.log_nonneg (by norm_num)

/-- Retaining the same exact particle in both observations costs no
additional entropy when the scalar clock changes. -/
theorem scalar_prefix_pair_recovery_cost {Ω J : Type*} [Fintype Ω] [DecidableEq J]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (particle : Ω → J) (f : Ω → ℝ) {ρ a b : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    Obs.condEnt p (fun ω => (particle ω, scalarDepthBin ρ b (f ω)))
      (fun ω => (particle ω, scalarDepthBin ρ a (f ω))) ≤
      max 0 (b - a) * Real.log (1 / ρ) + Real.log 2 := by
  have he : Obs.condEnt p (fun ω => (particle ω, scalarDepthBin ρ b (f ω)))
      (fun ω => (particle ω, scalarDepthBin ρ a (f ω))) =
      Obs.condEnt p (fun ω => scalarDepthBin ρ b (f ω))
        (fun ω => (particle ω, scalarDepthBin ρ a (f ω))) := by
    unfold Obs.condEnt
    congr 1
    apply Obs.ent_congr
    intro ω ω'
    simp only [Prod.mk.injEq]
    tauto
  rw [he]
  exact (Obs.condEnt_pair_le hp hp1 _ particle _).trans
    (scalar_prefix_recovery_cost p hp hp1 f hρ hρ1)

/-- Two clocks approaching the same real depth recover one another on
every probability law, including with a common exact particle parent. -/
theorem scalar_prefix_pair_recovery_tendsto_zero
    {Ω J : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, DecidableEq (J n)]
    (p : ∀ n, Ω n → ℝ) (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (particle : ∀ n, Ω n → J n) (f : ∀ n, Ω n → ℝ) (ρ a b : ℕ → ℝ)
    (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n < 1) (hρlim : Tendsto ρ atTop (𝓝 0))
    {A : ℝ} (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 A)) :
    Tendsto (fun n => Obs.condEnt (p n)
      (fun ω => (particle n ω, scalarDepthBin (ρ n) (b n) (f n ω)))
      (fun ω => (particle n ω, scalarDepthBin (ρ n) (a n) (f n ω))) /
        Real.log (1 / ρ n)) atTop (𝓝 0) := by
  have hell (n : ℕ) : 0 < Real.log (1 / ρ n) := Real.log_pos ((one_lt_div (hρ n)).mpr (hρ1 n))
  have hcost : Tendsto (fun n => max 0 (b n - a n) + Real.log 2 / Real.log (1 / ρ n))
      atTop (𝓝 0) := by
    simpa only [sub_self, max_self, add_zero] using
      ((tendsto_const_nhds (x := (0 : ℝ))).max (hb.sub ha)).add
        ((tendsto_const_nhds (x := Real.log 2)).div_atTop
          (Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hρlim))
  apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg
    (Obs.condEnt_nonneg (hp n) _ _) (hell n).le) ?_ hcost
  apply Eventually.of_forall
  intro n
  have hh := div_le_div_of_nonneg_right
    (scalar_prefix_pair_recovery_cost (p n) (hp n) (hp1 n) (particle n) (f n) (hρ n) (hρ1 n).le
      (a := a n) (b := b n)) (hell n).le
  simpa only [add_div, mul_div_cancel_right₀ _ (hell n).ne'] using hh

end Submission.Obl.br3_selected_profile_affine_block_laws
