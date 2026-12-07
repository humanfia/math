/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/ScalarPrefixAsymptotics.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 4f318fa8331db569ae5f96df32cb75d5695cb7c0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ScalarPrefixAsymptotics.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ScalarPrefixRecovery

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- A scalar prefix whose limiting depth is no finer than the predicting
prefix has zero normalized recovery cost on every current law. -/
theorem scalar_prefix_recovery_tendsto_zero_of_le_limit
    {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    (p : ∀ n, Ω n → ℝ) (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (f : ∀ n, Ω n → ℝ) (ρ a b : ℕ → ℝ)
    (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n < 1) (hρlim : Tendsto ρ atTop (𝓝 0))
    {A B : ℝ} (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B)) (hBA : B ≤ A) :
    Tendsto (fun n => Obs.condEnt (p n)
      (fun ω => scalarDepthBin (ρ n) (b n) (f n ω))
      (fun ω => scalarDepthBin (ρ n) (a n) (f n ω)) /
        Real.log (1 / ρ n)) atTop (𝓝 0) := by
  have hell (n : ℕ) : 0 < Real.log (1 / ρ n) := Real.log_pos ((one_lt_div (hρ n)).mpr (hρ1 n))
  have hcost : Tendsto (fun n => max 0 (b n - a n) + Real.log 2 / Real.log (1 / ρ n))
      atTop (𝓝 0) := by
    have hh := ((tendsto_const_nhds (x := (0 : ℝ))).max (hb.sub ha)).add
      ((tendsto_const_nhds (x := Real.log 2)).div_atTop
        (Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hρlim))
    simpa only [max_eq_left (sub_nonpos.mpr hBA), add_zero] using hh
  apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg
    (Obs.condEnt_nonneg (hp n) _ _) (hell n).le) ?_ hcost
  apply Eventually.of_forall
  intro n
  have hh := div_le_div_of_nonneg_right
    (scalar_prefix_recovery_cost (p n) (hp n) (hp1 n) (f n) (hρ n) (hρ1 n).le
      (a := a n) (b := b n)) (hell n).le
  simpa only [add_div, mul_div_cancel_right₀ _ (hell n).ne'] using hh

end Submission.Obl.br3_selected_profile_affine_block_laws
