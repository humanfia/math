/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/HomogeneousBoundedRecovery.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 63969d82f3d36565a66183fc0aecc938afa19460.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/HomogeneousBoundedRecovery.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousRecovery
import Submission.Lib.BR3DepthProfiles.PrecisionDiagonal

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Lib.BR3Homogenization.ProfileSelection
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical

/-- Uniform bounded recovery of the joint child observations preserves
the full homogeneous exponent over their common parent. -/
theorem homogeneous_same_parent_of_bounded_recovery {Ω P X Y : ℕ → Type*}
    [∀ l, Fintype (Ω l)] [∀ l, Fintype (P l)] [∀ l, Fintype (X l)] [∀ l, Fintype (Y l)]
    (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε1 : ∀ l, ε l < 1)
    (hlim : Tendsto ε atTop (𝓝 0))
    (p : ∀ l, Ω l → ℝ) (hp : ∀ l ω, 0 ≤ p l ω) (hp1 : ∀ l, ∑ ω, p l ω = 1)
    (parent : ∀ l, Ω l → P l) (x : ∀ l, Ω l → X l) (y : ∀ l, Ω l → Y l)
    {a C : ℝ} (H : Homogeneous ε p parent y a)
    (hC : ∀ᶠ l in atTop,
      Obs.condEnt (p l) (fun ω => (parent l ω, x l ω)) (fun ω => (parent l ω, y l ω)) +
        Obs.condEnt (p l) (fun ω => (parent l ω, y l ω)) (fun ω => (parent l ω, x l ω)) ≤ C) :
    Homogeneous ε p parent x a := by
  apply homogeneous_of_recovery_limit ε p parent x parent y hp hp1 hε hε1 H
  have hell (l : ℕ) : 0 < Real.log (1 / ε l) := Real.log_pos ((one_lt_div (hε l)).mpr (hε1 l))
  have hself (l : ℕ) : obsConditional (p l) (parent l) (parent l) = 0 := by
    simpa only [obs_condEnt_canonical] using
      obs_condEnt_of_factor (p l) (parent l) (parent l) (fun _ _ h => h)
  have hjoint : Tendsto (fun l =>
      (Obs.condEnt (p l) (fun ω => (parent l ω, x l ω)) (fun ω => (parent l ω, y l ω)) +
        Obs.condEnt (p l) (fun ω => (parent l ω, y l ω)) (fun ω => (parent l ω, x l ω))) /
          Real.log (1 / ε l)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun l => div_nonneg
      (add_nonneg (Obs.condEnt_nonneg (hp l) _ _) (Obs.condEnt_nonneg (hp l) _ _)) (hell l).le) ?_
      (show Tendsto (fun l => C / Real.log (1 / ε l)) atTop (𝓝 0) from
        tendsto_const_nhds.div_atTop (Submission.Lib.BR3DepthProfiles.log_precision_tendsto hε hlim))
    filter_upwards [hC] with l hl
    exact div_le_div_of_nonneg_right hl (hell l).le
  simpa only [obs_condEnt_canonical, hself, zero_add, add_zero] using hjoint

end Submission.Obl.br3_selected_profile_affine_block_laws
