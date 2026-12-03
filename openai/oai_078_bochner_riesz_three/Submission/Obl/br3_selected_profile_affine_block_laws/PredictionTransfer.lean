/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/PredictionTransfer.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit5b45db2.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/PredictionTransfer.lean. Written in this workspace by x0559.
Original attributions retained below; relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.SupportPartitions

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Filter Topology
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- A statistic of the later label that is predictable from the earlier
label is predictable from their common base, up to their actual residual
conditional information. This does not assert independence. -/
theorem obs_condEnt_processed_le_information_error {Ω X Y Z D : Type*}
    [Fintype Ω] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq D]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (x : Ω → X) (y : Ω → Y) (z : Ω → Z) (f : Y → D) :
    Obs.condEnt p (fun ω => f (y ω)) z ≤ Obs.condMutInf p x y z +
      Obs.condEnt p (fun ω => f (y ω)) x := by
  let d := fun ω => f (y ω)
  have hproc := obs_condMutInf_comp_right_le hp hp1 x y z f
  have hcond := (Obs.condEnt_sub_condEnt_pair_mem hp hp1 d x z).1
  have hbalance : Obs.condEnt p d z - Obs.condEnt p d (fun ω => (x ω, z ω)) =
      Obs.condMutInf p x d z := by
    unfold Obs.condEnt Obs.condMutInf
    have heq : Obs.ent p (fun ω => (d ω, x ω, z ω)) =
        Obs.ent p (fun ω => (x ω, d ω, z ω)) := by
      apply Obs.ent_congr
      intro ω ω'
      simp only [Prod.mk.injEq]
      tauto
    rw [heq]
    ring
  linarith only [hproc, hcond, hbalance]

/-- Vanishing recovery error and residual dependence give vanishing
entropy rate under the original common base. -/
theorem obs_condEnt_processed_tendsto_zero
    {Ω X Y Z D : ℕ → Type*} [∀ n, Fintype (Ω n)]
    [∀ n, DecidableEq (X n)] [∀ n, DecidableEq (Y n)]
    [∀ n, DecidableEq (Z n)] [∀ n, DecidableEq (D n)]
    (p : ∀ n, Ω n → ℝ) (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (x : ∀ n, Ω n → X n) (y : ∀ n, Ω n → Y n) (z : ∀ n, Ω n → Z n)
    (f : ∀ n, Y n → D n) (ell : ℕ → ℝ) (hell : ∀ n, 0 < ell n)
    (hdep : Tendsto (fun n => Obs.condMutInf (p n) (x n) (y n) (z n) / ell n) atTop (𝓝 0))
    (hrec : Tendsto (fun n => Obs.condEnt (p n) (fun ω => f n (y n ω)) (x n) / ell n)
      atTop (𝓝 0)) :
    Tendsto (fun n => Obs.condEnt (p n) (fun ω => f n (y n ω)) (z n) / ell n)
      atTop (𝓝 0) := by
  apply squeeze_zero
    (fun n => div_nonneg (Obs.condEnt_nonneg (hp n) _ _) (hell n).le)
    (fun n => ?_) (by simpa only [add_zero] using hdep.add hrec)
  have hh := div_le_div_of_nonneg_right
    (obs_condEnt_processed_le_information_error (p n) (hp n) (hp1 n) (x n) (y n) (z n) (f n))
    (hell n).le
  simpa only [add_div] using hh

end Submission.Obl.br3_selected_profile_affine_block_laws
