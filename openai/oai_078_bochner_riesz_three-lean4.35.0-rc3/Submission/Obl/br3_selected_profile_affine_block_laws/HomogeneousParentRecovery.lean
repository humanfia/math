/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/HomogeneousParentRecovery.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit e0a9c6f12163d1c35162abf2c26c803b00451cc8.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/HomogeneousParentRecovery.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousRecovery
import Submission.Obl.br3_selected_profile_affine_block_laws.TupleRecovery

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Lib.BR3Homogenization.ProfileSelection
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical

/-- A child recorded in both observations does not increase recovery
cost between their parents. -/
theorem obs_condEnt_common_child_recovery_le {Ω A B C : Type*}
    [Fintype Ω] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (X : Ω → A) (X' : Ω → B) (Y : Ω → C) :
    Obs.condEnt p (fun ω => (X ω, Y ω)) (fun ω => (X' ω, Y ω)) ≤ Obs.condEnt p X X' := by
  have heq : Obs.condEnt p (fun ω => (X ω, Y ω)) (fun ω => (X' ω, Y ω)) =
      Obs.condEnt p (fun ω => (Y ω, X ω)) (fun ω => (Y ω, X' ω)) := by
    apply Obs.condEnt_congr
    · intro ω ω'
      simp only [Prod.mk.injEq, and_comm]
    · intro ω ω'
      simp only [Prod.mk.injEq, and_comm]
  rw [heq]
  exact obs_condEnt_common_parent_le p hp hp1 Y X X'

/-- A change of parent with zero normalized two-way recovery preserves
the same homogeneous child exponent and all its sampled-surprise tails. -/
theorem homogeneous_change_parent_of_recovery {Ω A B C : ℕ → Type*}
    [∀ n, Fintype (Ω n)] [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (C n)]
    (e : ℕ → ℝ) (p : ∀ n, Ω n → ℝ)
    (X : ∀ n, Ω n → A n) (X' : ∀ n, Ω n → B n) (Y : ∀ n, Ω n → C n)
    (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (he : ∀ n, 0 < e n) (he1 : ∀ n, e n < 1) {a : ℝ}
    (H : Homogeneous e p X' Y a)
    (hparent : Tendsto (fun n => (Obs.condEnt (p n) (X n) (X' n) +
      Obs.condEnt (p n) (X' n) (X n)) / Real.log (1 / e n)) atTop (𝓝 0)) :
    Homogeneous e p X Y a := by
  apply homogeneous_of_recovery_limit e p X Y X' Y hp hp1 he he1 H
  have hell (n : ℕ) : 0 < Real.log (1 / e n) := Real.log_pos ((one_lt_div (he n)).mpr (he1 n))
  apply squeeze_zero
    (fun n => div_nonneg (add_nonneg
      (add_nonneg (Obs.condEnt_nonneg (hp n) _ _) (Obs.condEnt_nonneg (hp n) _ _))
      (add_nonneg (Obs.condEnt_nonneg (hp n) _ _) (Obs.condEnt_nonneg (hp n) _ _))) (hell n).le)
    (fun n => ?_)
    (show Tendsto (fun n => 2 * ((Obs.condEnt (p n) (X n) (X' n) +
      Obs.condEnt (p n) (X' n) (X n)) / Real.log (1 / e n))) atTop (𝓝 0) by
      simpa only [mul_zero] using hparent.const_mul 2)
  have h1 := obs_condEnt_common_child_recovery_le (p n) (hp n) (hp1 n) (X n) (X' n) (Y n)
  have h2 := obs_condEnt_common_child_recovery_le (p n) (hp n) (hp1 n) (X' n) (X n) (Y n)
  have hh := div_le_div_of_nonneg_right
    (show Obs.condEnt (p n) (fun ω => (X n ω, Y n ω)) (fun ω => (X' n ω, Y n ω)) +
      Obs.condEnt (p n) (fun ω => (X' n ω, Y n ω)) (fun ω => (X n ω, Y n ω)) +
      (Obs.condEnt (p n) (X n) (X' n) + Obs.condEnt (p n) (X' n) (X n)) ≤
      2 * (Obs.condEnt (p n) (X n) (X' n) + Obs.condEnt (p n) (X' n) (X n)) by
        linarith only [h1, h2]) (hell n).le
  simpa only [mul_div_assoc] using hh

end Submission.Obl.br3_selected_profile_affine_block_laws
