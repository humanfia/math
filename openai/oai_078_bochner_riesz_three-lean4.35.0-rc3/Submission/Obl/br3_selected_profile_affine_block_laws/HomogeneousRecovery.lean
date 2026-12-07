/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/HomogeneousRecovery.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousApproximation
import Submission.Obl.br3_selected_profile_affine_block_laws.ObsCanonical

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Lib.BR3Homogenization.FiniteObservations
open Submission.Lib.BR3Homogenization.ProfileSelection
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical

theorem homogeneous_of_surprise_difference
    {Ω A B C D : ℕ → Type*}
    [∀ n, Fintype (Ω n)] [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]
    [∀ n, Fintype (C n)] [∀ n, Fintype (D n)]
    (e : ℕ → ℝ) (p : ∀ n, Ω n → ℝ)
    (X : ∀ n, Ω n → A n) (Y : ∀ n, Ω n → B n)
    (X' : ∀ n, Ω n → C n) (Y' : ∀ n, Ω n → D n)
    (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (he : ∀ n, 0 < e n) (he1 : ∀ n, e n < 1) {a : ℝ}
    (H : Homogeneous e p X' Y' a)
    (hclose : Tendsto (fun n => ∑ ω, p n ω *
      |surprise (e n) (p n) (X n) (Y n) ω - surprise (e n) (p n) (X' n) (Y' n) ω|)
      atTop (𝓝 0)) : Homogeneous e p X Y a := by
  apply (homogeneous_iff_l1 e p X Y hp hp1 he he1 a).mpr
  have hL1 := (homogeneous_iff_l1 e p X' Y' hp hp1 he he1 a).mp H
  apply squeeze_zero
    (fun n => sum_nonneg fun ω _ => mul_nonneg (hp n ω) (abs_nonneg _))
    (fun n => ?_)
    (by simpa only [add_zero] using hclose.add hL1)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro ω _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hp n ω)
  simpa only [sub_add_sub_cancel] using
    abs_add_le (surprise (e n) (p n) (X n) (Y n) ω - surprise (e n) (p n) (X' n) (Y' n) ω)
      (surprise (e n) (p n) (X' n) (Y' n) ω - a)

/-- Zero normalized two-way recovery preserves the SAME entropy and
sampled-surprise exponent, including changes to the parent partition. -/
theorem homogeneous_of_recovery_limit
    {Ω A B C D : ℕ → Type*}
    [∀ n, Fintype (Ω n)] [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]
    [∀ n, Fintype (C n)] [∀ n, Fintype (D n)]
    (e : ℕ → ℝ) (p : ∀ n, Ω n → ℝ)
    (X : ∀ n, Ω n → A n) (Y : ∀ n, Ω n → B n)
    (X' : ∀ n, Ω n → C n) (Y' : ∀ n, Ω n → D n)
    (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (he : ∀ n, 0 < e n) (he1 : ∀ n, e n < 1) {a : ℝ}
    (H : Homogeneous e p X' Y' a)
    (hrec : Tendsto (fun n =>
      (Obs.condEnt (p n) (fun ω => (X n ω, Y n ω)) (fun ω => (X' n ω, Y' n ω)) +
        Obs.condEnt (p n) (fun ω => (X' n ω, Y' n ω)) (fun ω => (X n ω, Y n ω)) +
        (Obs.condEnt (p n) (X n) (X' n) + Obs.condEnt (p n) (X' n) (X n))) /
          Real.log (1 / e n)) atTop (𝓝 0)) : Homogeneous e p X Y a := by
  apply homogeneous_of_surprise_difference e p X Y X' Y' hp hp1 he he1 H
  exact squeeze_zero
    (fun n => sum_nonneg fun ω _ => mul_nonneg (hp n ω) (abs_nonneg _))
    (fun n => normalized_surprise_mean_difference_le (p n) (hp n) _ _ _ _
      (Real.log_pos ((one_lt_div (he n)).mpr (he1 n)))) hrec

theorem obs_condEnt_of_factor {Ω A B : Type*} [Fintype Ω]
    [DecidableEq A] [DecidableEq B] (p : Ω → ℝ) (X : Ω → A) (Y : Ω → B)
    (h : ∀ ω ω', Y ω' = Y ω → X ω' = X ω) : Obs.condEnt p X Y = 0 := by
  unfold Obs.condEnt
  have hh : Obs.ent p (fun ω => (X ω, Y ω)) = Obs.ent p Y := by
    apply Obs.ent_congr
    intro ω ω'
    simp only [Prod.mk.injEq]
    exact ⟨fun hh => hh.2, fun hh => ⟨h ω ω' hh, hh⟩⟩
  rw [hh, sub_self]

/-- A bounded extra child can be dropped at vanishing logarithmic
cost. This is used to combine physical and scalar tests in ONE initial
selector without changing the subsequently fixed profile values. -/
theorem homogeneous_forget_extra_child {Ω A B C : ℕ → Type*}
    [∀ n, Fintype (Ω n)] [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]
    [∀ n, Fintype (C n)]
    (e : ℕ → ℝ) (p : ∀ n, Ω n → ℝ)
    (X : ∀ n, Ω n → A n) (Y : ∀ n, Ω n → B n) (Z : ∀ n, Ω n → C n)
    (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (he : ∀ n, 0 < e n) (he1 : ∀ n, e n < 1) {a : ℝ}
    (H : Homogeneous e p X (fun n ω => (Y n ω, Z n ω)) a)
    (hZ : Tendsto (fun n => Obs.ent (p n) (Z n) / Real.log (1 / e n)) atTop (𝓝 0)) :
    Homogeneous e p X Y a := by
  apply homogeneous_of_recovery_limit e p X Y X (fun n ω => (Y n ω, Z n ω)) hp hp1 he he1 H
  have hz (n : ℕ) : Obs.condEnt (p n) (X n) (X n) = 0 :=
    obs_condEnt_of_factor _ _ _ (fun _ _ h => h)
  have hforward (n : ℕ) : Obs.condEnt (p n) (fun ω => (X n ω, Y n ω))
      (fun ω => (X n ω, (Y n ω, Z n ω))) = 0 :=
    obs_condEnt_of_factor (p n) (fun ω => (X n ω, Y n ω))
      (fun ω => (X n ω, (Y n ω, Z n ω)))
      (fun _ _ h => Prod.ext (congrArg (fun z : A n × (B n × C n) => z.1) h)
        (congrArg (fun z : A n × (B n × C n) => z.2.1) h))
  have hreverse (n : ℕ) : Obs.condEnt (p n) (fun ω => (X n ω, (Y n ω, Z n ω)))
      (fun ω => (X n ω, Y n ω)) ≤ Obs.ent (p n) (Z n) := by
    have hh := Obs.condEnt_le_ent (hp n) (hp1 n) (Z n) (fun ω => (X n ω, Y n ω))
    have heq : Obs.ent (p n) (fun ω => ((X n ω, (Y n ω, Z n ω)), (X n ω, Y n ω))) =
        Obs.ent (p n) (fun ω => (Z n ω, (X n ω, Y n ω))) := by
      apply Obs.ent_congr
      intro ω ω'
      simp only [Prod.mk.injEq]
      tauto
    unfold Obs.condEnt at hh ⊢
    rwa [heq]
  have hn (n : ℕ) := Obs.condEnt_nonneg (hp n)
    (fun ω => (X n ω, (Y n ω, Z n ω))) (fun ω => (X n ω, Y n ω))
  simp only [obs_condEnt_canonical] at hz hforward hreverse hn ⊢
  simp only [hz, hforward, zero_add, add_zero]
  exact squeeze_zero (fun n => div_nonneg (hn n)
      (Real.log_pos ((one_lt_div (he n)).mpr (he1 n))).le)
    (fun n => div_le_div_of_nonneg_right (hreverse n)
      (Real.log_pos ((one_lt_div (he n)).mpr (he1 n))).le) hZ

end Submission.Obl.br3_selected_profile_affine_block_laws
