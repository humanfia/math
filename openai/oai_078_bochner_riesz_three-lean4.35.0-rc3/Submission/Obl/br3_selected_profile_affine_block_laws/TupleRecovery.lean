/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/TupleRecovery.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.EntropyBridge
import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsCongruence

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical

variable {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)

/-- Refining the conditioning observation decreases conditional entropy. -/
theorem obs_condEnt_le_of_base_factor {A B C : Type*}
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (X : Ω → A) (coarse : Ω → B) (fine : Ω → C)
    (h : ∀ ω ω', fine ω' = fine ω → coarse ω' = coarse ω) :
    Obs.condEnt p X fine ≤ Obs.condEnt p X coarse := by
  have hh := Obs.condEnt_pair_le hp hp1 X fine coarse
  have heq : Obs.condEnt p X (fun ω => (fine ω, coarse ω)) = Obs.condEnt p X fine := by
    apply Obs.condEnt_congr
    · intro _ _
      rfl
    · intro ω ω'
      simp only [Prod.mk.injEq]
      exact ⟨fun hh => hh.1, fun hh => ⟨hh, h ω ω' hh⟩⟩
  rwa [heq] at hh

/-- A common exact particle in both parent descriptions costs no entropy. -/
theorem obs_condEnt_common_parent_le {A B C : Type*}
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (T : Ω → A) (X : Ω → B) (Y : Ω → C) :
    Obs.condEnt p (fun ω => (T ω, X ω)) (fun ω => (T ω, Y ω)) ≤ Obs.condEnt p X Y := by
  have heq : Obs.ent p (fun ω => ((T ω, X ω), (T ω, Y ω))) =
      Obs.ent p (fun ω => (X ω, (T ω, Y ω))) := by
    apply Obs.ent_congr
    intro ω ω'
    simp only [Prod.mk.injEq]
    tauto
  have hh := Obs.condEnt_pair_le hp hp1 X T Y
  unfold Obs.condEnt at hh ⊢
  rwa [heq]

/-- Recovery costs for two children add, including different parent
observations for the two coordinates. -/
theorem obs_condEnt_pair_recovery_le {A B C D : Type*}
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (X : Ω → A) (Y : Ω → B) (X' : Ω → C) (Y' : Ω → D) :
    Obs.condEnt p (fun ω => (X ω, Y ω)) (fun ω => (X' ω, Y' ω)) ≤
      Obs.condEnt p X X' + Obs.condEnt p Y Y' := by
  let Z := fun ω => (X' ω, Y' ω)
  have hh := Obs.condMutInf_nonneg hp hp1 X Y Z
  have heq : Obs.ent p (fun ω => ((X ω, Y ω), Z ω)) =
      Obs.ent p (fun ω => (X ω, Y ω, Z ω)) := by
    apply Obs.ent_congr
    intro ω ω'
    simp only [Prod.mk.injEq, and_assoc]
  have hX := obs_condEnt_le_of_base_factor p hp hp1 X X' Z
    (fun _ _ h => congrArg Prod.fst h)
  have hY := obs_condEnt_le_of_base_factor p hp hp1 Y Y' Z
    (fun _ _ h => congrArg Prod.snd h)
  unfold Obs.condMutInf at hh
  change Obs.condEnt p (fun ω => (X ω, Y ω)) Z ≤ _
  unfold Obs.condEnt at hX hY ⊢
  rw [heq]
  linarith only [hh, hX, hY]

/-- A finite tuple has at most the sum of its component recovery costs.
The component alphabets may depend on the index. -/
theorem obs_condEnt_tuple_recovery_le (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {k : ℕ} {A B : Fin k → Type*}
    (X : (j : Fin k) → Ω → A j) (Y : (j : Fin k) → Ω → B j) :
    Obs.condEnt p (fun ω j => X j ω) (fun ω j => Y j ω) ≤
      ∑ j, Obs.condEnt p (X j) (Y j) := by
  induction k with
  | zero =>
      have heq : Obs.ent p (fun ω => ((fun j => X j ω), (fun j => Y j ω))) =
          Obs.ent p (fun ω j => Y j ω) := by
        apply Obs.ent_congr
        intro ω ω'
        constructor
        · exact fun h => congrArg Prod.snd h
        · intro _
          exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      simp only [Obs.condEnt, heq, sub_self, Fin.sum_univ_zero, le_refl]
  | succ k ih =>
      have heq : Obs.condEnt p (fun ω j => X j ω) (fun ω j => Y j ω) =
          Obs.condEnt p
            (fun ω => (X 0 ω, fun j : Fin k => X j.succ ω))
            (fun ω => (Y 0 ω, fun j : Fin k => Y j.succ ω)) := by
        apply Obs.condEnt_congr
        · intro ω ω'
          simp only [funext_iff, Prod.mk.injEq, Fin.forall_fin_succ]
        · intro ω ω'
          simp only [funext_iff, Prod.mk.injEq, Fin.forall_fin_succ]
      rw [heq, Fin.sum_univ_succ]
      exact (obs_condEnt_pair_recovery_le p hp hp1 _ _ _ _).trans
        (add_le_add le_rfl (ih (fun j => X j.succ) (fun j => Y j.succ)))

end Submission.Obl.br3_selected_profile_affine_block_laws
