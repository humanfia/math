/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshMenus.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MeshMenus.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MeshStep
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshInitial

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport Submission.Lib.BR3RateModel

noncomputable def meshShapeCount (L η : ℝ) : ℝ :=
  (Fintype.card (Fin (⌊L / η⌋₊ + 1) × Fin (⌊L / η⌋₊ + 1)) : ℝ)

theorem one_le_meshShapeCount (L η : ℝ) : 1 ≤ meshShapeCount L η := by
  simp only [meshShapeCount, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  have hn : (0 : ℝ) ≤ (⌊L / η⌋₊ : ℝ) := Nat.cast_nonneg _
  nlinarith only [hn]

theorem meshShapeCount_mono {L K η : ℝ} (hη : 0 < η) (hLK : L ≤ K) :
    meshShapeCount L η ≤ meshShapeCount K η := by
  have hn := Nat.add_le_add_right (Nat.floor_mono
    (div_le_div_of_nonneg_right hLK hη.le)) 1
  dsimp only [meshShapeCount]
  simp only [Fintype.card_prod, Fintype.card_fin]
  exact_mod_cast Nat.mul_le_mul hn hn

/-- A finite menu of actual prefixes, ending at the original terminal
clock. All durations and positive gaps have a common lower bound fixed
before the precision and all finite geometric systems. -/
structure ClockMenu (ρ τ : ℝ) (k : ℕ) where
  stage : Fin (k + 1) → Option ℕ
  terminal : stage (Fin.last k) = none
  sorted : ∀ i j, i < j → StageLT (stage i) (stage j)
  duration : ∀ i, τ ≤ stageDuration ρ (stage i) ∧ stageDuration ρ (stage i) ≤ 1
  gap : ∀ i j, i < j → τ ≤ stageDuration ρ (stage j) - stageDuration ρ (stage i)

namespace ClockMenu

variable {ρ τ : ℝ} {k : ℕ}

def tail (menu : ClockMenu ρ τ (k + 1)) : ClockMenu ρ τ k where
  stage := fun i => menu.stage i.succ
  terminal := menu.terminal
  sorted := fun i j hij => menu.sorted i.succ j.succ (Nat.succ_lt_succ hij)
  duration := fun i => menu.duration i.succ
  gap := fun i j hij => menu.gap i.succ j.succ (Nat.succ_lt_succ hij)

theorem first_some (menu : ClockMenu ρ τ (k + 1)) : ∃ N, menu.stage 0 = some N := by
  have hh := menu.sorted 0 (Fin.last (k + 1)) (Nat.succ_pos k)
  rw [menu.terminal] at hh
  cases h : menu.stage 0 with
  | none => rw [h] at hh; exact False.elim hh
  | some N => exact ⟨N, rfl⟩

theorem zero_stages (menu : ClockMenu ρ τ 0) :
    menu.stage = fun _ : Fin 1 => (none : Option ℕ) := by
  funext i
  have hi : i = Fin.last 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
  rw [hi]
  exact menu.terminal

end ClockMenu

end Submission.Obl.br3_selected_profile_affine_block_laws
