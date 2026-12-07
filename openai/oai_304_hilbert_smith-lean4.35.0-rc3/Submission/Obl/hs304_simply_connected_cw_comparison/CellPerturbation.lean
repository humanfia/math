import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith

noncomputable section

open Metric Set Topology

namespace Submission.Obl.hs304_simply_connected_cw_comparison

def cubeClamp (m : ℕ) : C((Fin m → ℝ), closedBall (0 : Fin m → ℝ) 1) where
  toFun v := ⟨fun i ↦ (projIcc (-1 : ℝ) 1 (by norm_num) (v i) : ℝ), by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    exact (projIcc (-1 : ℝ) 1 (by norm_num) (v i)).property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact continuous_subtype_val.comp
      ((continuous_projIcc (a := (-1 : ℝ)) (b := 1) (h := by norm_num)).comp (continuous_apply i))

theorem cubeClamp_fixed (m : ℕ) (v : closedBall (0 : Fin m → ℝ) 1) :
    cubeClamp m v.val = v := by
  apply Subtype.ext
  funext i
  have hv : v.val i ∈ Icc (-1 : ℝ) 1 := by
    change -1 ≤ v.val i ∧ v.val i ≤ 1
    rw [← abs_le, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm v.val i).trans (mem_closedBall_zero_iff.mp v.property)
  change (projIcc (-1 : ℝ) 1 (by norm_num) (v.val i) : ℝ) = v.val i
  exact congrArg Subtype.val (projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) hv)

namespace CellPerturbation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def perturb (b : ℝ) (a h : F) : F := a + b • (h - a)

theorem perturb_zero (a h : F) : perturb 0 a h = a := by simp [perturb]

theorem perturb_one (a h : F) : perturb 1 a h = h := by simp [perturb]

theorem norm_perturb_sub_le {b : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) (a h : F) :
    ‖perturb b a h - a‖ ≤ ‖h - a‖ := by
  rw [perturb, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb₀]
  exact mul_le_of_le_one_left (norm_nonneg _) hb₁

theorem norm_perturb_le {b : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) (a h : F) :
    ‖perturb b a h‖ ≤ ‖a‖ + ‖h - a‖ := by
  calc
    ‖perturb b a h‖ ≤ ‖perturb b a h - a‖ + ‖a‖ := norm_le_norm_sub_add _ _
    _ ≤ ‖h - a‖ + ‖a‖ := add_le_add (norm_perturb_sub_le hb₀ hb₁ a h) le_rfl
    _ = ‖a‖ + ‖h - a‖ := add_comm _ _

theorem perturb_ne_zero {b : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) {a h : F}
    (hh : h ≠ 0) (hsmall : b ≠ 1 → ‖h - a‖ < ‖a‖) : perturb b a h ≠ 0 := by
  by_cases hb : b = 1
  · simpa only [hb, perturb_one] using hh
  · intro hz
    have hle := norm_perturb_sub_le hb₀ hb₁ a h
    rw [hz, zero_sub, norm_neg] at hle
    exact (not_le_of_gt (hsmall hb)) hle

end CellPerturbation

end Submission.Obl.hs304_simply_connected_cw_comparison
