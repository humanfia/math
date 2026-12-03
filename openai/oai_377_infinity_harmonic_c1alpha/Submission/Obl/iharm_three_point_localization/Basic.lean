import Mathlib

open Filter Metric Set
open scoped Topology

noncomputable section

namespace Submission.Obl.iharm_three_point_localization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def radius (v : Fin 3 → E) : ℝ := ‖v 0 - v 1‖

def center (v : Fin 3 → E) : E := (1 / 2 : ℝ) • (v 0 + v 1)

def displacement (v : Fin 3 → E) : E := v 2 - center v

noncomputable def profile (r : ℝ) : ℝ := r - r * Real.sqrt r / 8

noncomputable def penalty (B : E → ℝ) (v : Fin 3 → E) : ℝ :=
  B (center v) * profile (radius v) + ‖displacement v‖ ^ 2 / radius v ^ 2

noncomputable def objective (w B : E → ℝ) (v : Fin 3 → E) : ℝ :=
  w (v 0) + w (v 1) - 2 * w (v 2) - penalty B v

def tripleBall : Set (Fin 3 → E) := {v | ∀ j, ‖v j‖ ≤ 3 / 4}

lemma continuous_radius : Continuous (radius (E := E)) := by
  unfold radius
  fun_prop

lemma continuous_center : Continuous (center (E := E)) := by
  unfold center
  fun_prop

lemma continuous_displacement : Continuous (displacement (E := E)) := by
  exact (continuous_apply 2).sub continuous_center

lemma continuous_profile : Continuous profile := by
  unfold profile
  fun_prop

lemma profile_bounds {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 2) :
    r / 2 ≤ profile r ∧ profile r ≤ r := by
  have hs : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
  have hs' : Real.sqrt r ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
  unfold profile
  constructor <;> nlinarith [mul_nonneg hr hs, mul_le_mul_of_nonneg_left hs' hr]

lemma radius_nonneg (v : Fin 3 → E) : 0 ≤ radius v := norm_nonneg _

lemma radius_le_of_mem {v : Fin 3 → E} (hv : v ∈ tripleBall) : radius v ≤ 3 / 2 := by
  exact (norm_sub_le _ _).trans (by have h0 := hv 0; have h1 := hv 1; linarith)

lemma norm_center_le {v : Fin 3 → E} (hv : v ∈ tripleBall) : ‖center v‖ ≤ 3 / 4 := by
  unfold center
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h := norm_add_le (v 0) (v 1)
  have h0 := hv 0
  have h1 := hv 1
  nlinarith

lemma sub_center_eq (v : Fin 3 → E) : v 0 - center v = (1 / 2 : ℝ) • (v 0 - v 1) := by
  unfold center
  module

lemma sub_center_eq' (v : Fin 3 → E) : v 1 - center v = -(1 / 2 : ℝ) • (v 0 - v 1) := by
  unfold center
  module

lemma norm_sub_center (v : Fin 3 → E) : ‖v 0 - center v‖ = radius v / 2 := by
  rw [sub_center_eq, norm_smul]
  simp [radius, Real.norm_eq_abs]
  ring

lemma norm_sub_center' (v : Fin 3 → E) : ‖v 1 - center v‖ = radius v / 2 := by
  rw [sub_center_eq', norm_smul]
  simp [radius, Real.norm_eq_abs]
  ring

lemma norm_endpoint_le (v : Fin 3 → E) :
    ‖v 0‖ ≤ ‖center v‖ + radius v / 2 ∧ ‖v 1‖ ≤ ‖center v‖ + radius v / 2 := by
  constructor
  · calc
      ‖v 0‖ = ‖center v + (v 0 - center v)‖ := by congr 1; abel
      _ ≤ ‖center v‖ + ‖v 0 - center v‖ := norm_add_le _ _
      _ = _ := by rw [norm_sub_center]
  · calc
      ‖v 1‖ = ‖center v + (v 1 - center v)‖ := by congr 1; abel
      _ ≤ ‖center v‖ + ‖v 1 - center v‖ := norm_add_le _ _
      _ = _ := by rw [norm_sub_center']

lemma norm_third_le (v : Fin 3 → E) : ‖v 2‖ ≤ ‖center v‖ + ‖displacement v‖ := by
  calc
    ‖v 2‖ = ‖center v + displacement v‖ := by congr 1; simp [displacement]
    _ ≤ _ := norm_add_le _ _

lemma penalty_nonneg {B : E → ℝ} {v : Fin 3 → E} (hv : v ∈ tripleBall)
    (hB : 0 ≤ B (center v)) : 0 ≤ penalty B v := by
  have hf := (profile_bounds (radius_nonneg v) (by have h := radius_le_of_mem hv; linarith)).1
  exact add_nonneg (mul_nonneg hB (by linarith [radius_nonneg v])) (div_nonneg (sq_nonneg _) (sq_nonneg _))

lemma exists_localizer [HasContDiffBump E] (δ Bout : ℝ) (h : δ / 2 ≤ Bout) :
    ∃ B : E → ℝ, ContDiff ℝ 2 B ∧ (∀ x, δ / 2 ≤ B x) ∧
      (∀ x, ‖x‖ ≤ 1 / 4 → B x = δ / 2) ∧
      (∀ x, 1 / 2 ≤ ‖x‖ → B x = Bout) := by
  let β : ContDiffBump (0 : E) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨fun x => Bout - (Bout - δ / 2) * β x, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.sub (contDiff_const.mul β.contDiff)
  · intro x
    have hβ : β x ≤ 1 := β.le_one
    nlinarith
  · intro x hx
    have hβ : β x = 1 := β.one_of_mem_closedBall (by simpa [β, mem_closedBall, dist_zero_right] using hx)
    change Bout - (Bout - δ / 2) * β x = δ / 2
    rw [hβ]
    ring
  · intro x hx
    have hβ : β x = 0 := β.zero_of_le_dist (by simpa [β, dist_zero_right] using hx)
    simp [hβ]

lemma bounded_localizer_derivatives [ProperSpace E] {B : E → ℝ} (hB : ContDiff ℝ 2 B) :
    ∃ K₁ K₂ : ℝ, (∀ x, ‖x‖ ≤ 1 → ‖fderiv ℝ B x‖ ≤ K₁) ∧
      (∀ x, ‖x‖ ≤ 1 → ‖fderiv ℝ (fderiv ℝ B) x‖ ≤ K₂) := by
  obtain ⟨K₁, h₁⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    (hB.continuous_fderiv (by norm_num)).continuousOn
  have hB' : ContDiff ℝ 1 (fderiv ℝ B) := hB.fderiv_right (by norm_num)
  obtain ⟨K₂, h₂⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    (hB'.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨K₁, K₂, fun x hx => h₁ x ?_, fun x hx => h₂ x ?_⟩ <;>
    simpa [mem_closedBall, dist_zero_right] using hx

end Submission.Obl.iharm_three_point_localization
