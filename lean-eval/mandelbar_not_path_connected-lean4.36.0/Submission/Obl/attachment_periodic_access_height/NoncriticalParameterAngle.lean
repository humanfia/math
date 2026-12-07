import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.EscapingRayCoordinates
import Submission.Obl.attachment_periodic_access_height.RepellingStability

/-!
# Repelling landing excludes nearby critical-angle collisions
-/

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

/-- Every escaping parameter has an external angle in one standard turn.
This only uses the canonical coordinate and does not presume its injectivity. -/
lemma exists_parameter_angle {c : ℂ} (hc : c ∉ Mandelbar) :
    ∃ φ ∈ Ico (0 : ℝ) 1, ppar c = rpt (2 * green c 0) φ := by
  let θ : ℝ := (ppar c).arg / (2 * Real.pi)
  have hθeq : 2 * Real.pi * θ = (ppar c).arg := by
    dsimp [θ]
    field_simp
  have heq : ppar c = rpt (2 * green c 0) θ := by
    rw [rpt, Complex.exp_add]
    have harg : (2 * Real.pi : ℂ) * (θ : ℂ) = ((ppar c).arg : ℂ) := by
      exact_mod_cast hθeq
    rw [harg, ← Complex.ofReal_exp, ← norm_ppar hc]
    exact (Complex.norm_mul_exp_arg_mul_I (ppar c)).symm
  have hθlo : -(1 / 2 : ℝ) < θ := by
    have h := Complex.neg_pi_lt_arg (ppar c)
    rw [← hθeq] at h
    nlinarith [Real.pi_pos]
  have hθhi : θ ≤ (1 / 2 : ℝ) := by
    have h := Complex.arg_le_pi (ppar c)
    rw [← hθeq] at h
    nlinarith [Real.pi_pos]
  by_cases hθ : 0 ≤ θ
  · exact ⟨θ, ⟨hθ, by linarith⟩, heq⟩
  · refine ⟨θ + 1, ⟨by linarith, by linarith⟩, ?_⟩
    rw [rpt_add_one]
    exact heq

lemma rpt_rpow_eq_rayPoint (k : ℤ) (s : ℝ) :
    rpt ((1024 : ℝ) ^ s) ((k : ℝ) / 1023) = rayPoint k s := by
  unfold rpt rayPoint
  congr 1
  push_cast
  ring

lemma rpt_eq_rayPoint_logb (k : ℤ) {u : ℝ} (hu : 0 < u) :
    rpt u ((k : ℝ) / 1023) = rayPoint k (Real.logb 1024 u) := by
  rw [← rpt_rpow_eq_rayPoint, Real.rpow_logb (by norm_num : (0 : ℝ) < 1024)
    (by norm_num : (1024 : ℝ) ≠ 1) hu]

lemma parameterRay_avoided_near_repelling {c₀ p : ℂ} (hc₀ : c₀ ∈ Mandelbar) (k : ℤ)
    (hland : Tendsto (ray (bchart c₀) k) atBot (𝓝 p))
    (hp : (Tantibar c₀)^[10] p = p) (hrep : 1 < ‖deriv ((Tantibar c₀)^[10]) p‖) :
    ∀ᶠ a in 𝓝 c₀, ¬(a ∉ Mandelbar ∧ ∃ s : ℝ, ppar a = rayPoint k s) := by
  apply not_frequently.mp
  intro hacc
  exact not_repelling_of_accumulation hc₀ k hland hp hacc hrep

/-- A repelling landing of the forward angle excludes collision with the
critical diameter for all sufficiently nearby escaping parameters. -/
theorem parameter_angle_noncritical_near_repelling {c₀ p : ℂ}
    (hc₀ : c₀ ∈ Mandelbar) (k : ℤ)
    (hland : Tendsto (ray (bchart c₀) (-2 * k)) atBot (𝓝 p))
    (hp : (Tantibar c₀)^[10] p = p) (hrep : 1 < ‖deriv ((Tantibar c₀)^[10]) p‖) :
    ∀ᶠ a in 𝓝 c₀, a ∉ Mandelbar → ∀ φ : ℝ,
      ppar a = rpt (2 * green a 0) φ →
      ∀ m : ℤ, -2 * ((k : ℝ) / 1023) - φ ≠ m := by
  filter_upwards [parameterRay_avoided_near_repelling hc₀ (-2 * k) hland hp hrep]
    with a ha haM φ hφ m hm
  apply ha
  refine ⟨haM, Real.logb 1024 (2 * green a 0), ?_⟩
  rw [hφ, ← rpt_eq_rayPoint_logb (-2 * k) (by linarith [green_zero_pos haM])]
  calc
    rpt (2 * green a 0) φ = rpt (2 * green a 0) (φ + m) := (rpt_add_int _ _ m).symm
    _ = rpt (2 * green a 0) (((-2 * k : ℤ) : ℝ) / 1023) := by
      congr 1
      push_cast
      linarith

end Submission.Obl.attachment_periodic_access_height
