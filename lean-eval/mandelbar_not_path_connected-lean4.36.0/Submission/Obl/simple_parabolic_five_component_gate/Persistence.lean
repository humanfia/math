import Submission.Port.RealIrreducible
import Submission.Obl.simple_parabolic_five_component_gate.Dynamics
-- v4.36 port: heartbeats
set_option maxHeartbeats 4000000

set_option backward.isDefEq.respectTransparency false

open Set Filter Function
open scoped Topology ContDiff
open LeanEval.ComplexAnalysis

namespace Submission.Obl.simple_parabolic_five_component_gate

/-- A simple zero in the dynamical variable continues in a smooth real
parameter family, with uniqueness on a product neighborhood. -/
theorem simple_zero_smooth_continuation {F : ℂ × ℂ → ℂ} {c z : ℂ}
    (hF : ContDiff ℝ ∞ F)
    (hh : DifferentiableAt ℂ (fun w => F (c, w)) z)
    (hzero : F (c, z) = 0) (hne : deriv (fun w => F (c, w)) z ≠ 0) :
    ∃ p : ℂ → ℂ, p c = z ∧ ContDiffAt ℝ ∞ p c ∧
      (∀ᶠ a in nhds c, F (a, p a) = 0) ∧
      ∀ᶠ q : ℂ × ℂ in nhds (c, z), F q = 0 ↔ p q.1 = q.2 := by
  let d := deriv (fun w => F (c, w)) z
  have hpartial : fderiv ℝ F (c, z) ∘L .inr ℝ ℂ ℂ = ContinuousLinearMap.mul ℝ ℂ d :=
    real_partial_eq_mul (hF.differentiable (by simp) (c, z)) hh
  have hinv : (fderiv ℝ F (c, z) ∘L .inr ℝ ℂ ℂ).IsInvertible := by
    rw [hpartial]
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := ContinuousLinearMap.mul ℝ ℂ d⁻¹)
    · ext w
      change d * (d⁻¹ * w) = w
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    · ext w
      change d⁻¹ * (d * w) = w
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  let p := hF.contDiffAt.implicitFunction (by simp) hinv
  refine ⟨p, hF.contDiffAt.implicitFunction_apply_self (by simp) hinv,
    hF.contDiffAt.contDiffAt_implicitFunction (by simp) hinv, ?_, ?_⟩
  · simpa only [hzero] using hF.contDiffAt.eventually_apply_implicitFunction (by simp) hinv
  · simpa only [hzero] using hF.contDiffAt.eventually_apply_eq_iff_implicitFunction (by simp) hinv

/-- Continuous form of simple-zero continuation. -/
theorem simple_zero_continuation {F : ℂ × ℂ → ℂ} {c z : ℂ}
    (hF : ContDiff ℝ ∞ F)
    (hh : DifferentiableAt ℂ (fun w => F (c, w)) z)
    (hzero : F (c, z) = 0) (hne : deriv (fun w => F (c, w)) z ≠ 0) :
    ∃ p : ℂ → ℂ, p c = z ∧ ContinuousAt p c ∧
      (∀ᶠ a in nhds c, F (a, p a) = 0) ∧
      ∀ᶠ q : ℂ × ℂ in nhds (c, z), F q = 0 ↔ p q.1 = q.2 := by
  obtain ⟨p, hp, hpc, hpe, hpu⟩ := simple_zero_smooth_continuation hF hh hzero hne
  exact ⟨p, hp, hpc.continuousAt, hpe, hpu⟩

/-- A simple fixed point of the tenth return which is a fifth-return fixed
point stays a fifth-return fixed point under continuation. -/
theorem five_fixed_continuation {c z : ℂ}
    (hz : (Tantibar c)^[5] z = z)
    (hne : deriv ((Tantibar c)^[10]) z ≠ 1) :
    ∃ p : ℂ → ℂ, p c = z ∧ ContinuousAt p c ∧
      ∀ᶠ a in nhds c, (Tantibar a)^[5] (p a) = p a := by
  let F : ℂ × ℂ → ℂ := fun q => (Tantibar q.1)^[10] q.2 - q.2
  have hF : ContDiff ℝ ∞ F := (contDiff_iterate 10).sub contDiff_snd
  have hhol : DifferentiableAt ℂ (fun w => F (c, w)) z :=
    (differentiable_even c 5 z).sub differentiableAt_id
  have hfix : (Tantibar c)^[10] z = z := by
    rw [show 10 = 5 + 5 from rfl, iterate_add_apply, hz, hz]
  have hFzero : F (c, z) = 0 := sub_eq_zero.mpr hfix
  have hFne : deriv (fun w => F (c, w)) z ≠ 0 := by
    have hfun : (fun w => F (c, w)) = ((Tantibar c)^[2 * 5]) - id := by
      rw [show (2 * 5 : ℕ) = 10 by norm_num]
      funext w
      rfl
    rw [hfun, ((differentiable_even c 5 z).hasDerivAt.sub (hasDerivAt_id z)).deriv]
    exact sub_ne_zero.mpr hne
  obtain ⟨p, hp, hpc, hpeq, huniq⟩ := simple_zero_continuation hF hhol hFzero hFne
  refine ⟨p, hp, hpc, ?_⟩
  have ht : Tendsto (fun a => (a, (Tantibar a)^[5] (p a))) (nhds c) (nhds (c, z)) := by
    have hc : Tendsto (fun a => (a, p a)) (nhds c) (nhds (c, z)) := by
      simpa only [hp, id_eq] using (continuousAt_id.prodMk hpc).tendsto
    have hh := ((continuous_iterate 5).tendsto (c, z)).comp hc
    rw [hz] at hh
    exact tendsto_id.prodMk_nhds hh
  filter_upwards [hpeq, ht.eventually huniq] with a ha hu
  have ha' : (Tantibar a)^[10] (p a) = p a := sub_eq_zero.mp ha
  have hcomm : (Tantibar a)^[10] ((Tantibar a)^[5] (p a)) =
      (Tantibar a)^[5] ((Tantibar a)^[10] (p a)) :=
    Function.Commute.iterate_iterate_self (Tantibar a) 10 5 (p a)
  have hroot : F (a, (Tantibar a)^[5] (p a)) = 0 := by
    change (Tantibar a)^[10] ((Tantibar a)^[5] (p a)) - (Tantibar a)^[5] (p a) = 0
    rw [hcomm, ha', sub_self]
  exact (hu.mp hroot).symm

/-- The exact period-five attracting locus is open. -/
theorem isOpen_attractingFive : IsOpen attractingFive := by
  rw [isOpen_iff_mem_nhds]
  rintro c ⟨z, hz, hper, hatt⟩
  have hne : deriv ((Tantibar c)^[10]) z ≠ 1 := by
    intro he
    rw [he, norm_one] at hatt
    exact lt_irrefl _ hatt
  obtain ⟨p, hp, hpc, hfix⟩ := five_fixed_continuation hz hne
  have ht : Tendsto (fun a => (a, p a)) (nhds c) (nhds (c, z)) := by
    simpa only [hp, id_eq] using (continuousAt_id.prodMk hpc).tendsto
  have hper' := ht.eventually (eventually_exact_period hper)
  have hmult : ∀ᶠ a in nhds c, ‖deriv ((Tantibar a)^[10]) (p a)‖ < 1 :=
    (((continuous_deriv_even 5).norm.tendsto (c, z)).comp ht).eventually_lt_const hatt
  filter_upwards [hfix, hper', hmult] with a ha hpa hma
  exact ⟨p a, ha, hpa, hma⟩

/-- Every component of the attracting locus is open. -/
theorem isOpen_attractingFive_component (b : ℂ) :
    IsOpen (connectedComponentIn attractingFive b) :=
  isOpen_attractingFive.connectedComponentIn

end Submission.Obl.simple_parabolic_five_component_gate
