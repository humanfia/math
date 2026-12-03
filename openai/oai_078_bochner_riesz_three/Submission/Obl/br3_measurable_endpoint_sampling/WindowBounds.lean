import Mathlib
import Submission.Lib.BR3Oscillatory

/-!
Uniform bounds for multiplying an amplitude by a unit exponential. Only
positive-order derivatives of the real phase enter these bounds.
-/

open Set Finset
open scoped ContDiff Nat

namespace Submission.Obl.br3_measurable_endpoint_sampling

open Submission.Lib.BR3Oscillatory

/-- Every derivative of the unit-frequency real character has norm one. -/
theorem norm_iteratedFDeriv_character (n : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ n (oscPhase 1) t‖ = 1 := by
  have hderiv : ∀ n : ℕ, iteratedDeriv n (oscPhase 1) =
      fun s => Complex.I ^ n * oscPhase 1 s := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext s
      have h := ((hasDerivAt_oscPhase 1 s).const_mul (Complex.I ^ n)).deriv
      simpa [pow_succ, mul_assoc] using h
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hderiv]
  simp [norm_oscPhase]

/-- A convenient finite-order envelope for positive phase derivatives. -/
noncomputable def phaseEnvelope (H : ℕ → ℝ) (n : ℕ) : ℝ :=
  1 + ∑ j ∈ range (n + 1), |H j|

theorem one_le_phaseEnvelope (H : ℕ → ℝ) (n : ℕ) : 1 ≤ phaseEnvelope H n := by
  exact le_add_of_nonneg_right (sum_nonneg fun j hj => abs_nonneg _)

/-- The character's derivatives are uniform even if the phase itself has
an arbitrarily large additive constant. -/
theorem norm_iteratedFDeriv_exp_phase_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) (H : ℕ → ℝ)
    (n : ℕ) (x : E)
    (hH : ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j θ x‖ ≤ H j) :
    ‖iteratedFDeriv ℝ n
      (fun y => Complex.exp (Complex.I * (θ y : ℂ))) x‖ ≤
        (n.factorial : ℝ) * phaseEnvelope H n ^ n := by
  have hc : ContDiff ℝ ∞ (oscPhase 1) := by
    unfold oscPhase
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff)).cexp
  have heq : (fun y => Complex.exp (Complex.I * (θ y : ℂ))) = oscPhase 1 ∘ θ := by
    funext y
    simp [oscPhase]
  rw [heq]
  simpa only [mul_one] using
    (norm_iteratedFDeriv_comp_le hc hθ (n := n) (by simp) x
      (C := 1) (D := phaseEnvelope H n)
      (fun j hj => (norm_iteratedFDeriv_character j (θ x)).le)
      (fun j hj hjn => (hH j hj hjn).trans (by
        have hjH : |H j| ≤ ∑ k ∈ range (n + 1), |H k| :=
          single_le_sum (f := fun k : ℕ => |H k|) (fun k hk => abs_nonneg _)
            (mem_range.mpr (by omega))
        have hle : H j ≤ phaseEnvelope H n := by
          dsimp only [phaseEnvelope]
          linarith [le_abs_self (H j)]
        exact hle.trans (le_self_pow₀ (one_le_phaseEnvelope H n) (by omega)))))

/-- Multiplication by a smooth phase with controlled positive derivatives
preserves a uniformly bounded smooth amplitude class. -/
theorem norm_iteratedFDeriv_window_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : E → ℝ} {a : E → ℂ}
    (hθ : ContDiff ℝ ∞ θ) (ha : ContDiff ℝ ∞ a)
    (H M : ℕ → ℝ)
    (hH : ∀ j x, x ∈ tsupport a → 1 ≤ j →
      ‖iteratedFDeriv ℝ j θ x‖ ≤ H j)
    (hM : ∀ j x, ‖iteratedFDeriv ℝ j a x‖ ≤ M j)
    (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n
      (fun y => Complex.exp (Complex.I * (θ y : ℂ)) * a y) x‖ ≤
      ∑ j ∈ range (n + 1), (n.choose j : ℝ) *
        ((j.factorial : ℝ) * phaseEnvelope H j ^ j) * |M (n - j)| := by
  have hc : ContDiff ℝ ∞ (fun y => Complex.exp (Complex.I * (θ y : ℂ))) := by
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hθ)).cexp
  apply (norm_iteratedFDeriv_mul_le hc ha x (n := n) (by simp)).trans
  apply sum_le_sum
  intro j hj
  by_cases hx : x ∈ tsupport a
  · have hchar := norm_iteratedFDeriv_exp_phase_le hθ H j x
      (fun k hk hkj => hH k x hx hk)
    have hnonneg : 0 ≤ (j.factorial : ℝ) * phaseEnvelope H j ^ j := by
      have := (one_le_phaseEnvelope H j).trans' zero_le_one
      positivity
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left hchar (by positivity)
    · exact (hM _ _).trans (le_abs_self _)
    · exact norm_nonneg _
    · positivity
  · have hz : iteratedFDeriv ℝ (n - j) a x = 0 := by
      by_contra hne
      exact hx (support_iteratedFDeriv_subset (n - j) hne)
    rw [hz, norm_zero, mul_zero]
    have := (one_le_phaseEnvelope H j).trans' zero_le_one
    positivity

end Submission.Obl.br3_measurable_endpoint_sampling
