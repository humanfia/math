import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Seed.Mandelbar.SecondIterate

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Function
open scoped Topology ContDiff
open LeanEval.ComplexAnalysis

namespace Submission.Obl.simple_parabolic_five_component_gate

/-- The parameter and the initial point vary jointly in these formulas. -/
theorem contDiff_iterate (n : ℕ) :
    ContDiff ℝ ∞ (fun p : ℂ × ℂ => (Tantibar p.1)^[n] p.2) := by
  induction n with
  | zero => simpa using (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℂ × ℂ → ℂ))
  | succ n ih =>
    simp only [Function.iterate_succ_apply', Tantibar]
    exact ((Complex.conjCLE.contDiff.comp ih).pow 2).add contDiff_fst

theorem continuous_iterate (n : ℕ) :
    Continuous (fun p : ℂ × ℂ => (Tantibar p.1)^[n] p.2) :=
  (contDiff_iterate n).continuous

theorem differentiable_even (c : ℂ) (n : ℕ) :
    Differentiable ℂ ((Tantibar c)^[2 * n]) := by
  rw [Submission.Seed.Mandelbar.iterate_two_mul]
  exact (Polynomial.differentiable _).iterate n

/-- The second real partial derivative of a holomorphic slice is complex
multiplication by the complex derivative of that slice. -/
theorem real_partial_eq_mul {F : ℂ × ℂ → ℂ} {a w : ℂ}
    (hF : DifferentiableAt ℝ F (a, w))
    (hw : DifferentiableAt ℂ (fun z => F (a, z)) w) :
    fderiv ℝ F (a, w) ∘L .inr ℝ ℂ ℂ =
      ContinuousLinearMap.mul ℝ ℂ (deriv (fun z => F (a, z)) w) := by
  have h1 := hF.hasFDerivAt.comp w ((hasFDerivAt_const a w).prodMk (hasFDerivAt_id w))
  have h2 := hw.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have heq := h1.unique h2
  ext v
  simpa [mul_comm] using congrArg (fun L : ℂ →L[ℝ] ℂ => L v) heq

/-- Taking a complex derivative in the second variable of a smooth family
commutes with forgetting to real scalars. -/
theorem deriv_eq_real_partial {F : ℂ × ℂ → ℂ} {a w : ℂ}
    (hF : DifferentiableAt ℝ F (a, w))
    (hw : DifferentiableAt ℂ (fun z => F (a, z)) w) :
    deriv (fun z => F (a, z)) w = fderiv ℝ F (a, w) (0, 1) := by
  have heq := real_partial_eq_mul hF hw
  simpa using (congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) heq).symm

/-- A complex partial derivative is smooth in both real variables. -/
theorem contDiff_complex_partial {F : ℂ × ℂ → ℂ}
    (hF : ContDiff ℝ ∞ F)
    (hh : ∀ a : ℂ, Differentiable ℂ (fun w => F (a, w))) :
    ContDiff ℝ ∞ (fun p : ℂ × ℂ => deriv (fun w => F (p.1, w)) p.2) := by
  have heq : (fun p : ℂ × ℂ => deriv (fun w => F (p.1, w)) p.2) =
      fun p => fderiv ℝ F p (0, 1) := by
    funext p
    exact deriv_eq_real_partial (hF.differentiable (by simp) p) (hh p.1 p.2)
  rw [heq]
  exact (contDiff_infty_iff_fderiv.1 hF).2.clm_apply contDiff_const

theorem contDiff_deriv_even (n : ℕ) :
    ContDiff ℝ ∞ (fun p : ℂ × ℂ => deriv ((Tantibar p.1)^[2 * n]) p.2) :=
  contDiff_complex_partial (contDiff_iterate _) (fun c => differentiable_even c n)

theorem continuous_deriv_even (n : ℕ) :
    Continuous (fun p : ℂ × ℂ => deriv ((Tantibar p.1)^[2 * n]) p.2) :=
  (contDiff_deriv_even n).continuous

theorem contDiff_second_deriv_even (n : ℕ) :
    ContDiff ℝ ∞ (fun p : ℂ × ℂ => deriv (deriv ((Tantibar p.1)^[2 * n])) p.2) := by
  apply contDiff_complex_partial (contDiff_deriv_even n)
  intro c w
  exact ((differentiable_even c n).analyticAt w).deriv.differentiableAt

/-- Exact period is stable among nearby periodic points: only finitely many
short-return inequalities have to be preserved. -/
theorem eventually_exact_period {c z : ℂ} {k : ℕ}
    (hper : ∀ n : ℕ, 0 < n → n < k → (Tantibar c)^[n] z ≠ z) :
    ∀ᶠ p : ℂ × ℂ in nhds (c, z),
      ∀ n : ℕ, 0 < n → n < k → (Tantibar p.1)^[n] p.2 ≠ p.2 := by
  have hfinite : ∀ n : Fin k, ∀ᶠ p : ℂ × ℂ in nhds (c, z),
      0 < (n : ℕ) → (Tantibar p.1)^[(n : ℕ)] p.2 ≠ p.2 := by
    intro n
    by_cases hn : 0 < (n : ℕ)
    · have hev := (((continuous_iterate n).sub continuous_snd).continuousAt (x := (c, z))).eventually_ne
        (sub_ne_zero.mpr (hper n hn n.isLt))
      exact hev.mono (fun _ hp _ => sub_ne_zero.mp hp)
    · exact Filter.Eventually.of_forall (fun _ hp => (hn hp).elim)
  filter_upwards [Filter.eventually_all.2 hfinite] with p hp n hn hnk
  exact hp ⟨n, hnk⟩ hn

/-- The open locus whose component occurs in the frozen statement. -/
def attractingFive : Set ℂ :=
  {a : ℂ | ∃ p : ℂ, (Tantibar a)^[5] p = p ∧
    (∀ n : ℕ, 0 < n → n < 5 → (Tantibar a)^[n] p ≠ p) ∧
    ‖deriv ((Tantibar a)^[10]) p‖ < 1}

end Submission.Obl.simple_parabolic_five_component_gate
