import Submission.Port.RealIrreducible
import Submission.Seed.Mandelbar.SecondIterate
import Submission.LeanPool.RiemannMappingTheorem.DerivInj
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# Regularity at a pre-parabolic point of the repelling equator

An injective critical orbit cannot meet the orbit of a pre-parabolic point.
Consequently every even iterate is regular at such a point. Composing with a
univalent repelling parametrization gives a regular analytic arc through the
parabolic point, to which the analytic inverse function theorem applies.
-/

open Set Filter Topology Function
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.repelling_equator_analytic_chart

lemma orbit_ne_zero_of_landing {c z p : ℂ} {k : ℕ}
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z) (hp : (Tantibar c)^[k] p = z)
    (j : ℕ) : (Tantibar c)^[j] p ≠ 0 := by
  intro hj
  let f := Tantibar c
  have hperiod : f^[k + 5] p = f^[k] p := by
    rw [Nat.add_comm k 5, Function.iterate_add_apply, hp, hz]
  have heq : f^[k + 5] 0 = f^[k] 0 := by
    rw [← hj]
    rw [(Function.Commute.iterate_iterate_self f (k + 5) j) p,
      (Function.Commute.iterate_iterate_self f k j) p, hperiod]
  have := hinj heq
  omega

lemma differentiable_even_iterate (c : ℂ) (m : ℕ) :
    Differentiable ℂ ((Tantibar c)^[2 * m]) := by
  rw [Submission.Seed.Mandelbar.iterate_two_mul]
  exact (Polynomial.differentiable _).iterate m

lemma second_iterate_deriv_ne_zero {c w : ℂ}
    (hw : w ≠ 0) (hfw : Tantibar c w ≠ 0) :
    deriv (fun v => (Submission.Seed.Mandelbar.secondIterate c).eval v) w ≠ 0 := by
  rw [Polynomial.deriv, Submission.Seed.Mandelbar.derivative_secondIterate]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_add, Polynomial.eval_pow]
  refine mul_ne_zero (mul_ne_zero (by norm_num) hw) ?_
  intro heq
  apply hfw
  apply (starRingEnd ℂ).injective
  simpa only [Tantibar, map_add, map_pow, Complex.conj_conj, map_zero] using heq

lemma even_iterate_deriv_ne_zero {c p : ℂ}
    (hp : ∀ j : ℕ, (Tantibar c)^[j] p ≠ 0) (m : ℕ) :
    deriv ((Tantibar c)^[2 * m]) p ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
      have heq : (Tantibar c)^[2 * (m + 1)] =
          (fun v => (Submission.Seed.Mandelbar.secondIterate c).eval v) ∘
            (Tantibar c)^[2 * m] := by
        rw [show 2 * (m + 1) = 2 + 2 * m by omega, Function.iterate_add,
          Submission.Seed.Mandelbar.iterate_two_eq]
      rw [heq, deriv_comp p (Polynomial.differentiableAt _)
        ((differentiable_even_iterate c m) p)]
      apply mul_ne_zero _ ih
      apply second_iterate_deriv_ne_zero (hp (2 * m))
      simpa only [Function.iterate_succ_apply'] using hp (2 * m + 1)

lemma even_landing {c z p : ℂ} {j : ℕ}
    (hz : (Tantibar c)^[5] z = z) (hp : (Tantibar c)^[j] p = z) :
    ∃ m : ℕ, (Tantibar c)^[2 * m] p = z := by
  by_cases hj : Even j
  · obtain ⟨m, hm⟩ := hj
    exact ⟨m, by simpa only [hm, two_mul] using hp⟩
  · have hpar : Even (j + 5) := by
      rw [Nat.even_iff] at hj ⊢
      omega
    obtain ⟨m, hm⟩ := hpar
    refine ⟨m, ?_⟩
    have h : (Tantibar c)^[j + 5] p = z := by
      rw [Nat.add_comm j 5, Function.iterate_add_apply, hp, hz]
    simpa only [hm, two_mul] using h

lemma preparabolic_equator_regular {c z : ℂ} {Ψ : ℂ → ℂ} {R a : ℝ} {m : ℕ}
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (hΨ : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hΨi : InjOn Ψ {ξ : ℂ | ξ.re < -R}) (ha : a < -R)
    (hland : (Tantibar c)^[2 * m] (Ψ (a : ℂ)) = z) :
    AnalyticAt ℂ (fun ξ => (Tantibar c)^[2 * m] (Ψ ξ)) (a : ℂ) ∧
      deriv (fun ξ => (Tantibar c)^[2 * m] (Ψ ξ)) (a : ℂ) ≠ 0 := by
  have ho : IsOpen {ξ : ℂ | ξ.re < -R} :=
    isOpen_lt Complex.continuous_re continuous_const
  have hamem : (a : ℂ) ∈ {ξ : ℂ | ξ.re < -R} := ha
  have hd := hΨ.differentiableAt (ho.mem_nhds hamem)
  have hΨa : AnalyticAt ℂ Ψ (a : ℂ) := hΨ.analyticAt (ho.mem_nhds hamem)
  have hΨd : deriv Ψ (a : ℂ) ≠ 0 := deriv_ne_zero_of_inj ho hΨ hΨi hamem
  have hiter := differentiable_even_iterate c m
  refine ⟨(hiter.analyticAt _).comp hΨa, ?_⟩
  change deriv (((Tantibar c)^[2 * m]) ∘ Ψ) (a : ℂ) ≠ 0
  rw [deriv_comp (a : ℂ) (hiter _) hd]
  exact mul_ne_zero
    (even_iterate_deriv_ne_zero (orbit_ne_zero_of_landing hinj hz hland) m) hΨd

end Submission.Obl.repelling_equator_analytic_chart
