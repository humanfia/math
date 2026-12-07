import Submission.Port.RealIrreducible
import Submission.Obl.equator_in_filled_julia_marked_germ.Dynamics
import Submission.LeanPool.RiemannMappingTheorem.DerivInj

open Function Set
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.equator_in_filled_julia_marked_germ

lemma even_preperiodic_of_preperiodic (c z w : ℂ) (hz : (Tantibar c)^[5] z = z)
    (m : ℕ) (hm : (Tantibar c)^[m] w = z) :
    ∃ n : ℕ, (Tantibar c)^[2 * n] w = z := by
  by_cases he : m % 2 = 0
  · refine ⟨m / 2, ?_⟩
    have hn : 2 * (m / 2) = m := by omega
    simpa only [hn] using hm
  · refine ⟨(m + 5) / 2, ?_⟩
    have hn : 2 * ((m + 5) / 2) = 5 + m := by omega
    rw [hn, iterate_add_apply, hm, hz]

lemma critical_orbit_ne_periodic (c z : ℂ)
    (hi : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z) (n : ℕ) : (Tantibar c)^[n] 0 ≠ z := by
  intro he
  have hn : (Tantibar c)^[5 + n] 0 = (Tantibar c)^[n] 0 := by
    rw [iterate_add_apply, he, hz]
  have := hi hn
  omega

lemma preparabolic_orbit_ne_zero (c z w : ℂ)
    (hi : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z) (m : ℕ) (hw : (Tantibar c)^[m] w = z)
    (j : ℕ) (hj : j ≤ m) : (Tantibar c)^[j] w ≠ 0 := by
  intro he
  apply critical_orbit_ne_periodic c z hi hz (m - j)
  calc
    (Tantibar c)^[m - j] 0 = (Tantibar c)^[m - j] ((Tantibar c)^[j] w) := by rw [he]
    _ = (Tantibar c)^[m] w := by rw [← iterate_add_apply, Nat.sub_add_cancel hj]
    _ = z := hw

lemma deriv_two_iterate_ne_zero (c w : ℂ) (hw : w ≠ 0) (hf : Tantibar c w ≠ 0) :
    deriv ((Tantibar c)^[2]) w ≠ 0 := by
  have hd : deriv ((Tantibar c)^[2]) w = 4 * w * (w ^ 2 + conj c) := by
    rw [Submission.Seed.Mandelbar.iterate_two_eq, Polynomial.deriv,
      Submission.Seed.Mandelbar.derivative_secondIterate]
    simp
  rw [hd]
  refine mul_ne_zero (mul_ne_zero (by norm_num) hw) ?_
  intro he
  apply hf
  have hc := congrArg (conj : ℂ → ℂ) he
  simpa only [Tantibar, map_add, map_pow, Complex.conj_conj, map_zero] using hc

lemma deriv_even_iterate_ne_zero (c w : ℂ) (n : ℕ)
    (hw : ∀ j : ℕ, j < 2 * n → (Tantibar c)^[j] w ≠ 0) :
    deriv ((Tantibar c)^[2 * n]) w ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : deriv ((Tantibar c)^[2 * n]) w ≠ 0 :=
      ih (fun j hj => hw j (by omega))
    have h0 : (Tantibar c)^[2 * n] w ≠ 0 := hw _ (by omega)
    have h1 : Tantibar c ((Tantibar c)^[2 * n] w) ≠ 0 := by
      simpa only [iterate_succ_apply'] using hw (2 * n + 1) (by omega)
    rw [show 2 * (n + 1) = 2 + 2 * n by omega, iterate_add,
      deriv_comp w (analyticAt_even_iterate c _ 1).differentiableAt
        (analyticAt_even_iterate c w n).differentiableAt]
    exact mul_ne_zero (deriv_two_iterate_ne_zero c _ h0 h1) hn

/-- A preimage of the parabolic point is regular for every even iterate that
maps it to that point: otherwise the infinite critical orbit would be periodic. -/
lemma preparabolic_even_iterate_deriv_ne_zero (c z w : ℂ)
    (hi : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z) (n : ℕ) (hw : (Tantibar c)^[2 * n] w = z) :
    deriv ((Tantibar c)^[2 * n]) w ≠ 0 :=
  deriv_even_iterate_ne_zero c w n
    (fun j hj => preparabolic_orbit_ne_zero c z w hi hz (2 * n) hw j hj.le)

/-- The image of a repelling equator interval through a pre-parabolic point
is a regular analytic arc through the parabolic point. -/
theorem preparabolic_equator_regular (c z : ℂ) (Ψ : ℂ → ℂ) (R a : ℝ)
    (hi : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hΨ : InjOn Ψ {ξ : ℂ | ξ.re < -R}) (ha : a < -R)
    (n : ℕ) (hpre : (Tantibar c)^[2 * n] (Ψ (a : ℂ)) = z) :
    AnalyticAt ℂ (fun ξ => (Tantibar c)^[2 * n] (Ψ ξ)) (a : ℂ) ∧
      deriv (fun ξ => (Tantibar c)^[2 * n] (Ψ ξ)) (a : ℂ) ≠ 0 := by
  have hopen : IsOpen {ξ : ℂ | ξ.re < -R} := isOpen_lt Complex.continuous_re continuous_const
  have hpa : AnalyticAt ℂ Ψ (a : ℂ) := hd.analyticAt (hopen.mem_nhds ha)
  have hpd : deriv Ψ (a : ℂ) ≠ 0 := deriv_ne_zero_of_inj hopen hd hΨ ha
  refine ⟨(analyticAt_even_iterate c _ n).comp hpa, ?_⟩
  change deriv (((Tantibar c)^[2 * n]) ∘ Ψ) (a : ℂ) ≠ 0
  rw [deriv_comp (a : ℂ) (analyticAt_even_iterate c _ n).differentiableAt hpa.differentiableAt]
  exact mul_ne_zero (preparabolic_even_iterate_deriv_ne_zero c z _ hi hz n hpre) hpd

end Submission.Obl.equator_in_filled_julia_marked_germ
