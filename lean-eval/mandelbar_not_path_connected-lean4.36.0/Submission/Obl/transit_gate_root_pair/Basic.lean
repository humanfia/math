import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps

-- v4.36 port: noncomputable section
noncomputable section


noncomputable section

open Polynomial Filter Topology
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.transit_gate_root_pair

/-- The holomorphic polynomial whose conjugate is the fifth return. -/
def qpoly (a b : ℂ) : ℂ[X] :=
  (X ^ 2 + C b).comp (((X ^ 2 + C b) ^ 2 + C a).comp ((X ^ 2 + C b) ^ 2 + C a))

/-- A complexification of the fifth antiholomorphic return. -/
def q (a b w : ℂ) : ℂ := (((((w ^ 2 + b) ^ 2 + a) ^ 2 + b) ^ 2 + a) ^ 2 + b)

lemma qpoly_eval (a b w : ℂ) : (qpoly a b).eval w = q a b w := by
  simp [qpoly, q, eval_comp, eval_add, eval_pow, eval_C, eval_X]

lemma q_conj (a b w : ℂ) : conj (q a b w) = q (conj a) (conj b) (conj w) := by
  simp [q, map_add, map_pow]

lemma five_eq (a w : ℂ) : (Tantibar a)^[5] w = conj (q a (conj a) w) := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, Tantibar]
  simp [q, map_add, map_pow]

/-- Complexification of the tenth return. -/
def f (a b w : ℂ) : ℂ := q b a (q a b w)

lemma ten_eq (a : ℂ) : (Tantibar a)^[10] = f a (conj a) := by
  funext w
  rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, five_eq, five_eq]
  simp [f, q_conj]

lemma f_poly (a b : ℂ) : f a b = fun w => ((qpoly b a).comp (qpoly a b)).eval w := by
  funext w
  simp [f, eval_comp, qpoly_eval]

lemma analytic_f (a b : ℂ) : AnalyticOnNhd ℂ (f a b) Set.univ := by
  intro w _
  unfold f q
  fun_prop

lemma continuous_f : Continuous (fun p : (ℂ × ℂ) × ℂ => f p.1.1 p.1.2 p.2) := by
  unfold f q
  fun_prop

lemma continuous_five : Continuous (fun p : ℂ × ℂ => (Tantibar p.1)^[5] p.2) := by
  simp only [five_eq]
  unfold q
  fun_prop

/-- Derivative of the holomorphic fifth-return polynomial. -/
def qd (a b w : ℂ) : ℂ :=
  (2 * ((((w ^ 2 + b) ^ 2 + a) ^ 2 + b) ^ 2 + a)) *
    ((2 * (((w ^ 2 + b) ^ 2 + a) ^ 2 + b)) *
      ((2 * ((w ^ 2 + b) ^ 2 + a)) * ((2 * (w ^ 2 + b)) * (2 * w))))

lemma hasDerivAt_q (a b w : ℂ) : HasDerivAt (q a b) (qd a b w) w := by
  have h1 := ((hasDerivAt_id w).pow 2).add_const b
  have h2 := (h1.pow 2).add_const a
  have h3 := (h2.pow 2).add_const b
  have h4 := (h3.pow 2).add_const a
  have h5 := (h4.pow 2).add_const b
  convert h5 using 1 <;> norm_num [q, qd, Pi.pow_apply] <;> rfl

lemma qd_conj (a b w : ℂ) : conj (qd a b w) = qd (conj a) (conj b) (conj w) := by
  simp [qd, map_add, map_pow, map_mul, map_ofNat]

lemma deriv_f (a b w : ℂ) :
    deriv (f a b) w = qd b a (q a b w) * qd a b w :=
  ((hasDerivAt_q b a (q a b w)).comp w (hasDerivAt_q a b w)).deriv

lemma continuous_ten_deriv :
    Continuous (fun p : ℂ × ℂ => deriv ((Tantibar p.1)^[10]) p.2) := by
  simp only [ten_eq, deriv_f]
  unfold qd q
  fun_prop

lemma exchanged_multipliers (a s t : ℂ)
    (hs : (Tantibar a)^[5] s = t) (ht : (Tantibar a)^[5] t = s) :
    deriv ((Tantibar a)^[10]) t = conj (deriv ((Tantibar a)^[10]) s) := by
  have hs' : q a (conj a) s = conj t := by
    simpa [five_eq] using congrArg conj hs
  have ht' : q a (conj a) t = conj s := by
    simpa [five_eq] using congrArg conj ht
  simp only [ten_eq, deriv_f, hs', ht', map_mul, qd_conj, Complex.conj_conj]
  ring

end Submission.Obl.transit_gate_root_pair
