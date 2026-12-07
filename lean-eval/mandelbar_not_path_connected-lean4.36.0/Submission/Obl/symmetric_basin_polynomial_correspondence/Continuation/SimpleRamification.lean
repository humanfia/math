import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.parabolic_basin_boundary_unbranched

open Set Filter Function Topology
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- An orbit can meet a point with an injective forward orbit at most once. -/
theorem iterate_hits_injective_orbit_once {X : Type*} {f : X → X} {a w : X}
    (ha : Injective (fun n : ℕ => f^[n] a)) {i j : ℕ}
    (hi : f^[i] w = a) (hj : f^[j] w = a) : i = j := by
  suffices h : ∀ i j : ℕ, i ≤ j → f^[i] w = a → f^[j] w = a → i = j by
    rcases le_total i j with hij | hji
    · exact h i j hij hi hj
    · exact (h j i hji hj hi).symm
  intro i j hij hi hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_comm, iterate_add_apply, hi] at hj
  have hk : k = 0 := ha (hj.trans (iterate_zero_apply f a).symm)
  omega

/-- Noncritical points along an orbit give a noncritical iterate. -/
theorem deriv_iterate_ne_zero_of_regular {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (n : ℕ) (w : ℂ)
    (hreg : ∀ i < n, deriv f (f^[i] w) ≠ 0) : deriv (f^[n]) w ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ', deriv_comp w (hf _) ((hf.iterate n) w)]
    exact mul_ne_zero (hreg n (Nat.lt_succ_self n))
      (ih (fun i hi => hreg i (hi.trans (Nat.lt_succ_self n))))

/-- Simple critical points remain simple under iteration if an orbit
contains at most one critical point. -/
theorem analyticOrder_iterate_one_or_two {f : ℂ → ℂ}
    (hf : Differentiable ℂ f)
    (hcrit : ∀ w : ℂ, deriv f w = 0 →
      analyticOrderAt (fun t => f t - f w) w = 2)
    (n : ℕ) (w : ℂ)
    (huniq : ∀ i < n, ∀ j < n, deriv f (f^[i] w) = 0 →
      deriv f (f^[j] w) = 0 → i = j) :
    analyticOrderAt (fun t => f^[n] t - f^[n] w) w = 1 ∨
      analyticOrderAt (fun t => f^[n] t - f^[n] w) w = 2 := by
  induction n with
  | zero =>
    exact Or.inl (analyticAt_id.analyticOrderAt_sub_eq_one_of_deriv_ne_zero (by simp))
  | succ n ih =>
    have hcomp : analyticOrderAt (fun t => f^[n + 1] t - f^[n + 1] w) w =
        analyticOrderAt (fun t => f t - f (f^[n] w)) (f^[n] w) *
          analyticOrderAt (fun t => f^[n] t - f^[n] w) w := by
      simpa only [iterate_succ_apply', comp_def, Pi.sub_def] using
        ((hf.analyticAt (f^[n] w)).sub analyticAt_const).analyticOrderAt_comp
          ((hf.iterate n).analyticAt w)
    rw [hcomp]
    by_cases hc : deriv f (f^[n] w) = 0
    · have hreg : ∀ i < n, deriv f (f^[i] w) ≠ 0 := by
        intro i hi hci
        have := huniq i (hi.trans (Nat.lt_succ_self n)) n (Nat.lt_succ_self n) hci hc
        omega
      rw [hcrit _ hc, ((hf.iterate n).analyticAt w).analyticOrderAt_sub_eq_one_of_deriv_ne_zero
        (deriv_iterate_ne_zero_of_regular hf n w hreg), mul_one]
      exact Or.inr rfl
    · rw [(hf.analyticAt _).analyticOrderAt_sub_eq_one_of_deriv_ne_zero hc, one_mul]
      exact ih (fun i hi j hj => huniq i (hi.trans (Nat.lt_succ_self n))
        j (hj.trans (Nat.lt_succ_self n)))

private theorem second_order_at_critical (c : ℂ) (hc : c ≠ 0) (w : ℂ)
    (hd : deriv (Submission.Obl.parabolic_basin_boundary_unbranched.secondIter c) w = 0) :
    analyticOrderAt (fun t =>
      Submission.Obl.parabolic_basin_boundary_unbranched.secondIter c t -
      Submission.Obl.parabolic_basin_boundary_unbranched.secondIter c w) w = 2 := by
  let f := Submission.Obl.parabolic_basin_boundary_unbranched.secondIter c
  have hf : Differentiable ℂ f :=
    Submission.Obl.parabolic_basin_boundary_unbranched.differentiable_secondIter c
  have hder : deriv f = fun t => 4 * t * (t ^ 2 + conj c) := by
    funext t
    rw [(Submission.Obl.parabolic_basin_boundary_unbranched.hasDerivAt_secondIter c t).deriv]
    ring
  have hder₂ : deriv (deriv f) w = 12 * w ^ 2 + 4 * conj c := by
    rw [hder]
    have h := (((hasDerivAt_id w).const_mul 4).mul
      ((hasDerivAt_pow 2 w).add_const (conj c)))
    convert h.deriv using 1 <;>
      simp only [Pi.mul_def, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one] <;> ring
  have hne : deriv (deriv f) w ≠ 0 := by
    rw [hder₂]
    change deriv f w = 0 at hd
    rw [hder] at hd
    have hcj : conj c ≠ 0 := (map_ne_zero _).mpr hc
    rcases mul_eq_zero.mp hd with h | h
    · have hw : w = 0 := (mul_eq_zero.mp h).resolve_left (by norm_num)
      simp [hw, hcj]
    · intro hz
      have hh : conj c = 0 := by linear_combination (12 * h - hz) / 8
      exact hcj hh
  have ho : analyticOrderAt (deriv f) w = 1 :=
    (hf.analyticAt w).deriv.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hd hne
  simpa only [ho, show (1 : ENat) + 1 = 2 from rfl] using
    ((hf.analyticAt w).analyticOrderAt_deriv_add_one).symm

/-- Every holomorphic even iterate has local degree one or two when the
critical orbit is injective. This includes all the return iterates. -/
theorem tantibar_even_iterate_order_one_or_two (c : ℂ)
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0)) (n : ℕ) (w : ℂ) :
    analyticOrderAt (fun t => (Tantibar c)^[2 * n] t - (Tantibar c)^[2 * n] w) w = 1 ∨
      analyticOrderAt (fun t => (Tantibar c)^[2 * n] t - (Tantibar c)^[2 * n] w) w = 2 := by
  have hc : c ≠ 0 := by
    intro hc
    have he : (Tantibar c)^[1] 0 = (Tantibar c)^[0] 0 := by simp [Tantibar, hc]
    have := hinj he
    omega
  let f := Submission.Obl.parabolic_basin_boundary_unbranched.secondIter c
  have hiter (k : ℕ) : (Tantibar c)^[2 * k] = f^[k] :=
    Submission.Obl.parabolic_basin_boundary_unbranched.tantibar_iterate_two_mul c k
  rw [hiter]
  apply analyticOrder_iterate_one_or_two
    (Submission.Obl.parabolic_basin_boundary_unbranched.differentiable_secondIter c)
    (second_order_at_critical c hc)
  have hzero (k : ℕ) (hk : deriv f (f^[k] w) = 0) :
      ∃ e : ℕ, e ≤ 1 ∧ (Tantibar c)^[2 * k + e] w = 0 := by
    rw [(Submission.Obl.parabolic_basin_boundary_unbranched.hasDerivAt_secondIter c _).deriv]
      at hk
    rcases mul_eq_zero.mp hk with hk | hk
    · have hh : (f^[k] w) ^ 2 + conj c = 0 :=
        (mul_eq_zero.mp hk).resolve_left (by norm_num)
      refine ⟨1, le_rfl, ?_⟩
      rw [iterate_succ_apply', hiter]
      have he : Tantibar c (f^[k] w) = conj ((f^[k] w) ^ 2 + conj c) := by
        simp [Tantibar]
      rw [he, hh, map_zero]
    · have hh : f^[k] w = 0 := (mul_eq_zero.mp hk).resolve_left (by norm_num)
      exact ⟨0, by omega, by simpa only [Nat.add_zero, hiter] using hh⟩
  intro i hi j hj hdi hdj
  obtain ⟨e, he, hei⟩ := hzero i hdi
  obtain ⟨d, hd, hdj⟩ := hzero j hdj
  have := iterate_hits_injective_orbit_once hinj hei hdj
  omega

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
