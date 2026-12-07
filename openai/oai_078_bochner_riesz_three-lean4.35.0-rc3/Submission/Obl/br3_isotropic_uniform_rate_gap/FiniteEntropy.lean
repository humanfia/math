import Submission.Lib.BR3Transport
import Submission.Obl.br3_transport_score_row_conditioning.Score
import Submission.Obl.br3_isotropic_uniform_rate_gap.Replicas

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset
open Submission.Lib.BR3Transport

/-- Finite mutual information is nonnegative for a probability table. -/
theorem tableInformation_nonneg {P V : Type*} [Fintype P] [Fintype V]
    (q : P → V → ℝ) (hq : ∀ x v, 0 ≤ q x v) (hprob : (∑ x, ∑ v, q x v) = 1) :
    0 ≤ tableInformation q := by
  have hrow (x : P) : 0 ≤ ∑ v, q x v := sum_nonneg fun v _ => hq x v
  have hcol (v : V) : 0 ≤ ∑ x, q x v := sum_nonneg fun x _ => hq x v
  have hsupp (x : P) (v : V) (h : 0 < q x v) :
      0 < (∑ w, q x w) * ∑ y, q y v := by
    exact mul_pos
      (h.trans_le (single_le_sum (fun w _ => hq x w) (mem_univ v)))
      (h.trans_le (single_le_sum (fun y _ => hq y v) (mem_univ x)))
  have hmass : (∑ xv : P × V, (∑ w, q xv.1 w) * ∑ y, q y xv.2) = 1 := by
    have hcolsum : (∑ v, ∑ x, q x v) = 1 := by rw [sum_comm]; exact hprob
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, ← sum_mul, hprob, hcolsum, one_mul]
  have hg := Submission.Obl.br3_transport_score_row_conditioning.gibbs_sum univ
    (Function.uncurry q) (fun xv : P × V => (∑ w, q xv.1 w) * ∑ y, q y xv.2)
    (fun xv _ => hq xv.1 xv.2) (fun xv _ => mul_nonneg (hrow xv.1) (hcol xv.2))
    (fun xv _ h => hsupp xv.1 xv.2 h)
    (by rw [hmass, Fintype.sum_prod_type]; exact hprob.ge)
  rw [tableInformation_eq_sum q hq]
  simpa only [Fintype.sum_prod_type, Function.uncurry_apply_pair] using hg

/-- Entropy subadditivity, in the same real-mass convention as the transport toolkit. -/
theorem massEntropy_subadditive {P V : Type*} [Fintype P] [Fintype V]
    (q : P → V → ℝ) (hq : ∀ x v, 0 ≤ q x v) (hprob : (∑ x, ∑ v, q x v) = 1) :
    massEntropy (Function.uncurry q) ≤
      massEntropy (fun x => ∑ v, q x v) + massEntropy (fun v => ∑ x, q x v) := by
  have h := tableInformation_nonneg q hq hprob
  unfold tableInformation at h
  linarith

/-- Scaling a finite mass law has an exact entropy correction. No positivity
hypothesis is needed for this algebraic identity. -/
theorem massEntropy_scale {P : Type*} [Fintype P] (p : P → ℝ) (a : ℝ) :
    massEntropy (fun x => a * p x) =
      a * massEntropy p + (∑ x, p x) * Real.negMulLog a := by
  simp only [massEntropy, Real.negMulLog_mul, sum_add_distrib, ← sum_mul, ← mul_sum]
  ring

/-- The unnormalized product-law identity. -/
theorem massEntropy_product {P V : Type*} [Fintype P] [Fintype V]
    (p : P → ℝ) (q : V → ℝ) :
    massEntropy (fun xv : P × V => p xv.1 * q xv.2) =
      massEntropy p * (∑ v, q v) + (∑ x, p x) * massEntropy q := by
  simp only [massEntropy, Fintype.sum_prod_type, Real.negMulLog_mul, sum_add_distrib,
    ← sum_mul, ← mul_sum]
  ring

/-- Reindexing observations by a bijection preserves entropy. -/
theorem massEntropy_equiv {P V : Type*} [Fintype P] [Fintype V]
    (e : P ≃ V) (p : V → ℝ) : massEntropy (p ∘ e) = massEntropy p := by
  unfold massEntropy
  exact e.sum_comp (fun x => Real.negMulLog (p x))

/-- The entropy of independent replicas is the sum of their entropies. -/
theorem massEntropy_independent_replicas {V : Type*} [Fintype V]
    (p : V → ℝ) (hp : ∑ v, p v = 1) (r : ℕ) :
    massEntropy (fun v : Fin r → V => ∏ j, p (v j)) = r * massEntropy p := by
  induction r with
  | zero => simp [massEntropy]
  | succ r ih =>
    let e := Fin.consEquiv (fun _ : Fin (r + 1) => V)
    have he := massEntropy_equiv e (fun v : Fin (r + 1) → V => ∏ j, p (v j))
    have hf : (fun xv : V × (Fin r → V) => ∏ j, p ((e xv) j)) =
        (fun xv => p xv.1 * ∏ j, p (xv.2 j)) := by
      funext xv
      simp only [e, Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ,
        Fin.cons_zero, Fin.cons_succ]
    change massEntropy (fun xv : V × (Fin r → V) => ∏ j, p ((e xv) j)) = _ at he
    rw [hf, massEntropy_product p (fun v : Fin r → V => ∏ j, p (v j)), ih, hp] at he
    have hsum : (∑ v : Fin r → V, ∏ j, p (v j)) = 1 := by
      rw [← Fintype.prod_sum (fun _j : Fin r => p)]
      simp only [hp, prod_const_one]
    rw [hsum] at he
    push_cast
    linarith

/-- Product-coordinate summation with one coordinate singled out. -/
theorem sum_fin_function_succ {V : Type*} [Fintype V] (r : ℕ)
    (F : (Fin (r + 1) → V) → ℝ) :
    (∑ v, F v) = ∑ a, ∑ v : Fin r → V, F (Fin.cons a v) := by
  simpa only [Fintype.sum_prod_type, Fin.consEquiv, Equiv.coe_fn_mk] using
    ((Fin.consEquiv (fun _ : Fin (r + 1) => V)).sum_comp F).symm

/-- Under independent sampling, the expected sum of one-coordinate costs is
exactly the number of replicas times the one-coordinate expectation. -/
theorem independent_sum_expectation {V : Type*} [Fintype V]
    (p L : V → ℝ) (hp : ∑ v, p v = 1) (r : ℕ) :
    (∑ v : Fin r → V, (∏ j, p (v j)) * ∑ j, L (v j)) =
      r * ∑ v, p v * L v := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_fin_function_succ]
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hsum : (∑ v : Fin r → V, ∏ j, p (v j)) = 1 := by
      rw [← Fintype.prod_sum (fun _j : Fin r => p)]
      simp only [hp, prod_const_one]
    calc
      _ = (∑ a, p a * L a) * (∑ v : Fin r → V, ∏ j, p (v j)) +
          (∑ a, p a) * (∑ v : Fin r → V, (∏ j, p (v j)) * ∑ j, L (v j)) := by
        simp only [mul_add, sum_add_distrib, mul_assoc, ← mul_sum, ← sum_mul]
        congr 1
        rw [sum_mul]
        apply sum_congr rfl
        intro a ha
        ring
      _ = _ := by rw [hsum, hp, ih]; push_cast; ring

/-- Gibbs' inequality bounds entropy by any comparison cross entropy. -/
theorem massEntropy_le_cross {P : Type*} [Fintype P]
    (p q : P → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hsupport : ∀ x, 0 < p x → 0 < q x)
    (hprob : ∑ x, p x = 1) (hqprob : ∑ x, q x = 1) :
    massEntropy p ≤ -(∑ x, p x * Real.log (q x)) := by
  have hg := Submission.Obl.br3_transport_score_row_conditioning.gibbs_sum univ p q
    (fun x _ => hp x) (fun x _ => hq x) (fun x _ hx => hsupport x hx)
    (by rw [hprob, hqprob])
  have hlog (x : P) : p x * Real.log (p x / q x) =
      p x * Real.log (p x) - p x * Real.log (q x) := by
    by_cases hx : p x = 0
    · simp [hx]
    · have hxpos := lt_of_le_of_ne (hp x) (Ne.symm hx)
      rw [Real.log_div hx (hsupport x hxpos).ne', mul_sub]
  simp_rw [hlog] at hg
  simp only [sum_sub_distrib] at hg
  unfold massEntropy
  simp only [Real.negMulLog, neg_mul, sum_neg_distrib]
  linarith

end Submission.Obl.br3_isotropic_uniform_rate_gap
