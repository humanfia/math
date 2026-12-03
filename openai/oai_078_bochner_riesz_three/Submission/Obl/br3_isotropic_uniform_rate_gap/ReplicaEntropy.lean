import Submission.Obl.br3_isotropic_uniform_rate_gap.FiniteEntropy

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset
open Submission.Lib.BR3Transport

/-- A single point fiber of the replica law has an exact unnormalized entropy. -/
theorem replicaLaw_entropy_row {P V : Type*} [Fintype P] [Fintype V]
    (q : P → V → ℝ) (μ : P → ℝ) (r : ℕ)
    (hq : ∀ x v, 0 ≤ q x v) (hrow : ∀ x, ∑ v, q x v = μ x) (x : P) :
    massEntropy (replicaLaw q μ r x) =
      r * massEntropy (q x) + (1 - r) * Real.negMulLog (μ x) := by
  classical
  by_cases hx : μ x = 0
  · have hz (v : V) : q x v = 0 := by
      apply le_antisymm _ (hq x v)
      calc
        q x v ≤ ∑ w, q x w := single_le_sum (fun w _ => hq x w) (mem_univ v)
        _ = 0 := (hrow x).trans hx
    simp [replicaLaw, hx, hz, massEntropy]
  · have hs : (∑ v, q x v / μ x) = 1 := by rw [← sum_div, hrow, div_self hx]
    have hprod : (∑ v : Fin r → V, ∏ j, q x (v j) / μ x) = 1 := by
      rw [← Fintype.prod_sum (fun _j : Fin r => fun v : V => q x v / μ x)]
      simp only [hs, prod_const_one]
    have heq : (fun v => μ x * (q x v / μ x)) = q x := by
      funext v
      exact mul_div_cancel₀ _ hx
    have hscale := massEntropy_scale (fun v => q x v / μ x) (μ x)
    rw [heq, hs, one_mul] at hscale
    unfold replicaLaw
    rw [massEntropy_scale, massEntropy_independent_replicas _ hs r, hprod, one_mul, hscale]
    ring

/-- The full star joint entropy is the point entropy plus the sum of the
replica conditional entropies. -/
theorem replicaLaw_joint_entropy {P V : Type*} [Fintype P] [Fintype V]
    (q : P → V → ℝ) (μ : P → ℝ) (r : ℕ)
    (hq : ∀ x v, 0 ≤ q x v) (hrow : ∀ x, ∑ v, q x v = μ x) :
    massEntropy (Function.uncurry (replicaLaw q μ r)) =
      r * massEntropy (Function.uncurry q) + (1 - r) * massEntropy μ := by
  calc
    _ = ∑ x, massEntropy (replicaLaw q μ r x) := by
      simp only [massEntropy, Fintype.sum_prod_type, Function.uncurry_apply_pair]
    _ = ∑ x, (r * massEntropy (q x) + (1 - r) * Real.negMulLog (μ x)) := by
      exact sum_congr rfl fun x _ => replicaLaw_entropy_row q μ r hq hrow x
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, massEntropy, Fintype.sum_prod_type,
        Function.uncurry_apply_pair]

/-- Replication adds the one-slope costs exactly, without requiring pointwise
comparison with independent marginals. -/
theorem replicaLaw_sum_cost {P V : Type*} [Fintype P] [Fintype V]
    (q : P → V → ℝ) (μ : P → ℝ) (r : ℕ) (L : V → ℝ)
    (hq : ∀ x v, 0 ≤ q x v) (hrow : ∀ x, ∑ v, q x v = μ x) (x : P) :
    (∑ v : Fin r → V, replicaLaw q μ r x v * ∑ j, L (v j)) =
      r * ∑ v, q x v * L v := by
  classical
  by_cases hx : μ x = 0
  · have hz (v : V) : q x v = 0 := by
      apply le_antisymm _ (hq x v)
      calc
        q x v ≤ ∑ w, q x w := single_le_sum (fun w _ => hq x w) (mem_univ v)
        _ = 0 := (hrow x).trans hx
    simp [replicaLaw, hx, hz]
  · have hs : (∑ v, q x v / μ x) = 1 := by rw [← sum_div, hrow, div_self hx]
    have hc : μ x * (∑ v, (q x v / μ x) * L v) = ∑ v, q x v * L v := by
      rw [mul_sum]
      apply sum_congr rfl
      intro v hv
      rw [← mul_assoc, mul_div_cancel₀ _ hx]
    calc
      _ = μ x * (∑ v : Fin r → V, (∏ j, q x (v j) / μ x) * ∑ j, L (v j)) := by
        simp only [replicaLaw, mul_assoc, mul_sum]
      _ = μ x * (r * ∑ v, (q x v / μ x) * L v) := by
        rw [independent_sum_expectation _ L hs r]
      _ = r * (μ x * ∑ v, (q x v / μ x) * L v) := by ring
      _ = _ := by rw [hc]

/-- The star slope marginal retains the original expectation for every sum
of coordinate costs. -/
theorem replicaLaw_marginal_cost {P V : Type*} [Fintype P] [Fintype V]
    (q : P → V → ℝ) (μ : P → ℝ) (ν : V → ℝ) (r : ℕ) (L : V → ℝ)
    (hq : ∀ x v, 0 ≤ q x v) (hrow : ∀ x, ∑ v, q x v = μ x)
    (hcol : ∀ v, ∑ x, q x v = ν v) :
    (∑ v : Fin r → V, (∑ x, replicaLaw q μ r x v) * ∑ j, L (v j)) =
      r * ∑ v, ν v * L v := by
  calc
    _ = ∑ x, ∑ v : Fin r → V, replicaLaw q μ r x v * ∑ j, L (v j) := by
      simp only [sum_mul]
      rw [sum_comm]
    _ = ∑ x, r * ∑ v, q x v * L v := by
      exact sum_congr rfl fun x _ => replicaLaw_sum_cost q μ r L hq hrow x
    _ = _ := by
      rw [← mul_sum, sum_comm]
      simp only [← sum_mul, hcol]

/-- A positive-mass slope tuple has positive mass under the independent law
of the actual one-slope marginals. -/
theorem replicaLaw_marginal_support {P V : Type*} [Fintype P] [Fintype V]
    (q : P → V → ℝ) (μ : P → ℝ) (ν : V → ℝ) (r : ℕ)
    (hq : ∀ x v, 0 ≤ q x v) (hcol : ∀ v, ∑ x, q x v = ν v)
    (v : Fin r → V) (hv : 0 < ∑ x, replicaLaw q μ r x v) :
    ∀ j : Fin r, 0 < ν (v j) := by
  classical
  intro j
  have hν : 0 ≤ ν (v j) := by rw [← hcol]; exact sum_nonneg fun x _ => hq x (v j)
  by_contra hn
  have hz : ν (v j) = 0 := le_antisymm (not_lt.mp hn) hν
  have hqz (x : P) : q x (v j) = 0 := by
    apply le_antisymm _ (hq x (v j))
    calc
      q x (v j) ≤ ∑ y, q y (v j) := single_le_sum (fun y _ => hq y (v j)) (mem_univ x)
      _ = 0 := (hcol _).trans hz
  have hstar (x : P) : replicaLaw q μ r x v = 0 := by
    have hprod : (∏ k, q x (v k) / μ x) = 0 :=
      prod_eq_zero (mem_univ j) (by rw [hqz]; simp)
    simp only [replicaLaw, hprod, mul_zero]
  simp only [hstar, sum_const_zero] at hv
  exact (lt_irrefl _ hv)

/-- The entropy of a star's slope marginal is at most the sum of the
one-slope entropies, even though its replicas need not be independent. -/
theorem replicaLaw_marginal_entropy {P V : Type*} [Fintype P] [Fintype V]
    (q : P → V → ℝ) (μ : P → ℝ) (ν : V → ℝ) (r : ℕ)
    (hq : ∀ x v, 0 ≤ q x v) (hprob : (∑ x, ∑ v, q x v) = 1)
    (hrow : ∀ x, ∑ v, q x v = μ x) (hcol : ∀ v, ∑ x, q x v = ν v) :
    massEntropy (fun v => ∑ x, replicaLaw q μ r x v) ≤ r * massEntropy ν := by
  classical
  let lam : (Fin r → V) → ℝ := fun v => ∑ x, replicaLaw q μ r x v
  let pi : (Fin r → V) → ℝ := fun v => ∏ j, ν (v j)
  have hμ (x : P) : 0 ≤ μ x := by rw [← hrow]; exact sum_nonneg fun v _ => hq x v
  have hν (v : V) : 0 ≤ ν v := by rw [← hcol]; exact sum_nonneg fun x _ => hq x v
  have hμprob : ∑ x, μ x = 1 := by simp_rw [← hrow]; exact hprob
  have hνprob : ∑ v, ν v = 1 := by simp_rw [← hcol]; rw [sum_comm]; exact hprob
  have hlam (v) : 0 ≤ lam v :=
    sum_nonneg fun x _ => replicaLaw_nonneg q μ r hq hμ x v
  have hlamprob : ∑ v, lam v = 1 := by
    change (∑ v, ∑ x, replicaLaw q μ r x v) = 1
    rw [sum_comm]
    exact replicaLaw_total q μ r hrow hμprob
  have hpi (v) : 0 ≤ pi v := prod_nonneg fun j _ => hν (v j)
  have hpiprob : ∑ v, pi v = 1 := by
    change (∑ v : Fin r → V, ∏ j, ν (v j)) = 1
    rw [← Fintype.prod_sum (fun _j : Fin r => ν)]
    simp only [hνprob, prod_const_one]
  have hsupp (v) (hv : 0 < lam v) : ∀ j : Fin r, 0 < ν (v j) :=
    replicaLaw_marginal_support q μ ν r hq hcol v hv
  have hpos (v) (hv : 0 < lam v) : 0 < pi v := prod_pos fun j _ => hsupp v hv j
  have hc := massEntropy_le_cross lam pi hlam hpi hpos hlamprob hpiprob
  have hlog (v : Fin r → V) : lam v * Real.log (pi v) =
      lam v * ∑ j, Real.log (ν (v j)) := by
    by_cases hv : lam v = 0
    · simp [hv]
    · have hvpos : 0 < lam v := lt_of_le_of_ne (hlam v) (Ne.symm hv)
      congr 1
      exact Real.log_prod fun j _ => (hsupp v hvpos j).ne'
  simp_rw [hlog] at hc
  have hcost := replicaLaw_marginal_cost q μ ν r (fun v => Real.log (ν v)) hq hrow hcol
  change (∑ v, lam v * ∑ j, Real.log (ν (v j))) = r * ∑ v, ν v * Real.log (ν v) at hcost
  rw [hcost] at hc
  calc
    _ ≤ -(r * ∑ v, ν v * Real.log (ν v)) := hc
    _ = r * massEntropy ν := by
      simp only [massEntropy, Real.negMulLog, neg_mul, sum_neg_distrib, mul_neg]

/-- Conditionally independent slope replicas reveal at most the sum of their
individual information about the common point. -/
theorem replicaLaw_information_le {P V : Type*} [Fintype P] [Fintype V]
    (q : P → V → ℝ) (μ : P → ℝ) (ν : V → ℝ) (r : ℕ)
    (hq : ∀ x v, 0 ≤ q x v) (hprob : (∑ x, ∑ v, q x v) = 1)
    (hrow : ∀ x, ∑ v, q x v = μ x) (hcol : ∀ v, ∑ x, q x v = ν v) :
    tableInformation (replicaLaw q μ r) ≤ r * tableInformation q := by
  have hm := replicaLaw_marginal_entropy q μ ν r hq hprob hrow hcol
  have hj := replicaLaw_joint_entropy q μ r hq hrow
  have hr : (fun x => ∑ v, replicaLaw q μ r x v) = μ := by
    funext x
    exact replicaLaw_point_marginal q μ r hrow x
  have hrow' : (fun x => ∑ v, q x v) = μ := funext hrow
  have hcol' : (fun v => ∑ x, q x v) = ν := funext hcol
  unfold tableInformation
  rw [hr, hj, hrow', hcol']
  nlinarith only [hm]

/-- The equivalent lower bound on point entropy left after pinning the tuple,
averaged over the actual tuple marginal. -/
theorem replicaLaw_point_conditional_entropy {P V : Type*} [Fintype P] [Fintype V]
    (q : P → V → ℝ) (μ : P → ℝ) (ν : V → ℝ) (r : ℕ)
    (hq : ∀ x v, 0 ≤ q x v) (hprob : (∑ x, ∑ v, q x v) = 1)
    (hrow : ∀ x, ∑ v, q x v = μ x) (hcol : ∀ v, ∑ x, q x v = ν v) :
    massEntropy μ - r * tableInformation q ≤
      massEntropy (Function.uncurry (replicaLaw q μ r)) -
        massEntropy (fun v => ∑ x, replicaLaw q μ r x v) := by
  have hi := replicaLaw_information_le q μ ν r hq hprob hrow hcol
  have hr : (fun x => ∑ v, replicaLaw q μ r x v) = μ := by
    funext x
    exact replicaLaw_point_marginal q μ r hrow x
  unfold tableInformation at hi
  rw [hr] at hi
  unfold tableInformation
  linarith

end Submission.Obl.br3_isotropic_uniform_rate_gap
