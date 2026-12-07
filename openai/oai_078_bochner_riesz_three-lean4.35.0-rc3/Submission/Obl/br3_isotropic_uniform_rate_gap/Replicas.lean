import Mathlib

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset

/-- Independent slope replicas conditioned on a common point. Zero point
fibers contribute zero, with the usual real-division convention. -/
noncomputable def replicaLaw {P V : Type*} [Fintype P] [Fintype V]
    (q : P → V → ℝ) (μ : P → ℝ) (r : ℕ) (x : P) (v : Fin r → V) : ℝ :=
  μ x * (∏ j, (q x (v j) / μ x))

theorem replicaLaw_nonneg {P V : Type*} [Fintype P] [Fintype V]
    (q : P → V → ℝ) (μ : P → ℝ) (r : ℕ)
    (hq : ∀ x v, 0 ≤ q x v) (hμ : ∀ x, 0 ≤ μ x) (x : P) (v : Fin r → V) :
    0 ≤ replicaLaw q μ r x v :=
  mul_nonneg (hμ x) (prod_nonneg (fun j _ => div_nonneg (hq x (v j)) (hμ x)))

/-- Replication preserves the actual point marginal, including its zero fibers. -/
theorem replicaLaw_point_marginal {P V : Type*} [Fintype P] [Fintype V]
    (q : P → V → ℝ) (μ : P → ℝ) (r : ℕ)
    (hrow : ∀ x, ∑ v, q x v = μ x) (x : P) :
    ∑ v : Fin r → V, replicaLaw q μ r x v = μ x := by
  classical
  by_cases hx : μ x = 0
  · simp [replicaLaw, hx]
  · unfold replicaLaw
    rw [← mul_sum]
    rw [← Fintype.prod_sum (fun _j : Fin r => fun v : V => q x v / μ x)]
    simp only [← sum_div, hrow, div_self hx, prod_const_one, mul_one]

theorem replicaLaw_total {P V : Type*} [Fintype P] [Fintype V]
    (q : P → V → ℝ) (μ : P → ℝ) (r : ℕ)
    (hrow : ∀ x, ∑ v, q x v = μ x) (hprob : ∑ x, μ x = 1) :
    ∑ x, ∑ v : Fin r → V, replicaLaw q μ r x v = 1 := by
  simp_rw [replicaLaw_point_marginal q μ r hrow]
  exact hprob

/-- A pair comparison against the actual marginals tensorizes under the
conditional replica sampling, with a cost of one factor per replica. -/
theorem replicaLaw_comparison {P V : Type*} [Fintype P] [Fintype V]
    (q : P → V → ℝ) (μ : P → ℝ) (ν : V → ℝ) (r : ℕ) {K : ℝ}
    (hq : ∀ x v, 0 ≤ q x v) (hμ : ∀ x, 0 ≤ μ x)
    (hpair : ∀ x v, q x v ≤ K * μ x * ν v) (x : P) (v : Fin r → V) :
    replicaLaw q μ r x v ≤ K ^ r * μ x * ∏ j, ν (v j) := by
  classical
  by_cases hx : μ x = 0
  · simp [replicaLaw, hx]
  have hxpos : 0 < μ x := lt_of_le_of_ne (hμ x) (Ne.symm hx)
  have hcond (j : Fin r) : q x (v j) / μ x ≤ K * ν (v j) := by
    apply (div_le_iff₀ hxpos).mpr
    nlinarith only [hpair x (v j)]
  calc
    replicaLaw q μ r x v ≤ μ x * ∏ j, K * ν (v j) := by
      apply mul_le_mul_of_nonneg_left _ (hμ x)
      exact prod_le_prod₀ (fun j _ => div_nonneg (hq x (v j)) (hμ x))
        (fun j _ => hcond j)
    _ = K ^ r * μ x * ∏ j, ν (v j) := by
      rw [prod_mul_distrib]
      simp only [prod_const, card_univ, Fintype.card_fin]
      ring

/-- A small independent slope event stays small under the star law. -/
theorem replicaLaw_event_bound {P V : Type*} [Fintype P] [Fintype V]
    (q : P → V → ℝ) (μ : P → ℝ) (ν : V → ℝ) (r : ℕ) {K : ℝ}
    (hq : ∀ x v, 0 ≤ q x v) (hμ : ∀ x, 0 ≤ μ x)
    (hpair : ∀ x v, q x v ≤ K * μ x * ν v) (hprob : ∑ x, μ x = 1)
    (S : Finset (Fin r → V)) :
    ∑ v ∈ S, ∑ x, replicaLaw q μ r x v ≤
      K ^ r * ∑ v ∈ S, ∏ j, ν (v j) := by
  classical
  calc
    _ ≤ ∑ v ∈ S, ∑ x, K ^ r * μ x * ∏ j, ν (v j) := by
      exact sum_le_sum fun v _ => sum_le_sum fun x _ =>
        replicaLaw_comparison q μ ν r hq hμ hpair x v
    _ = _ := by
      simp only [← sum_mul, ← mul_sum, hprob, mul_one]

/-- The total mass of tuples with likelihood below `1/L` relative to the
independent law is at most `1/L`. No pointwise lower marginal bound is needed. -/
theorem small_likelihood_mass {W : Type*} [Fintype W]
    (lam π : W → ℝ) {L : ℝ} (hL : 0 < L) (hπ : ∑ w, π w = 1)
    (S : Finset W) (hsmall : ∀ w ∈ S, lam w < π w / L)
    (hπnonneg : ∀ w, 0 ≤ π w) :
    ∑ w ∈ S, lam w ≤ 1 / L := by
  calc
    ∑ w ∈ S, lam w ≤ ∑ w ∈ S, π w / L := sum_le_sum fun w hw => (hsmall w hw).le
    _ = (∑ w ∈ S, π w) / L := (sum_div ..).symm
    _ ≤ (∑ w, π w) / L := by
      apply div_le_div_of_nonneg_right _ hL.le
      exact sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun w _ _ => hπnonneg w)
    _ = 1 / L := by rw [hπ]

/-- Pinning a tuple whose marginal is not too small keeps the point law
bounded by its original marginal, up to the explicit replica and pinning costs. -/
theorem replicaLaw_pinning {P V : Type*} [Fintype P] [Fintype V]
    (q : P → V → ℝ) (μ : P → ℝ) (ν : V → ℝ) (r : ℕ) {K L : ℝ}
    (hK : 0 ≤ K) (hL : 0 < L)
    (hq : ∀ x v, 0 ≤ q x v) (hμ : ∀ x, 0 ≤ μ x)
    (hpair : ∀ x v, q x v ≤ K * μ x * ν v)
    (v : Fin r → V) (hlam : 0 < ∑ x, replicaLaw q μ r x v)
    (hlower : (∏ j, ν (v j)) / L ≤ ∑ x, replicaLaw q μ r x v) (x : P) :
    replicaLaw q μ r x v / (∑ y, replicaLaw q μ r y v) ≤ K ^ r * L * μ x := by
  have hprod : (∏ j, ν (v j)) ≤ L * ∑ y, replicaLaw q μ r y v := by
    exact (div_le_iff₀ hL).mp hlower |>.trans_eq (mul_comm _ _)
  have hcomp := replicaLaw_comparison q μ ν r hq hμ hpair x v
  apply (div_le_iff₀ hlam).mpr
  calc
    _ ≤ K ^ r * μ x * ∏ j, ν (v j) := hcomp
    _ ≤ K ^ r * μ x * (L * ∑ y, replicaLaw q μ r y v) :=
      mul_le_mul_of_nonneg_left hprod (mul_nonneg (pow_nonneg hK _) (hμ x))
    _ = _ := by ring

end Submission.Obl.br3_isotropic_uniform_rate_gap
