import Submission.Obl.Root.Resolvent

set_option autoImplicit false

namespace Submission.Obl.Root

open Finset Matrix

noncomputable section

variable {I X : Type*} [Fintype I] [DecidableEq I] [PseudoMetricSpace X]

def endpointCost (π : I → ℝ) (P : Matrix I I ℝ) (x : I → X) : ℝ :=
  ∑ i, ∑ j, π i*P i j*dist (x i) (x j)^2

def walkCost (π : I → ℝ) (A : Matrix I I ℝ) (x : I → X) (s : ℕ) : ℝ :=
  endpointCost π (A^s) x

lemma walkCost_nonneg {π : I → ℝ} (hπ : ∀ i, 0 ≤ π i)
    {A : Matrix I I ℝ} (hA : A ∈ rowStochastic ℝ I) (x : I → X) (s : ℕ) :
    0 ≤ walkCost π A x s := by
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  exact mul_nonneg (mul_nonneg (hπ i) (nonneg_of_mem_rowStochastic (pow_stochastic hA s)))
    (sq_nonneg _)

lemma walkCost_zero (π : I → ℝ) (A : Matrix I I ℝ) (x : I → X) :
    walkCost π A x 0 = 0 := by
  simp [walkCost, endpointCost, Matrix.one_apply, apply_ite]

lemma triple_left {Q : Matrix I I ℝ} (hQ : Q ∈ rowStochastic ℝ I)
    (π : I → ℝ) (P : Matrix I I ℝ) (F : I → I → ℝ) :
    (∑ i, ∑ k, ∑ j, π i*P i k*Q k j*F i k) = ∑ i, ∑ k, π i*P i k*F i k := by
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  calc
    _ = π i*P i k*F i k*(∑ j, Q k j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [sum_row_of_mem_rowStochastic hQ k, mul_one]

lemma triple_right (Q : Matrix I I ℝ) (π : I → ℝ) (P : Matrix I I ℝ)
    (hP : ∀ k, ∑ i, π i*P i k = π k) (F : I → I → ℝ) :
    (∑ i, ∑ k, ∑ j, π i*P i k*Q k j*F k j) = ∑ k, ∑ j, π k*Q k j*F k j := by
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [← mul_assoc, ← sum_mul, hP]

lemma endpoint_product_bound {π : I → ℝ} (hπ : ∀ i, 0 ≤ π i)
    {P Q : Matrix I I ℝ} (hP : P ∈ rowStochastic ℝ I) (hQ : Q ∈ rowStochastic ℝ I)
    (hstat : ∀ k, ∑ i, π i*P i k = π k) (x : I → X)
    (a b c : ℝ) (hmetric : ∀ i k j,
      a*dist (x i) (x j)^2 ≤ b*dist (x i) (x k)^2+c*dist (x k) (x j)^2) :
    a*endpointCost π (P*Q) x ≤ b*endpointCost π P x+c*endpointCost π Q x := by
  have hexpand : a*endpointCost π (P*Q) x =
      ∑ i, ∑ k, ∑ j, π i*P i k*Q k j*(a*dist (x i) (x j)^2) := by
    simp only [endpointCost, Matrix.mul_apply, mul_sum, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro j _
    ring
  rw [hexpand]
  calc
    _ ≤ ∑ i, ∑ k, ∑ j, π i*P i k*Q k j*
        (b*dist (x i) (x k)^2+c*dist (x k) (x j)^2) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro k _
      apply sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (hmetric i k j)
        (mul_nonneg (mul_nonneg (hπ i) (nonneg_of_mem_rowStochastic hP))
          (nonneg_of_mem_rowStochastic hQ))
    _ = b*(∑ i, ∑ k, ∑ j, π i*P i k*Q k j*dist (x i) (x k)^2)+
        c*(∑ i, ∑ k, ∑ j, π i*P i k*Q k j*dist (x k) (x j)^2) := by
      simp only [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [triple_left hQ, triple_right Q π P hstat]; rfl

lemma metric_triangle_weighted (a : ℝ) (ha : 0 ≤ a) (u v z : X) :
    a*dist u z^2 ≤ (a+1)*dist u v^2+a*(a+1)*dist v z^2 := by
  have hsq : dist u z^2 ≤ (dist u v+dist v z)^2 :=
    pow_le_pow_left₀ dist_nonneg (dist_triangle u v z) 2
  have h := mul_le_mul_of_nonneg_left hsq ha
  nlinarith [sq_nonneg (dist u v-a*dist v z)]

lemma walkCost_double {π : I → ℝ} (hπ : ∀ i, 0 ≤ π i)
    {A : Matrix I I ℝ} (hA : A ∈ rowStochastic ℝ I)
    (hstat : ∀ j, ∑ i, π i*A i j = π j) (x : I → X) (r s : ℕ) :
    walkCost π A x (r+s) ≤ 2*walkCost π A x r+2*walkCost π A x s := by
  unfold walkCost
  rw [pow_add]
  have h := endpoint_product_bound hπ (pow_stochastic hA r) (pow_stochastic hA s)
    (stationary_pow hstat r) x 1 2 2 (fun i k j => by
      convert metric_triangle_weighted 1 (by norm_num) (x i) (x k) (x j) using 1 <;> norm_num)
  simpa using h

lemma walkCost_multiple {π : I → ℝ} (hπ : ∀ i, 0 ≤ π i)
    {A : Matrix I I ℝ} (hA : A ∈ rowStochastic ℝ I)
    (hstat : ∀ j, ∑ i, π i*A i j = π j) (x : I → X) (t j : ℕ) :
    walkCost π A x (j*t) ≤ (j : ℝ)^2*walkCost π A x t := by
  induction j with
  | zero => simp [walkCost_zero]
  | succ j ih =>
    by_cases hj : j = 0
    · subst j; simp
    have hjpos : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
    have h := endpoint_product_bound hπ (pow_stochastic hA (j*t)) (pow_stochastic hA t)
      (stationary_pow hstat (j*t)) x (j : ℝ) ((j : ℝ)+1) ((j : ℝ)*((j : ℝ)+1))
      (fun i k j' => metric_triangle_weighted (j : ℝ) hjpos.le (x i) (x k) (x j'))
    have heq : A^(j*t)*A^t = A^((j+1)*t) := by rw [← pow_add, Nat.add_mul, one_mul]
    rw [heq] at h
    change (j : ℝ)*walkCost π A x ((j+1)*t) ≤
      ((j : ℝ)+1)*walkCost π A x (j*t)+
      (j : ℝ)*((j : ℝ)+1)*walkCost π A x t at h
    have hmul := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ (j : ℝ)+1)
    have hres : (j : ℝ)*walkCost π A x ((j+1)*t) ≤
        (j : ℝ)*(((j : ℝ)+1)^2*walkCost π A x t) := by nlinarith
    simpa only [Nat.cast_add, Nat.cast_one] using le_of_mul_le_mul_left hres hjpos

lemma walkCost_geom_summable {A : Matrix I I ℝ} (hA : A ∈ rowStochastic ℝ I)
    (π : I → ℝ) (x : I → X) (t : ℕ) :
    Summable (fun s => kill t*survive t^s*walkCost π A x s) := by
  have h := summable_sum fun i (_ : i ∈ (univ : Finset I)) =>
    summable_sum fun j (_ : j ∈ (univ : Finset I)) =>
      (geom_entry_summable hA t i j).mul_left (π i*dist (x i) (x j)^2)
  apply h.congr
  intro s
  simp only [walkCost, endpointCost, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

lemma geom_endpointCost {A : Matrix I I ℝ} (hA : A ∈ rowStochastic ℝ I)
    (π : I → ℝ) (x : I → X) (t : ℕ) :
    endpointCost π (geom A t) x = ∑' s, kill t*survive t^s*walkCost π A x s := by
  have h := (Summable.tsum_finsetSum (fun i (_ : i ∈ (univ : Finset I)) =>
    summable_sum fun j (_ : j ∈ (univ : Finset I)) =>
      (geom_entry_summable hA t i j).mul_left (π i*dist (x i) (x j)^2)))
  calc
    _ = ∑ i, ∑ j, ∑' s, (π i*dist (x i) (x j)^2)*(kill t*survive t^s*(A^s) i j) := by
      simp only [endpointCost, geom, tsum_mul_left, tsum_mul_right]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ = ∑' s, ∑ i, ∑ j, (π i*dist (x i) (x j)^2)*(kill t*survive t^s*(A^s) i j) := by
      rw [h]
      apply sum_congr rfl
      intro i _
      exact (Summable.tsum_finsetSum (fun j _ =>
        (geom_entry_summable hA t i j).mul_left (π i*dist (x i) (x j)^2))).symm
    _ = _ := by
      apply tsum_congr
      intro s
      simp only [walkCost, endpointCost, mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring

end
end Submission.Obl.Root
