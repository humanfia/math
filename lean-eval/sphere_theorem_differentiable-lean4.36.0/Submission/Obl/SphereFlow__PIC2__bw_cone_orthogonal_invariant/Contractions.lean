import Submission.Obl.SphereFlow__PIC2__bw_cone_orthogonal_invariant.Basic

open scoped BigOperators

namespace Submission.Obl.SphereFlow__PIC2__bw_cone_orthogonal_invariant

open Submission.Obl.SphereFlow__PIC2__flat_extension_model

variable {n : ℕ}

lemma ricci_act {A : Fin n → Fin n → ℝ} (hA : Orthogonal A) (R : Tensor n)
    (i j : Fin n) :
    ricci (act A R) i j = ∑ a, ∑ c, A i a * A j c * ricci R a c := by
  calc
    _ = ∑ a, ∑ b, ∑ c, ∑ d,
        (A i a * A j c * R a b c d) * (∑ k, A k b * A k d) := by
      simp only [ricci, act]
      rw [sum_one_four]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro c _
      apply Finset.sum_congr rfl; intro d _
      apply Finset.sum_congr rfl; intro k _
      ring
    _ = _ := by
      simp only [orthogonal_columns hA, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
      simp only [ricci, Finset.mul_sum]

lemma scalar_act {A : Fin n → Fin n → ℝ} (hA : Orthogonal A) (R : Tensor n) :
    scalar (act A R) = scalar R := by
  change (∑ i, ricci (act A R) i i) = _
  calc
    _ = ∑ a, ∑ b, (∑ i, A i a * A i b) * ricci R a b := by
      simp only [ricci_act hA, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
    _ = _ := by simp [orthogonal_columns hA, scalar, ricci]

lemma ricci_form_act {A : Fin n → Fin n → ℝ} (hA : Orthogonal A) (R : Tensor n)
    (u v : Vec n) :
    (∑ i, ∑ j, ricci (act A R) i j * u i * v j) =
      ∑ a, ∑ b, ricci R a b * pullVec A u a * pullVec A v b := by
  simp only [ricci_act hA, pullVec, Finset.sum_mul, Finset.mul_sum]
  rw [sum_exchange_pairs]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

lemma ricci_bound_act {A : Fin n → Fin n → ℝ} (hA : Orthogonal A)
    (R : Tensor n) (p : ℝ)
    (hR : ∀ v : Vec n, p * scalar R / (n : ℝ) * (∑ i, v i * v i) ≤
      ∑ i, ∑ j, ricci R i j * v i * v j) :
    ∀ v : Vec n, p * scalar (act A R) / (n : ℝ) * (∑ i, v i * v i) ≤
      ∑ i, ∑ j, ricci (act A R) i j * v i * v j := by
  intro v
  rw [scalar_act hA, ricci_form_act hA]
  simpa only [dot_pull hA] using hR (pullVec A v)

end Submission.Obl.SphereFlow__PIC2__bw_cone_orthogonal_invariant
