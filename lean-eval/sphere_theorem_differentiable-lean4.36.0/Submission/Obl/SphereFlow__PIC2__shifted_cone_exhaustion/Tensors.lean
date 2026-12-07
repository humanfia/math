import Mathlib

namespace Submission.Obl.SphereFlow__PIC2__shifted_cone_exhaustion

abbrev Tensor (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

noncomputable def round (n : ℕ) : Tensor n := fun i j k l =>
  (if i = k then 1 else 0) * (if j = l then 1 else 0) -
  (if i = l then 1 else 0) * (if j = k then 1 else 0)

noncomputable def action {n : ℕ} (A : Fin n → Fin n → ℝ) (R : Tensor n) : Tensor n :=
  fun i j k l => ∑ a, ∑ b, ∑ c, ∑ d, A i a * A j b * A k c * A l d * R a b c d

theorem action_add_smul {n : ℕ} (A : Fin n → Fin n → ℝ) (R S : Tensor n) (h : ℝ) :
    action A (R + h • S) = action A R + h • action A S := by
  ext i j k l
  simp only [action, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib]
  congr 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem action_round {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j, ∑ k, A i k * A j k = if i = j then 1 else 0) :
    action A (round n) = round n := by
  classical
  ext i j k l
  simp only [action, round, mul_sub, Finset.sum_sub_distrib]
  simp only [mul_ite, mul_zero, mul_one, Finset.sum_ite_eq, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mem_univ,
    ite_true]
  have h1 : (∑ a, ∑ b, A i a * A j b * A k a * A l b) =
      (∑ a, A i a * A k a) * (∑ b, A j b * A l b) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have h2 : (∑ a, ∑ b, A i a * A j b * A k b * A l a) =
      (∑ a, A i a * A l a) * (∑ b, A j b * A k b) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [h1, h2, hA, hA, hA, hA]
  simp only [mul_ite, mul_one, mul_zero]

theorem action_shift {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j, ∑ k, A i k * A j k = if i = j then 1 else 0)
    (R : Tensor n) (h : ℝ) :
    action A (R + h • round n) = action A R + h • round n := by
  rw [action_add_smul, action_round A hA]

noncomputable def scalar {n : ℕ} (R : Tensor n) : ℝ := ∑ i, ∑ j, R i j i j

theorem continuous_scalar (n : ℕ) : Continuous (scalar (n := n)) := by
  unfold scalar
  fun_prop

noncomputable def reaction {n : ℕ} (R : Tensor n) : Tensor n := fun i j k l =>
  ∑ p, ∑ q, (R i j p q * R k l p q + 2 * R i p k q * R j p l q -
    2 * R i p l q * R j p k q)

def Invariant {n : ℕ} (F : Set (Tensor n)) : Prop :=
  ∀ (R : ℝ → Tensor n) (T : ℝ), R 0 ∈ F →
    (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt R (reaction (R t)) (Set.Icc 0 T) t) →
    ∀ t ∈ Set.Icc 0 T, R t ∈ F

theorem invariant_sInter {n : ℕ} (S : Set (Set (Tensor n)))
    (hS : ∀ F ∈ S, Invariant F) : Invariant (⋂₀ S) := by
  intro R T hR hd t ht
  exact Set.mem_sInter.mpr fun F hF => hS F hF R T (Set.mem_sInter.mp hR F hF) hd t ht

end Submission.Obl.SphereFlow__PIC2__shifted_cone_exhaustion
