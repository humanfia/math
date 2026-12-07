import Submission.Obl.SphereFlow__sectional_gram_identity

set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder

open scoped BigOperators

abbrev Tensor (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ
abbrev Vec (n : ℕ) := Fin n → ℝ

def Algebraic {n : ℕ} (R : Tensor n) : Prop :=
  (∀ i j k l, R i j k l = -R j i k l) ∧
  (∀ i j k l, R i j k l = R k l i j) ∧
  ∀ i j k l, R i j k l + R j k i l + R k i j l = 0

noncomputable def form {n : ℕ} (R : Tensor n) :
    Vec n →ₗ[ℝ] Vec n →ₗ[ℝ] Vec n →ₗ[ℝ] Vec n →ₗ[ℝ] ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l,
    (LinearMap.proj i : Vec n →ₗ[ℝ] ℝ).smulRight
      ((LinearMap.proj j : Vec n →ₗ[ℝ] ℝ).smulRight
        ((LinearMap.proj k : Vec n →ₗ[ℝ] ℝ).smulRight
          ((LinearMap.proj l : Vec n →ₗ[ℝ] ℝ).smulRight (R i j k l))))
lemma form_apply {n : ℕ} (R : Tensor n) (u v w z : Vec n) :
    form R u v w z = ∑ i, ∑ j, ∑ k, ∑ l, R i j k l * u i * v j * w k * z l := by
  simp only [form, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    LinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

lemma form_first {n : ℕ} {R : Tensor n} (hR : Algebraic R) (u v w z : Vec n) :
    form R u v w z = -form R v u w z := by
  simp only [form_apply, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [hR.1 i j k l]
  ring

lemma form_last {n : ℕ} {R : Tensor n} (hR : Algebraic R) (u v w z : Vec n) :
    form R u v w z = -form R u v z w := by
  simp only [form_apply, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  have h : R i j k l = -R i j l k := by
    rw [hR.2.1 i j k l, hR.1 k l i j, hR.2.1 l k i j]
  rw [h]
  ring

lemma form_cyclic {n : ℕ} {R : Tensor n} (hR : Algebraic R) (u v w z : Vec n) :
    form R u v w z + form R v w u z + form R w u v z = 0 := by
  have h2 : form R v w u z =
      ∑ i, ∑ j, ∑ k, ∑ l, R j k i l * u i * v j * w k * z l := by
    simp only [form_apply]
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have h3 : form R w u v z =
      ∑ i, ∑ j, ∑ k, ∑ l, R k i j l * u i * v j * w k * z l := by
    simp only [form_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [h2, h3, form_apply]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro l _
  have h := hR.2.2 i j k l
  linear_combination (u i * v j * w k * z l) * h

end Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder
