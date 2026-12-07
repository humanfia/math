import Submission.Obl.SphereFlow__PIC2__bw_cone_orthogonal_invariant.Contractions

open scoped BigOperators

namespace Submission.Obl.SphereFlow__PIC2__bw_cone_orthogonal_invariant

open Submission.Obl.SphereFlow__PIC2__flat_extension_model

noncomputable section

variable {n : ℕ}

def matrixAct (A H : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ a, ∑ b, A i a * A j b * H a b

def liftMetric (H : Fin n → Fin n → ℝ) : Tensor n := fun i j k l =>
  H i k * (if j = l then 1 else 0)

lemma act_add (A : Fin n → Fin n → ℝ) (R S : Tensor n) :
    act A (R + S) = act A R + act A S := by
  ext i j k l
  simp [act, mul_add, Finset.sum_add_distrib]

lemma act_sub (A : Fin n → Fin n → ℝ) (R S : Tensor n) :
    act A (R - S) = act A R - act A S := by
  ext i j k l
  simp [act, mul_sub, Finset.sum_sub_distrib]

lemma act_smul (A : Fin n → Fin n → ℝ) (c : ℝ) (R : Tensor n) :
    act A (c • R) = c • act A R := by
  ext i j k l
  simp only [act, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro d _
  ring

lemma act_swap_first (A : Fin n → Fin n → ℝ) (R : Tensor n) (i j k l : Fin n) :
    act A (fun a b c d => R b a c d) i j k l = act A R j i k l := by
  unfold act
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro d _
  ring

lemma act_swap_last (A : Fin n → Fin n → ℝ) (R : Tensor n) (i j k l : Fin n) :
    act A (fun a b c d => R a b d c) i j k l = act A R i j l k := by
  unfold act
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro d _
  ring

lemma act_liftMetric {A : Fin n → Fin n → ℝ} (hA : Orthogonal A)
    (H : Fin n → Fin n → ℝ) (i j k l : Fin n) :
    act A (liftMetric H) i j k l = matrixAct A H i k * (if j = l then 1 else 0) := by
  calc
    _ = ∑ a, ∑ b, ∑ c, A i a * A j b * A k c * A l b * H a c := by
      simp only [act, liftMetric, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = (∑ a, ∑ c, A i a * A k c * H a c) * (∑ b, A j b * A l b) := by
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c _
      apply Finset.sum_congr rfl; intro b _
      ring
    _ = _ := by rw [hA j l]; rfl

lemma act_wedgeMetric {A : Fin n → Fin n → ℝ} (hA : Orthogonal A)
    (H : Fin n → Fin n → ℝ) :
    act A (wedgeMetric H) = wedgeMetric (matrixAct A H) := by
  have h : wedgeMetric H = liftMetric H - (fun a b c d => liftMetric H a b d c) -
      (fun a b c d => liftMetric H b a c d) + (fun a b c d => liftMetric H b a d c) := rfl
  rw [h, act_add, act_sub, act_sub]
  ext i j k l
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [act_swap_last A (liftMetric H), act_swap_first A (liftMetric H),
    act_swap_first A (fun a b c d => liftMetric H a b d c), act_swap_last A (liftMetric H)]
  simp only [act_liftMetric hA, wedgeMetric]

lemma matrixAct_identity {A : Fin n → Fin n → ℝ} (hA : Orthogonal A) (i j : Fin n) :
    matrixAct A (fun a b => if a = b then 1 else 0) i j = if i = j then 1 else 0 := by
  simpa [matrixAct] using hA i j

lemma act_metricTensor {A : Fin n → Fin n → ℝ} (hA : Orthogonal A) :
    act A (metricTensor n) = metricTensor n := by
  let H : Fin n → Fin n → ℝ := fun a b => if a = b then 1 else 0
  have h : metricTensor n = liftMetric H - (fun a b c d => liftMetric H a b d c) := rfl
  rw [h, act_sub]
  ext i j k l
  simp only [Pi.sub_apply]
  rw [act_swap_last A (liftMetric H)]
  simp only [act_liftMetric hA, H, matrixAct_identity hA, liftMetric]

lemma act_deformation {A : Fin n → Fin n → ℝ} (hA : Orthogonal A)
    (α β : ℝ) (R : Tensor n) :
    act A (deformation α β R) = deformation α β (act A R) := by
  have hric : matrixAct A (ricci R) = ricci (act A R) := by
    ext i j
    exact (ricci_act hA R i j).symm
  simp only [deformation, act_add, act_smul, act_wedgeMetric hA, act_metricTensor hA,
    scalar_act hA, hric]

end
end Submission.Obl.SphereFlow__PIC2__bw_cone_orthogonal_invariant
