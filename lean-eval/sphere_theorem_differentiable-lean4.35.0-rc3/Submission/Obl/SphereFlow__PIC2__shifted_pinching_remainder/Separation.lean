import Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder.Algebra

namespace Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder

open scoped BigOperators

noncomputable def dot {n : ℕ} : Vec n →ₗ[ℝ] Vec n →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v => ∑ i, u i * v i
      map_add' := by intros; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intros
        simp [smul_eq_mul, ← Finset.mul_sum, mul_left_comm, mul_comm, mul_assoc] }
  map_add' := by
    intros
    ext v
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intros
    ext v
    simp [smul_eq_mul, ← Finset.mul_sum, mul_left_comm, mul_comm, mul_assoc]

lemma dot_apply {n : ℕ} (u v : Vec n) : dot u v = ∑ i, u i * v i := rfl

lemma dot_self_nonneg {n : ℕ} (u : Vec n) : 0 ≤ dot u u := by
  rw [dot_apply]
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (u i))

lemma dot_self_zero {n : ℕ} {u : Vec n} (hu : dot u u = 0) : u = 0 := by
  funext i
  have hi := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => mul_self_nonneg (u j))
    (Finset.mem_univ i)
  change u i * u i ≤ dot u u at hi
  change u i = 0
  rw [hu] at hi
  nlinarith [sq_nonneg (u i)]

lemma form_basis {n : ℕ} (R : Tensor n) (i j k l : Fin n) :
    form R (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (Pi.single l 1) = R i j k l := by
  classical
  simp [form_apply, Pi.single_apply, mul_ite, ite_mul]

/-- The orthonormal sectional evaluations separate algebraic curvature tensors. -/
lemma eq_zero_of_sectional_zero {n : ℕ} {R : Tensor n} (hR : Algebraic R)
    (hsec : ∀ u v : Vec n, dot u u = 1 → dot v v = 1 → dot u v = 0 →
      form R u v u v = 0) : R = 0 := by
  have hz : ∀ u v : Vec n, form R u v v u = 0 := by
    intro u v
    by_cases hu : dot u u = 0
    · rw [dot_self_zero hu]
      simp
    · have h := Submission.Obl.SphereFlow__sectional_gram_identity.gram_of_orthonormal
        (form R) (form_first hR) (form_last hR) (form_cyclic hR) dot
        (fun a b => by simp [dot_apply, mul_comm]) dot_self_nonneg
        (fun w hw a b c => by rw [dot_self_zero hw]; simp) 0
        (fun a b ha hb hab => by rw [form_last hR, hsec a b ha hb hab]; simp)
        u v hu
      simpa using h
  funext i j k l
  have h := Submission.Obl.SphereFlow__quarter_pinched_pic2.berger_identity
    (form R) (form_first hR) (form_last hR) (form_cyclic hR)
    (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (Pi.single l 1)
  simp only [hz, form_basis] at h
  change R i j k l = 0
  linarith

end Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder
