import Submission.Obl.SphereFlow__PIC2__shifted_cone_step.Algebra

open scoped BigOperators

namespace Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse

open Submission.Obl.SphereFlow__PIC2__shifted_cone_step

variable {n : ℕ}

noncomputable def ric (R : Tensor n) (i j : Fin n) : ℝ := ∑ k, R i k j k

noncomputable def kulkarni (H : Fin n → Fin n → ℝ) : Tensor n := fun i j k l =>
  H i k * (if j = l then 1 else 0) - H i l * (if j = k then 1 else 0) -
  H j k * (if i = l then 1 else 0) + H j l * (if i = k then 1 else 0)

noncomputable def kn (R : Tensor n) : Tensor n := kulkarni (ric R)

lemma ric_symmetric {R : Tensor n} (hR : Alg R) (i j : Fin n) :
    ric R i j = ric R j i := by
  exact Finset.sum_congr rfl (fun k _ => hR.2.1 i k j k)

lemma alg_kulkarni (H : Fin n → Fin n → ℝ) (hH : ∀ i j, H i j = H j i) :
    Alg (kulkarni H) := by
  have hd (i j : Fin n) : (if i = j then (1 : ℝ) else 0) =
      (if j = i then 1 else 0) := by simp [eq_comm]
  refine ⟨?_, ?_, ?_⟩
  · intro i j k l
    simp only [kulkarni]
    ring
  · intro i j k l
    simp only [kulkarni]
    rw [hH k i, hH k j, hH l i, hH l j, hd l j, hd l i, hd k j, hd k i]
    ring
  · intro i j k l
    simp only [kulkarni]
    rw [hH j i, hH k i, hH k j, hd j i, hd k i, hd k j]
    ring

lemma alg_kn {R : Tensor n} (hR : Alg R) : Alg (kn R) :=
  alg_kulkarni (ric R) (ric_symmetric hR)

lemma ric_add (R S : Tensor n) (i j : Fin n) :
    ric (R + S) i j = ric R i j + ric S i j := by
  simp [ric, Finset.sum_add_distrib]

lemma ric_smul (c : ℝ) (R : Tensor n) (i j : Fin n) :
    ric (c • R) i j = c * ric R i j := by
  simp [ric, Finset.mul_sum]

lemma scal_eq_trace (R : Tensor n) : scal R = ∑ i, ric R i i := rfl

lemma scal_add (R S : Tensor n) : scal (R + S) = scal R + scal S := by
  simp [scal, Finset.sum_add_distrib]

lemma ric_kulkarni (H : Fin n → Fin n → ℝ) (i j : Fin n) :
    ric (kulkarni H) i j = ((n : ℝ) - 2) * H i j +
      (∑ k, H k k) * (if i = j then 1 else 0) := by
  simp only [ric, kulkarni, ite_true, mul_one, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_eq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases h : i = j <;> simp [h] <;> ring

lemma ric_kn (R : Tensor n) (i j : Fin n) :
    ric (kn R) i j = ((n : ℝ) - 2) * ric R i j +
      scal R * (if i = j then 1 else 0) := by
  exact ric_kulkarni (ric R) i j

lemma ric_round (i j : Fin n) :
    ric (round n) i j = ((n : ℝ) - 1) * (if i = j then 1 else 0) := by
  simp only [ric, SphereFlow__PIC2__shifted_cone_step.round, ite_true, mul_one, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h : (∑ k : Fin n, (if i = k then (1 : ℝ) else 0) *
      (if k = j then 1 else 0)) = (if i = j then 1 else 0) := by
    simp
  rw [h]
  ring

lemma scal_kn (R : Tensor n) : scal (kn R) = 2 * ((n : ℝ) - 1) * scal R := by
  simp only [scal_eq_trace, ric_kn, ite_true, mul_one, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

lemma scal_round : scal (round n) = (n : ℝ) * ((n : ℝ) - 1) := by
  simp [scal_eq_trace, ric_round]
  ring

lemma kn_add (R S : Tensor n) : kn (R + S) = kn R + kn S := by
  ext i j k l
  simp only [kn, kulkarni, ric_add, Pi.add_apply]
  ring

lemma kn_smul (c : ℝ) (R : Tensor n) : kn (c • R) = c • kn R := by
  ext i j k l
  simp only [kn, kulkarni, ric_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma kn_kn (R : Tensor n) :
    kn (kn R) = ((n : ℝ) - 2) • kn R + (2 * scal R) • round n := by
  ext i j k l
  change kulkarni (ric (kn R)) i j k l = _
  simp only [kulkarni, ric_kn]
  simp only [kn, kulkarni, SphereFlow__PIC2__shifted_cone_step.round,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma kn_round : kn (round n) = (2 * ((n : ℝ) - 1)) • round n := by
  ext i j k l
  simp only [kn, kulkarni, ric_round, SphereFlow__PIC2__shifted_cone_step.round, Pi.smul_apply, smul_eq_mul]
  ring

end Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse
