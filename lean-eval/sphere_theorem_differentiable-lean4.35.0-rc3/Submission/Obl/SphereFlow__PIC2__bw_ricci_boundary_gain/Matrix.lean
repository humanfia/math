import Mathlib

namespace Submission.Obl.SphereFlow__PIC2__bw_ricci_boundary_gain

open scoped BigOperators MatrixOrder
open Matrix

variable {n : ℕ}

noncomputable def qform (H : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, H i j * v i * v j

noncomputable def pairing (H K : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, H i j * K i j

lemma qform_eq_dot (H : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    qform H v = star v ⬝ᵥ (H *ᵥ v) := by
  simp [qform, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_comm, mul_left_comm]

lemma posSemidef_of_qform {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : ∀ i j, H i j = H j i) (h : ∀ v, 0 ≤ qform H v) : H.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => by simpa [qform_eq_dot] using h v⟩
  exact Matrix.isHermitian_iff_isSymm.mpr (funext fun i => funext fun j => hH j i)

lemma qform_sub_id (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (v : Fin n → ℝ) :
    qform (H - lam • (1 : Matrix (Fin n) (Fin n) ℝ)) v =
      qform H v - lam * (∑ i, v i * v i) := by
  simp [qform, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib,
    mul_ite, ite_mul, Finset.mul_sum, mul_assoc]

lemma active_eigenvector {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : ∀ i j, H i j = H j i) {lam : ℝ}
    (hp : ∀ v, lam * (∑ i, v i * v i) ≤ qform H v)
    {v : Fin n → ℝ} (hv : ∑ i, v i * v i = 1) (he : qform H v = lam) :
    ∀ i, (∑ j, H i j * v j) = lam * v i := by
  have hA : (H - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    apply posSemidef_of_qform
    · intro i j
      simp [Matrix.one_apply, hH i j, eq_comm]
    · intro w
      rw [qform_sub_id]
      exact sub_nonneg.mpr (hp w)
  have hz : (H - lam • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v = 0 :=
    hA.dotProduct_mulVec_zero_iff.mp (by rw [← qform_eq_dot, qform_sub_id, hv, he]; ring)
  intro i
  have hi := congrFun hz i
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  exact sub_eq_zero.mp hi

lemma pairing_nonneg {H K : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) (hK : K.PosSemidef) : 0 ≤ pairing H K := by
  have h := (hH.conjTranspose_mul_mul_same (CFC.sqrt K)).trace_nonneg
  have hs : (CFC.sqrt K).conjTranspose = CFC.sqrt K :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)).isHermitian.eq
  rw [hs, Matrix.trace_mul_cycle,
    CFC.sqrt_mul_sqrt_self K hK.nonneg] at h
  have heq : (K * H).trace = pairing H K := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pairing]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hij : H j i = H i j := by simpa using congrFun (congrFun hH.isHermitian.eq i) j
    rw [hij, mul_comm]
  rwa [heq] at h

lemma pairing_lower {H M : Matrix (Fin n) (Fin n) ℝ}
    (hH : ∀ i j, H i j = H j i) (hM : M.PosSemidef) {lam : ℝ}
    (hp : ∀ v, lam * (∑ i, v i * v i) ≤ qform H v) :
    lam * (∑ i, M i i) ≤ pairing M H := by
  have hA : (H - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    apply posSemidef_of_qform
    · intro i j
      simp [Matrix.one_apply, hH i j, eq_comm]
    · intro w
      rw [qform_sub_id]
      exact sub_nonneg.mpr (hp w)
  have h := pairing_nonneg hM hA
  have heq : pairing M (H - lam • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      pairing M H - lam * ∑ i, M i i := by
    simp [pairing, Matrix.one_apply, mul_sub, Finset.sum_sub_distrib, mul_ite,
      Finset.mul_sum, mul_comm]
  rw [heq] at h
  linarith

lemma strict_square_bound {H : Matrix (Fin n) (Fin n) ℝ} {r lam : ℝ}
    (ht : ∑ i, H i i = (n : ℝ) * r)
    {v : Fin n → ℝ} (hv : ∑ i, v i * v i = 1)
    (he : qform H v = lam) (hlam : lam ≠ r) :
    (n : ℝ) * r^2 < ∑ i, ∑ j, (H i j)^2 := by
  let D : Matrix (Fin n) (Fin n) ℝ := H - r • 1
  have hD : D ≠ 0 := by
    intro h
    have hh : qform D v = 0 := by simp [h, qform]
    rw [qform_sub_id, hv, he, mul_one] at hh
    exact hlam (sub_eq_zero.mp hh)
  have hpos : 0 < ∑ i, ∑ j, (D i j)^2 := by
    apply lt_of_le_of_ne
    · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    · intro h
      apply hD
      ext i j
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (D i j))).mp h.symm i
        (Finset.mem_univ i)
      have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (D i j))).mp
        hi j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hij
  have hd (i j : Fin n) : (D i j)^2 =
      (H i j)^2 - 2*r*(if i=j then H i i else 0) + (if i=j then r^2 else 0) := by
    by_cases hij : i = j <;> simp [D, Matrix.one_apply, hij] <;> ring
  simp only [hd, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum] at hpos
  simp only [← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ht] at hpos
  nlinarith

lemma pairing_add_left (A B C : Matrix (Fin n) (Fin n) ℝ) :
    pairing (A+B) C = pairing A C + pairing B C := by
  simp [pairing, add_mul, Finset.sum_add_distrib]

lemma pairing_add_right (A B C : Matrix (Fin n) (Fin n) ℝ) :
    pairing A (B+C) = pairing A B + pairing A C := by
  simp [pairing, mul_add, Finset.sum_add_distrib]

lemma pairing_sub_left (A B C : Matrix (Fin n) (Fin n) ℝ) :
    pairing (A-B) C = pairing A C - pairing B C := by
  simp [pairing, sub_mul, Finset.sum_sub_distrib]

lemma pairing_smul_left (c : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    pairing (c • A) B = c*pairing A B := by
  simp [pairing, Finset.mul_sum, mul_assoc]

lemma pairing_smul_right (c : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    pairing A (c • B) = c*pairing A B := by
  simp [pairing, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

lemma pairing_one_left (A : Matrix (Fin n) (Fin n) ℝ) :
    pairing 1 A = ∑ i, A i i := by simp [pairing, Matrix.one_apply, ite_mul]

lemma pairing_one_right (A : Matrix (Fin n) (Fin n) ℝ) :
    pairing A 1 = ∑ i, A i i := by simp [pairing, Matrix.one_apply, mul_ite]

lemma pairing_outer (v : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    pairing (fun i j => v i*v j) A = qform A v := by
  simp [pairing, qform, mul_comm, mul_left_comm, mul_assoc]

lemma pairing_self (A : Matrix (Fin n) (Fin n) ℝ) :
    pairing A A = ∑ i, ∑ j, (A i j)^2 := by simp [pairing, pow_two]

lemma squares_affine (H : Matrix (Fin n) (Fin n) ℝ) (u d : ℝ) :
    (∑ i, ∑ j, (u*H i j+d*(if i=j then 1 else 0))^2) =
      u^2*(∑ i, ∑ j, (H i j)^2)+2*u*d*(∑ i, H i i)+(n : ℝ)*d^2 := by
  have he (i j : Fin n) : (u*H i j+d*(if i=j then 1 else 0))^2 =
      u^2*(H i j)^2+2*u*d*(if i=j then H i i else 0)+(if i=j then d^2 else 0) := by
    by_cases h : i = j <;> simp [h] <;> ring
  simp only [he]
  simp [Finset.sum_add_distrib, ← Finset.mul_sum]

end Submission.Obl.SphereFlow__PIC2__bw_ricci_boundary_gain
