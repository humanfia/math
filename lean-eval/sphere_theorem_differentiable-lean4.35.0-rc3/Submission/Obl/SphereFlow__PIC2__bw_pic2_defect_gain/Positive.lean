import Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain.TensorTests

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

namespace Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain

open Submission.Obl.SphereFlow__PIC2__shifted_cone_step
open Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse
open Submission.Obl.SphereFlow__PIC2__strict_pic2_margin (test Frame)

variable {n : ℕ}

noncomputable def tensorProduct (H G : Fin n → Fin n → ℝ) : Tensor n :=
  fun i j k l => H i k * G j l

noncomputable def symmetricProduct (H G : Fin n → Fin n → ℝ) : Tensor n :=
  fun i j k l => H i k * G j l - H i l * G j k - H j k * G i l + H j l * G i k

lemma tpair_transpose (H G A B : Fin n → Fin n → ℝ) :
    tpair (tensorProduct H G) (fun i j => A j i) B =
      tpair (tensorProduct G H) A (fun i j => B j i) := by
  simp only [tpair, tensorProduct]
  rw [Finset.sum_comm]
  conv_rhs => arg 2; ext i; arg 2; ext j; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

lemma tpair_symmetricProduct (H G A B : Fin n → Fin n → ℝ) :
    tpair (symmetricProduct H G) A B =
      tpair (tensorProduct H G) A B - tpair (tensorProduct H G) A (fun i j => B j i) +
      tpair (tensorProduct G H) A B - tpair (tensorProduct G H) A (fun i j => B j i) := by
  have hswap (H G : Fin n → Fin n → ℝ) :
      tpair (tensorProduct H G) A (fun i j => B j i) =
      ∑ i, ∑ j, ∑ k, ∑ l, H i l * G j k * A i j * B k l := by
    simp only [tpair, tensorProduct]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
  rw [hswap, hswap]
  simp only [tpair, tensorProduct, symmetricProduct,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

lemma tpair_symmetricProduct_eq (H G A : Fin n → Fin n → ℝ) :
    tpair (symmetricProduct H G) A A =
      tpair (tensorProduct H G) (A + (-1 : ℝ) • (fun i j => A j i))
        (A + (-1 : ℝ) • (fun i j => A j i)) := by
  simp only [tpair_symmetricProduct, tpair_add_left, tpair_add_right,
    tpair_smul_left, tpair_smul_right]
  simp only [tpair_transpose]
  ring

lemma tpair_product_nonneg (H G : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosSemidef) (hG : G.PosSemidef) (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ tpair (tensorProduct H G) A A := by
  have h := (hH.kronecker hG).dotProduct_mulVec_nonneg (fun p => A p.1 p.2)
  simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, star_trivial,
    Fintype.sum_prod_type, Finset.mul_sum] at h
  convert h using 1
  simp only [tpair, tensorProduct]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

lemma tpair_symmetricProduct_nonneg (H G : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosSemidef) (hG : G.PosSemidef) (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ tpair (symmetricProduct H G) A A := by
  rw [tpair_symmetricProduct_eq]
  exact tpair_product_nonneg H G hH hG _

lemma alg_wedge (H : Fin n → Fin n → ℝ) (hH : ∀ i j, H i j = H j i) :
    Alg (wedge H) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j k l
    simp only [wedge]
    ring
  · intro i j k l
    simp only [wedge]
    rw [hH k i, hH l j, hH k j, hH l i]
    ring
  · intro i j k l
    simp only [wedge]
    rw [hH j i, hH k i, hH k j]
    ring

lemma symmetric_of_posSemidef (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosSemidef)
    (i j : Fin n) : H i j = H j i :=
  (congrFun (congrFun hH.isHermitian.isSymm i) j).symm

lemma test_wedge_nonneg (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosSemidef)
    (e : Frame n) (x y : ℝ) : 0 ≤ test (wedge H) e x y := by
  apply test_nonneg_of_operator (alg_wedge H (symmetric_of_posSemidef H hH))
  intro A
  have h := tpair_symmetricProduct_nonneg H H hH hH A
  have heq : tpair (symmetricProduct H H) A A = 2 * tpair (wedge H) A A := by
    simp only [tpair, symmetricProduct, wedge, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [heq] at h
  linarith

lemma test_kulkarni_nonneg (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosSemidef)
    (e : Frame n) (x y : ℝ) : 0 ≤ test (kulkarni H) e x y := by
  apply test_nonneg_of_operator (alg_kulkarni H (symmetric_of_posSemidef H hH))
  intro A
  exact tpair_symmetricProduct_nonneg H (1 : Matrix (Fin n) (Fin n) ℝ) hH
    Matrix.PosSemidef.one A

lemma square_posSemidef (H : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.PosSemidef (square H) := by
  have heq : square H = H * H.conjTranspose := by
    ext i j
    simp [square, Matrix.mul_apply]
  rw [heq]
  exact Matrix.posSemidef_self_mul_conjTranspose H

end Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain
