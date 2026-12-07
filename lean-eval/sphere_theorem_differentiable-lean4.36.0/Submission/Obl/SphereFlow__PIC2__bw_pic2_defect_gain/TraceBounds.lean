import Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain.Positive
import Submission.Obl.SphereFlow__PIC2__pic2_sectional_nonneg
import Submission.Obl.SphereFlow__PIC2__nonneg_sectional_trace_bounds

open scoped BigOperators

namespace Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain

open Submission.Obl.SphereFlow__PIC2__shifted_cone_step
open Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse
open Submission.Obl.SphereFlow__PIC2__strict_pic2_margin (test PIC)

variable {n : ℕ}

lemma scalar_pos (hn : 4 ≤ n) {R : Tensor n} (hR : PIC R) (hne : R ≠ 0) :
    0 < scal R := by
  have hpic := hR.2
  simp only [test, SphereFlow__PIC2__shifted_pinching_remainder.form_apply] at hpic
  have hsec := Submission.SphereFlow.PIC2.pic2_sectional_nonneg n hn R hpic
  have hbound := Submission.SphereFlow.PIC2.nonneg_sectional_trace_bounds n (by omega) R hR.1 hsec
  by_contra hnpos
  have hz : scal R = 0 := le_antisymm (le_of_not_gt hnpos) hbound.1
  apply hne
  apply SphereFlow__PIC2__shifted_pinching_remainder.eq_zero_of_sectional_zero hR.1
  intro u v hu hv huv
  have hl := hsec u v hu hv huv
  have hr := hbound.2.1 u v hu hv huv
  change _ ≤ scal R at hr
  rw [hz] at hr
  simpa only [SphereFlow__PIC2__shifted_pinching_remainder.form_apply] using le_antisymm hr hl

lemma normSq_nonneg (H : Fin n → Fin n → ℝ) : 0 ≤ normSq H :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma entry_sq_le (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosSemidef) (i j : Fin n) :
    H i j * H i j ≤ H i i * H j j := by
  classical
  have hp (t : ℝ) : 0 ≤ H i i * (t * t) + (2 * H i j) * t + H j j := by
    have h := hH.dotProduct_mulVec_nonneg (t • Pi.single i 1 + Pi.single j 1)
    simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      star_trivial, Pi.single_apply, mul_add, add_mul, Finset.sum_add_distrib] at h
    simp only [mul_ite, ite_mul, one_mul, mul_one, mul_zero, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    rw [symmetric_of_posSemidef H hH j i] at h
    convert h using 1 <;> ring
  have hd := discrim_le_zero hp
  unfold discrim at hd
  nlinarith

lemma normSq_le_trace_sq (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosSemidef) :
    normSq H ≤ (∑ i, H i i) ^ 2 := by
  calc
    normSq H ≤ ∑ i, ∑ j, H i i * H j j := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact entry_sq_le H hH i j
    _ = (∑ i, H i i) ^ 2 := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      ring

lemma shift_symmetric (H : Fin n → Fin n → ℝ) (hH : ∀ i j, H i j = H j i)
    (c : ℝ) (i j : Fin n) : shift H c i j = shift H c j i := by
  simp only [shift, ident, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hH i j]
  simp [eq_comm]

lemma shift_posSemidef (H : Fin n → Fin n → ℝ) (hH : ∀ i j, H i j = H j i)
    (c : ℝ) (hp : ∀ v : Fin n → ℝ,
      c * (∑ i, v i * v i) ≤ ∑ i, ∑ j, H i j * v i * v j) :
    Matrix.PosSemidef (shift H c) := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.isHermitian_iff_isSymm.mpr
    ext i j
    exact shift_symmetric H hH c j i
  · intro v
    have h := sub_nonneg.mpr (hp v)
    convert h using 1
    simp only [dotProduct, Matrix.mulVec, star_trivial, shift, ident,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_sub,
      Finset.sum_sub_distrib, Finset.mul_sum]
    simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    · apply Finset.sum_congr rfl
      intro i _
      ring

lemma trace_shift (H : Fin n → Fin n → ℝ) (c : ℝ) :
    (∑ i, shift H c i i) = (∑ i, H i i) - (n : ℝ) * c := by
  simp [shift, ident, Finset.sum_sub_distrib]

lemma traceless_norm_bound (H : Fin n → Fin n → ℝ) (μ q : ℝ)
    (htrace : (∑ i, H i i) = (n : ℝ) * μ)
    (hP : Matrix.PosSemidef (shift H ((1 - q) * μ))) :
    normSq (shift H μ) ≤ (n : ℝ) * ((n : ℝ) - 1) * q ^ 2 * μ ^ 2 := by
  have h := normSq_le_trace_sq (shift H ((1 - q) * μ)) hP
  rw [normSq_shift, trace_shift, htrace] at h
  rw [normSq_shift, htrace]
  nlinarith only [h]

end Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain
