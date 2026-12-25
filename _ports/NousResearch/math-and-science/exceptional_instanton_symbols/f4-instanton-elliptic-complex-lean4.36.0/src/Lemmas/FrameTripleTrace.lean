import Lemmas.FrameTripleRat
namespace F4InstantonComplex
open FrameCert
theorem grade_cut (p : IncTuple 3) (a : Fin 3) : grade p = deg (p.val a) ^^^ grade (cut p a) := by
  rw [grade_pair]; have g : grade p = deg (p.val 0) ^^^ deg (p.val 1) ^^^ deg (p.val 2) := by simp [grade,deg,List.ofFn_succ]
  rw [g]; fin_cases a <;> simp only [cut,Function.comp_apply] <;> change _ = _ ^^^ (_ ^^^ _) <;> first | exact Nat.xor_assoc .. | (change _ = deg (p.val 1) ^^^ (deg (p.val 0) ^^^ deg (p.val 2)); ac_rfl) | (change _ = deg (p.val 2) ^^^ (deg (p.val 0) ^^^ deg (p.val 1)); ac_rfl)
theorem rat3_cross (p q : IncTuple 3) (h : grade p ≠ grade q) : ratFrame3 p q = 0 := by
  apply Finset.sum_eq_zero; intro b _; apply Finset.sum_eq_zero; intro a _; split
  next e => have n : grade (cut p a) ≠ grade (cut q b) := fun z => h (by rw [grade_cut p a,grade_cut q b,e,z]); rw [rat_cross _ _ n,mul_zero]
  next => rfl
theorem frame3_trace_rational : LinearMap.trace ℝ (Form 3) ((32 : ℝ) • frame3 - frame3.comp frame3) = ((∑ p : IncTuple 3, (32 * ratFrame3 p p - ∑ q : IncTuple 3, ratFrame3 p q * ratFrame3 q p) : ℚ) : ℝ) := (by
  have aux {ι : Type} [Fintype ι] (M : Matrix ι ι ℝ) (R : ι → ι → ℚ) (s : ι → ℝ)
      (hs : ∀ i, s i ≠ 0) (he : ∀ i j, s i * M i j = (R i j : ℝ) * s j) :
      Matrix.trace ((32 : ℝ) • M - M * M) =
        ((∑ i, (32 * R i i - ∑ j, R i j * R j i) : ℚ) : ℝ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply, Rat.cast_sum, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg₂ (· - ·)
    · apply congrArg ((32 : ℝ) * ·)
      apply mul_left_cancel₀ (hs i)
      exact (he i i).trans (mul_comm _ _)
    · apply Finset.sum_congr rfl
      intro j _
      apply mul_left_cancel₀ (hs i)
      rw [← mul_assoc, he i j, mul_assoc, he j i, ← mul_assoc, mul_comm (s i)]
  let b := (fbasis 3).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ b, map_sub, map_smul, LinearMap.toMatrix_comp b b b]
  refine aux (LinearMap.toMatrix b b frame3) ratFrame3 tripleScale ?_ ?_
  · intro i
    exact ne_of_gt (mul_pos (mul_pos (scale_pos _) (scale_pos _)) (scale_pos _))
  · intro i j
    simp only [b, frameMat_entry]
    exact frame3_rat_entry i j
  )
end F4InstantonComplex
