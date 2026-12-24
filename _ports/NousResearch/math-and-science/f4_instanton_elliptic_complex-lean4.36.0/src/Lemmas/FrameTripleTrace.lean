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
  have aux (k : ℕ) (f : Form k →ₗ[ℝ] Form k) (r : IncTuple k → IncTuple k → ℚ)
      (s : IncTuple k → ℝ) (hs : ∀ i, s i ≠ 0)
      (he : ∀ i j, s i * f (formUnit j) i = (r i j : ℝ) * s j) :
      LinearMap.trace ℝ (Form k) ((32 : ℝ) • f - f.comp f) =
        ((∑ i : IncTuple k, (32 * r i i - ∑ j : IncTuple k, r i j * r j i) : ℚ) : ℝ) := by
    have diag (i : IncTuple k) : f (formUnit i) i = (r i i : ℝ) := by
      apply mul_left_cancel₀ (hs i)
      exact (he i i).trans (mul_comm _ _)
    have prod (i j : IncTuple k) : f (formUnit j) i * f (formUnit i) j =
        (r i j : ℝ) * (r j i : ℝ) := by
      apply mul_left_cancel₀ (mul_ne_zero (hs i) (hs j))
      rw [mul_mul_mul_comm (s i) (s j), he i j, he j i,
        mul_mul_mul_comm (r i j : ℝ) (s j), mul_comm (s j) (s i),
        mul_comm ((r i j : ℝ) * (r j i : ℝ))]
    rw [LinearMap.trace_eq_matrix_trace ℝ (fbasis k).toBasis, map_sub, map_smul,
      LinearMap.toMatrix_comp (fbasis k).toBasis (fbasis k).toBasis (fbasis k).toBasis,
      Matrix.trace, Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.diag_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, frameMat_entry, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat,
      Rat.cast_sum, prod, diag]
  have hs (i : IncTuple 3) : tripleScale i ≠ 0 := by
    unfold tripleScale
    exact ne_of_gt (mul_pos (mul_pos (scale_pos _) (scale_pos _)) (scale_pos _))
  exact aux 3 frame3 ratFrame3 tripleScale hs frame3_rat_entry
  )
end F4InstantonComplex
