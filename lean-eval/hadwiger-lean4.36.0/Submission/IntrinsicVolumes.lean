import Submission.SteinerTheory

open LeanEval.ConvexGeometry
open scoped NNReal

namespace Submission

theorem linearIndependent_of_ball_homogeneous {n : ℕ}
    (v : Fin (n + 1) → valuations n)
    (homogeneous : ∀ i (r : ℝ≥0),
      (v i : ConvexBody (E n) → ℝ) (r • Helpers.unitBall n) =
        (r : ℝ) ^ (i : ℕ) *
          (v i : ConvexBody (E n) → ℝ) (Helpers.unitBall n))
    (unitBall_ne_zero : ∀ i,
      (v i : ConvexBody (E n) → ℝ) (Helpers.unitBall n) ≠ 0) :
    LinearIndependent ℝ v := by
  rw [linearIndependent_iff]
  intro l hl
  let p : Polynomial ℝ := ∑ i : Fin (n + 1),
    Polynomial.C (l i * (v i : ConvexBody (E n) → ℝ) (Helpers.unitBall n)) *
      Polynomial.X ^ (i : ℕ)
  have hp_eval (r : ℝ≥0) : p.eval (r : ℝ) = 0 := by
    have heval := congrArg
      (fun f : valuations n ↦ (f : ConvexBody (E n) → ℝ) (r • Helpers.unitBall n)) hl
    rw [Finsupp.linearCombination_apply,
      Finsupp.sum_fintype l (fun i a ↦ a • v i) (fun _ ↦ zero_smul ℝ _)] at heval
    have heval' : ∑ i, l i * (v i : ConvexBody (E n) → ℝ)
        (r • Helpers.unitBall n) = 0 := by
      simpa using heval
    calc
      p.eval (r : ℝ) = ∑ i, l i *
          (v i : ConvexBody (E n) → ℝ) (Helpers.unitBall n) *
            (r : ℝ) ^ (i : ℕ) := by
        simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      _ = ∑ i, l i * (v i : ConvexBody (E n) → ℝ)
          (r • Helpers.unitBall n) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [homogeneous]
        ring
      _ = 0 := heval'
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.infinite_range_of_injective NNReal.coe_injective).mono ?_
    rintro x ⟨r, rfl⟩
    simpa [Polynomial.IsRoot] using hp_eval r
  apply Finsupp.ext
  intro i
  have hcoeff := congrArg (Polynomial.lcoeff ℝ (i : ℕ)) hp
  have hproduct : l i * (v i : ConvexBody (E n) → ℝ) (Helpers.unitBall n) = 0 := by
    simpa only [p, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Fin.val_inj] using hcoeff
  exact (mul_eq_zero.mp hproduct).resolve_right (unitBall_ne_zero i)

theorem intrinsicValuation_linearIndependent (n : ℕ) :
    LinearIndependent ℝ (intrinsicValuation n) := by
  apply linearIndependent_of_ball_homogeneous (intrinsicValuation n)
  · intro i r
    exact intrinsicVolumeCandidate_scaled_unitBall n i r
  · intro i
    exact intrinsicVolumeCandidate_unitBall_ne_zero n i

end Submission
