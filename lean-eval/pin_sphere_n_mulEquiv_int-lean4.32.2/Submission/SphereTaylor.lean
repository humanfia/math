import Submission.RealMatrixComponents

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace Submission.SphereTaylor

open Filter Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem toEuclideanLin_norm_le
    (A : Matrix n n ℝ) (v : EuclideanSpace ℝ n) :
    ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  exact
    (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A).le_opNorm v

/-- An invertible real matrix expands every vector by at least one fixed
positive multiple of its norm. -/
theorem exists_pos_lower_norm_bound [Nonempty n]
    (A : Matrix n n ℝ) (hA : A.det ≠ 0) :
    ∃ c : ℝ, 0 < c ∧
      ∀ v : EuclideanSpace ℝ n,
        c * ‖v‖ ≤ ‖A.toEuclideanLin v‖ := by
  have hunit : IsUnit A.det :=
    isUnit_iff_ne_zero.mpr hA
  let C : ℝ := max ‖A⁻¹‖ 1
  have hC : 0 < C :=
    zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨C⁻¹, inv_pos.mpr hC, ?_⟩
  intro v
  have hinv_apply :
      (A⁻¹).toEuclideanLin (A.toEuclideanLin v) = v := by
    ext i
    change
      ((A⁻¹ *ᵥ (A *ᵥ WithLp.ofLp v)) i) =
        WithLp.ofLp v i
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit,
      Matrix.one_mulVec]
  have hbound :
      ‖v‖ ≤ ‖A⁻¹‖ * ‖A.toEuclideanLin v‖ := by
    calc
      ‖v‖ = ‖(A⁻¹).toEuclideanLin (A.toEuclideanLin v)‖ := by
        rw [hinv_apply]
      _ ≤ ‖A⁻¹‖ * ‖A.toEuclideanLin v‖ :=
        toEuclideanLin_norm_le _ _
  have hboundC :
      ‖v‖ ≤ C * ‖A.toEuclideanLin v‖ :=
    hbound.trans <|
      mul_le_mul_of_nonneg_right
        (le_max_left ‖A⁻¹‖ 1) (norm_nonneg _)
  rw [inv_mul_le_iff₀ hC]
  exact hboundC

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The defining little-oh estimate for a Fréchet derivative, in the
pointwise norm form used by the local straight-line homotopy. -/
theorem eventually_norm_taylor_error_le
    {f : E → F} {f' : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f f' x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x,
      ‖f y - f x - f' (y - x)‖ ≤ ε * ‖y - x‖ :=
  hf.isLittleO.bound hε

/-- A ball version of the quantitative first-order Taylor estimate. -/
theorem exists_ball_taylor_error_le
    {f : E → F} {f' : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f f' x) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧
      ∀ y, dist y x < r →
        ‖f y - f x - f' (y - x)‖ ≤ ε * ‖y - x‖ := by
  obtain ⟨r, hr, hbound⟩ :=
    Metric.eventually_nhds_iff_ball.mp
      (eventually_norm_taylor_error_le hf hε)
  exact ⟨r, hr, fun y hy =>
    hbound y (by simpa [Metric.mem_ball, dist_comm] using hy)⟩

end Submission.SphereTaylor
