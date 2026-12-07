import Submission.Obl.iharm_bad_fit_nonaffine_limit.Geometry

set_option autoImplicit false

namespace Submission.Obl.iharm_bad_fit_nonaffine_limit

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A sufficiently accurate affine normalized approximation gives a physical cylinder fit. -/
theorem good_fit_of_close (U : F → ℝ) (z : F) (r l c : ℝ) (Q : (E × ℝ) ≃L[ℝ] F)
    (w : E × ℝ → ℝ) (p : E) (q : ℝ)
    (hr : 0 < r) (hl : 0 < l) (hc : 0 < c) (hl1 : l ≤ 1) (hq : |l * q| ≤ 1 / 2)
    (hQ : ∀ x t, ‖Q (x,t)‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2)
    (hU : ∀ x t, U (z + r • Q (Real.sqrt l • x, t)) =
      U z + r * c * (t + l * w (x,t)))
    (hclose : ∀ x t, ‖x‖ ≤ 2 * ‖p‖ + 1 → |t| ≤ 4 →
      c * |w (x,t) - (inner ℝ p x + q * t)| ≤ 1) :
    ∃ (N : F) (d : ℝ), ‖N‖ = 1 ∧ 0 < d ∧ ∀ Z : F,
      |inner ℝ N (Z - z)| ≤ r →
      ‖Z - z - inner ℝ N (Z - z) • N‖ ≤ Real.sqrt l * r →
      |U Z - U z - d * inner ℝ N (Z - z)| ≤ l * r := by
  let V := Q (Real.sqrt l • p, 1 + l * q)
  have hn : 0 < ‖V‖ := by
    have hh := (coordinate_norm_le Q hQ (Real.sqrt l • p) (1 + l * q)).2
    change |1 + l * q| ≤ ‖V‖ at hh
    have hqq := (abs_le.mp hq).1
    linarith [le_abs_self (1 + l * q)]
  let N := ‖V‖⁻¹ • V
  refine ⟨N, c * ‖V‖, ?_, mul_pos hc hn, ?_⟩
  · dsimp [N]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  intro Z hlong htrans
  let y := Q.symm (r⁻¹ • (Z - z))
  let x := (Real.sqrt l)⁻¹ • y.1
  let t := y.2
  have hs : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl
  have hcoords : (Real.sqrt l • x, t) = y := by
    dsimp [x, t]
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hdisp : Z - z = r • Q (Real.sqrt l • x, t) := by
    rw [hcoords]
    dsimp [y]
    rw [Q.apply_symm_apply, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hbox := cylinder_box Q hQ p x q t l r (inner ℝ N (Z-z))
    hl hl1 hr hq hlong (by simpa only [← hdisp] using htrans)
  have hinner : inner ℝ V (Q (Real.sqrt l • x, t)) =
      l * inner ℝ p x + (1 + l * q) * t := by
    dsimp [V]
    rw [inner_coordinates Q hQ, real_inner_smul_left, real_inner_smul_right]
    calc
      _ = (Real.sqrt l) ^ 2 * inner ℝ p x + (1 + l * q) * t := by ring
      _ = _ := by rw [Real.sq_sqrt hl.le]
  have hlin : (c * ‖V‖) * inner ℝ N (Z - z) =
      r * c * (t + l * (inner ℝ p x + q * t)) := by
    rw [hdisp]
    dsimp [N]
    rw [real_inner_smul_left, real_inner_smul_right, hinner]
    field_simp
    ring
  have hz : Z = z + r • Q (Real.sqrt l • x, t) := by rw [← hdisp]; abel
  have hu : U Z = U z + r * c * (t + l * w (x,t)) := by rw [hz, hU]
  have hres : U Z - U z - (c * ‖V‖) * inner ℝ N (Z - z) =
      r * l * (c * (w (x,t) - (inner ℝ p x + q * t))) := by
    rw [hu, hlin]
    ring
  rw [hres, abs_mul, abs_of_pos (mul_pos hr hl), abs_mul, abs_of_pos hc]
  calc
    r * l * (c * |w (x,t) - (inner ℝ p x + q * t)|) ≤ r * l * 1 :=
      mul_le_mul_of_nonneg_left (hclose x t hbox.1 hbox.2) (mul_pos hr hl).le
    _ = l * r := by ring

end Submission.Obl.iharm_bad_fit_nonaffine_limit
