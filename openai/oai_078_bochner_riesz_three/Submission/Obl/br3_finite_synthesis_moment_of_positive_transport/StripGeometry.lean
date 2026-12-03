import Submission.Obl.br3_finite_synthesis_moment_of_positive_transport.TangentRows

namespace Submission.Obl.br3_finite_synthesis_moment_of_positive_transport

/-- The unit tangent of the oriented frame. -/
noncomputable def frameTangent (U : Plane →ₗᵢ[ℝ] Plane) : Plane :=
  (U.toLinearIsometryEquiv rfl).symm (EuclideanSpace.single 0 1)

theorem apply_frameTangent (U : Plane →ₗᵢ[ℝ] Plane) :
    U (frameTangent U) = EuclideanSpace.single 0 1 :=
  (U.toLinearIsometryEquiv rfl).apply_symm_apply _

theorem norm_frameTangent (U : Plane →ₗᵢ[ℝ] Plane) : ‖frameTangent U‖ = 1 := by
  rw [← U.norm_map, apply_frameTangent]
  simp

/-- The source centers differ from their tangent displacement by at most the
combined normal strip widths. -/
theorem strip_center_residual_le (U : Plane →ₗᵢ[ℝ] Plane) (v₀ V V' : Plane)
    {s W : ℝ} (hs : 0 ≤ s) (hW : 0 ≤ W)
    (hV : |(U (V - v₀)) 1| ≤ W * s) (hV' : |(U (V' - v₀)) 1| ≤ W * s) :
    ‖V - V' - (((U (V - v₀)) 0 - (U (V' - v₀)) 0) • frameTangent U)‖ ≤ 2 * W * s := by
  let t := (U (V - v₀)) 0 - (U (V' - v₀)) 0
  have hsplit : U (V - V') = U (V - v₀) - U (V' - v₀) := by
    rw [← map_sub]
    congr 1
    abel
  have h0 : (U (V - V' - t • frameTangent U)) 0 = 0 := by
    rw [map_sub, map_smul, apply_frameTangent, hsplit]
    simp [t]
  have h1 : (U (V - V' - t • frameTangent U)) 1 =
      (U (V - v₀)) 1 - (U (V' - v₀)) 1 := by
    rw [map_sub, map_smul, apply_frameTangent, hsplit]
    simp
  have hnorm : ‖U (V - V' - t • frameTangent U)‖ =
      |(U (V - v₀)) 1 - (U (V' - v₀)) 1| := by
    have hsq : ‖U (V - V' - t • frameTangent U)‖ ^ 2 =
        ((U (V - v₀)) 1 - (U (V' - v₀)) 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, h0, h1]
      simp
    nlinarith [sq_abs ((U (V - v₀)) 1 - (U (V' - v₀)) 1),
      norm_nonneg (U (V - V' - t • frameTangent U)),
      abs_nonneg ((U (V - v₀)) 1 - (U (V' - v₀)) 1)]
  rw [← U.norm_map, hnorm]
  exact (abs_sub _ _).trans (by linarith)

/-- Whole source supports obey the residual condition used by the continuous
strip Gram estimate, with one fixed enlargement of the strip width. -/
theorem strip_support_residual_le (U : Plane →ₗᵢ[ℝ] Plane) (v₀ V V' v v' : Plane)
    {s W R : ℝ} (hs : 0 ≤ s) (hW : 0 ≤ W)
    (hV : |(U (V - v₀)) 1| ≤ W * s) (hV' : |(U (V' - v₀)) 1| ≤ W * s)
    (hv : ‖v - V‖ ≤ R * s) (hv' : ‖v' - V'‖ ≤ R * s) :
    ‖v - v' - (((U (V - v₀)) 0 - (U (V' - v₀)) 0) • frameTangent U)‖ ≤
      (2 * R + 2 * W) * s := by
  let t := (U (V - v₀)) 0 - (U (V' - v₀)) 0
  have heq : v - v' - t • frameTangent U =
      (v - V) + (V - V' - t • frameTangent U) - (v' - V') := by abel
  rw [heq]
  calc
    _ ≤ ‖v - V‖ + ‖V - V' - t • frameTangent U‖ + ‖v' - V'‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ R * s + 2 * W * s + R * s :=
      add_le_add (add_le_add hv (strip_center_residual_le U v₀ V V' hs hW hV hV')) hv'
    _ = _ := by ring

end Submission.Obl.br3_finite_synthesis_moment_of_positive_transport
