-- Adapted from this LOT tree, o250 session x1221, commit 0adf69f7.
-- Source: Submission/Obl/hs304_translated_region_contraction/RationalRotation.lean.
import Mathlib

set_option autoImplicit false

namespace Submission.Obl.hs304_supported_global_region_contraction

open scoped InnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The product of the reflections with normals c and c+b, written without
normalizing either normal. It carries the unit vector c to the unit vector b. -/
def rationalRotation (c b x : E) : E :=
  x - (⟪x, c + b⟫_ℝ / (1 + ⟪c, b⟫_ℝ)) • (c + b) + (2 * ⟪x, c⟫_ℝ) • b

theorem rationalRotation_self (c x : E) (hc : ‖c‖ = 1) :
    rationalRotation c c x = x := by
  have hcc : ⟪c, c⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hc]; norm_num
  simp only [rationalRotation, inner_add_right, hcc]
  module

theorem rationalRotation_center (c b : E) (hc : ‖c‖ = 1)
    (hd : 1 + ⟪c, b⟫_ℝ ≠ 0) : rationalRotation c b c = b := by
  have hcc : ⟪c, c⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hc]; norm_num
  simp only [rationalRotation, inner_add_right, hcc, div_self hd, one_smul]
  module

theorem rationalRotation_norm (c b x : E) (hc : ‖c‖ = 1) (hb : ‖b‖ = 1)
    (hd : 1 + ⟪c, b⟫_ℝ ≠ 0) : ‖rationalRotation c b x‖ = ‖x‖ := by
  have hcc : ⟪c, c⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hc]; norm_num
  have hbb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [← real_inner_self_eq_norm_sq]
  simp only [rationalRotation, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    hcc, hbb, real_inner_comm c b, real_inner_comm x c, real_inner_comm x b]
  field_simp [hd]
  ring

theorem continuous_rationalRotation {Y : Type*} [TopologicalSpace Y]
    (c : E) {b x : Y → E} (hb : Continuous b) (hx : Continuous x)
    (hd : ∀ y, 1 + ⟪c, b y⟫_ℝ ≠ 0) :
    Continuous (fun y => rationalRotation c (b y) (x y)) := by
  unfold rationalRotation
  fun_prop

end
end Submission.Obl.hs304_supported_global_region_contraction
