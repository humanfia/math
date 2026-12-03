import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NarrowClassScales

/-! Pay the natural S1 list rounding uniformly over arbitrarily small atlas tolerances. -/
namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
noncomputable section
set_option autoImplicit false

theorem class_pinning_list_budget {N α κ H rc horizon : ℝ} (hN : 1 ≤ N)
    (hκ0 : 0 ≤ κ) (hκH : κ ≤ H) (hαH : N ^ α ≤ H) (hH : 1936 ≤ H)
    (hdepth : rc ≤ horizon) :
    κ * N ^ α * (2 * (N ^ α * delta N horizon + N ^ α * delta N rc) /
      narrowClassWidth N α rc + 2) ≤ (⌈2 * κ * N ^ α + κ⌉₊ : ℝ) ∧
      (⌈2 * κ * N ^ α + κ⌉₊ : ℝ) ≤ 3 * H ^ 2 := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hA : 0 < N ^ α := Real.rpow_pos_of_pos hN0 _
  have hδ : 0 < delta N rc := Submission.Lib.K4XInterface.gδ_pos _ _
  have hδown : delta N horizon ≤ delta N rc :=
    Submission.Obl.k4_clean_cover_graph_atlas.delta_antitone hN hdepth
  have hw : narrowClassWidth N α rc = 4 * (N ^ α) ^ 2 * delta N rc := by
    unfold narrowClassWidth narrowClassCeiling
    rw [mul_comm 2 α,Real.rpow_mul hN0.le]
    norm_num
  have hw0 : 0 < narrowClassWidth N α rc := narrow_class_width_pos hN0
  have hquot : 2 * (N ^ α * delta N horizon + N ^ α * delta N rc) /
      narrowClassWidth N α rc ≤ (N ^ α)⁻¹ := by
    apply (div_le_iff₀ hw0).mpr
    have heq : (N ^ α)⁻¹ * narrowClassWidth N α rc = 4 * N ^ α * delta N rc := by
      rw [hw]
      field_simp
    rw [heq]
    have hh := mul_le_mul_of_nonneg_left hδown hA.le
    linarith only [hh]
  have hraw : κ * N ^ α * (2 * (N ^ α * delta N horizon + N ^ α * delta N rc) /
      narrowClassWidth N α rc + 2) ≤ 2 * κ * N ^ α + κ := by
    calc _ ≤ κ * N ^ α * ((N ^ α)⁻¹ + 2) :=
           mul_le_mul_of_nonneg_left (add_le_add hquot (le_refl 2)) (mul_nonneg hκ0 hA.le)
         _ = _ := by field_simp; ring
  refine ⟨hraw.trans (Nat.le_ceil _),?_⟩
  have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * κ * N ^ α + κ)).le
  have hprod : κ * N ^ α ≤ H ^ 2 := by
    have hh := mul_le_mul hκH hαH hA.le (by linarith : 0 ≤ H)
    simpa only [pow_two] using hh
  calc _ ≤ 2 * κ * N ^ α + κ + 1 := hceil
       _ ≤ 2 * H ^ 2 + H + 1 := by nlinarith only [hprod,hκH]
       _ ≤ 3 * H ^ 2 := by nlinarith only [hH]
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
