/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/FrameProjectionCover.lean,
branch x0145 through f1e1d91f (OriginalFrameProducts from the same session).
Earlier attributions are retained below.
-/

import Submission.Lib.BR3OriginalMiddle.FiniteAffineProjectionCover

namespace Submission.Lib.BR3OriginalMiddle

open Finset FiniteBlocks
open scoped Classical

/-- Actual outer frame codes give the errors used in a middle-plane
projection test. -/
theorem frame_parent_bin_errors {Ω : Type*} {ρ : ℝ} (hρ : 0 < ρ)
    (X Y W Z : Ω → ℝ) (P : Ω) (a b : PairedCoordinateCode)
    (hX : frameGroupCode ρ X Y W Z 0 P = a)
    (hZ : frameGroupCode ρ X Y W Z 2 P = b) :
    |X P - (a 0 : ℝ) * ρ| ≤ ρ ∧ |Z P - (b 3 : ℝ) * ρ| ≤ ρ := by
  have hx := congrFun hX 0
  have hz := congrFun hZ 3
  change bin ρ (X P) = a 0 at hx
  change bin ρ (Z P) = b 3 at hz
  constructor
  · simpa only [hx] using abs_sub_bin_le hρ (X P)
  · simpa only [hz] using abs_sub_bin_le hρ (Z P)

theorem frame_projection_slope_bound {dc dr : ℝ}
    (hchart : |dr| ≤ |dc|) : |-dr / dc| ≤ 1 := by
  rw [abs_div, abs_neg]
  exact div_le_one_of_le₀ hchart (abs_nonneg dc)

/-- Keeping an actual X,Z parent fixes the affine offset. The whole
middle block remains the point population. -/
theorem frame_projection_shear_error {ρ dc dr X Y W Z target x0 z0 : ℝ}
    (hdc : dc ≠ 0) (hc : |dc| ≤ 1 / 2) (hr : |dr| ≤ 1 / 2)
    (hX : |X - x0| ≤ ρ) (hZ : |Z - z0| ≤ ρ)
    (hshear : target = Z + dc * W + dr * Y + dc * dr * X) :
    |(4 * dc) * (W / 4 - (-dr / dc) * (Y / 4)) -
      (target - (z0 + dc * dr * x0))| ≤ 2 * ρ := by
  have hprod : |dc * dr| ≤ 1 := by
    rw [abs_mul]
    nlinarith [mul_le_mul hc hr (abs_nonneg dr) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have heq : (4 * dc) * (W / 4 - (-dr / dc) * (Y / 4)) -
      (target - (z0 + dc * dr * x0)) = -(Z - z0) - dc * dr * (X - x0) := by
    rw [hshear]
    field_simp [hdc]
    <;> ring
  rw [heq]
  calc
    _ ≤ |-(Z - z0)| + |dc * dr * (X - x0)| := abs_sub _ _
    _ = |Z - z0| + |dc * dr| * |X - x0| := by rw [abs_neg, abs_mul]
    _ ≤ ρ + 1 * ρ := add_le_add hZ (mul_le_mul hprod hX (abs_nonneg _) zero_le_one)
    _ = _ := by ring

noncomputable def frameProjectionNeighborCount (δ : ℝ) : ℕ := ⌈3 / (4 * δ)⌉₊

theorem frameProjectionNeighborCount_lower {δ : ℝ} (hδ : 0 < δ) :
    3 ≤ (frameProjectionNeighborCount δ : ℝ) * (4 * δ) := by
  have hceil : (3 : ℝ) / (4 * δ) ≤ (frameProjectionNeighborCount δ : ℝ) := Nat.le_ceil _
  exact (div_le_iff₀ (by positivity : 0 < 4 * δ)).mp hceil

/-- The only cover cost is inverse separation; it becomes subpower
when the original chosen pin separation is subpower. -/
theorem frameProjectionNeighborCount_cost {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ((2 * frameProjectionNeighborCount δ + 1 : ℕ) : ℝ) ≤ 5 / δ := by
  have hceil : (frameProjectionNeighborCount δ : ℝ) < (3 : ℝ) / (4 * δ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hmul := mul_lt_mul_of_pos_right hceil (show 0 < 4 * δ by positivity)
  have hden : (4 * δ : ℝ) ≠ 0 := by positivity
  rw [add_mul, div_mul_cancel₀ _ hden, one_mul] at hmul
  push_cast
  apply (le_div_iff₀ hδ).mpr
  nlinarith

/-- Original target bins cover a middle-plane projection on every
current incidence of an actual outer parent. No new target neighbor
is introduced. The finite cover cost is bounded by 5 / separation. -/
theorem frame_projection_cover_from_original_bins {Ω Θ : Type*}
    (original : Θ → Finset Ω) (G : Ω → Θ → Prop)
    (X Y W Z : Ω → ℝ) (target : Ω → Θ → ℝ) (dc dr : Θ → ℝ)
    {ρ δ x0 z0 : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hc : ∀ θ, |dc θ| ≤ 1 / 2) (hr : ∀ θ, |dr θ| ≤ 1 / 2)
    (hsep : ∀ θ, δ ≤ |dc θ|)
    (hsource : ∀ P θ, G P θ → P ∈ original θ)
    (hX : ∀ P θ, G P θ → |X P - x0| ≤ ρ)
    (hZ : ∀ P θ, G P θ → |Z P - z0| ≤ ρ)
    (hshear : ∀ P θ, G P θ → target P θ =
      Z P + dc θ * W P + dr θ * Y P + dc θ * dr θ * X P) (θ : Θ) :
    ∃ S : Finset ℝ,
      S.card ≤ (2 * frameProjectionNeighborCount δ + 1) *
        ((original θ).image (fun P => bin ρ (target P θ))).card ∧
      ∀ P, G P θ → ∃ c ∈ S,
        |W P / 4 - (-dr θ / dc θ) * (Y P / 4) - c| ≤ ρ := by
  have hdc : dc θ ≠ 0 := abs_pos.mp (lt_of_lt_of_le hδ (hsep θ))
  apply affine_projection_cover_from_original_bins (original θ) (fun P => G P θ)
    (fun P => W P / 4 - (-dr θ / dc θ) * (Y P / 4)) (fun P => target P θ)
    (β := 4 * dc θ) (translation := z0 + dc θ * dr θ * x0) (C := 2)
    hρ (mul_ne_zero (by norm_num) hdc) (frameProjectionNeighborCount δ)
  · norm_num only
    calc
      _ ≤ (frameProjectionNeighborCount δ : ℝ) * (4 * δ) := frameProjectionNeighborCount_lower hδ
      _ ≤ (frameProjectionNeighborCount δ : ℝ) * |4 * dc θ| := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        rw [abs_mul, show |(4 : ℝ)| = 4 by norm_num]
        exact mul_le_mul_of_nonneg_left (hsep θ) (by norm_num)
  · exact fun P hP => hsource P θ hP
  · intro P hP
    exact frame_projection_shear_error hdc (hc θ) (hr θ) (hX P θ hP) (hZ P θ hP) (hshear P θ hP)

/-- The scalar target support is decoded from the ORIGINAL grouped
Z code; retaining points can only decrease this number. -/
theorem scalar_bins_card_le_frame_Z {Ω : Type*} (E : Finset Ω) (ρ : ℝ)
    (X Y W Z : Ω → ℝ) :
    (E.image (fun P => bin ρ (Z P))).card ≤
      (E.image (frameGroupCode ρ X Y W Z 2)).card := by
  have himage : E.image (fun P => bin ρ (Z P)) =
      (E.image (frameGroupCode ρ X Y W Z 2)).image (fun a => a 3) := by
    rw [Finset.image_image]
    rfl
  rw [himage]
  exact card_image_le

end Submission.Lib.BR3OriginalMiddle
