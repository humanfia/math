/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/XZEndpointSource.lean,
branch x0145, written after eba1ea21. Earlier attributions are retained below.
-/

import Submission.Lib.BR3OriginalMiddle.PairedProjectionLosses
import Submission.Lib.BR3OriginalMiddle.MiddleEndpointSource
import Submission.Lib.BR3FiniteCore.Proj
import Submission.Lib.BR3ScalarExpansion.Part0

namespace Submission.Lib.BR3OriginalMiddle

open Finset Submission.Lib.BR3FiniteCore
open scoped Classical

/-- Actual two-pin columns and the pre-slice third-label population.
Only ORIGINAL products and caps are assumed. The finite paired
core, finite parent slice, and X/Z endpoint are conclusions. -/
structure XZEndpointSource (ρ κ x z s : ℝ) where
  N : ℕ
  M : ℕ
  u : ℝ
  v : ℝ
  α : ℝ
  unit : u ^ 2 + v ^ 2 = 1
  α_pos : 0 < α
  α_le : α ≤ 1
  separated : (ρ ^ (-κ))⁻¹ ≤ α
  X : Fin N → ℝ
  Y0 : Fin N → ℝ
  W0 : Fin N → ℝ
  Z0 : Fin N → ℝ
  Y1 : Fin N → ℝ
  W1 : Fin N → ℝ
  Z1 : Fin N → ℝ
  parallel_Y : ∀ y, Y1 y = Y0 y + α * u * X y
  parallel_W : ∀ y, W1 y = W0 y + α * v * X y
  point_bound : ∀ y, |Y1 y| ≤ 1 / 2 ∧ |W1 y| ≤ 1 / 2 ∧ |Z1 y| ≤ 1 / 2
  old : Fin 2 → Fin N → ℝ
  old_nonneg : ∀ i y, 0 ≤ old i y
  old_total : ∀ i, ∑ y, old i y = 1
  q : Fin N → ℝ
  q_nonneg : ∀ y, 0 ≤ q y
  q_total : ∑ y, q y = 1
  domination : ∀ i y, q y ≤ ρ ^ (-κ) * old i y
  product : ∀ i a,
    fiberIn (old i) univ (fun y => fun g => pairedOldFrameCodes ρ X Y0 W0 Z0 Y1 W1 Z1 i g y) a ≤
      ρ ^ (-κ) * ∏ g, fiberIn (old i) univ (pairedOldFrameCodes ρ X Y0 W0 Z0 Y1 W1 Z1 i g) (a g)
  X_cap : ∀ t R, ρ ≤ R →
    setMass (old 0) (univ.filter (fun y => |X y - t| ≤ R)) ≤ ρ ^ (-κ) * R ^ x
  Z_cap : ∀ t R, ρ ≤ R →
    setMass (old 1) (univ.filter (fun y => |Z1 y - t| ≤ R)) ≤ ρ ^ (-κ) * R ^ z
  lam : Fin M → ℝ
  lam_nonneg : ∀ θ, 0 ≤ lam θ
  lam_total : ∑ θ, lam θ = 1
  joint : Fin N → Fin M → ℝ
  joint_nonneg : ∀ y θ, 0 ≤ joint y θ
  row : ∀ y, ∑ θ, joint y θ = q y
  comparison : ∀ y θ, joint y θ ≤ ρ ^ (-κ) * q y * lam θ
  original : Fin M → Finset (Fin N)
  target : Fin N → Fin M → ℝ
  dc : Fin M → ℝ
  dr : Fin M → ℝ
  coefficient_bound : ∀ θ, |dc θ| ≤ 1 / 2 ∧ |dr θ| ≤ 1 / 2
  original_source : ∀ y θ, 0 < joint y θ → y ∈ original θ
  shear : ∀ y θ, 0 < joint y θ → target y θ =
    Z1 y + dc θ * W1 y + dr θ * Y1 y + dc θ * dr θ * X y
  label_cap : ∀ t R, ρ ≤ R → R ≤ 1 →
    (∑ θ ∈ univ.filter (fun θ => |-stripFlip u v (dc θ) (dr θ) - t| ≤ R), lam θ) ≤ ρ ^ (-κ) * R ^ s
  target_card : ∀ θ,
    (((original θ).image (fun y => FiniteBlocks.bin ρ (target y θ))).card : ℝ) ≤ ρ ^ (-z) * ρ ^ (-κ)

/-- Apply PROJ to the ACTUAL paired point slice. All finite losses
fit into ten copies of the original loss. -/
theorem xz_endpoint_source_projection_bound (H : FiniteProjectionHypothesis)
    {x z s α : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hs : 0 < s) (hs1 : s ≤ 1) (hα : 0 < α) :
    ∃ η ρ₀ : ℝ, 0 < η ∧ 0 < ρ₀ ∧ ∀ ρ κ : ℝ,
      0 < ρ → ρ < ρ₀ → 10 * κ ≤ η → pairedProjectionFixedCost ≤ ρ ^ (-κ) →
      XZEndpointSource ρ κ x z s →
      min 1 (min (x + z) ((x + z + s) / 2)) ≤ z + α + κ := by
  have hd : 0 < x + z := by linarith only [hx, hz]
  have hd2 : x + z ≤ 2 := by linarith only [hx1, hz1]
  obtain ⟨η, ρ₁, hη, hρ₁, HP⟩ :=
    H (x + z) s α hd hd2 hs hs1 hα
  refine ⟨η, min ρ₁ 1, hη, lt_min hρ₁ one_pos, ?_⟩
  intro ρ κ hρ hsmall hloss hconst D
  have hρ1 : ρ < 1 := hsmall.trans_le (min_le_right _ _)
  let B := ρ ^ (-κ)
  let M := ⌊ρ ^ (-z) * B⌋₊
  have hB : 0 < B := Real.rpow_pos_of_pos hρ _
  have hB2 : 2 ≤ B := (show (2 : ℝ) ≤ pairedProjectionFixedCost by norm_num [pairedProjectionFixedCost]).trans hconst
  have hB1 : 1 ≤ B := by linarith only [hB2]
  have hcard (θ : Fin D.M) : ((D.original θ).image (fun y => FiniteBlocks.bin ρ (D.target y θ))).card ≤ M :=
    Nat.le_floor (D.target_card θ)
  obtain ⟨μ, G, hμ, hμ1, hcap, hmass, hcover⟩ := exists_paired_frame_projection_data hρ D.unit D.α_pos D.α_le
    D.X D.Y0 D.W0 D.Z0 D.Y1 D.W1 D.Z1 D.parallel_Y D.parallel_W
    D.old D.q D.old_nonneg D.q_nonneg D.old_total D.q_total (fun _ => B) (fun _ => B)
    (fun _ => hB.le) (fun _ => hB.le) D.domination D.product hB.le hB.le hx.le hz hB
    D.X_cap D.Z_cap D.lam D.joint D.joint_nonneg D.row D.comparison D.original D.target D.dc D.dr
    (fun θ => (D.coefficient_bound θ).1) (fun θ => (D.coefficient_bound θ).2)
    D.original_source D.shear M hcard
  have hBpow (n : ℕ) : B ^ n = ρ ^ (-(n : ℝ) * κ) := by
    dsimp only [B]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
    congr 1
    ring
  have hreserve : B ^ 10 ≤ ρ ^ (-η) := by
    rw [hBpow]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by norm_num; linarith only [hloss])
  have hpoint : pairedProjectionCapCost B D.α x z ≤ ρ ^ (-η) :=
    (paired_projection_cap_cost_le hB hconst D.α_pos D.α_le D.separated hx1 hd2).trans hreserve
  have hpair : 2 * B ≤ ρ ^ (-η) := by
    apply le_trans _ hreserve
    calc
      _ ≤ B * B := mul_le_mul_of_nonneg_right hB2 hB.le
      _ = B ^ 2 := by ring
      _ ≤ B ^ 10 := pow_le_pow_right₀ hB1 (by omega)
  have hlabel : B ≤ ρ ^ (-η) := by
    apply le_trans _ hreserve
    simpa only [pow_one] using pow_le_pow_right₀ hB1 (by omega : 1 ≤ 10)
  have hinc : ρ ^ η ≤ 1 / (2 * B) := by
    calc
      _ = (ρ ^ (-η))⁻¹ := by rw [← Real.rpow_neg hρ.le, neg_neg]
      _ ≤ (2 * B)⁻¹ := inv_anti₀ (by positivity) hpair
      _ = _ := (one_div _).symm
  have hxy (y : Fin D.N) : |pairedAlong D.u D.v D.Y1 D.W1 y / 4| ≤ 1 ∧ |D.Z1 y / 4| ≤ 1 := by
    exact paired_projection_point_bound D.unit (D.point_bound y).1 (D.point_bound y).2.1 (D.point_bound y).2.2
  have hlow := HP ρ hρ (hsmall.trans_le (min_le_left _ _)) (Fin D.N) (Fin D.M) μ
    (fun y => pairedAlong D.u D.v D.Y1 D.W1 y / 4) (fun y => D.Z1 y / 4) D.lam
    (fun θ => -stripFlip D.u D.v (D.dc θ) (D.dr θ)) G M hμ hμ1 hxy
    D.lam_nonneg D.lam_total
    (fun θ => paired_projection_slope_bound D.unit (D.coefficient_bound θ).1 (D.coefficient_bound θ).2)
    (fun tL tZ R hR _ => (hcap tL tZ R hR).trans
      (mul_le_mul_of_nonneg_right hpoint (Real.rpow_nonneg (hρ.le.trans hR) _)))
    (fun t R hR hR1 => (D.label_cap t R hR hR1).trans
      (mul_le_mul_of_nonneg_right hlabel (Real.rpow_nonneg (hρ.le.trans hR) _)))
    (hinc.trans hmass) hcover
  have hcount : (M : ℝ) ≤ ρ ^ (-z - κ) := by
    calc
      _ ≤ ρ ^ (-z) * B := Nat.floor_le (by positivity)
      _ = _ := by dsimp only [B]; rw [← Real.rpow_add hρ]; congr 1
  have he := (Real.rpow_le_rpow_left_iff_of_base_lt_one hρ hρ1).mp (hlow.trans hcount)
  linarith only [he]

theorem xz_endpoint_rate_of_original_sources (H : FiniteProjectionHypothesis)
    {x z s : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hs : 0 < s) (hs1 : s ≤ 1)
    (family : ∀ κ : ℝ, 0 < κ → ∀ ρ₀ : ℝ, 0 < ρ₀ →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < ρ₀ ∧ Nonempty (XZEndpointSource ρ κ x z s)) :
    min 1 (min (x + z) ((x + z + s) / 2)) ≤ z := by
  by_contra! hbad
  let α := (min 1 (min (x + z) ((x + z + s) / 2)) - z) / 4
  have hα : 0 < α := by dsimp only [α]; linarith only [hbad]
  obtain ⟨η, ρ₀, hη, hρ₀, HP⟩ := xz_endpoint_source_projection_bound H hx hx1 hz hz1 hs hs1 hα
  let κ := min (η / 20) (α / 2)
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  obtain ⟨ρ₁, hρ₁, _, hpower⟩ :=
    Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.exists_power_bound pairedProjectionFixedCost hκ
  obtain ⟨ρ, hρ, hsmall, ⟨D⟩⟩ := family κ hκ (min ρ₀ ρ₁) (lt_min hρ₀ hρ₁)
  have hκη : 10 * κ ≤ η := by have := min_le_left (η / 20) (α / 2); dsimp only [κ]; linarith
  have hκα : κ ≤ α / 2 := min_le_right _ _
  have he := HP ρ κ hρ (hsmall.trans_le (min_le_left _ _)) hκη
    (hpower ρ hρ (hsmall.le.trans (min_le_right _ _))) D
  dsimp only [α] at hκα he
  linarith only [hκα, he, hbad]

theorem xz_endpoint_of_original_sources (H : FiniteProjectionHypothesis)
    {x z s : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hz : 0 ≤ z) (hz1 : z < 1)
    (hs : 0 < s) (hs1 : s ≤ 1)
    (family : ∀ κ : ℝ, 0 < κ → ∀ ρ₀ : ℝ, 0 < ρ₀ →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < ρ₀ ∧ Nonempty (XZEndpointSource ρ κ x z s)) : x + s ≤ z := by
  have he := transfer_of_chain (xz_endpoint_rate_of_original_sources H hx hx1 hz hz1.le hs hs1 family) hx
  exact (min_le_iff.mp he).resolve_left (not_le.mpr hz1)

end Submission.Lib.BR3OriginalMiddle
