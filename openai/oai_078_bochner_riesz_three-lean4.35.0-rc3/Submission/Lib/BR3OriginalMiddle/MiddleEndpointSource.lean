/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/MiddleEndpointSource.lean,
branch x0145 through f1e1d91f (OriginalFrameProducts from the same session).
Earlier attributions are retained below.
-/

import Submission.Lib.BR3OriginalMiddle.OriginalMiddleProjection
import Submission.Lib.BR3ScalarExpansion.Part0

namespace Submission.Lib.BR3OriginalMiddle

open Finset Submission.Lib.BR3FiniteCore
open scoped Classical

/-- The finite-type form of PROJ, supplied by the accepted projection
adapter. It keeps arbitrary original point and label populations. -/
def FiniteProjectionHypothesis : Prop :=
  ∀ d s α : ℝ, 0 < d → d ≤ 2 → 0 < s → s ≤ 1 → 0 < α →
    ∃ η ρ₁ : ℝ, 0 < η ∧ 0 < ρ₁ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₁ →
      ∀ (Pt Lb : Type) [Fintype Pt] [Fintype Lb]
        (ν x y : Pt → ℝ) (lam a : Lb → ℝ) (G : Pt → Lb → Prop)
        [∀ P θ, Decidable (G P θ)] (M : ℕ),
      (∀ P, 0 ≤ ν P) → ∑ P, ν P = 1 → (∀ P, |x P| ≤ 1 ∧ |y P| ≤ 1) →
      (∀ θ, 0 ≤ lam θ) → ∑ θ, lam θ = 1 → (∀ θ, |a θ| ≤ 1) →
      (∀ z₀ z₁ r : ℝ, ρ ≤ r → r ≤ 1 →
        (∑ P ∈ Finset.univ.filter (fun P => |x P - z₀| ≤ r ∧ |y P - z₁| ≤ r), ν P) ≤
          ρ ^ (-η) * r ^ d) →
      (∀ t r : ℝ, ρ ≤ r → r ≤ 1 →
        (∑ θ ∈ Finset.univ.filter (fun θ => |a θ - t| ≤ r), lam θ) ≤ ρ ^ (-η) * r ^ s) →
      ρ ^ η ≤ ∑ P, ∑ θ, (if G P θ then ν P * lam θ else 0) →
      (∀ θ, ∃ S : Finset ℝ, S.card ≤ M ∧
        ∀ P, G P θ → ∃ c ∈ S, |y P - a θ * x P - c| ≤ ρ) →
      ρ ^ (-(min 1 (min d ((d + s) / 2))) + α) ≤ (M : ℝ)

/-- Actual finite data used by the middle/Z endpoint. The point law is
a named original column; the joint law is lifted from a selected
original pair row. No slice law or endpoint inequality is assumed. -/
structure MiddleEndpointSource (ρ κ q s z : ℝ) where
  N : ℕ
  M : ℕ
  p : Fin N → ℝ
  lam : Fin M → ℝ
  joint : Fin N → Fin M → ℝ
  p_nonneg : ∀ x, 0 ≤ p x
  p_total : ∑ x, p x = 1
  lam_nonneg : ∀ θ, 0 ≤ lam θ
  lam_total : ∑ θ, lam θ = 1
  joint_nonneg : ∀ x θ, 0 ≤ joint x θ
  joint_total : ∑ x, ∑ θ, joint x θ = 1
  comparison : ∀ x θ, joint x θ ≤ (4 * (ρ ^ (-κ)) ^ 2) * p x * lam θ
  X : Fin N → ℝ
  Y : Fin N → ℝ
  W : Fin N → ℝ
  Z : Fin N → ℝ
  target : Fin N → Fin M → ℝ
  dc : Fin M → ℝ
  dr : Fin M → ℝ
  slope : Fin M → ℝ
  middle_bound : ∀ x, |Y x| ≤ 1 / 2 ∧ |W x| ≤ 1 / 2
  coefficient_bound : ∀ θ, |dc θ| ≤ 1 / 2 ∧ |dr θ| ≤ 1 / 2
  slope_bound : ∀ θ, |slope θ| ≤ 1
  separated : ∀ θ, 0 < lam θ → (ρ ^ (-κ))⁻¹ ≤ |dc θ|
  slope_eq : ∀ θ, 0 < lam θ → slope θ = -dr θ / dc θ
  product : ∀ a,
    fiberIn p univ (fun x => fun g => frameGroupCode ρ X Y W Z g x) a ≤
      ρ ^ (-κ) * ∏ g, fiberIn p univ (frameGroupCode ρ X Y W Z g) (a g)
  middle_cap : ∀ tY tW R, ρ ≤ R →
    setMass p (univ.filter (fun x => |Y x - tY| ≤ R ∧ |W x - tW| ≤ R)) ≤ ρ ^ (-κ) * R ^ q
  label_cap : ∀ t R, ρ ≤ R → R ≤ 1 →
    (∑ θ ∈ univ.filter (fun θ => |slope θ - t| ≤ R), lam θ) ≤ (2 * ρ ^ (-κ)) * R ^ s
  original : Fin M → Finset (Fin N)
  original_source : ∀ x θ, 0 < joint x θ → x ∈ original θ
  shear : ∀ x θ, 0 < joint x θ → target x θ =
    Z x + dc θ * W x + dr θ * Y x + dc θ * dr θ * X x
  target_card : ∀ θ,
    (((original θ).image (fun x => FiniteBlocks.bin ρ (target x θ))).card : ℝ) ≤
      ρ ^ (-z) * ρ ^ (-κ)

/-- The full finite middle/Z test, with every constant and power loss
shown. All source data are the original finite populations. -/
theorem middle_endpoint_source_projection_bound (H : FiniteProjectionHypothesis)
    {q s z α : ℝ} (hq : 0 < q) (hq2 : q ≤ 2) (hs : 0 < s) (hs1 : s ≤ 1) (hα : 0 < α) :
    ∃ η ρ₀ : ℝ, 0 < η ∧ 0 < ρ₀ ∧ ∀ ρ κ : ℝ,
      0 < ρ → ρ < ρ₀ → 5 * κ ≤ η → 1024 ≤ ρ ^ (-κ) →
      MiddleEndpointSource ρ κ q s z →
      min 1 (min q ((q + s) / 2)) ≤ z + α + 3 * κ := by
  obtain ⟨η, ρ₁, hη, hρ₁, HP⟩ :=
    H q s α hq hq2 hs hs1 hα
  refine ⟨η, min ρ₁ 1, hη, lt_min hρ₁ one_pos, ?_⟩
  intro ρ κ hρ hsmall hloss hconst D
  have hρ1 : ρ < 1 := hsmall.trans_le (min_le_right _ _)
  let B := ρ ^ (-κ)
  let δ := B⁻¹
  let L := 4 * B ^ 2
  let M := ⌊ρ ^ (-z) * B⌋₊
  have hB : 0 < B := Real.rpow_pos_of_pos hρ _
  have hB1 : 1 ≤ B := by linarith only [hconst]
  have hδ : 0 < δ := inv_pos.mpr hB
  have hδ1 : δ ≤ 1 := by
    exact (inv_le_iff_one_le_mul₀' hB).mpr (by simpa only [mul_one] using hB1)
  have hL : 0 < L := by dsimp only [L]; positivity
  have hcard (θ : Fin D.M) : ((D.original θ).image (fun x => FiniteBlocks.bin ρ (D.target x θ))).card ≤ M :=
    Nat.le_floor (D.target_card θ)
  obtain ⟨μ, G, hμ, hμ1, hcap, hmass, hcover⟩ := exists_original_middle_projection_data
    D.p D.p_nonneg D.p_total D.lam D.lam_nonneg D.lam_total
    D.joint D.joint_nonneg D.joint_total D.X D.Y D.W D.Z D.target D.dc D.dr D.slope
    hρ hδ hL hB.le hB.le hq.le hq2 D.comparison
    (fun θ => (D.coefficient_bound θ).1) (fun θ => (D.coefficient_bound θ).2)
    D.separated D.slope_eq D.product D.middle_cap D.original D.original_source D.shear M hcard
  have hBpow (n : ℕ) : B ^ n = ρ ^ (-(n : ℝ) * κ) := by
    dsimp only [B]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
    congr 1
    ring
  have hreserve : B ^ 5 ≤ ρ ^ (-η) := by
    rw [hBpow]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by norm_num; linarith only [hloss])
  have hpoint : 256 * L * B * B ≤ ρ ^ (-η) := by
    apply le_trans _ hreserve
    calc
      _ = 1024 * B ^ 4 := by dsimp only [L]; ring
      _ ≤ B * B ^ 4 := mul_le_mul_of_nonneg_right hconst (pow_nonneg hB.le _)
      _ = B ^ 5 := by ring
  have hpair : 2 * L ≤ ρ ^ (-η) := by
    apply le_trans _ hreserve
    calc
      _ = 8 * B ^ 2 := by dsimp only [L]; ring
      _ ≤ B * B ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [hconst]) (pow_nonneg hB.le _)
      _ = B ^ 3 := by ring
      _ ≤ B ^ 5 := pow_le_pow_right₀ hB1 (by omega)
  have hlabel : 2 * B ≤ ρ ^ (-η) := by
    apply le_trans _ hreserve
    calc
      _ ≤ B * B := mul_le_mul_of_nonneg_right (by linarith only [hconst]) hB.le
      _ = B ^ 2 := by ring
      _ ≤ B ^ 5 := pow_le_pow_right₀ hB1 (by omega)
  have hinc : ρ ^ η ≤ 1 / (2 * L) := by
    calc
      _ = (ρ ^ (-η))⁻¹ := by rw [← Real.rpow_neg hρ.le, neg_neg]
      _ ≤ (2 * L)⁻¹ := inv_anti₀ (by positivity) hpair
      _ = _ := (one_div _).symm
  have hxy (x : Fin D.N) : |D.Y x / 4| ≤ 1 ∧ |D.W x / 4| ≤ 1 := by
    constructor
    · rw [abs_div, show |(4 : ℝ)| = 4 by norm_num]
      linarith only [(D.middle_bound x).1]
    · rw [abs_div, show |(4 : ℝ)| = 4 by norm_num]
      linarith only [(D.middle_bound x).2]
  have hlow := HP ρ hρ (hsmall.trans_le (min_le_left _ _)) (Fin D.N) (Fin D.M)
    μ (fun x => D.Y x / 4) (fun x => D.W x / 4) D.lam D.slope G
    ((2 * frameProjectionNeighborCount δ + 1) * M)
    hμ hμ1 hxy D.lam_nonneg D.lam_total D.slope_bound
    (fun tY tW R hR _ => (hcap tY tW R hR).trans
      (mul_le_mul_of_nonneg_right hpoint (Real.rpow_nonneg (hρ.le.trans hR) _)))
    (fun t R hR hR1 => (D.label_cap t R hR hR1).trans
      (mul_le_mul_of_nonneg_right hlabel (Real.rpow_nonneg (hρ.le.trans hR) _)))
    (hinc.trans hmass) hcover
  have hcount : (((2 * frameProjectionNeighborCount δ + 1) * M : ℕ) : ℝ) ≤ ρ ^ (-z - 3 * κ) := by
    have hneighbor : ((2 * frameProjectionNeighborCount δ + 1 : ℕ) : ℝ) ≤ 5 * B := by
      simpa only [δ, div_inv_eq_mul] using frameProjectionNeighborCount_cost hδ hδ1
    have hM : (M : ℝ) ≤ ρ ^ (-z) * B := Nat.floor_le (by positivity)
    calc
      _ = ((2 * frameProjectionNeighborCount δ + 1 : ℕ) : ℝ) * (M : ℝ) := Nat.cast_mul _ _
      _ ≤ (5 * B) * (ρ ^ (-z) * B) := mul_le_mul hneighbor hM (Nat.cast_nonneg _) (by positivity)
      _ = (5 * B ^ 2) * ρ ^ (-z) := by ring
      _ ≤ (B * B ^ 2) * ρ ^ (-z) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hconst]) (pow_nonneg hB.le _))
        (Real.rpow_nonneg hρ.le _)
      _ = B ^ 3 * ρ ^ (-z) := by ring
      _ = _ := by rw [hBpow, ← Real.rpow_add hρ]; congr 1 <;> norm_num <;> ring
  have he := (Real.rpow_le_rpow_left_iff_of_base_lt_one hρ hρ1).mp (hlow.trans hcount)
  linarith only [he]

/-- Apply the finite test before taking the precision to zero. -/
theorem middle_endpoint_rate_of_original_sources (H : FiniteProjectionHypothesis)
    {q s z : ℝ} (hq : 0 < q) (hq2 : q ≤ 2) (hs : 0 < s) (hs1 : s ≤ 1)
    (family : ∀ κ : ℝ, 0 < κ → ∀ ρ₀ : ℝ, 0 < ρ₀ →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < ρ₀ ∧ Nonempty (MiddleEndpointSource ρ κ q s z)) :
    min 1 (min q ((q + s) / 2)) ≤ z := by
  by_contra! hbad
  let α := (min 1 (min q ((q + s) / 2)) - z) / 4
  have hα : 0 < α := by dsimp only [α]; linarith only [hbad]
  obtain ⟨η, ρ₀, hη, hρ₀, HP⟩ := middle_endpoint_source_projection_bound H hq hq2 hs hs1 hα
  let κ := min (η / 10) (α / 6)
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  obtain ⟨ρ₁, hρ₁, _, hpower⟩ :=
    Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.exists_power_bound 1024 hκ
  obtain ⟨ρ, hρ, hsmall, ⟨D⟩⟩ := family κ hκ (min ρ₀ ρ₁) (lt_min hρ₀ hρ₁)
  have hκη : 5 * κ ≤ η := by have := min_le_left (η / 10) (α / 6); dsimp only [κ]; linarith
  have hκα : 3 * κ ≤ α / 2 := by have := min_le_right (η / 10) (α / 6); dsimp only [κ]; linarith
  have he := HP ρ κ hρ (hsmall.trans_le (min_le_left _ _)) hκη
    (hpower ρ hρ (hsmall.le.trans (min_le_right _ _))) D
  dsimp only [α] at hκα he
  linarith only [hκα, he, hbad]

theorem middle_upper_of_original_sources (H : FiniteProjectionHypothesis)
    {q s z : ℝ} (hq2 : q ≤ 2) (hs : 0 < s) (hs1 : s ≤ 1) (hz : z < 1)
    (family : ∀ κ : ℝ, 0 < κ → ∀ ρ₀ : ℝ, 0 < ρ₀ →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < ρ₀ ∧ Nonempty (MiddleEndpointSource ρ κ q s z)) : q ≤ 2 - s := by
  by_contra! hbad
  have hq : 0 < q := by linarith only [hbad, hs1]
  have he := middle_endpoint_rate_of_original_sources H hq hq2 hs hs1 family
  have hlo : 1 ≤ min 1 (min q ((q + s) / 2)) := le_min le_rfl
    (le_min (by linarith only [hbad, hs1]) (by linarith only [hbad]))
  exact not_le.mpr hz (hlo.trans he)

end Submission.Lib.BR3OriginalMiddle
