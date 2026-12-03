/- Adapted from: here:o289
   Session x1051, checked commits 45170c911 and b7d45ad82.
   Source: Submission/Obl/k4_profile_adapted_potential_completion/.
   Only the geometric atlas upgrade is exported; no completion theorem is assumed. -/
import Submission.Lib.K4PotentialAtlasUpgrade.CoherentRefinementMenus
import Submission.Lib.K4PotentialAtlasUpgrade.SingleStrip
/-! The actual strengthened deep-clock threshold pays for nearby strip
menus using the geometric gain, independently of the format exponent. -/

namespace Submission.Lib.K4PotentialAtlasUpgrade.CoherentRefinementMenus

open Set MeasureTheory Quadratic
open Submission.Lib.K4PotentialStripAtlas.Narrowing

theorem inverse_clock_ratio {N x : ℝ} (hN : 0 < N) (T T' : ℕ)
    (hclock : (2 : ℝ) ^ T * N ^ x ≤ (2 : ℝ) ^ T') :
    (((2 : ℝ) ^ T')⁻¹) / (((2 : ℝ) ^ T)⁻¹) ≤ N ^ (-x) := by
  have hid : (((2 : ℝ) ^ T')⁻¹) / (((2 : ℝ) ^ T)⁻¹) =
      (2 : ℝ) ^ T / (2 : ℝ) ^ T' := by field_simp
  rw [hid]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ T')).mpr
  rw [Real.rpow_neg hN.le]
  have hh := (le_div_iff₀ (Real.rpow_pos_of_pos hN x)).mpr hclock
  simpa only [div_eq_mul_inv, mul_comm] using hh

theorem inverse_frame_price {N α κfine nw β L : ℝ}
    (hN : 1 ≤ N) (hκ : 1 ≤ N ^ α) (hκfine : 0 ≤ κfine) (hκfine' : κfine ≤ N ^ α)
    (hβL : 0 ≤ β * L) :
    1 + 2 * N ^ α + 4 * N ^ α * κfine ^ 2 / N ^ (-(nw + β * L + α)) ≤
      7 * (N ^ α) ^ 4 * N ^ (|nw| + β * L) := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hκpos : 0 < N ^ α := Real.rpow_pos_of_pos hNpos _
  have hR : 1 ≤ N ^ (|nw| + β * L) :=
    Real.one_le_rpow hN (add_nonneg (abs_nonneg _) hβL)
  have hinv : (N ^ (-(nw + β * L + α)))⁻¹ ≤ N ^ (|nw| + β * L) * N ^ α := by
    rw [← Real.rpow_neg hNpos.le, neg_neg, ← Real.rpow_add hNpos]
    apply Real.rpow_le_rpow_of_exponent_le hN
    linarith [le_abs_self nw]
  have hκ4 : N ^ α ≤ (N ^ α) ^ 4 := le_self_pow₀ hκ (by norm_num : 4 ≠ 0)
  have hκR : N ^ α ≤ (N ^ α) ^ 4 * N ^ (|nw| + β * L) :=
    le_trans hκ4 (le_mul_of_one_le_right (by positivity) hR)
  calc
    _ ≤ 1 + 2 * N ^ α +
        4 * N ^ α * (N ^ α) ^ 2 * (N ^ (|nw| + β * L) * N ^ α) := by
      rw [div_eq_mul_inv]
      gcongr
    _ = 1 + 2 * N ^ α + 4 * (N ^ α) ^ 4 * N ^ (|nw| + β * L) := by ring
    _ ≤ _ := by nlinarith

theorem small_midpoint_radius {κ E δ r : ℝ} (hκ : 4 ≤ κ) (hE : 0 < E)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 7 * E / κ ^ 12)
    (hr : r = E / (2 * κ)) (hr1 : r ≤ 1) :
    2 * δ + δ * (2 * κ + r) ≤ r := by
  have hκ0 : 0 < κ := by linarith
  have hκ1 : 1 ≤ κ := by linarith
  have hpow : (70 : ℝ) ≤ κ ^ 10 := by
    calc
      _ ≤ (4 : ℝ) ^ 10 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hκ _
  calc
    _ ≤ 5 * κ * δ := by nlinarith
    _ ≤ 5 * κ * (7 * E / κ ^ 12) :=
      mul_le_mul_of_nonneg_left hδ (by positivity)
    _ ≤ r := by
      rw [hr, ← mul_div_assoc]
      apply (div_le_div_iff₀ (by positivity : 0 < κ ^ 12) (by positivity : 0 < 2 * κ)).mpr
      have hh := mul_le_mul_of_nonneg_right hpow (mul_nonneg (sq_nonneg κ) hE.le)
      convert hh using 1 <;> ring

theorem fourfold_slack {N α : ℝ} (hN : 0 ≤ N) (hκ : 4 ≤ N ^ α) :
    16 * (N ^ α) ^ 2 ≤ N ^ (4 * α) := by
  rw [show N ^ (4 * α) = (N ^ α) ^ 4 by
    rw [show 4 * α = α * (4 : ℝ) by ring, Real.rpow_mul hN]
    exact Real.rpow_natCast _ 4]
  have hh : (16 : ℝ) ≤ (N ^ α) ^ 2 := by
    calc
      _ = (4 : ℝ) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hκ _
  convert mul_le_mul_of_nonneg_right hh (sq_nonneg (N ^ α)) using 1 <;> ring

section Actual

variable {W m Mp Dp Mf Df q : ℕ} {p : OriginalPath W}
    {N L κ₁ δ₀ σ gain α e : ℝ} {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Geometry N Mp Dp B E)
    {a : AtlasData p} {H : Fin W → Set Incidence}
    (ha : a.Valid N L ω ν E B m s gain Mf Df q α e H)

include hp ha in
theorem deep_base_radius_gain_bound (hN : 1 ≤ N) (hL : 0 ≤ L) (hκ : p.κ ≤ N ^ α)
    (β α' : ℝ) (b : Fin p.C)
    (hclock : (2 : ℝ) ^ p.T a.level * N ^ (β * L + |p.nw a.level| + 4 * α') ≤
      (2 : ℝ) ^ p.T (p.lev b)) :
    deepBaseRadius a N L α p.κ b ≤
      7 * N ^ (-(β - a.gain) * L) * N ^ (4 * α - 4 * α') := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hκ1 : 1 ≤ N ^ α := hp.one_le_slack.trans hκ
  have hκ0 : 0 ≤ p.κ := zero_le_one.trans hp.one_le_slack
  have hprice := inverse_frame_price hN hκ1 hκ0 hκ (mul_nonneg ha.2.2.2.1.le hL)
    (nw := p.nw a.level)
  have hratio := inverse_clock_ratio hNpos (p.T a.level) (p.T (p.lev b)) hclock
  calc
    _ ≤ (7 * (N ^ α) ^ 4 * N ^ (|p.nw a.level| + a.gain * L)) *
        N ^ (-(β * L + |p.nw a.level| + 4 * α')) := by
      unfold deepBaseRadius
      exact mul_le_mul hprice hratio (by positivity) (by positivity)
    _ = _ := by
      rw [show (N ^ α) ^ 4 = N ^ (4 * α) by
        rw [show 4 * α = α * (4 : ℝ) by ring, Real.rpow_mul hNpos.le]
        exact (Real.rpow_natCast _ 4).symm]
      simp only [mul_assoc, ← Real.rpow_add hNpos]
      congr 2
      ring

include hp ha in
theorem single_refinement_midpoint_small (hN : 1 ≤ N) (hL : 0 ≤ L)
    (hκ : p.κ ≤ N ^ α) (hκ4 : 4 ≤ N ^ α)
    (β : ℝ) (hβ : a.gain ≤ β) (b : Fin p.C)
    (hclock : (2 : ℝ) ^ p.T a.level * N ^ (β * L + |p.nw a.level| + 4 * (4 * α)) ≤
      (2 : ℝ) ^ p.T (p.lev b)) :
    let r := N ^ (-(β - a.gain) * L) / (2 * N ^ α)
    2 * deepBaseRadius a N L α p.κ b +
      deepBaseRadius a N L α p.κ b * (2 * N ^ α + r) ≤ r := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hE : 0 < N ^ (-(β - a.gain) * L) := Real.rpow_pos_of_pos hNpos _
  have hE1 : N ^ (-(β - a.gain) * L) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hN
      (by nlinarith : -(β - a.gain) * L ≤ 0)
  have hpow : N ^ (4 * α - 4 * (4 * α)) = ((N ^ α) ^ 12)⁻¹ := by
    rw [show 4 * α - 4 * (4 * α) = -(α * (12 : ℝ)) by ring,
      Real.rpow_neg hNpos.le, Real.rpow_mul hNpos.le]
    congr 1
    exact Real.rpow_natCast _ 12
  have hd : deepBaseRadius a N L α p.κ b ≤ 7 * N ^ (-(β - a.gain) * L) / (N ^ α) ^ 12 := by
    have hh := deep_base_radius_gain_bound hp ha hN hL hκ β (4 * α) b hclock
    simpa only [hpow, div_eq_mul_inv] using hh
  have hr1 : N ^ (-(β - a.gain) * L) / (2 * N ^ α) ≤ 1 := by
    apply (div_le_one (by positivity : 0 < 2 * N ^ α)).mpr
    linarith
  exact small_midpoint_radius hκ4 hE (by unfold deepBaseRadius; positivity) hd rfl hr1

set_option maxHeartbeats 800000 in
include hp ha in
open Classical in
/-- For one strip per old fragment the genuine new deep-packet menu
fits in the enlarged slack. No further geometric supplier is assumed. -/
theorem single_refinement_deep_bound (hN : 1 ≤ N) (hL : 0 ≤ L) (hα : 0 ≤ α)
    (hκ : p.κ ≤ N ^ α) (hκ4 : 4 ≤ N ^ α)
    (β : ℝ) (hβ : a.gain ≤ β)
    (n : Fin a.n → Plane) (offset : Fin a.n → ℝ)
    (hn : ∀ v, ‖n v‖ = 1) :
    let r := N ^ (-(β - a.gain) * L) / (2 * N ^ α)
    let d := CoherentStripAtlas.singleRefinement (N ^ α) r n offset
    ∀ b : Fin p.C,
      (CoherentAtlasRefinement.refinementAtlas hp ha d β (N ^ α)).deep N L (4 * α) b →
      (({i : Fin (Fintype.card d.Label) |
        p.world ((CoherentAtlasRefinement.refinementAtlas hp ha d β (N ^ α)).original i) = p.world b ∧
          ((CoherentAtlasRefinement.refinementAtlas hp ha d β (N ^ α)).counted i ∩
            p.counted b).Nonempty}).ncard : ℝ) ≤ N ^ (4 * α) := by
  classical
  apply refinement_deep_bound hp ha
    (CoherentStripAtlas.singleRefinement (N ^ α)
      (N ^ (-(β - a.gain) * L) / (2 * N ^ α)) n offset) β (4 * α) (C₀ := 1)
    hN hL hβ (by linarith) (by
      change 0 < N ^ (-(β - a.gain) * L) / (2 * N ^ α)
      exact div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hN) _)
        (mul_pos (by norm_num) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hN) _)))
    (fun v _ => hn v)
  · simp only [CoherentStripAtlas.singleRefinement, Nat.cast_one, one_mul]
    norm_num only [Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat]
    rw [show N ^ (4 * α) = (N ^ α) ^ 4 by
      rw [show 4 * α = α * (4 : ℝ) by ring, Real.rpow_mul (zero_le_one.trans hN)]
      exact Real.rpow_natCast _ 4]
    have hh : (5 : ℝ) ≤ (N ^ α) ^ 3 := by
      calc
        _ ≤ (4 : ℝ) ^ 3 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hκ4 _
    nlinarith [mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg (zero_le_one.trans hN) α)]
  · intro b hb
    simpa only [CoherentStripAtlas.singleRefinement, Nat.cast_one, one_mul] using
      single_refinement_midpoint_small hp ha hN hL hκ hκ4 β hβ b hb.2

end Actual

end Submission.Lib.K4PotentialAtlasUpgrade.CoherentRefinementMenus
