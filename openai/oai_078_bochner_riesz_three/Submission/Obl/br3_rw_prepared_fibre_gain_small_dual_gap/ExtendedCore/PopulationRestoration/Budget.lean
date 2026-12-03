-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/PopulationRestoration/Budget.lean.
-- Existing source and provenance comments are retained below.
-- Adapted from this LOT tree o146, x0738 at 004053fd399b0d2830d12b4885796b81522adfa6, Submission/Obl/br3_rw_fibre_prefix_excess_gain/PopulationRestoration/Budget.lean.
import Submission.Lib.BR3AffineGain.SamplingCore.Scales

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.PopulationRestoration

open Submission.Lib.BR3AffineGain.SamplingCore

/-- The point restoration budget is uniform over the source normalized
constant. Only its absolute population `A * q` must be below dimension two. -/
theorem exists_restoration_budget {d ε ν τ : ℝ} (hε : 0 < ε) (hν : 0 < ν)
    (hgap : 0 < 2 - d - τ - ν) :
    ∃ D : ℝ, 0 < D ∧ ∀ δ A v q : ℝ,
      0 < δ → δ < D → δ < 1 → 1 ≤ A → 1 ≤ q →
      δ ^ (-2 : ℝ) ≤ v → v ≤ 4 * δ ^ (-2 : ℝ) → q ≤ 64 * δ ^ (-2 : ℝ) →
      A * q ≤ δ ^ (-d - τ) →
      let p := δ ^ (-ν) * A / v
      let H := 1600 * δ ^ (-ε) * p * v * q
      0 < p ∧ p ≤ 1 ∧ 1600 * p * v * q ≤ H ∧
        Real.exp (-(p * v) / 4) + Real.exp (-2 * p * v) +
          (v * q) ^ 4 * Real.exp (-H / (8 * A * q)) +
          800 * δ ^ 2 * p * v * q < 1 := by
  obtain ⟨D₁, hD₁, h₁⟩ := exists_power_exp_small 1 0 ν (1 / 4) (1 / 4) hν
    (by norm_num) (by norm_num)
  obtain ⟨D₂, hD₂, h₂⟩ := exists_power_exp_small 1 0 ν 2 (1 / 4) hν
    (by norm_num) (by norm_num)
  obtain ⟨D₃, hD₃, h₃⟩ := exists_power_exp_small (256 ^ 4) 16 (ε + ν) 200 (1 / 4)
    (by positivity) (by norm_num) (by norm_num)
  obtain ⟨D₄, hD₄, h₄⟩ := exists_small_power hgap (show (0 : ℝ) < 3200 by norm_num)
  refine ⟨min D₁ (min D₂ (min D₃ D₄)), by positivity, ?_⟩
  intro δ A v q hδ hδD hδ1 hA hq hvlow hvhigh hqhigh hAq
  dsimp only
  have hAp : 0 < A := by linarith
  have hqp : 0 < q := by linarith
  have hvp : 0 < v := (Real.rpow_pos_of_pos hδ (-2)).trans_le hvlow
  let p := δ ^ (-ν) * A / v
  let H := 1600 * δ ^ (-ε) * p * v * q
  have hp : 0 < p := by dsimp [p]; positivity
  have hpv : p * v = δ ^ (-ν) * A := by dsimp [p]; field_simp
  have hAbound : A ≤ δ ^ (-d - τ) := by nlinarith
  have hp1 : p ≤ 1 := by
    apply (div_le_one hvp).mpr
    calc
      δ ^ (-ν) * A ≤ δ ^ (-ν) * δ ^ (-d - τ) :=
        mul_le_mul_of_nonneg_left hAbound (by positivity)
      _ = δ ^ (-ν - d - τ) := by rw [← Real.rpow_add hδ]; congr 1; ring
      _ ≤ δ ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)
      _ ≤ v := hvlow
  have hHp : 1600 * p * v * q ≤ H := by
    have hεpow : 1 ≤ δ ^ (-ε) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1.le (by linarith)
    dsimp [H]
    nlinarith [mul_le_mul_of_nonneg_right hεpow (show 0 ≤ 1600 * p * v * q by positivity)]
  have hfirst := h₁ δ hδ (hδD.trans_le (min_le_left _ _))
  have hsecond := h₂ δ hδ (hδD.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hthird := h₃ δ hδ (hδD.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hfourth := h₄ δ hδ (hδD.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  simp only [neg_zero, Real.rpow_zero, mul_one, one_mul] at hfirst hsecond
  have hpvlow : δ ^ (-ν) ≤ p * v := by rw [hpv]; nlinarith [Real.rpow_pos_of_pos hδ (-ν)]
  have hlo : Real.exp (-(p * v) / 4) < 1 / 4 := by
    apply lt_of_le_of_lt (Real.exp_le_exp.mpr (show -(p * v) / 4 ≤ -(1 / 4 : ℝ) * δ ^ (-ν) by linarith)) hfirst
  have hhi : Real.exp (-2 * p * v) < 1 / 4 := by
    apply lt_of_le_of_lt (Real.exp_le_exp.mpr (show -2 * p * v ≤ -2 * δ ^ (-ν) by nlinarith)) hsecond
  have hVQ : (v * q) ^ 4 ≤ (256 : ℝ) ^ 4 * δ ^ (-16 : ℝ) := by
    have hproduct : v * q ≤ 256 * δ ^ (-4 : ℝ) := by
      calc
        _ ≤ (4 * δ ^ (-2 : ℝ)) * (64 * δ ^ (-2 : ℝ)) :=
          mul_le_mul hvhigh hqhigh hqp.le (by positivity)
        _ = 256 * (δ ^ (-2 : ℝ) * δ ^ (-2 : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hδ]; norm_num
    calc
      _ ≤ (256 * δ ^ (-4 : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hproduct 4
      _ = _ := by
        rw [mul_pow, ← Real.rpow_mul_natCast hδ.le]
        norm_num
  have hratio : H / (8 * A * q) = 200 * δ ^ (-(ε + ν)) := by
    dsimp [H]
    rw [show 1600 * δ ^ (-ε) * p * v * q = 1600 * δ ^ (-ε) * (p * v) * q by ring,
      hpv, show -(ε + ν) = -ε + -ν by ring, Real.rpow_add hδ]
    field_simp
    ring
  have htests : (v * q) ^ 4 * Real.exp (-H / (8 * A * q)) < 1 / 4 := by
    calc
      _ = (v * q) ^ 4 * Real.exp (-200 * δ ^ (-(ε + ν))) := by rw [neg_div, hratio]; ring_nf
      _ ≤ (256 : ℝ) ^ 4 * δ ^ (-16 : ℝ) * Real.exp (-200 * δ ^ (-(ε + ν))) :=
        mul_le_mul_of_nonneg_right hVQ (Real.exp_nonneg _)
      _ < _ := hthird
  have hcollision : 800 * δ ^ 2 * p * v * q ≤ 1 / 4 := by
    have hpow : δ ^ 2 * δ ^ (-ν) * δ ^ (-d - τ) = δ ^ (2 - d - τ - ν) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hδ, ← Real.rpow_add hδ]
      congr 1
      ring
    have hmassbound : 800 * δ ^ 2 * p * v * q ≤ 800 * δ ^ (2 - d - τ - ν) := by
      calc
        _ = 800 * δ ^ 2 * (p * v) * q := by ring
        _ = 800 * δ ^ 2 * δ ^ (-ν) * (A * q) := by rw [hpv]; ring
        _ ≤ 800 * δ ^ 2 * δ ^ (-ν) * δ ^ (-d - τ) :=
          mul_le_mul_of_nonneg_left hAq (by positivity)
        _ = 800 * (δ ^ 2 * δ ^ (-ν) * δ ^ (-d - τ)) := by ring
        _ = _ := by rw [hpow]
    linarith
  refine ⟨hp, hp1, hHp, ?_⟩
  linarith

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.PopulationRestoration
