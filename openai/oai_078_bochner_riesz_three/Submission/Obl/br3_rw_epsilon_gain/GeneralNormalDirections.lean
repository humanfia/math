-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GeneralNormalDirections.lean.
-- Original source attributions are retained below.
import Submission.Lib.BR3NormalGain.Preparation

/-! Scale conversion for the accepted general-dimensional normal preparation. -/
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralAffine

open Submission.Lib.BR3Incidence
open Submission.Lib.BR3AffineGain.Affine.NormalChart

/-- A global sample with a separated unit-normal bush at each original point. -/
structure NormalDirectionData (ρ κ s M : ℝ) (P : Finset Plane)
    (T : Plane → Finset Plane) where
  sample : Finset Plane
  sample_subset : sample ⊆ P.biUnion T
  sample_card : (sample.card : ℝ) ≤ (4 * ρ ^ (-s) / M) * (P.biUnion T).card
  directions : P → Finset Plane
  represented : ∀ x : P, ∀ e ∈ directions x,
    ∃ l ∈ sample ∩ T x, e = normal (l 0)
  unit : ∀ x : P, ∀ e ∈ directions x, ‖e‖ = 1
  separated : ∀ x : P, ∀ e ∈ directions x, ∀ e' ∈ directions x, e ≠ e' →
    4 * ρ ≤ dist e e'
  mass : ∀ x : P, (4 * ρ) ^ (κ - s) ≤ ((directions x).card : ℝ)
  count : ∀ x : P, ∀ (z : Plane) (r : ℝ), 4 * ρ ≤ r →
    (((directions x).filter (fun e => dist e z ≤ r)).card : ℝ) ≤
      (4 * ρ) ^ (-κ) * (r / (4 * ρ)) ^ s

/-- The accepted normal preparation, with both direction mass and counts
measured at the factor-four scale used by the failed configuration. -/
theorem prepare_normal_directions {s κ : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hκ : 0 < κ) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ η d M : ℝ, 0 < ρ → ρ < D →
      0 ≤ η → η ≤ κ / 256 → 0 ≤ d → 0 < M →
      ∀ (P : Finset Plane) (T : Plane → Finset Plane),
        Configuration ρ η s d M P T → Nonempty (NormalDirectionData ρ κ s M P T) := by
  classical
  obtain ⟨DN, hDN, hprepare⟩ := Submission.Lib.BR3NormalGain.prepare_general_normal_bush hs hs1
    (show 0 < κ / 4 by positivity)
  obtain ⟨DC, hDC, hsmall⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    (t := 3 * κ / 4) (C := (4 : ℝ) ^ (κ + 1)) (by positivity) (by positivity)
  refine ⟨min DN (min DC 1), lt_min hDN (lt_min hDC zero_lt_one), ?_⟩
  intro ρ η d M hρ hρD hη hηκ hd hM P T hc
  have hρ1 : ρ ≤ 1 := hρD.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨b⟩ := hprepare ρ η d M hρ (hρD.trans_le (min_le_left _ _)) hη (by linarith) hd hM P T hc
  have hreserve {t : ℝ} (ht : t ≤ κ + 1) : (4 : ℝ) ^ t * ρ ^ (3 * κ / 4) ≤ 1 :=
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) ht) (by positivity)).trans
      (hsmall ρ hρ (hρD.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
  have hmass (x : P) : (4 * ρ) ^ (κ - s) ≤ ((b.directions x).card : ℝ) := by
    have he : ρ ^ (3 * κ / 4) * ρ ^ (κ / 4 - s) = ρ ^ (κ - s) := by
      rw [← Real.rpow_add hρ]
      congr 1
      ring
    calc
      _ = ((4 : ℝ) ^ (κ - s) * ρ ^ (3 * κ / 4)) * ρ ^ (κ / 4 - s) := by
        rw [Real.mul_rpow (by norm_num) hρ.le, ← he]
        ring
      _ ≤ ρ ^ (κ / 4 - s) := mul_le_of_le_one_left (by positivity) (hreserve (by linarith))
      _ ≤ _ := b.mass x
  have hcoef : ρ ^ (-κ / 4 - s) ≤ (4 * ρ) ^ (-κ - s) := by
    have he : ρ ^ (-κ / 4 - s) = ρ ^ (3 * κ / 4) * ρ ^ (-κ - s) := by
      rw [← Real.rpow_add hρ]
      congr 1
      ring
    have hf : ρ ^ (3 * κ / 4) ≤ (4 : ℝ) ^ (-κ - s) := by
      apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) (κ + s))).mp
      have hcancel : (4 : ℝ) ^ (-κ - s) * 4 ^ (κ + s) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
        convert Real.rpow_zero 4 using 1
        congr 1
        ring
      rw [hcancel]
      nlinarith only [hreserve (t := κ + s) (by linarith)]
    rw [he, Real.mul_rpow (by norm_num) hρ.le]
    exact mul_le_mul_of_nonneg_right hf (by positivity)
  refine ⟨{ sample := b.sample
            sample_subset := b.sample_subset
            sample_card := b.sample_card
            directions := b.directions
            represented := b.represented
            unit := b.unit
            separated := b.separated
            mass := hmass
            count := ?_ }⟩
  intro x z R hR
  have hRp : 0 < R := (show 0 < 4 * ρ by positivity).trans_le hR
  calc
    _ ≤ ρ ^ (-(κ / 4)) * (R / ρ) ^ s := b.count x z R hR
    _ = ρ ^ (-κ / 4 - s) * R ^ s := by
      rw [Real.div_rpow hRp.le hρ.le, Real.rpow_sub hρ]
      ring
    _ ≤ (4 * ρ) ^ (-κ - s) * R ^ s := mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = _ := by
      rw [Real.div_rpow hRp.le (by positivity : 0 ≤ 4 * ρ),
        Real.rpow_sub (by positivity : 0 < 4 * ρ)]
      ring

end Submission.Obl.br3_rw_epsilon_gain.GeneralAffine
