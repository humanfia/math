-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/EndpointTransfer.lean.
-- Existing source and provenance comments are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.InflatedPoints
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.TranslationGraph

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.EndpointTransfer

open Finset
open scoped BigOperators Classical
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3TwoSided (Configuration Rate)
open TranslationGraph

/-- The critical endpoint estimate transfers to sparse lower point dimensions
with the full dimension loss. No prefix or fibre-excess hypothesis is needed. -/
theorem sparse_endpoint_rate {s d : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hd : d ≤ 2 - s) (H : Rate s (2 - s) 1) (α : ℝ) (hα : 0 < α) :
    ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      Configuration ρ η s d P m T → (P.card : ℝ) ≤ ρ ^ (-d - η) →
      c * ρ ^ (-(s + d - 1) + α) * m ≤ ((P.biUnion T).card : ℝ) := by
  let a := α / 4
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨ηR, DR, c, hηR, hDR, hc, hR⟩ := H a ha
  let ε := ηR / 4
  let ν := min (α / 4) (s / 8)
  let η := min (α / 4) (min (ηR / 4) (s / 8))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hν : 0 < ν := lt_min (by positivity) (by positivity)
  have hη : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hνα : ν ≤ α / 4 := min_le_left _ _
  have hνs : ν ≤ s / 8 := min_le_right _ _
  have hηα : η ≤ α / 4 := min_le_left _ _
  have hηR' : η ≤ ηR / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hηs : η ≤ s / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hd' : 0 ≤ 2 - s := by linarith
  have hd'2 : 2 - s ≤ 2 := by linarith
  have hgap : 0 < 2 - (2 - s) - 2 * η - ν := by linarith
  obtain ⟨DI, hDI, hInflate⟩ := exists_inflated_points hd' hd'2 hd hη.le hε hν hgap
  obtain ⟨DP, hDP, hsmallP⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      (show 0 < ηR - ε by dsimp [ε]; linarith) (by norm_num : (0 : ℝ) < 819200)
  obtain ⟨DL, hDL, hsmallL⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      (show 0 < ηR - η by linarith) (by norm_num : (0 : ℝ) < 2400)
  let c' := c * (4 : ℝ) ^ (1 - a) / 1600
  have hc' : 0 < c' := by dsimp [c']; positivity
  refine ⟨η, min DI (min DR (min DP DL)), c', hη, by positivity, hc', ?_⟩
  intro ρ hρ hρD hρ1 P m T hcfg hcard
  have hρDI := hρD.trans_le (min_le_left _ _)
  have hρDR := hρD.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρDP := hρD.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hρDL := hρD.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨W, Q, tag, hW, hWcard, hQ, hQcard, htag, hQbox, hQNC, hQsep⟩ :=
    hInflate ρ hρ hρDI hρ1 P hcfg.1 hcfg.2.1 hcfg.2.2.1 hcfg.2.2.2.1 hcard
  have hcut : ρ ^ (-ηR) ≤ (ρ / 4) ^ (-ηR) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have hbudget {A e : ℝ} (hsmall : A * ρ ^ (ηR - e) ≤ 1) :
      A * ρ ^ (-e) ≤ (ρ / 4) ^ (-ηR) := by
    apply le_trans _ hcut
    calc
      _ = (A * ρ ^ (ηR - e)) * ρ ^ (-ηR) := by
        rw [mul_assoc, ← Real.rpow_add hρ]
        congr 1
        ring
      _ ≤ 1 * ρ ^ (-ηR) := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = _ := one_mul _
  have hpoint : (51200 * ρ ^ (-ε)) * (4 : ℝ) ^ (2 - s) ≤ (ρ / 4) ^ (-ηR) := by
    have h4 : (4 : ℝ) ^ (2 - s) ≤ 16 := by
      calc
        _ ≤ (4 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hd'2
        _ = _ := by norm_num
    calc
      _ ≤ (51200 * ρ ^ (-ε)) * 16 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 819200 * ρ ^ (-ε) := by ring
      _ ≤ _ := hbudget (hsmallP ρ hρ hρDP)
  have hline : (400 * ρ ^ (-η)) * (6 : ℝ) ^ s ≤ (ρ / 4) ^ (-ηR) := by
    have h6 : (6 : ℝ) ^ s ≤ 6 := by
      calc
        _ ≤ (6 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1.le
        _ = _ := by norm_num
    calc
      _ ≤ (400 * ρ ^ (-η)) * 6 := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = 2400 * ρ ^ (-η) := by ring
      _ ≤ _ := hbudget (hsmallL ρ hρ hρDL)
  have hA : 1 ≤ 51200 * ρ ^ (-ε) := by
    have hpow := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1.le (by linarith : -ε ≤ 0)
    linarith
  obtain ⟨T', hcfg', hmass, hsize⟩ := configuration_of_translated_points hρ hρ1.le hη.le hs.le hd'
    hA hpoint hline P m T hcfg W Q tag hW hQ htag hQbox hQNC hQsep
  have hfine := hR (ρ / 4) (by positivity) (by linarith) (Q.image pointMap) (fibreSize m) T' hcfg'
  have hU : c * (ρ / 4) ^ (-1 + a) * fibreSize m ≤ (W.card : ℝ) * (P.biUnion T).card :=
    hfine.trans (by exact_mod_cast hsize)
  let r := (2 - s) - d + η + ν
  have htotal : c * (ρ / 4) ^ (-1 + a) * fibreSize m ≤
      4 * ρ ^ (-r) * (P.biUnion T).card :=
    hU.trans (mul_le_mul_of_nonneg_right hWcard (Nat.cast_nonneg _))
  have hmult := mul_le_mul_of_nonneg_left hmass
    (show 0 ≤ c * (ρ / 4) ^ (-1 + a) by positivity)
  have hraw : c * (ρ / 4) ^ (-1 + a) * m ≤ 1600 * ρ ^ (-r) * (P.biUnion T).card := by
    nlinarith
  have hscaled := mul_le_mul_of_nonneg_left hraw (show 0 ≤ ρ ^ r / 1600 by positivity)
  have hprod : ρ ^ r * ρ ^ (-r) = 1 := by rw [← Real.rpow_add hρ]; simp
  have hδpow : (ρ / 4) ^ (-1 + a) = ρ ^ (-1 + a) * (4 : ℝ) ^ (1 - a) := by
    rw [Real.div_rpow hρ.le (by norm_num), show (-1 + a) = -(1 - a) by ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
    simp only [div_eq_mul_inv, inv_inv]
  have hgain : c' * ρ ^ (-(s + d - 1) + (a + η + ν)) * m ≤ (P.biUnion T).card := by
    calc
      _ = (ρ ^ r / 1600) * (c * (ρ / 4) ^ (-1 + a) * m) := by
        rw [hδpow]
        dsimp [c']
        have hp : ρ ^ (-(s + d - 1) + (a + η + ν)) = ρ ^ r * ρ ^ (-1 + a) := by
          rw [← Real.rpow_add hρ]
          congr 1
          dsimp [r]
          ring
        rw [hp]
        ring
      _ ≤ _ := hscaled
      _ = _ := by
        calc
          _ = (ρ ^ r * ρ ^ (-r)) * (P.biUnion T).card := by ring
          _ = _ := by rw [hprod, one_mul]
  apply le_trans _ hgain
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ hc'.le
  exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by dsimp [a]; linarith)

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.EndpointTransfer
