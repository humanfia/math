-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/TubePencilRounding.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.FullIntegerTubeCost

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Submission.Lib.BR3ChartChainCuts (cutCost)

/-- Lowering a positive pencil exponent costs at most its change times
the actual angular length, simultaneously for all four branches. -/
theorem cutCost_positive_pencil_loss {p p' γ L A B T : ℝ}
    (hp : 0 < p) (hp' : 0 < p') (hpp : p' ≤ p) (hL : 0 ≤ L) :
    cutCost p γ L A B T ≤ cutCost p' γ L A B T + (p - p') * L := by
  unfold cutCost
  rw [if_neg hp.ne', if_neg hp'.ne']
  let Z := max (A + p' * L) (max ((A + B) / 2)
    (max ((A + B + p' * L) / 2 - γ * L) (B + (p' - 1) * L)))
  have h1 : A + p' * L ≤ Z := le_max_left _ _
  have h2 : (A + B) / 2 ≤ Z := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : (A + B + p' * L) / 2 - γ * L ≤ Z :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h4 : B + (p' - 1) * L ≤ Z :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hδ := mul_nonneg (sub_nonneg.mpr hpp) hL
  have hh : max (A + p * L) (max ((A + B) / 2)
      (max ((A + B + p * L) / 2 - γ * L) (B + (p - 1) * L))) ≤ Z + (p - p') * L := by
    apply max_le (by nlinarith only [h1])
    apply max_le (by nlinarith only [h2, hδ])
    exact max_le (by nlinarith only [h3, hδ]) (by nlinarith only [h4])
  change _ ≤ Z + T + (p - p') * L
  linarith only [hh]

/-- Both pencil dimensions may be rounded down to a fixed finite menu.
At every natural cut the total cost loss is at most twice the dimension
mesh times the original horizon. No point-profile hypothesis is used. -/
theorem fullIntegerBallCost_pencil_loss
    {h : ℕ → ℝ} {s α α' β β' γ ν : ℝ} {M a k oP oQ u v p q r z : ℕ}
    (hα : 0 < α) (hα' : 0 < α') (hαle : α' ≤ α)
    (hαdiff : α - α' ≤ ν) (hβdiff : β - β' ≤ ν) (hν : 0 ≤ ν)
    (huv : u ≤ v) (hvM : a + v + k ≤ M)
    (hup : a + u ≤ p) (hpq : p ≤ q) (hq : q ≤ a + u + k)
    (hvr : a + v ≤ r) (hrz : r ≤ z) (hz : z ≤ a + v + k) :
    fullIntegerBallCost h s α γ (β / 2 - γ) M a k oP oQ u v p q r z ≤
      fullIntegerBallCost h s α' γ (β' / 2 - γ) M a k oP oQ u v p q r z + 2 * ν * M := by
  have hU0 : (0 : ℝ) ≤ (q : ℝ) - p := sub_nonneg.mpr (Nat.cast_le.mpr hpq)
  have hV0 : (0 : ℝ) ≤ (z : ℝ) - r := sub_nonneg.mpr (Nat.cast_le.mpr hrz)
  have hUM : (q : ℝ) - p ≤ M := by
    have hh : (q : ℝ) ≤ M := by exact_mod_cast (show q ≤ M by omega)
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    linarith only [hh, hp0]
  have hVM : (z : ℝ) - r ≤ M := by
    have hh : (z : ℝ) ≤ M := by exact_mod_cast (hz.trans hvM)
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    linarith only [hh, hr0]
  have hUcost : fullIntegerWindowCost h α γ (a + u) (a + u + k) p q ≤
      fullIntegerWindowCost h α' γ (a + u) (a + u + k) p q + ν * M := by
    have hh := cutCost_positive_pencil_loss (γ := γ) (A := h p - h (a + u))
      (B := h q - h (a + u)) (T := ((a + u + k : ℕ) : ℝ) - q) hα hα' hαle hU0
    have hprod := mul_le_mul hαdiff hUM hU0 hν
    unfold fullIntegerWindowCost fullLogWindowCost
    simp only [one_mul]
    linarith only [hh, hprod]
  have hVcost : fullIntegerWindowCost h α γ (a + v) (a + v + k) r z ≤
      fullIntegerWindowCost h α' γ (a + v) (a + v + k) r z + ν * M := by
    have hh := cutCost_positive_pencil_loss (γ := γ) (A := h r - h (a + v))
      (B := h z - h (a + v)) (T := ((a + v + k : ℕ) : ℝ) - z) hα hα' hαle hV0
    have hprod := mul_le_mul hαdiff hVM hV0 hν
    unfold fullIntegerWindowCost fullLogWindowCost
    simp only [one_mul]
    linarith only [hh, hprod]
  have hUV0 : (0 : ℝ) ≤ (v : ℝ) - u := sub_nonneg.mpr (Nat.cast_le.mpr huv)
  have hUVM : (v : ℝ) - u ≤ M := by
    have hh : (v : ℝ) ≤ M := by exact_mod_cast (show v ≤ M by omega)
    have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
    linarith only [hh, hu0]
  have hFine := mul_le_mul (show (β - β') / 2 ≤ ν by linarith only [hβdiff, hν])
    hUVM hUV0 hν
  unfold fullIntegerBallCost
  nlinarith only [hUcost, hVcost, hFine]

end Submission.Obl.br3_ren_wang.WeightedChart
