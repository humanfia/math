-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- WeightedChart/ScalarSchemeMatch.lean; prior attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.CertifiedTubeScheme
import Submission.Obl.br3_ren_wang.Narrow.Scalar.UniformMenu

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Submission.Lib.BR3ChartChainCuts (cutCost)

theorem windowCostNat_le_fullIntegerWindowCost {s γ : ℝ} (hs : 0 < s)
    (h : ℕ → ℝ) (a b u v : ℕ) :
    Narrow.Scalar.windowCostNat h (s / 2 - γ) a b u v ≤ fullIntegerWindowCost h s γ a b u v := by
  have hh := Narrow.Scalar.central_le_cutCost (γ := γ) (L := (v : ℝ) - u)
    (A := h u - h a) (B := h v - h a) (tail := (b : ℝ) - v) hs
  unfold Narrow.Scalar.windowCostNat fullIntegerWindowCost fullLogWindowCost
  simp only [one_mul]
  linarith only [hh]

theorem integer_inner_floor_eq (h : ℕ → ℝ) (α γ : ℝ) (a k u p q : ℕ) :
    h (a + u) - h a + fullIntegerWindowCost h α γ (a + u) (a + u + k) (a + p) (a + q) =
      Narrow.Scalar.innerFullNat h α γ a k u p q := by
  unfold fullIntegerWindowCost fullLogWindowCost Narrow.Scalar.innerFullNat
  simp only [one_mul, Nat.cast_add]
  rw [show ((a : ℝ) + q) - ((a : ℝ) + p) = (q : ℝ) - p by ring,
    show ((a : ℝ) + u + k) - ((a : ℝ) + q) = (u : ℝ) + k - q by ring]

/-- The raw-fine scalar S1 cost is a genuine branch of the counting
functional after translating its coarse cuts to absolute point levels. -/
theorem finS1Cost_le_fullIntegerBallCost {s γ : ℝ} (hs : 0 < s)
    (h : ℕ → ℝ) (α β : ℝ) (H a k oP oQ u v p q r z : ℕ) :
    Narrow.Scalar.finS1Cost H h s γ α β a k oP oQ u v p q r z ≤
      fullIntegerBallCost h s α γ (β / 2 - γ) H a k oP oQ u v
        (a + p) (a + q) (a + r) (a + z) := by
  have hhead := windowCostNat_le_fullIntegerWindowCost (γ := γ) hs h 0 a oP oQ
  unfold Narrow.Scalar.finS1Cost Narrow.Scalar.tubeOuterCost fullIntegerBallCost
  rw [integer_inner_floor_eq, integer_inner_floor_eq]
  linarith only [hhead]

/-- The scalar menu's finite S1 branch gives the exact pure numerical
certificate consumed by the actual original-source power theorem. -/
theorem certifiedTubeScheme_of_finS1 {s d γ e : ℝ} {ψ : ℝ → ℝ}
    {H : ℕ} {h f : ℕ → ℝ} (hs : 0 < s) (he : 0 < e)
    (hS : Narrow.Scalar.FinS1 s d γ e ψ H h f) :
    CertifiedTubeScheme ψ e s γ ((d + s) / 2 - γ) H h f := by
  obtain ⟨a, k, i, j, l, hel, hls, hli, hi1, hlj, hj1, _hlk, hmacro, hcoarse, htail, hgain⟩ := hS
  have hg : 0 < (l : ℝ) * e := he.trans_le hel
  have hnonneg := mul_nonneg hg.le (Nat.cast_nonneg H)
  have hfit : a + k ≤ H := by
    have hh : (a : ℝ) + k ≤ H := by linarith only [hmacro, hnonneg]
    exact_mod_cast hh
  refine ⟨l * e, i * e, j * e, a, k, hel, hli, hi1, hlj, hj1, hfit,
    by linarith only [hmacro], hcoarse, ?_, ?_⟩
  · intro u hku huH
    have hsum : k + (u - k) = u := by omega
    have hh := htail (u - k) (by omega : a + k + (u - k) ≤ H)
    simpa only [hsum] using hh
  · intro oP oQ u v p q r z hoPQ hoQa huv hvH hup hpq hq hvr hrz hz
    have hcuts : Narrow.Scalar.FinCutsIn H a k oP oQ u v (p - a) (q - a) (r - a) (z - a) :=
      ⟨hoPQ, hoQa, huv, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    have hh := (hgain oP oQ u v (p - a) (q - a) (r - a) (z - a) hcuts).trans
      (finS1Cost_le_fullIntegerBallCost hs h (i * e) (j * e) H a k oP oQ u v
        (p - a) (q - a) (r - a) (z - a))
    have hp' : a + (p - a) = p := by omega
    have hq' : a + (q - a) = q := by omega
    have hr' : a + (r - a) = r := by omega
    have hz' : a + (z - a) = z := by omega
    simpa only [hp', hq', hr', hz'] using hh

end Submission.Obl.br3_ren_wang.WeightedChart
