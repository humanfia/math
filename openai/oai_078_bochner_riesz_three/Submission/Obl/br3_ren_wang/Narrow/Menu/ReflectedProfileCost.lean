-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/ReflectedProfileCost.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/ReflectedProfileCost.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit a9ada096,
-- file Submission/Obl/br3_ren_wang/ReflectedProfileCost.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Submission.Obl.br3_ren_wang.Narrow.Menu.UnequalPencilCost

/-!
The second inner window exposes the reflected point clock L-c.
Its distance is paid by the outer right displacement and the second
inner left displacement. This complements the c-endpoint point gap.
-/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

/-- A point excess at the reflected clock gives a strict gap for every
nested cut. Only actual point values and cut displacements enter. -/
theorem terminalNestedCost_gap_reflected
    {h : ℝ → ℝ} {L d kC kF c θ K ζ u v p q r z : ℝ}
    (hAC : 0 ≤ d / 2 - kC) (hBC : 0 ≤ 1 - d / 2 - kC)
    (hAF : 0 ≤ d / 2 - kF) (hBF : 0 ≤ 1 - d / 2 - kF)
    (hK : 0 ≤ K) (hζ : 0 < ζ)
    (hζBF : ζ ≤ 1 - d / 2 - kF) (hζAC : ζ ≤ (d / 2 - kC) / 2)
    (hc : c ∈ Set.Icc 0 L) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ L - c)
    (hup : u ≤ p) (hpq : p ≤ q) (hq : q ≤ u + c)
    (hvr : v ≤ r) (hrz : r ≤ z) (hz : z ≤ v + c)
    (hbase : ∀ x ∈ Set.Icc (0 : ℝ) L, d * x ≤ h x)
    (hexcess : d * (L - c) + θ ≤ h (L - c))
    (hlip : |(h (L - c) - d * (L - c)) - (h r - d * r)| ≤ K * |L - c - r|) :
    d * L / 2 + kC * c + kF * (L - c) + ζ * θ / (4 * (K + ζ)) ≤
      terminalNestedCost h kC kF L c u v p q r z := by
  have hp0 : 0 ≤ p := hu.trans hup
  have hq0 : 0 ≤ q := hp0.trans hpq
  have hqL : q ≤ L := by linarith only [hq, huv, hv]
  have hpL : p ≤ L := hpq.trans hqL
  have hr0 : 0 ≤ r := (hu.trans huv).trans hvr
  have hz0 : 0 ≤ z := hr0.trans hrz
  have hzL : z ≤ L := by linarith only [hz, hv]
  have hrL : r ≤ L := hrz.trans hzL
  have hgp := sub_nonneg.mpr (hbase p ⟨hp0, hpL⟩)
  have hgq := sub_nonneg.mpr (hbase q ⟨hq0, hqL⟩)
  have hgr := sub_nonneg.mpr (hbase r ⟨hr0, hrL⟩)
  have hgz := sub_nonneg.mpr (hbase z ⟨hz0, hzL⟩)
  let D := (L - c - v) + (r - v)
  have hD : 0 ≤ D := by dsimp only [D]; linarith only [hv, hvr]
  have hdist : |L - c - r| ≤ D := by
    rw [abs_le]
    dsimp only [D]
    constructor <;> linarith only [hv, hvr]
  have hθ : θ ≤ (h r - d * r) + K * D := by
    have hh := (le_abs_self ((h (L - c) - d * (L - c)) - (h r - d * r))).trans hlip
    have hm := mul_le_mul_of_nonneg_left hdist hK
    linarith only [hexcess, hh, hm]
  let X := terminalNestedCost h kC kF L c u v p q r z -
    (d * L / 2 + kC * c + kF * (L - c))
  have hX : ζ * D + (h r - d * r) / 4 ≤ X := by
    dsimp only [X, D]
    rw [terminalNestedCost_expansion]
    have hBv := mul_le_mul_of_nonneg_right hζBF (show 0 ≤ L - c - v by linarith only [hv])
    have hAr := mul_le_mul_of_nonneg_right hζAC (sub_nonneg.mpr hvr)
    have hleft := mul_nonneg hAF hu
    have hfirst := mul_nonneg hAC (sub_nonneg.mpr hup)
    have hsecond := mul_nonneg hBC (show 0 ≤ u + c - q by linarith only [hq])
    have hlast := mul_nonneg hBC (show 0 ≤ v + c - z by linarith only [hz])
    nlinarith only [hBv, hAr, hleft, hfirst, hsecond, hlast, hgp, hgq, hgz]
  have hden : 0 < 4 * (K + ζ) := by positivity
  have hgap : ζ * θ / (4 * (K + ζ)) ≤ X := by
    apply (div_le_iff₀ hden).mpr
    have hm := mul_le_mul_of_nonneg_left hX hden.le
    have ht := mul_le_mul_of_nonneg_left hθ hζ.le
    have hKD := mul_nonneg hK hD
    have hζD := mul_nonneg hζ.le hD
    nlinarith only [hm, ht, mul_nonneg hζ.le hKD, mul_nonneg hζ.le hζD,
      mul_nonneg hK hgr]
  dsimp only [X] at hgap
  linarith only [hgap]

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
