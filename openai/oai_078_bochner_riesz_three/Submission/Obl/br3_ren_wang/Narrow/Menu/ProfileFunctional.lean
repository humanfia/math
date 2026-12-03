-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/ProfileFunctional.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/ProfileFunctional.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit a9ada096,
-- file Submission/Obl/br3_ren_wang/ProfileFunctional.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
-- From this LOT tree, o005/x0093, origin/x0093 at eeb2f24b.
import Mathlib

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

/-- The three branches `min(D,1,D/2+k)` integrated on a lower-convex
profile. No geometric realization is asserted by this scalar definition. -/
noncomputable def windowCost (h : ℝ → ℝ) (k a b u v : ℝ) : ℝ :=
  (h u + h v) / 2 - h a + k * (v - u) + (b - v)

/-- Two nested chart-window costs, after the actual coarse information
has canceled. Every cut is still explicit. -/
noncomputable def nestedCost (h : ℝ → ℝ) (k c u v p q r z : ℝ) : ℝ :=
  ((h u + windowCost h k u (u + c) p q) +
    (h v + windowCost h k v (v + c) r z)) / 2 + k * (v - u) + (1 - c - v)

/-- Exact bookkeeping: every cut displacement has a positive price
at a strict middle dimension. The four remaining terms are ACTUAL
point-profile excesses, with no concavity assumption. -/
theorem nestedCost_expansion (h : ℝ → ℝ) (d k c u v p q r z : ℝ) :
    nestedCost h k c u v p q r z - (d / 2 + k) =
      (d / 2 - k) * u + (1 - d / 2 - k) * (1 - c - v) +
      ((d / 2 - k) * (p - u) + (1 - d / 2 - k) * (u + c - q) +
        (d / 2 - k) * (r - v) + (1 - d / 2 - k) * (v + c - z)) / 2 +
      ((h p - d * p) + (h q - d * q) + (h r - d * r) + (h z - d * z)) / 4 := by
  unfold nestedCost windowCost
  ring

/-- The ACTUAL coarse information cancels before any optimization over
the chart cuts. No replacement by its lower rate and no monotonicity
claim about a single minimum chart dimension are needed here. -/
theorem actual_information_cancellation {h H : ℝ → ℝ}
    {k c u v p q r z I J L₀ L₁ LC : ℝ} (hzero : H 0 = 0)
    (hu : h u + windowCost h k u (u + c) p q - I - L₀ ≤ H u)
    (hv : h v + windowCost h k v (v + c) r z - I - L₁ ≤ H v)
    (hchart : windowCost H k 0 (1 - c) u v - LC ≤ J) :
    nestedCost h k c u v p q r z - (L₀ + L₁) / 2 - LC ≤ I + J := by
  unfold nestedCost
  unfold windowCost at hchart
  rw [hzero] at hchart
  linarith only [hu, hv, hchart]

private theorem gap_of_distance {X θ K ζ E G : ℝ}
    (hK : 0 ≤ K) (hζ : 0 < ζ) (hE : 0 ≤ E) (hG : 0 ≤ G)
    (hθ : θ ≤ G + K * E) (hX : ζ * E + G / 4 ≤ X) :
    ζ * θ / (4 * (K + ζ)) ≤ X := by
  apply (div_le_iff₀ (by positivity : 0 < 4 * (K + ζ))).mpr
  have hmul := mul_le_mul_of_nonneg_left hX (show 0 ≤ 4 * (K + ζ) by positivity)
  have hθmul := mul_le_mul_of_nonneg_left hθ hζ.le
  have hEG := mul_nonneg hE hK
  have hζE := mul_nonneg hE hζ.le
  nlinarith [mul_nonneg hζ.le hEG, mul_nonneg hζ.le hζE, mul_nonneg hK hG]

/-- A uniform strict gap for every tuple of nested cuts. The profile
may be arbitrarily nonconcave. The only regularity used is a Lipschitz
bound for its excess, to charge a cut that avoids the known excess. -/
theorem nestedCost_gap {h : ℝ → ℝ} {d k c θ K ζ u v p q r z : ℝ}
    (hA : 0 ≤ d / 2 - k) (hB : 0 ≤ 1 - d / 2 - k)
    (hK : 0 ≤ K) (hζ : 0 < ζ) (hζA : ζ ≤ d / 2 - k)
    (hζB : ζ ≤ (1 - d / 2 - k) / 2)
    (hc : c ∈ Set.Icc 0 1) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1 - c)
    (hup : u ≤ p) (hpq : p ≤ q) (hq : q ≤ u + c)
    (hvr : v ≤ r) (hrz : r ≤ z) (hz : z ≤ v + c)
    (hbase : ∀ x ∈ Set.Icc (0 : ℝ) 1, d * x ≤ h x)
    (hexcess : d * c + θ ≤ h c)
    (hlip : |(h c - d * c) - (h q - d * q)| ≤ K * |c - q|) :
    d / 2 + k + ζ * θ / (4 * (K + ζ)) ≤ nestedCost h k c u v p q r z := by
  have hp0 : 0 ≤ p := hu.trans hup
  have hq0 : 0 ≤ q := hp0.trans hpq
  have hq1 : q ≤ 1 := by linarith
  have hp1 : p ≤ 1 := hpq.trans hq1
  have hr0 : 0 ≤ r := hu.trans (huv.trans hvr)
  have hz0 : 0 ≤ z := hr0.trans hrz
  have hz1 : z ≤ 1 := by linarith
  have hr1 : r ≤ 1 := hrz.trans hz1
  have hgp : 0 ≤ h p - d * p := sub_nonneg.mpr (hbase p ⟨hp0, hp1⟩)
  have hgq : 0 ≤ h q - d * q := sub_nonneg.mpr (hbase q ⟨hq0, hq1⟩)
  have hgr : 0 ≤ h r - d * r := sub_nonneg.mpr (hbase r ⟨hr0, hr1⟩)
  have hgz : 0 ≤ h z - d * z := sub_nonneg.mpr (hbase z ⟨hz0, hz1⟩)
  have hE : 0 ≤ u + (u + c - q) := by linarith
  have hdist : |c - q| ≤ u + (u + c - q) := by
    rw [abs_le]
    constructor <;> linarith
  have hθ : θ ≤ (h q - d * q) + K * (u + (u + c - q)) := by
    have hh := (le_abs_self ((h c - d * c) - (h q - d * q))).trans hlip
    have hm := mul_le_mul_of_nonneg_left hdist hK
    linarith
  have hcost : ζ * (u + (u + c - q)) + (h q - d * q) / 4 ≤
      nestedCost h k c u v p q r z - (d / 2 + k) := by
    rw [nestedCost_expansion]
    have hAu := mul_le_mul_of_nonneg_right hζA hu
    have hBw := mul_le_mul_of_nonneg_right hζB (show 0 ≤ u + c - q by linarith)
    have houter := mul_nonneg hB (show 0 ≤ 1 - c - v by linarith)
    have hleft := mul_nonneg hA (show 0 ≤ p - u by linarith)
    have hright := mul_nonneg hA (show 0 ≤ r - v by linarith)
    have hlast := mul_nonneg hB (show 0 ≤ v + c - z by linarith)
    nlinarith only [hAu, hBw, houter, hleft, hright, hlast, hgp, hgr, hgz]
  have hh := gap_of_distance hK hζ hE hgq hθ hcost
  linarith only [hh]

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
