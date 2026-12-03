-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/UnequalPencilCost.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/UnequalPencilCost.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit a9ada096,
-- file Submission/Obl/br3_ren_wang/UnequalPencilCost.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

/-!
Two nested profile costs with distinct coarse and conditional pencil
rates. This extends the scalar accounting of this tree's o005/x0093
ProfileFunctional.lean (eeb2f24b), without assuming that the two pencil
profiles have the same slope. The exact missing angular budget is
displayed, rather than hidden in a concavity premise.

These are scalar estimates. A geometric application must separately
certify both actual pencil rates. In particular, these formulas do not
extend a positive-pencil incidence theorem to angular dimension zero.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

/-- The inner and outer windows use their own actual pencil rates. -/
noncomputable def unequalNestedCost (h : ℝ → ℝ)
    (kC kF c u v p q r z : ℝ) : ℝ :=
  ((h u + windowCost h kC u (u + c) p q) +
    (h v + windowCost h kC v (v + c) r z)) / 2 +
      kF * (v - u) + (1 - c - v)

/-- The same cost on an interval with an arbitrary terminal clock. -/
noncomputable def terminalNestedCost (h : ℝ → ℝ)
    (kC kF L c u v p q r z : ℝ) : ℝ :=
  unequalNestedCost h kC kF c u v p q r z + (L - 1)

/-- General terminal clock version of the exact displacement identity. -/
theorem terminalNestedCost_expansion (h : ℝ → ℝ)
    (d kC kF L c u v p q r z : ℝ) :
    terminalNestedCost h kC kF L c u v p q r z -
        (d * L / 2 + kC * c + kF * (L - c)) =
      (d / 2 - kF) * u + (1 - d / 2 - kF) * (L - c - v) +
      ((d / 2 - kC) * (p - u) + (1 - d / 2 - kC) * (u + c - q) +
        (d / 2 - kC) * (r - v) + (1 - d / 2 - kC) * (v + c - z)) / 2 +
      ((h p - d * p) + (h q - d * q) +
        (h r - d * r) + (h z - d * z)) / 4 := by
  unfold terminalNestedCost unequalNestedCost windowCost
  ring

/-- Every cut displacement and point excess is charged explicitly.
Only the weighted sum of the two angular rates enters the baseline. -/
theorem unequalNestedCost_expansion (h : ℝ → ℝ)
    (d kC kF c u v p q r z : ℝ) :
    unequalNestedCost h kC kF c u v p q r z -
        (d / 2 + kC * c + kF * (1 - c)) =
      (d / 2 - kF) * u + (1 - d / 2 - kF) * (1 - c - v) +
      ((d / 2 - kC) * (p - u) + (1 - d / 2 - kC) * (u + c - q) +
        (d / 2 - kC) * (r - v) + (1 - d / 2 - kC) * (v + c - z)) / 2 +
      ((h p - d * p) + (h q - d * q) +
        (h r - d * r) + (h z - d * z)) / 4 := by
  unfold unequalNestedCost windowCost
  ring

/-- The actual coarse information cancels also for unequal pencil
rates. No proxy for that information is substituted. -/
theorem unequal_actual_information_cancellation {h H : ℝ → ℝ}
    {kC kF c u v p q r z I J L₀ L₁ LC : ℝ} (hzero : H 0 = 0)
    (hu : h u + windowCost h kC u (u + c) p q - I - L₀ ≤ H u)
    (hv : h v + windowCost h kC v (v + c) r z - I - L₁ ≤ H v)
    (hchart : windowCost H kF 0 (1 - c) u v - LC ≤ J) :
    unequalNestedCost h kC kF c u v p q r z - (L₀ + L₁) / 2 - LC ≤ I + J := by
  unfold unequalNestedCost
  unfold windowCost at hchart
  rw [hzero] at hchart
  linarith only [hu, hv, hchart]

-- The distance estimate is adapted from the private gap_of_distance
-- in this tree's o005/x0093 ProfileFunctional.lean at eeb2f24b.
private theorem unequal_gap_of_distance {X θ K ζ E G : ℝ}
    (hK : 0 ≤ K) (hζ : 0 < ζ) (hE : 0 ≤ E) (hG : 0 ≤ G)
    (hθ : θ ≤ G + K * E) (hX : ζ * E + G / 4 ≤ X) :
    ζ * θ / (4 * (K + ζ)) ≤ X := by
  apply (div_le_iff₀ (by positivity : 0 < 4 * (K + ζ))).mpr
  have hmul := mul_le_mul_of_nonneg_left hX (show 0 ≤ 4 * (K + ζ) by positivity)
  have hθmul := mul_le_mul_of_nonneg_left hθ hζ.le
  have hEG := mul_nonneg hE hK
  have hζE := mul_nonneg hE hζ.le
  nlinarith [mul_nonneg hζ.le hEG, mul_nonneg hζ.le hζE, mul_nonneg hK hG]

/-- A point excess pays a uniform gain for all nested cuts. Different
coarse and conditional angular dimensions are allowed. -/
theorem terminalNestedCost_gap {h : ℝ → ℝ} {L d kC kF c θ K ζ u v p q r z : ℝ}
    (hAC : 0 ≤ d / 2 - kC) (hBC : 0 ≤ 1 - d / 2 - kC)
    (hAF : 0 ≤ d / 2 - kF) (hBF : 0 ≤ 1 - d / 2 - kF)
    (hK : 0 ≤ K) (hζ : 0 < ζ)
    (hζAF : ζ ≤ d / 2 - kF) (hζBC : ζ ≤ (1 - d / 2 - kC) / 2)
    (hc : c ∈ Set.Icc 0 L) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ L - c)
    (hup : u ≤ p) (hpq : p ≤ q) (hq : q ≤ u + c)
    (hvr : v ≤ r) (hrz : r ≤ z) (hz : z ≤ v + c)
    (hbase : ∀ x ∈ Set.Icc (0 : ℝ) L, d * x ≤ h x)
    (hexcess : d * c + θ ≤ h c)
    (hlip : |(h c - d * c) - (h q - d * q)| ≤ K * |c - q|) :
    d * L / 2 + kC * c + kF * (L - c) + ζ * θ / (4 * (K + ζ)) ≤
      terminalNestedCost h kC kF L c u v p q r z := by
  have hp0 : 0 ≤ p := hu.trans hup
  have hq0 : 0 ≤ q := hp0.trans hpq
  have hq1 : q ≤ L := by linarith
  have hp1 : p ≤ L := hpq.trans hq1
  have hr0 : 0 ≤ r := hu.trans (huv.trans hvr)
  have hz0 : 0 ≤ z := hr0.trans hrz
  have hz1 : z ≤ L := by linarith
  have hr1 : r ≤ L := hrz.trans hz1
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
      terminalNestedCost h kC kF L c u v p q r z -
        (d * L / 2 + kC * c + kF * (L - c)) := by
    rw [terminalNestedCost_expansion]
    have hAu := mul_le_mul_of_nonneg_right hζAF hu
    have hBw := mul_le_mul_of_nonneg_right hζBC (show 0 ≤ u + c - q by linarith)
    have houter := mul_nonneg hBF (show 0 ≤ L - c - v by linarith)
    have hleft := mul_nonneg hAC (show 0 ≤ p - u by linarith)
    have hright := mul_nonneg hAC (show 0 ≤ r - v by linarith)
    have hlast := mul_nonneg hBC (show 0 ≤ v + c - z by linarith)
    nlinarith only [hAu, hBw, houter, hleft, hright, hlast, hgp, hgr, hgz]
  have hh := unequal_gap_of_distance hK hζ hE hgq hθ hcost
  linarith only [hh]

/-- The original unit-clock form of the general terminal estimate. -/
theorem unequalNestedCost_gap {h : ℝ → ℝ} {d kC kF c θ K ζ u v p q r z : ℝ}
    (hAC : 0 ≤ d / 2 - kC) (hBC : 0 ≤ 1 - d / 2 - kC)
    (hAF : 0 ≤ d / 2 - kF) (hBF : 0 ≤ 1 - d / 2 - kF)
    (hK : 0 ≤ K) (hζ : 0 < ζ)
    (hζAF : ζ ≤ d / 2 - kF) (hζBC : ζ ≤ (1 - d / 2 - kC) / 2)
    (hc : c ∈ Set.Icc 0 1) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1 - c)
    (hup : u ≤ p) (hpq : p ≤ q) (hq : q ≤ u + c)
    (hvr : v ≤ r) (hrz : r ≤ z) (hz : z ≤ v + c)
    (hbase : ∀ x ∈ Set.Icc (0 : ℝ) 1, d * x ≤ h x)
    (hexcess : d * c + θ ≤ h c)
    (hlip : |(h c - d * c) - (h q - d * q)| ≤ K * |c - q|) :
    d / 2 + kC * c + kF * (1 - c) + ζ * θ / (4 * (K + ζ)) ≤
      unequalNestedCost h kC kF c u v p q r z := by
  simpa only [terminalNestedCost, sub_self, add_zero, mul_one] using
    (terminalNestedCost_gap (L := 1) hAC hBC hAF hBF hK hζ hζAF hζBC
      hc hu huv hv hup hpq hq hvr hrz hz hbase hexcess hlip)

/-- The exact angular deficit is subtracted once, before the point
gain. This is the budget a general pencil selection must certify. -/
theorem unequalNestedCost_gap_of_budget
    {h : ℝ → ℝ} {s d γ kC kF c θ K ζ u v p q r z L : ℝ}
    (hAC : 0 ≤ d / 2 - kC) (hBC : 0 ≤ 1 - d / 2 - kC)
    (hAF : 0 ≤ d / 2 - kF) (hBF : 0 ≤ 1 - d / 2 - kF)
    (hK : 0 ≤ K) (hζ : 0 < ζ)
    (hζAF : ζ ≤ d / 2 - kF) (hζBC : ζ ≤ (1 - d / 2 - kC) / 2)
    (hc : c ∈ Set.Icc 0 1) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1 - c)
    (hup : u ≤ p) (hpq : p ≤ q) (hq : q ≤ u + c)
    (hvr : v ≤ r) (hrz : r ≤ z) (hz : z ≤ v + c)
    (hbase : ∀ x ∈ Set.Icc (0 : ℝ) 1, d * x ≤ h x)
    (hexcess : d * c + θ ≤ h c)
    (hlip : |(h c - d * c) - (h q - d * q)| ≤ K * |c - q|)
    (hbudget : s / 2 - γ - L ≤ kC * c + kF * (1 - c)) :
    (d + s) / 2 - γ - L + ζ * θ / (4 * (K + ζ)) ≤
      unequalNestedCost h kC kF c u v p q r z := by
  have hh := unequalNestedCost_gap hAC hBC hAF hBF hK hζ hζAF hζBC
    hc hu huv hv hup hpq hq hvr hrz hz hbase hexcess hlip
  linarith only [hh, hbudget]

/-- In the strict middle range, only the coarse pencil needs the two
additional margins. The conditional pencil may be arbitrarily small.
The displayed angular deficit leaves an explicit positive point gain. -/
theorem unequal_core_margin
    {h : ℝ → ℝ} {s d γ α β c θ u v p q r z : ℝ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hθ : 0 < θ)
    (hsd : s ≤ d) (hds : d + s ≤ 2)
    (hαd : α ≤ d + γ) (hαtop : α ≤ 2 - d + γ) (hβs : β ≤ s)
    (hc : c ∈ Set.Icc 0 1) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1 - c)
    (hup : u ≤ p) (hpq : p ≤ q) (hq : q ≤ u + c)
    (hvr : v ≤ r) (hrz : r ≤ z) (hz : z ≤ v + c)
    (hbase : ∀ x ∈ Set.Icc (0 : ℝ) 1, d * x ≤ h x)
    (hexcess : d * c + θ ≤ h c)
    (hlip : |(h c - d * c) - (h q - d * q)| ≤ 4 * |c - q|)
    (hbudget : s - (α * c + β * (1 - c)) ≤ γ * θ / 100) :
    (d + s) / 2 - γ + γ * θ / 200 ≤
      unequalNestedCost h (α / 2 - γ) (β / 2 - γ) c u v p q r z := by
  have hAC : 0 ≤ d / 2 - (α / 2 - γ) := by linarith
  have hBC : 0 ≤ 1 - d / 2 - (α / 2 - γ) := by linarith
  have hAF : 0 ≤ d / 2 - (β / 2 - γ) := by linarith
  have hBF : 0 ≤ 1 - d / 2 - (β / 2 - γ) := by linarith
  have hζAF : γ / 4 ≤ d / 2 - (β / 2 - γ) := by linarith
  have hζBC : γ / 4 ≤ (1 - d / 2 - (α / 2 - γ)) / 2 := by linarith
  have hang : s / 2 - γ - γ * θ / 200 ≤
      (α / 2 - γ) * c + (β / 2 - γ) * (1 - c) := by nlinarith only [hbudget]
  have hh := unequalNestedCost_gap_of_budget hAC hBC hAF hBF
    (show (0 : ℝ) ≤ 4 by norm_num) (show 0 < γ / 4 by positivity) hζAF hζBC
    hc hu huv hv hup hpq hq hvr hrz hz hbase hexcess hlip hang
  have hgain : γ * θ / 100 ≤ (γ / 4) * θ / (4 * (4 + γ / 4)) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * (4 + γ / 4))).mpr
    have hpos : 0 ≤ γ * θ := mul_nonneg hγ.le hθ.le
    have hsmall := mul_nonneg hpos (show 0 ≤ 1 - γ by linarith)
    nlinarith only [hpos, hsmall]
  linarith only [hh, hgain]

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
