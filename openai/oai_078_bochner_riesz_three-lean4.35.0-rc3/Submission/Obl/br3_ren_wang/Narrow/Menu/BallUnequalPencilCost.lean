-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/BallUnequalPencilCost.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/BallUnequalPencilCost.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit a9ada096,
-- file Submission/Obl/br3_ren_wang/BallUnequalPencilCost.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Submission.Obl.br3_ren_wang.Narrow.Menu.ContactProfileCost
import Submission.Obl.br3_ren_wang.Narrow.Menu.AngularBudgetSelection

/-!
An outer point ball shortens the actual conditional pencil clock. A
pencil excess on that shorter clock can then pay the old point-ball
excess. The coarse and conditional pencil exponents remain distinct.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

noncomputable def ballUnequalCost (h : ℝ → ℝ)
    (kO kC kF a c oP oQ u v p q r z : ℝ) : ℝ :=
  windowCost h kO 0 a oP oQ +
    terminalNestedCost (fun t => h (a + t) - h a) kC kF (1 - a) c u v p q r z

/-- A lower chord bounds every nested cut by the exact weighted angular
budget, without concavity of the point profile. -/
theorem terminalNestedCost_lower_of_baseline
    {h : ℝ → ℝ} {d kC kF L c u v p q r z : ℝ}
    (hAC : 0 ≤ d / 2 - kC) (hBC : 0 ≤ 1 - d / 2 - kC)
    (hAF : 0 ≤ d / 2 - kF) (hBF : 0 ≤ 1 - d / 2 - kF)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ L - c)
    (hup : u ≤ p) (hpq : p ≤ q) (hq : q ≤ u + c)
    (hvr : v ≤ r) (hrz : r ≤ z) (hz : z ≤ v + c)
    (hbase : ∀ t ∈ Set.Icc (0 : ℝ) L, d * t ≤ h t) :
    d * L / 2 + kC * c + kF * (L - c) ≤
      terminalNestedCost h kC kF L c u v p q r z := by
  have hp0 : 0 ≤ p := hu.trans hup
  have hq0 : 0 ≤ q := hp0.trans hpq
  have hr0 : 0 ≤ r := hu.trans (huv.trans hvr)
  have hz0 : 0 ≤ z := hr0.trans hrz
  have hqL : q ≤ L := by linarith only [hq, huv, hv]
  have hzL : z ≤ L := by linarith only [hz, hv]
  have hgp := hbase p ⟨hp0, hpq.trans hqL⟩
  have hgq := hbase q ⟨hq0, hqL⟩
  have hgr := hbase r ⟨hr0, hrz.trans hzL⟩
  have hgz := hbase z ⟨hz0, hzL⟩
  have hAu := mul_nonneg hAF hu
  have hBv := mul_nonneg hBF (show 0 ≤ L - c - v by linarith only [hv])
  have hAp := mul_nonneg hAC (sub_nonneg.mpr hup)
  have hBq := mul_nonneg hBC (show 0 ≤ u + c - q by linarith only [hq])
  have hAr := mul_nonneg hAC (sub_nonneg.mpr hvr)
  have hBz := mul_nonneg hBC (show 0 ≤ v + c - z by linarith only [hz])
  have hexp := terminalNestedCost_expansion h d kC kF L c u v p q r z
  nlinarith only [hexp, hgp, hgq, hgr, hgz, hAu, hBv, hAp, hBq, hAr, hBz]

/-- The old point-ball excess is charged exactly once; all angular
contributions use their actual remaining clock lengths. -/
theorem ballUnequalCost_lower_of_baseline
    {h : ℝ → ℝ} {d kO kC kF a c oP oQ u v p q r z : ℝ}
    (hAO : 0 ≤ d / 2 - kO) (hBO : 0 ≤ 1 - d / 2 - kO)
    (hAC : 0 ≤ d / 2 - kC) (hBC : 0 ≤ 1 - d / 2 - kC)
    (hAF : 0 ≤ d / 2 - kF) (hBF : 0 ≤ 1 - d / 2 - kF)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c ≤ 1)
    (hoP : 0 ≤ oP) (hoPQ : oP ≤ oQ) (hoQ : oQ ≤ a)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1 - a - c)
    (hup : u ≤ p) (hpq : p ≤ q) (hq : q ≤ u + c)
    (hvr : v ≤ r) (hrz : r ≤ z) (hz : z ≤ v + c)
    (hzero : h 0 = 0)
    (hbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, d * t ≤ h t) :
    d / 2 + kO * a + kC * c + kF * (1 - a - c) - (h a - d * a) ≤
      ballUnequalCost h kO kC kF a c oP oQ u v p q r z := by
  let H := fun t : ℝ => h (a + t) - d * a
  have ha1 : a ≤ 1 := by linarith only [hac, hc]
  have hHbase : ∀ t ∈ Set.Icc (0 : ℝ) (1 - a), d * t ≤ H t := by
    intro t ht
    have hh := hbase (a + t) ⟨by linarith only [ha, ht.1], by linarith only [ht.2]⟩
    dsimp only [H]
    nlinarith only [hh]
  have hi := terminalNestedCost_lower_of_baseline hAC hBC hAF hBF
    hu huv hv hup hpq hq hvr hrz hz hHbase
  have ho := windowCost_lower_of_baseline hAO hBO ha1 hoP hoPQ hoQ hzero hbase
  have hshift : terminalNestedCost (fun t => h (a + t) - h a)
      kC kF (1 - a) c u v p q r z =
      terminalNestedCost H kC kF (1 - a) c u v p q r z - (h a - d * a) := by
    unfold terminalNestedCost unequalNestedCost windowCost H
    ring
  unfold ballUnequalCost
  rw [hshift]
  nlinarith only [hi, ho]

/-- A true angular bonus can pay the point excess at the outer ball.
The conditional angular exponent may exceed the original one. -/
theorem ballUnequalCost_gap_of_angular_bonus
    {h : ℝ → ℝ} {s d γ β Δ a c oP oQ u v p q r z : ℝ}
    (hγ : 0 < γ) (hsd : s ≤ d) (hds : d + s ≤ 2) (hβ : β ≤ s + γ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c ≤ 1)
    (hoP : 0 ≤ oP) (hoPQ : oP ≤ oQ) (hoQ : oQ ≤ a)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1 - a - c)
    (hup : u ≤ p) (hpq : p ≤ q) (hq : q ≤ u + c)
    (hvr : v ≤ r) (hrz : r ≤ z) (hz : z ≤ v + c)
    (hzero : h 0 = 0)
    (hbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, d * t ≤ h t)
    (hbudget : s * (1 - a) + Δ ≤ s * c + β * (1 - a - c))
    (hpoint : h a - d * a ≤ Δ / 4) :
    (d + s) / 2 - γ + Δ / 4 ≤
      ballUnequalCost h (s / 2 - γ) (s / 2 - γ) (β / 2 - γ)
        a c oP oQ u v p q r z := by
  have hAC : 0 ≤ d / 2 - (s / 2 - γ) := by linarith only [hsd, hγ]
  have hBC : 0 ≤ 1 - d / 2 - (s / 2 - γ) := by linarith only [hds, hγ]
  have hAF : 0 ≤ d / 2 - (β / 2 - γ) := by linarith only [hsd, hβ, hγ]
  have hBF : 0 ≤ 1 - d / 2 - (β / 2 - γ) := by linarith only [hds, hβ, hγ]
  have hh := ballUnequalCost_lower_of_baseline hAC hBC hAC hBC hAF hBF
    ha hc hac hoP hoPQ hoQ hu huv hv hup hpq hq hvr hrz hz hzero hbase
  nlinarith only [hh, hbudget, hpoint]

/-- A uniform profitable branch for a genuine pencil-profile excess
whose reflected point excess is small. Both point and pencil profiles
may be nonconcave. The positive gain precedes every profile and clock.
A zero coarse cut is the direct improved ordinary-window branch. -/
theorem exists_ball_gain_of_pencil_excess
    {h g : ℝ → ℝ} {s d γ L θ : ℝ}
    (hs : 0 < s) (hγ : 0 < γ) (hsd : s ≤ d) (hds : d + s ≤ 2)
    (hL : 0 < L) (hL1 : L ≤ 1) (hθ : 0 < θ)
    (hgzero : g 0 = 0) (hgcont : ContinuousOn g (Set.Icc (0 : ℝ) L))
    (hginc : ∀ u ∈ Set.Icc (0 : ℝ) L, ∀ v ∈ Set.Icc (0 : ℝ) L,
      u ≤ v → g v - g u ≤ v - u)
    (hgbase : ∀ t ∈ Set.Icc (0 : ℝ) L, s * t ≤ g t)
    (hgexcess : s * L + θ ≤ g L)
    (hhzero : h 0 = 0)
    (hhbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, d * t ≤ h t)
    (hpoint : h (1 - L) - d * (1 - L) ≤ min (θ / 4) (γ / 2) * θ / 8) :
    ∃ c β : ℝ, 0 ≤ c ∧ c < L ∧ s < β ∧ β ≤ s + γ ∧ β < 1 ∧
      θ / 2 ≤ L - c ∧
      (∀ t ∈ Set.Icc (0 : ℝ) c, s * t ≤ g t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (L - c), β * t ≤ g (c + t) - g c) ∧
      ∀ oP oQ u v p q r z : ℝ,
        0 ≤ oP → oP ≤ oQ → oQ ≤ 1 - L →
        0 ≤ u → u ≤ v → v ≤ L - c →
        u ≤ p → p ≤ q → q ≤ u + c →
        v ≤ r → r ≤ z → z ≤ v + c →
        (d + s) / 2 - γ + min (θ / 4) (γ / 2) * θ / 8 ≤
          ballUnequalCost h (s / 2 - γ) (s / 2 - γ) (β / 2 - γ)
            (1 - L) c oP oQ u v p q r z := by
  let δ := min (θ / (4 * L)) (γ / 2)
  let δ₀ := min (θ / 4) (γ / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ₀δ : δ₀ ≤ δ := by
    apply min_le_min_right
    apply (le_div_iff₀ (show 0 < 4 * L by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_left hL1 hθ.le
    nlinarith only [hh]
  have hbonus : δ₀ * θ / 8 ≤ δ * θ / 8 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hδ₀δ hθ.le) (by norm_num)
  obtain ⟨c, β, hc, hcL, hsβ, hβs, hβ1, hlen, htail, hbudget⟩ :=
    Submission.Obl.br3_ren_wang.Narrow.Menu.AngularBudgetSelection.exists_boosted_tail
      hs hγ hL hθ hgzero hgcont hginc hgexcess
  change s * L + δ * θ / 2 ≤ s * c + β * (L - c) at hbudget
  refine ⟨c, β, hc, hcL, hsβ, hβs, hβ1, hlen,
    fun t ht => hgbase t ⟨ht.1, ht.2.trans hcL.le⟩, htail, ?_⟩
  intro oP oQ u v p q r z hoP hoPQ hoQ hu huv hv hup hpq hq hvr hrz hz
  have hhpoint : h (1 - L) - d * (1 - L) ≤ (δ * θ / 2) / 4 := by
    change h (1 - L) - d * (1 - L) ≤ δ₀ * θ / 8 at hpoint
    linarith only [hpoint, hbonus]
  have hbudget' : s * (1 - (1 - L)) + δ * θ / 2 ≤
      s * c + β * (1 - (1 - L) - c) := by
    convert hbudget using 1 <;> ring
  have hh := ballUnequalCost_gap_of_angular_bonus hγ hsd hds hβs
    (sub_nonneg.mpr hL1) hc (by linarith only [hcL])
    hoP hoPQ hoQ hu huv (show v ≤ 1 - (1 - L) - c by linarith only [hv])
    hup hpq hq hvr hrz hz hhzero hhbase hbudget' hhpoint
  dsimp only [δ₀] at hbonus
  linarith only [hh, hbonus]

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
