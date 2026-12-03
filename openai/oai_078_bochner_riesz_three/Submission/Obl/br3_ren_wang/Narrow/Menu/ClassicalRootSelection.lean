-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/ClassicalRootSelection.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/ClassicalRootSelection.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit a9ada096,
-- file Submission/Obl/br3_ren_wang/ClassicalRootSelection.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Submission.Obl.br3_ren_wang.Narrow.Menu.ClassicalNestedRootGain
import Submission.Obl.br3_ren_wang.Narrow.Menu.SmallAngularBudgetSelection

/-!
For a root pencil slope above the point dimension, either a short
ordinary classical head gains, or a classical-coarse tube gains. These
are additional scalar witnesses, not instances of the weaker raw-soft
ScalarProfileGain predicate.
-/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

open Submission.Obl.br3_ren_wang.Narrow.Menu.AngularBudgetSelection

/-- A classical first point window and an ordinary soft suffix. -/
def ClassicalHeadGain (h g : ℝ → ℝ) (s d γ : ℝ) : Prop :=
  ∃ c α e : ℝ, 0 < c ∧ c < 1 ∧ 0 < α ∧ α ≤ 1 ∧ 0 < e ∧
    (∀ t ∈ Set.Icc (0 : ℝ) c, α * t ≤ g t) ∧
    ∀ p u v : ℝ, 0 ≤ p → p ≤ c → c ≤ u → u ≤ v → v ≤ 1 →
      (d + s) / 2 - γ + e ≤
        classicalWindowCost h α 0 c p + windowCost h (s / 2 - γ) c 1 u v

/-- A classical coarse tube and a genuinely certified soft fine pencil. -/
def ClassicalTubeGain (h g : ℝ → ℝ) (s d γ : ℝ) : Prop :=
  ∃ c α β e : ℝ, 0 < c ∧ c < 1 ∧ 0 < α ∧ α ≤ 1 ∧ 0 < β ∧ β ≤ 1 ∧ 0 < e ∧
    (∀ t ∈ Set.Icc (0 : ℝ) c, α * t ≤ g t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 - c), β * t ≤ g (c + t) - g c) ∧
    ∀ u v p r : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 - c →
      u ≤ p → p ≤ u + c → v ≤ r → r ≤ v + c →
      (d + s) / 2 - γ + e ≤ classicalNestedCost h α (β / 2 - γ) c u v p r

private theorem supported_root_slope_of_lt {f : ℝ → ℝ} {x : ℝ}
    (hne : (rootSlopes f).Nonempty) (hx : x < sSup (rootSlopes f)) :
    x ∈ rootSlopes f := by
  obtain ⟨b, hb, hxb⟩ := exists_lt_of_lt_csSup hne hx
  obtain ⟨R, hR, hR1, hroot⟩ := hb
  exact ⟨R, hR, hR1, fun t ht =>
    (mul_le_mul_of_nonneg_right hxb.le ht.1).trans (hroot t ht)⟩

/-- The lower-dimension saturation alternative. The ordinary head uses
its own original root pencil certificate; the tube branch uses the
classical min(alpha,D) rate on every coarse window. -/
theorem classical_gain_of_root_above_point
    {h g : ℝ → ℝ} {s d γ K : ℝ}
    (hs : 0 < s) (hγ : 0 < γ) (hsd : s ≤ d) (hds : d + s ≤ 2)
    (hK : 0 ≤ K) (hhzero : h 0 = 0)
    (hhbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, d * t ≤ h t)
    (hhlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |(h x - d * x) - (h y - d * y)| ≤ K * |x - y|)
    (hgzero : g 0 = 0) (hgcont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hgbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, s * t ≤ g t)
    (hgupper : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≤ t)
    (hgstrict : ∀ t ∈ Set.Ioo (0 : ℝ) 1, s * t < g t)
    (hdA : d < sSup (rootSlopes g)) :
    ClassicalHeadGain h g s d γ ∨ ClassicalTubeGain h g s d γ := by
  let A := sSup (rootSlopes g)
  let D := sSup (rootSlopes h)
  have hd : 0 < d := hs.trans_le hsd
  have hdA' : d < A := hdA
  have hslope : s ∈ rootSlopes g := ⟨1, zero_lt_one, le_rfl, hgbase⟩
  have hgne : (rootSlopes g).Nonempty := ⟨s, hslope⟩
  have hA1 : A ≤ 1 := csSup_le hgne (fun _ ha => rootSlope_le_one hgupper ha)
  have hdroot : d ∈ rootSlopes h := ⟨1, zero_lt_one, le_rfl, hhbase⟩
  have hhne : (rootSlopes h).Nonempty := ⟨d, hdroot⟩
  have hupper : ∀ t ∈ Set.Icc (0 : ℝ) 1, h t ≤ (d + K) * t := by
    intro t ht
    have hh := hhlip t ht 0 ⟨le_rfl, zero_le_one⟩
    simp only [hhzero, mul_zero, sub_self, sub_zero, abs_of_nonneg ht.1] at hh
    have hl := (le_abs_self (h t - d * t)).trans hh
    nlinarith only [hl]
  have hhbound : BddAbove (rootSlopes h) := by
    refine ⟨d + K, ?_⟩
    intro b hb
    obtain ⟨R, hR, hR1, hroot⟩ := hb
    have hh := (hroot R ⟨hR.le, le_rfl⟩).trans (hupper R ⟨hR.le, hR1⟩)
    nlinarith only [hh, hR]
  have hdD : d ≤ D := le_csSup hhbound hdroot
  by_cases hDA : D < A
  · left
    let δ := min ((A - D) / 4) (min (γ / 8) (d / 4))
    let α := (D + A) / 2
    have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have hδγ : δ ≤ γ / 8 := (min_le_right _ _).trans (min_le_left _ _)
    have hδd : δ ≤ d / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have hαA : α < A := by dsimp only [α]; linarith only [hDA]
    have hα : 0 < α := by dsimp only [α]; linarith only [hdD, hd, hDA]
    have hα1 : α ≤ 1 := hαA.le.trans hA1
    have hDα : D - δ ≤ α := by dsimp only [α]; linarith only [hDA, hδ]
    obtain ⟨R, hR, hR1, hroot⟩ := supported_root_slope_of_lt hhne
      (show D - δ < sSup (rootSlopes h) by change D - δ < D; linarith only [hδ])
    obtain ⟨S, hS, hS1, hgroot⟩ := supported_root_slope_of_lt hgne hαA
    let R₀ := min (1 / 2) (min R S)
    have hRS : 0 < R₀ := lt_min (by norm_num) (lt_min hR hS)
    have hRS1 : R₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
    obtain ⟨c, hc, hcRS, hhc⟩ := exists_root_upper_ratio hdroot hhbound hhzero hδ hRS hRS1
    change h c < (D + δ) * c at hhc
    have hcR : c ≤ R := hcRS.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hcS : c ≤ S := hcRS.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hc1 : c < 1 := (hcRS.trans (min_le_left _ _)).trans_lt (by norm_num)
    refine ⟨c, α, γ * c / 2, hc, hc1, hα, hα1, by positivity,
      fun t ht => hgroot t ⟨ht.1, ht.2.trans hcS⟩, ?_⟩
    intro p u v hp hpc hcu huv hv
    have hph := hroot p ⟨hp, hpc.trans hcR⟩
    have hC : (D - δ) * c ≤ classicalWindowCost h α 0 c p := by
      have hh := mul_nonneg (sub_nonneg.mpr hDα) (show 0 ≤ c - p by linarith only [hpc])
      unfold classicalWindowCost
      rw [hhzero]
      nlinarith only [hph, hh]
    have hpu : d * u ≤ h u := hhbase u ⟨hc.le.trans hcu, huv.trans hv⟩
    have hpv : d * v ≤ h v := hhbase v ⟨(hc.le.trans hcu).trans huv, hv⟩
    have hleft := mul_nonneg (show 0 ≤ d / 2 - (s / 2 - γ) by linarith only [hsd, hγ])
      (sub_nonneg.mpr hcu)
    have hright := mul_nonneg (show 0 ≤ 1 - d / 2 - (s / 2 - γ) by linarith only [hds, hγ])
      (sub_nonneg.mpr hv)
    unfold windowCost
    have hδc := mul_le_mul_of_nonneg_right hδγ hc.le
    nlinarith only [hC, hhc, hpu, hpv, hleft, hright, hδc, hsd, mul_nonneg (sub_nonneg.mpr hsd) hc.le, mul_nonneg hγ.le hc.le]
  · right
    let α := (max d (A - γ / 4) + A) / 2
    have hmaxA : max d (A - γ / 4) < A := max_lt hdA' (by linarith only [hγ])
    have hαA : α < A := by dsimp only [α]; linarith only [hmaxA]
    have hdα : d < α := by
      have hh := le_max_left d (A - γ / 4)
      dsimp only [α]
      linarith only [hh, hdA']
    have hα : 0 < α := hd.trans hdα
    have hα1 : α ≤ 1 := hαA.le.trans hA1
    have hnear : A - α ≤ γ / 8 := by
      have hh := le_max_right d (A - γ / 4)
      dsimp only [α]
      linarith only [hh]
    have hαD : α < D := hαA.trans_le (le_of_not_gt hDA)
    obtain ⟨R, hR, hR1, hroot⟩ := supported_root_slope_of_lt hhne hαD
    obtain ⟨S, hS, _hS1, hgroot⟩ := supported_root_slope_of_lt hgne hαA
    let r₀ := min (R / 2) (min (γ * R / 2) S)
    have hr₀ : 0 < r₀ := by dsimp only [r₀]; positivity
    obtain ⟨c, a, β, hc, hc1, hcr, _hsa, _ha1, haA, _hβlow, hβ, hβs,
        _hacoarse, hfine, hbudget⟩ :=
      exists_small_nearly_conserved_split hs (show 0 < γ / 4 by positivity)
        hgzero hgcont hgbase hgupper hr₀ hgstrict
    have hcR : c ≤ R / 2 := hcr.le.trans (min_le_left _ _)
    have hcγR : c ≤ γ * R / 2 := hcr.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hcS : c ≤ S := hcr.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hbudget' : s - (α * c + β * (1 - c)) ≤ γ * c := by
      have hh := hbudget.trans (mul_le_mul_of_nonneg_left (min_le_left c (1 - c)) (by positivity))
      have haα : a - α ≤ γ / 8 := by linarith only [haA, hnear]
      have hm := mul_le_mul_of_nonneg_right haα hc.le
      have hγc := mul_nonneg hγ.le hc.le
      nlinarith only [hh, hm, hγc]
    have hs1 : s ≤ 1 := by linarith only [hsd, hds]
    refine ⟨c, α, β, γ * c / 2, hc, hc1, hα, hα1, hβ, hβs.trans hs1, by positivity,
      fun t ht => hgroot t ⟨ht.1, ht.2.trans hcS⟩, hfine, ?_⟩
    intro u v p r hu huv hv hup hpc hvr hrc
    exact classicalNestedCost_gap_of_root hγ hd.le hsd hds hdα.le hα1 hβs
      hR hR1 hc hc1 hcR hcγR hu huv hv hup hpc hvr hrc hhbase hroot hbudget'

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
