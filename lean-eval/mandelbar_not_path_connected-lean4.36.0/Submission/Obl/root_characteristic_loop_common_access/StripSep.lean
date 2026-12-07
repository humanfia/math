import Submission.Port.RealIrreducible
import Mathlib
import Submission.Obl.root_essential_loop_component_classification.Sectors_Winding
import Submission.Obl.root_characteristic_loop_common_access.NullSeq

/-!
# The middle crossing separates

A crossing `β` of the vertical strip `a ≤ re ≤ b`, together with the horizontal ray leaving
`β 1` to the right and the one leaving `β 0` to the left, separates the plane. Concretely, on
the closed strip minus the crossing, the function
`argCh (β - z) 0 1 - log (β 1 - z) + log (z - β 0) + π i`
is continuous with values in `2πiℤ` (the two logarithms are continuous there, their cuts being
the two rays), and it is `0` below `β 0` and `2πi` above `β 0` on the line `re = a`. This proves
`MiddleSep` (the bound `‖w‖ ≤ M` is not needed).
-/

open Set Filter Topology Complex
open Submission.Obl.root_essential_loop_component_classification.SectorsAux

namespace Submission.Obl.root_characteristic_loop_common_access

noncomputable section

/-- The increment of a continuous logarithm of `γ - z` along a curve, as a function of the base
point `z`, near a point off the closure of the curve. -/
lemma argCh_sub_near {γ : ℝ → ℂ} (hγ : Continuous γ) {w : ℂ}
    (hw : w ∉ closure (range γ)) (a b : ℝ) :
    ∀ᶠ z in 𝓝 w, argCh (fun t => γ t - z) a b = argCh (fun t => γ t - w) a b +
      (log ((γ b - z) / (γ b - w)) - log ((γ a - z) / (γ a - w))) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl w hw
  have hdist : ∀ t, ε ≤ ‖γ t - w‖ := by
    intro t
    by_contra h
    rw [not_le] at h
    have : γ t ∈ Metric.ball w ε := by rw [Metric.mem_ball, dist_eq_norm]; exact h
    exact hball this (subset_closure (mem_range_self t))
  have hne : ∀ t, γ t - w ≠ 0 := fun t h => by
    have := hdist t; rw [h, norm_zero] at this; linarith
  filter_upwards [Metric.ball_mem_nhds w hε] with z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  set q : ℝ → ℂ := fun t => (γ t - z) / (γ t - w) with hq
  have hq1 : ∀ t, ‖q t - 1‖ < 1 := by
    intro t
    have : q t - 1 = (w - z) / (γ t - w) := by
      simp only [hq]; field_simp [hne t]; ring
    rw [this, norm_div, div_lt_one (norm_pos_iff.mpr (hne t)), ← norm_neg]
    simp only [neg_sub]
    exact lt_of_lt_of_le hz (hdist t)
  have hqc : Continuous q := (hγ.sub continuous_const).div (hγ.sub continuous_const) hne
  have hqs : ∀ t, q t ∈ slitPlane := fun t => mem_slitPlane_of_norm_sub_one_lt (hq1 t)
  have hq0 : ∀ t, q t ≠ 0 := fun t h => slitPlane_ne_zero (hqs t) h
  have hsplit : (fun t => γ t - z) = fun t => (γ t - w) * q t := by
    funext t; simp only [hq]; field_simp [hne t]
  have hc1 : Continuous (fun t => γ t - w) := hγ.sub continuous_const
  rw [hsplit, argCh_mul (g₁ := fun t => γ t - w) hc1 hne hqc hq0,
    argCh_eq (hqc.clog hqs) (fun t => exp_log (hq0 t))]

/-- The increment of a continuous logarithm of `γ - z` along a curve is continuous in the base
point `z` off the closure of the curve. -/
lemma continuousAt_argCh_sub {γ : ℝ → ℂ} (hγ : Continuous γ) {w : ℂ}
    (hw : w ∉ closure (range γ)) (a b : ℝ) :
    ContinuousAt (fun z => argCh (fun t => γ t - z) a b) w := by
  have hne : ∀ t, γ t - w ≠ 0 := fun t h =>
    hw (subset_closure ⟨t, sub_eq_zero.mp h⟩)
  have h1 : ∀ s : ℝ, ContinuousAt (fun z => log ((γ s - z) / (γ s - w))) w := by
    intro s
    apply ContinuousAt.clog
    · exact ((continuous_const.sub continuous_id).div_const _).continuousAt
    · show (γ s - w) / (γ s - w) ∈ slitPlane
      rw [div_self (hne s)]
      exact one_mem_slitPlane
  have hcont : ContinuousAt (fun z => argCh (fun t => γ t - w) a b +
      (log ((γ b - z) / (γ b - w)) - log ((γ a - z) / (γ a - w)))) w :=
    continuousAt_const.add ((h1 b).sub (h1 a))
  refine hcont.congr ?_
  filter_upwards [argCh_sub_near hγ hw a b] with z hz
  exact hz.symm

/-- **The middle crossing separates.** Of three crossings of a vertical strip, the middle one
disjoint from the outer two, a preconnected subset of the open strip missing the middle one
cannot meet both outer ones. -/
theorem middleSep : MiddleSep := by
  intro a b M _hab β₁ β₂ β₃ h₁ h₂ h₃ hd12 hd23 hlt12 hlt23 S hS hSs hS2 hS1 hS3
  -- the middle crossing, clamped to its parameter interval
  set γ : ℝ → ℂ := fun t => β₂ (max 0 (min 1 t)) with hγdef
  have hγc : Continuous γ :=
    h₂.cont.comp (continuous_const.max (continuous_const.min continuous_id))
  have hγr : range γ = β₂ '' Icc 0 1 := by
    ext w
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, by simp only [hγdef, min_eq_right ht.2, max_eq_right ht.1]⟩
  have hγcl : closure (range γ) = β₂ '' Icc 0 1 := by
    rw [hγr]
    exact (isCompact_Icc.image h₂.cont).isClosed.closure_eq
  have hγ0 : γ 0 = β₂ 0 := by simp [hγdef]
  have hγ1 : γ 1 = β₂ 1 := by simp [hγdef]
  -- the preconnected set joining the outer crossings
  set T := β₁ '' Icc 0 1 ∪ S ∪ β₃ '' Icc 0 1 with hTdef
  have hT : IsPreconnected T := by
    have hb1 : IsPreconnected (β₁ '' Icc 0 1) :=
      isPreconnected_Icc.image _ h₁.cont.continuousOn
    have hb3 : IsPreconnected (β₃ '' Icc 0 1) :=
      isPreconnected_Icc.image _ h₃.cont.continuousOn
    refine (hb1.union' ?_ hS).union' ?_ hb3
    · obtain ⟨x, hxS, hx1⟩ := hS1
      exact ⟨x, hx1, hxS⟩
    · obtain ⟨x, hxS, hx3⟩ := hS3
      exact ⟨x, Or.inr hxS, hx3⟩
  have hTre : ∀ w ∈ T, a ≤ w.re ∧ w.re ≤ b := by
    rintro w ((⟨t, ht, rfl⟩ | hw) | ⟨t, ht, rfl⟩)
    · exact ⟨(h₁.mem t ht).1, (h₁.mem t ht).2.1⟩
    · exact ⟨(hSs w hw).1.le, (hSs w hw).2.1.le⟩
    · exact ⟨(h₃.mem t ht).1, (h₃.mem t ht).2.1⟩
  have hT2 : ∀ w ∈ T, w ∉ β₂ '' Icc 0 1 := by
    rintro w ((hw | hw) | hw) hw2
    · exact Set.disjoint_left.mp hd12 hw hw2
    · exact Set.disjoint_left.mp hS2 hw hw2
    · exact Set.disjoint_left.mp hd23 hw2 hw
  -- the two logarithms are continuous on `T`
  have hsl1 : ∀ w ∈ T, β₂ 1 - w ∈ slitPlane := by
    intro w hw
    rw [mem_slitPlane_iff]
    by_contra hcon
    push Not at hcon
    obtain ⟨hre, him⟩ := hcon
    rw [sub_re] at hre
    rw [sub_im] at him
    apply hT2 w hw
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, Complex.ext ?_ ?_⟩
    · linarith [h₂.right, (hTre w hw).2]
    · linarith
  have hsl0 : ∀ w ∈ T, w - β₂ 0 ∈ slitPlane := by
    intro w hw
    rw [mem_slitPlane_iff]
    by_contra hcon
    push Not at hcon
    obtain ⟨hre, him⟩ := hcon
    rw [sub_re] at hre
    rw [sub_im] at him
    apply hT2 w hw
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, Complex.ext ?_ ?_⟩
    · linarith [h₂.left, (hTre w hw).1]
    · linarith
  have hγne : ∀ w ∈ T, ∀ t, γ t - w ≠ 0 := fun w hw t h =>
    hT2 w hw (by rw [← hγr]; exact ⟨t, sub_eq_zero.mp h⟩)
  -- the separating function
  set G : ℂ → ℂ := fun z => argCh (fun t => γ t - z) 0 1 - log (β₂ 1 - z) +
    log (z - β₂ 0) + (Real.pi : ℂ) * I with hGdef
  have hGexp : ∀ z ∈ T, exp (G z) = 1 := by
    intro z hz
    have h1 : β₂ 1 - z ≠ 0 := slitPlane_ne_zero (hsl1 z hz)
    have h0 : z - β₂ 0 ≠ 0 := slitPlane_ne_zero (hsl0 z hz)
    have h0' : β₂ 0 - z ≠ 0 := fun h => h0 (by linear_combination -h)
    have hea : exp (argCh (fun t => γ t - z) 0 1) = (β₂ 1 - z) / (β₂ 0 - z) := by
      have hγz : Continuous (fun t => γ t - z) := hγc.sub continuous_const
      rw [exp_argCh hγz (hγne z hz)]
      show (γ 1 - z) / (γ 0 - z) = _
      rw [hγ0, hγ1]
    rw [hGdef]
    simp only []
    rw [exp_add, exp_add, exp_sub, hea, exp_log h1, exp_log h0, exp_pi_mul_I]
    field_simp
    ring
  have hd : IsDiscrete ((AddSubgroup.zmultiples (2 * (Real.pi : ℂ) * I) : AddSubgroup ℂ) :
      Set ℂ) := by
    rw [isDiscrete_iff_discreteTopology]
    exact NormedSpace.discreteTopology_zmultiples _
  have hmaps : MapsTo G T
      ((AddSubgroup.zmultiples (2 * (Real.pi : ℂ) * I) : AddSubgroup ℂ) : Set ℂ) := by
    intro z hz
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (hGexp z hz)
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨n, by
      show n • _ = G z
      rw [hn, zsmul_eq_mul]⟩
  have hGc : ContinuousOn G T := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    have hzc : z ∉ closure (range γ) := by rw [hγcl]; exact hT2 z hz
    have hl1 : ContinuousAt (fun z => log (β₂ 1 - z)) z := by
      apply ContinuousAt.clog
      · fun_prop
      · exact hsl1 z hz
    have hl0 : ContinuousAt (fun z => log (z - β₂ 0)) z := by
      apply ContinuousAt.clog
      · fun_prop
      · exact hsl0 z hz
    rw [hGdef]
    exact (((continuousAt_argCh_sub hγc hzc 0 1).sub hl1).add hl0).add continuousAt_const
  -- its values on the left edge, below and above the middle crossing
  have hval : ∀ p : ℂ, p.re = a → p ∉ β₂ '' Icc 0 1 →
      (G p).im = arg (p - β₂ 0) - arg (β₂ 0 - p) + Real.pi := by
    intro p hpa hp2
    have hsl : ∀ t, γ t - p ∈ slitPlane := by
      intro t
      rw [mem_slitPlane_iff]
      by_contra hcon
      push Not at hcon
      obtain ⟨hre, him⟩ := hcon
      rw [sub_re] at hre
      rw [sub_im] at him
      have hγt : γ t ∈ β₂ '' Icc 0 1 := by rw [← hγr]; exact mem_range_self t
      obtain ⟨s, hs, hst⟩ := hγt
      have has : a ≤ (γ t).re := hst ▸ (h₂.mem s hs).1
      apply hp2
      refine ⟨s, hs, Complex.ext ?_ ?_⟩
      · rw [hst]; linarith
      · rw [hst]; linarith
    have hA : argCh (fun t => γ t - p) 0 1 = log (β₂ 1 - p) - log (β₂ 0 - p) := by
      have hγp : Continuous (fun t => γ t - p) := hγc.sub continuous_const
      rw [argCh_eq (hγp.clog hsl)
        (fun t => exp_log (slitPlane_ne_zero (hsl t)))]
      show log (γ 1 - p) - log (γ 0 - p) = _
      rw [hγ0, hγ1]
    rw [hGdef]
    simp only []
    rw [hA]
    simp only [add_im, sub_im, log_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    ring
  have hp₁ : β₁ 0 ∈ T := Or.inl (Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  have hp₃ : β₃ 0 ∈ T := Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have heq : G (β₁ 0) = G (β₃ 0) := hT.constant_of_mapsTo hd hGc hmaps hp₁ hp₃
  have hv1 := hval (β₁ 0) h₁.left (hT2 _ hp₁)
  have hv3 := hval (β₃ 0) h₃.left (hT2 _ hp₃)
  have a1 : arg (β₁ 0 - β₂ 0) = -(Real.pi / 2) := by
    rw [arg_eq_neg_pi_div_two_iff, sub_re, sub_im, h₁.left, h₂.left]
    exact ⟨sub_self a, by linarith⟩
  have a2 : arg (β₂ 0 - β₁ 0) = Real.pi / 2 := by
    rw [arg_eq_pi_div_two_iff, sub_re, sub_im, h₁.left, h₂.left]
    exact ⟨sub_self a, by linarith⟩
  have a3 : arg (β₃ 0 - β₂ 0) = Real.pi / 2 := by
    rw [arg_eq_pi_div_two_iff, sub_re, sub_im, h₃.left, h₂.left]
    exact ⟨sub_self a, by linarith⟩
  have a4 : arg (β₂ 0 - β₃ 0) = -(Real.pi / 2) := by
    rw [arg_eq_neg_pi_div_two_iff, sub_re, sub_im, h₃.left, h₂.left]
    exact ⟨sub_self a, by linarith⟩
  have him := congrArg Complex.im heq
  rw [hv1, hv3, a1, a2, a3, a4] at him
  linarith [Real.pi_pos]

end

end Submission.Obl.root_characteristic_loop_common_access
