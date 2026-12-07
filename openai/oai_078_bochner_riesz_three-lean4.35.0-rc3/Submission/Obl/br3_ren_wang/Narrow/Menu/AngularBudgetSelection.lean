-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/AngularBudgetSelection.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/AngularBudgetSelection.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit a9ada096,
-- file Submission/Obl/br3_ren_wang/AngularBudgetSelection.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Mathlib

/-!
A continuous pencil profile need not be concave. Near-optimal lower
slopes at its root, followed by a minimum of a tilted profile, give a
genuine coarse and conditional pencil certificate whose missing angular
budget is arbitrarily small relative to both remaining clock lengths.
No point-profile or geometric gain is asserted here.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.AngularBudgetSelection

/-- Slopes supported on some initial nonempty interval. -/
def rootSlopes (g : ℝ → ℝ) : Set ℝ :=
  {a | ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ t ∈ Set.Icc (0 : ℝ) r, a * t ≤ g t}

theorem rootSlope_le_one {g : ℝ → ℝ} {a : ℝ}
    (hupper : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≤ t) (ha : a ∈ rootSlopes g) : a ≤ 1 := by
  obtain ⟨r, hr, hr1, ha⟩ := ha
  have hh := (ha r ⟨hr.le, le_rfl⟩).trans (hupper r ⟨hr.le, hr1⟩)
  nlinarith only [hh, hr]

theorem rootSlopes_bddAbove {g : ℝ → ℝ}
    (hupper : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≤ t) : BddAbove (rootSlopes g) :=
  ⟨1, fun _ ha => rootSlope_le_one hupper ha⟩

/-- Arbitrarily near the root one finds a value whose ratio is close
to the largest slope supported on a sufficiently short interval. -/
theorem exists_root_upper_ratio {g : ℝ → ℝ} {s ε r : ℝ}
    (_hslope : s ∈ rootSlopes g) (hbound : BddAbove (rootSlopes g))
    (hzero : g 0 = 0) (hε : 0 < ε) (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ t : ℝ, 0 < t ∧ t ≤ r ∧ g t < (sSup (rootSlopes g) + ε) * t := by
  by_contra! hn
  have hmem : sSup (rootSlopes g) + ε ∈ rootSlopes g := by
    refine ⟨r, hr, hr1, ?_⟩
    intro t ht
    rcases ht.1.eq_or_lt with hz | ht0
    · simpa only [← hz, hzero, mul_zero] using (le_refl (0 : ℝ))
    · exact hn t ht0 ht.2
  have hh := le_csSup hbound hmem
  linarith only [hh, hε]

/-- Every continuous pencil profile between its lower chord and the
unit-slope upper bound has a nontrivial split with genuine positive
conditional pencil dimension and an arbitrarily small angular deficit.
The split need not be near the root, and no point-profile gain follows
without a further argument aligning this clock with the point profile. -/
theorem exists_nearly_conserved_split_with_barrier {g : ℝ → ℝ} {s ε r₀ : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hzero : g 0 = 0)
    (hcont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, s * t ≤ g t)
    (hupper : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≤ t)
    (hbarrier : ∀ κ : ℝ, 0 < κ → ∃ m : ℝ, 0 < m ∧
      ∀ u ∈ Set.Icc r₀ (1 - κ), m ≤ g u - s * u) :
    ∃ c α β : ℝ, 0 < c ∧ c < 1 ∧ c < r₀ ∧ s ≤ α ∧ α ≤ 1 ∧
      α ≤ sSup (rootSlopes g) ∧ 3 * s / 4 ≤ β ∧ 0 < β ∧ β ≤ s ∧
      (∀ t ∈ Set.Icc (0 : ℝ) c, α * t ≤ g t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (1 - c), β * t ≤ g (c + t) - g c) ∧
      s - (α * c + β * (1 - c)) ≤ ε * min c (1 - c) := by
  have hslope : s ∈ rootSlopes g := ⟨1, by norm_num, le_rfl, hbase⟩
  have hbound := rootSlopes_bddAbove hupper
  have hne : (rootSlopes g).Nonempty := ⟨s, hslope⟩
  let A := sSup (rootSlopes g)
  have hsA : s ≤ A := le_csSup hbound hslope
  have hA1 : A ≤ 1 := csSup_le hne (by
    intro a ha
    exact rootSlope_le_one hupper ha)
  let ν := min (ε / 4) (1 / 4)
  have hν : 0 < ν := lt_min (by positivity) (by norm_num)
  have hνε : 2 * ν ≤ ε := by have hh : ν ≤ ε / 4 := min_le_left _ _; linarith
  obtain ⟨a, ha, haA⟩ := exists_lt_of_lt_csSup hne
    (show A - ν < sSup (rootSlopes g) by dsimp only [A]; linarith only [hν])
  obtain ⟨r, hr, hr1, hroot⟩ := ha
  let α₀ := max s a
  have hα₀s : s ≤ α₀ := le_max_left _ _
  have hα₀a : a ≤ α₀ := le_max_right _ _
  have ha1 : a ≤ 1 := rootSlope_le_one hupper ⟨r, hr, hr1, hroot⟩
  have haAupper : a ≤ A := le_csSup hbound ⟨r, hr, hr1, hroot⟩
  have hα₀Aupper : α₀ ≤ A := max_le hsA haAupper
  have hα₀1 : α₀ ≤ 1 := max_le (hsA.trans hA1) ha1
  have hα₀A : A - ν < α₀ := haA.trans_le hα₀a
  have hroot₀ : ∀ t ∈ Set.Icc (0 : ℝ) r, α₀ * t ≤ g t := by
    intro t ht
    rcases le_total s a with hsa | has
    · simpa only [α₀, max_eq_right hsa] using hroot t ht
    · simpa only [α₀, max_eq_left has] using hbase t ⟨ht.1, ht.2.trans hr1⟩
  let B := A - s + ν
  have hB : 0 < B := by dsimp only [B]; linarith only [hsA, hν]
  let κ := ν / (4 * B)
  have hκ : 0 < κ := div_pos hν (by positivity)
  have hκB : B * κ = ν / 4 := by dsimp only [κ]; field_simp
  let R := min (1 / 2) (min (κ / 2)
    (min (s / (4 * B)) (min (ν * r / (2 * B)) (ν * κ / (2 * B)))))
  have hR : 0 < R := by dsimp only [R]; positivity
  have hR1 : R ≤ 1 := (min_le_left _ _).trans (by norm_num)
  obtain ⟨m, hm, hbar⟩ := hbarrier κ hκ
  let R' := min R (m / 2)
  have hR' : 0 < R' := lt_min hR (half_pos hm)
  have hR'1 : R' ≤ 1 := (min_le_left _ _).trans hR1
  obtain ⟨t, ht, htR', hgt⟩ := exists_root_upper_ratio hslope hbound hzero
    (show 0 < ν / 4 by positivity) hR' hR'1
  have htR : t ≤ R := htR'.trans (min_le_left _ _)
  have htm : t ≤ m / 2 := htR'.trans (min_le_right _ _)
  change g t < (A + ν / 4) * t at hgt
  have htκ : t ≤ κ / 2 := htR.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hts : t ≤ s / (4 * B) := htR.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have htr : t ≤ ν * r / (2 * B) := htR.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have htk : t ≤ ν * κ / (2 * B) := htR.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have ht1 : t ≤ 1 := htR.trans hR1
  let L := B * t
  have hL : 0 < L := mul_pos hB ht
  have hLs : L ≤ s / 4 := by
    have hh := (le_div_iff₀ (show 0 < 4 * B by positivity)).mp hts
    dsimp only [L]
    nlinarith only [hh]
  have hLr : L ≤ ν * r := by
    have hh := (le_div_iff₀ (show 0 < 2 * B by positivity)).mp htr
    have hpos := mul_nonneg hν.le hr.le
    dsimp only [L]
    nlinarith only [hh, hpos]
  have hLκ : L ≤ ν * κ := by
    have hh := (le_div_iff₀ (show 0 < 2 * B by positivity)).mp htk
    have hpos := mul_nonneg hν.le hκ.le
    dsimp only [L]
    nlinarith only [hh, hpos]
  let β := s - L
  have hβlower : 3 * s / 4 ≤ β := by dsimp only [β]; linarith only [hLs]
  have hβ : 0 < β := by dsimp only [β]; linarith only [hLs, hs]
  have hβs : β ≤ s := by dsimp only [β]; linarith only [hL]
  let F := fun u : ℝ => g u - β * u
  have hFcont : ContinuousOn F (Set.Icc t 1) :=
    ((hcont.mono (by intro u hu; exact ⟨ht.le.trans hu.1, hu.2⟩)).sub
      (continuousOn_const.mul continuousOn_id))
  obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr ht1) hFcont
  have hcpos : 0 < c := ht.trans_le hc.1
  have hc1 : c ≤ 1 := hc.2
  have hFc : L * c ≤ F c := by
    have hh := hbase c ⟨hcpos.le, hc1⟩
    dsimp only [F, β]
    nlinarith only [hh]
  have hFt : F t < L * (1 - κ) := by
    have hBt : B * t ≤ B * (κ / 2) := mul_le_mul_of_nonneg_left htκ hB.le
    have hBκ : B * (κ / 2) = ν / 8 := by nlinarith only [hκB]
    rw [hBκ] at hBt
    have hsmall := mul_le_mul_of_nonneg_right hBt ht.le
    have hκBt : (B * κ) * t = (ν / 4) * t := congrArg (fun z : ℝ => z * t) hκB
    dsimp only [F, β, L, B] at *
    nlinarith only [hgt, hsmall, mul_pos hν ht, hκBt]
  have hfcft : F c ≤ F t := hmin ⟨le_rfl, ht1⟩
  have hcκ : c < 1 - κ := (mul_lt_mul_iff_right₀ hL).mp
    (hFc.trans_lt (hfcft.trans_lt hFt))
  have hcLt : c < 1 := by linarith only [hcκ, hκ]
  have hcr₀ : c < r₀ := by
    by_contra hh
    have hhbar := hbar c ⟨le_of_not_gt hh, hcκ.le⟩
    have hgtupper := hupper t ⟨ht.le, ht1⟩
    have hβt := mul_nonneg hβ.le ht.le
    dsimp only [F, β] at hfcft hFc ⊢
    have hLc := mul_nonneg hL.le hcpos.le
    nlinarith only [hfcft, hhbar, hgtupper, hβt, htm, hm, hLc]
  have htail : ∀ u ∈ Set.Icc (0 : ℝ) (1 - c), β * u ≤ g (c + u) - g c := by
    intro u hu
    have hh := hmin (show c + u ∈ Set.Icc t 1 from
      ⟨by linarith only [hc.1, hu.1], by linarith only [hu.2]⟩)
    change g c - β * c ≤ g (c + u) - β * (c + u) at hh
    nlinarith only [hh]
  have hgap {α : ℝ} (hαs : s ≤ α) :
      s - (α * c + β * (1 - c)) ≤ L := by
    have hh := mul_nonneg (sub_nonneg.mpr hαs) hcpos.le
    dsimp only [β]
    nlinarith only [hh, mul_nonneg hL.le hcpos.le]
  have hright {α : ℝ} (hαs : s ≤ α) :
      s - (α * c + β * (1 - c)) ≤ 2 * ν * (1 - c) := by
    have hh := mul_le_mul_of_nonneg_left (show κ ≤ 1 - c by linarith only [hcκ]) hν.le
    have hp := mul_nonneg hν.le (show 0 ≤ 1 - c from sub_nonneg.mpr hc1)
    linarith only [hgap hαs, hLκ, hh, hp]
  have hfinish {α : ℝ} (hαs : s ≤ α)
      (hleft : s - (α * c + β * (1 - c)) ≤ 2 * ν * c) :
      s - (α * c + β * (1 - c)) ≤ ε * min c (1 - c) := by
    have hm : s - (α * c + β * (1 - c)) ≤ 2 * ν * min c (1 - c) := by
      by_cases hh : c ≤ 1 - c
      · simpa only [min_eq_left hh] using hleft
      · simpa only [min_eq_right (le_of_not_ge hh)] using hright hαs
    exact hm.trans (mul_le_mul_of_nonneg_right hνε
      (le_min hcpos.le (sub_nonneg.mpr hc1)))
  by_cases hcr : c ≤ r
  · refine ⟨c, α₀, β, hcpos, hcLt, hcr₀, hα₀s, hα₀1, hα₀Aupper, hβlower, hβ, hβs,
      fun u hu => hroot₀ u ⟨hu.1, hu.2.trans hcr⟩, htail, hfinish hα₀s ?_⟩
    have hLc : L ≤ B * c := mul_le_mul_of_nonneg_left hc.1 hB.le
    have hh := mul_lt_mul_of_pos_right hα₀A hcpos
    dsimp only [β, B] at *
    nlinarith only [hLc, hh, mul_nonneg hL.le hcpos.le]
  · refine ⟨c, s, β, hcpos, hcLt, hcr₀, le_rfl, hsA.trans hA1, hsA, hβlower, hβ, hβs,
      fun u hu => hbase u ⟨hu.1, hu.2.trans hc1⟩, htail, hfinish le_rfl ?_⟩
    have hh := mul_le_mul_of_nonneg_left (lt_of_not_ge hcr).le hν.le
    have hp := mul_nonneg hν.le hcpos.le
    linarith only [hgap (α := s) le_rfl, hLr, hh, hp]

theorem exists_nearly_conserved_split {g : ℝ → ℝ} {s ε : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hzero : g 0 = 0)
    (hcont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, s * t ≤ g t)
    (hupper : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≤ t) :
    ∃ c α β : ℝ, 0 < c ∧ c < 1 ∧ s ≤ α ∧ α ≤ 1 ∧
      α ≤ sSup (rootSlopes g) ∧ 3 * s / 4 ≤ β ∧ 0 < β ∧ β ≤ s ∧
      (∀ t ∈ Set.Icc (0 : ℝ) c, α * t ≤ g t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (1 - c), β * t ≤ g (c + t) - g c) ∧
      s - (α * c + β * (1 - c)) ≤ ε * min c (1 - c) := by
  obtain ⟨c, α, β, hc, hc1, _hcr, hrest⟩ :=
    exists_nearly_conserved_split_with_barrier (r₀ := 2) hs hε hzero hcont hbase hupper (by
      intro κ hκ
      exact ⟨1, zero_lt_one, fun u hu => by linarith only [hu.1, hu.2, hκ]⟩)
  exact ⟨c, α, β, hc, hc1, hrest⟩

/-- With no interior pencil contacts, the genuine nearly conserved
split can be chosen below any prescribed positive clock. Both angular
certificates and the loss relative to BOTH clocks are retained. -/
theorem exists_small_nearly_conserved_split {g : ℝ → ℝ} {s ε r₀ : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hzero : g 0 = 0)
    (hcont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, s * t ≤ g t)
    (hupper : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≤ t)
    (hr₀ : 0 < r₀)
    (hstrict : ∀ u ∈ Set.Ioo (0 : ℝ) 1, s * u < g u) :
    ∃ c α β : ℝ, 0 < c ∧ c < 1 ∧ c < r₀ ∧ s ≤ α ∧ α ≤ 1 ∧
      α ≤ sSup (rootSlopes g) ∧ 3 * s / 4 ≤ β ∧ 0 < β ∧ β ≤ s ∧
      (∀ t ∈ Set.Icc (0 : ℝ) c, α * t ≤ g t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (1 - c), β * t ≤ g (c + t) - g c) ∧
      s - (α * c + β * (1 - c)) ≤ ε * min c (1 - c) := by
  apply exists_nearly_conserved_split_with_barrier hs hε hzero hcont hbase hupper
  intro κ hκ
  by_cases hinterval : r₀ ≤ 1 - κ
  · have hsub : Set.Icc r₀ (1 - κ) ⊆ Set.Icc (0 : ℝ) 1 := by
      intro u hu
      exact ⟨hr₀.le.trans hu.1, by linarith only [hu.2, hκ]⟩
    have hf : ContinuousOn (fun u : ℝ => g u - s * u) (Set.Icc r₀ (1 - κ)) :=
      (hcont.mono hsub).sub (continuousOn_const.mul continuousOn_id)
    obtain ⟨m, hm, hmb⟩ := isCompact_Icc.exists_forall_le' hf (by
      intro u hu
      exact sub_pos.mpr (hstrict u ⟨hr₀.trans_le hu.1, by linarith only [hu.2, hκ]⟩))
    exact ⟨m, hm, hmb⟩
  · exact ⟨1, zero_lt_one, fun u hu => by linarith only [hu.1, hu.2, hinterval]⟩

/-- A positive terminal pencil excess supplies an actual improved tail
exponent. A zero coarse clock means that the whole original prefix
already has this improved exponent. The tail has a quantitative length
and the angular gain is displayed explicitly. -/
theorem exists_boosted_tail {g : ℝ → ℝ} {s m L θ : ℝ}
    (hs : 0 < s) (hm : 0 < m) (hL : 0 < L) (hθ : 0 < θ)
    (hzero : g 0 = 0) (hcont : ContinuousOn g (Set.Icc (0 : ℝ) L))
    (hinc : ∀ u ∈ Set.Icc (0 : ℝ) L, ∀ v ∈ Set.Icc (0 : ℝ) L,
      u ≤ v → g v - g u ≤ v - u)
    (hexcess : s * L + θ ≤ g L) :
    let δ := min (θ / (4 * L)) (m / 2)
    ∃ c β : ℝ, 0 ≤ c ∧ c < L ∧ s < β ∧ β ≤ s + m ∧ β < 1 ∧
      θ / 2 ≤ L - c ∧
      (∀ u ∈ Set.Icc (0 : ℝ) (L - c), β * u ≤ g (c + u) - g c) ∧
      s * L + δ * θ / 2 ≤ s * c + β * (L - c) := by
  dsimp only
  let δ := min (θ / (4 * L)) (m / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδθ : δ ≤ θ / (4 * L) := min_le_left _ _
  have hδm : δ ≤ m / 2 := min_le_right _ _
  have hupper : g L ≤ L := by
    have hh := hinc 0 ⟨le_rfl, hL.le⟩ L ⟨hL.le, le_rfl⟩ hL.le
    simpa only [hzero, sub_zero] using hh
  have hθbound : θ ≤ (1 - s) * L := by nlinarith only [hexcess, hupper]
  have hs1 : s < 1 := by nlinarith only [hθbound, hL, hθ]
  have hδL : δ * L ≤ θ / 4 := by
    have hh := (le_div_iff₀ (show 0 < 4 * L by positivity)).mp hδθ
    nlinarith only [hh]
  have hδs : δ ≤ (1 - s) / 4 := by
    have hh := (le_div_iff₀ (show 0 < 4 * L by positivity)).mp hδθ
    nlinarith only [hh, hθbound, hL]
  let β := s + δ
  have hβ : 0 < β := by dsimp only [β]; linarith only [hs, hδ]
  have hβs : s < β := by dsimp only [β]; linarith only [hδ]
  have hβm : β ≤ s + m := by dsimp only [β]; linarith only [hδm, hm]
  have hβ1 : β < 1 := by dsimp only [β]; linarith only [hδs, hs1]
  let F := fun u : ℝ => g u - β * u
  have hFcont : ContinuousOn F (Set.Icc (0 : ℝ) L) :=
    hcont.sub (continuousOn_const.mul continuousOn_id)
  obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hL.le) hFcont
  have hFc : F c ≤ 0 := by
    have hh : F c ≤ F 0 := hmin ⟨le_rfl, hL.le⟩
    simpa only [F, hzero, mul_zero, sub_zero] using hh
  have hFL : θ / 2 ≤ F L := by
    dsimp only [F, β]
    nlinarith only [hexcess, hδL, hθ.le]
  have hspread : F L - F c ≤ L - c := by
    have hh := hinc c hc L ⟨hL.le, le_rfl⟩ hc.2
    have hmβ := mul_nonneg hβ.le (sub_nonneg.mpr hc.2)
    dsimp only [F]
    nlinarith only [hh, hmβ]
  have hlen : θ / 2 ≤ L - c := by linarith only [hFc, hFL, hspread]
  have hcLt : c < L := by linarith only [hlen, hθ]
  refine ⟨c, β, hc.1, hcLt, hβs, hβm, hβ1, hlen, ?_, ?_⟩
  · intro u hu
    have hh : F c ≤ F (c + u) := hmin
      ⟨by linarith only [hc.1, hu.1], by linarith only [hu.2]⟩
    dsimp only [F] at hh
    nlinarith only [hh]
  · have hh := mul_le_mul_of_nonneg_left hlen hδ.le
    dsimp only [β] at *
    nlinarith only [hh]

end Submission.Obl.br3_ren_wang.Narrow.Menu.AngularBudgetSelection
