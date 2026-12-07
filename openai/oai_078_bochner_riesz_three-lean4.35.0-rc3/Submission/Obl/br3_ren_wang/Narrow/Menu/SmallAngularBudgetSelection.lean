-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/SmallAngularBudgetSelection.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/SmallAngularBudgetSelection.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit a9ada096,
-- file Submission/Obl/br3_ren_wang/SmallAngularBudgetSelection.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Submission.Obl.br3_ren_wang.Narrow.Menu.AngularBudgetSelection

/-!
A strict interior pencil profile admits arbitrarily short nearly
conserved splits, with the coarse exponent as close as prescribed to
the largest genuinely supported root slope. No point gain is asserted.
-/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.AngularBudgetSelection

/-- The small split may also preserve a prescribed approximation to the
optimal root exponent. The two conditional clocks keep their true
certificates, and the budget error is relative to their minimum length. -/
theorem exists_small_split_near_root
    {g : ℝ → ℝ} {s ε δ r₀ : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hδ : 0 < δ) (hr₀ : 0 < r₀)
    (hzero : g 0 = 0) (hcont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, s * t ≤ g t)
    (hupper : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≤ t)
    (hstrict : ∀ u ∈ Set.Ioo (0 : ℝ) 1, s * u < g u) :
    ∃ c α β : ℝ, 0 < c ∧ c < 1 ∧ c < r₀ ∧ s ≤ α ∧ α ≤ 1 ∧
      sSup (rootSlopes g) - δ < α ∧ α ≤ sSup (rootSlopes g) ∧
      3 * s / 4 ≤ β ∧ 0 < β ∧ β ≤ s ∧
      (∀ t ∈ Set.Icc (0 : ℝ) c, α * t ≤ g t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (1 - c), β * t ≤ g (c + t) - g c) ∧
      s - (α * c + β * (1 - c)) ≤ ε * min c (1 - c) := by
  have hslope : s ∈ rootSlopes g := ⟨1, zero_lt_one, le_rfl, hbase⟩
  have hne : (rootSlopes g).Nonempty := ⟨s, hslope⟩
  have hbound := rootSlopes_bddAbove hupper
  obtain ⟨a, ha, haA⟩ := exists_lt_of_lt_csSup hne
    (show sSup (rootSlopes g) - δ < sSup (rootSlopes g) by linarith only [hδ])
  obtain ⟨r, hr, hr1, hroot⟩ := ha
  have ha1 : a ≤ 1 := rootSlope_le_one hupper ⟨r, hr, hr1, hroot⟩
  have haAupper : a ≤ sSup (rootSlopes g) := le_csSup hbound ⟨r, hr, hr1, hroot⟩
  obtain ⟨c, α, β, hc, hc1, hcr, hsα, hα1, hαA, hβlower, hβ, hβs,
      hcoarse, hfine, hbudget⟩ :=
    exists_small_nearly_conserved_split hs hε hzero hcont hbase hupper (lt_min hr₀ hr) hstrict
  let α' := max α a
  have hαα' : α ≤ α' := le_max_left _ _
  have haα' : a ≤ α' := le_max_right _ _
  have hcc : c < r₀ := hcr.trans_le (min_le_left _ _)
  have hcr' : c ≤ r := hcr.le.trans (min_le_right _ _)
  refine ⟨c, α', β, hc, hc1, hcc, hsα.trans hαα', max_le hα1 ha1,
    haA.trans_le haα', max_le hαA haAupper, hβlower, hβ, hβs, ?_, hfine, ?_⟩
  · intro t ht
    rcases le_total α a with hh | hh
    · simpa only [α', max_eq_right hh] using hroot t ⟨ht.1, ht.2.trans hcr'⟩
    · simpa only [α', max_eq_left hh] using hcoarse t ht
  · have hh := mul_le_mul_of_nonneg_right hαα' hc.le
    linarith only [hbudget, hh]

end Submission.Obl.br3_ren_wang.Narrow.Menu.AngularBudgetSelection
