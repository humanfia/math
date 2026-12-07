/-
Adapted from this LOT tree, obligation o148, session x0539, branch x0539,
commit 18e5a78e, file
Submission/Obl/br3_tied_critical_aspect_impossible/RateTests.lean.
Written there from the supplied Section 7 and the accepted BR3FiniteCore
and BR3RateClosure libraries. No additional provenance was stated.
-/

import Submission.Lib.BR3FiniteCore.Proj
import Submission.Lib.BR3RateClosure

/-!
# The three tied rate inequalities from finite projection tests

These are the limiting projection steps in Section 7 of the supplied paper.
The scalar profile argument uses its infimum over fixed positive depths; it
never assumes an infimum is attained. The two alternatives for the final test
are kept separate, since the strip case has point dimension `q - 1 + z`.
-/

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Submission.Lib.BR3FiniteCore Submission.Lib.BR3RateClosure

/-- Finite projection tests at arbitrarily small precision and loss. -/
def ProjectionTests (d s e : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ ρ κ : ℝ, 0 < ρ ∧ ρ < ε ∧ 0 ≤ κ ∧ κ ≤ ε ∧
    Nonempty (ProjConfig ρ κ d s e)

/-- The joint middle coordinate contains a scalar profile. Testing each fixed
positive depth before taking its infimum gives the lower bound `s`. -/
theorem middle_rate_of_scalar_tests (H : ProjHyp)
    {s x q : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hx : 0 < x) (hx1 : x ≤ 1)
    (g : ℝ → ℝ) (hg : ∀ d ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g d ∧ g d ≤ d)
    (hgq : g 1 ≤ q)
    (htest : ∀ d ∈ Set.Ioc (0 : ℝ) 1,
      ProjectionTests (x + sInf ((fun d : ℝ => g d / d) '' Set.Ioc 0 1)) s (g d / d)) :
    s ≤ q := by
  let S : Set ℝ := (fun d : ℝ => g d / d) '' Set.Ioc 0 1
  have hne : S.Nonempty := ⟨g 1 / 1, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩
  have hbd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro v ⟨d, hd, rfl⟩
    exact div_nonneg (hg d hd).1 hd.1.le
  have hinf0 : 0 ≤ sInf S := by
    apply le_csInf hne
    rintro v ⟨d, hd, rfl⟩
    exact div_nonneg (hg d hd).1 hd.1.le
  have hinf1 : sInf S ≤ 1 := by
    have h := csInf_le hbd (show g 1 / 1 ∈ S from ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩)
    have h1 := (hg 1 ⟨zero_lt_one, le_rfl⟩).2
    norm_num at h
    exact h.trans h1
  have hchain : min 1 (min (x + sInf S) ((x + sInf S + s) / 2)) ≤ sInf S := by
    apply le_csInf hne
    rintro v ⟨d, hd, rfl⟩
    exact rate_of_projConfigs H (by linarith) (by linarith) hs hs1 (htest d hd)
  have hmin := transfer_of_chain hchain hx
  have hsinf : s ≤ sInf S := (le_min hs1 (by linarith)).trans hmin
  have hginf : sInf S ≤ g 1 := by
    simpa only [div_one] using csInf_le hbd
      (show g 1 / 1 ∈ S from ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩)
  exact hsinf.trans (hginf.trans hgq)

/-- The three-label test transfers a positive X-rate to the Z-rate. -/
theorem xz_rate_of_tests (H : ProjHyp)
    {s x z : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hx : 0 < x) (hx1 : x ≤ 1) (hz : 0 ≤ z) (hz1 : z < 1)
    (htest : ProjectionTests (x + z) s z) : x + s ≤ z := by
  have h := rate_of_projConfigs H (by linarith) (by linarith) hs hs1 htest
  have h' := transfer_of_chain h hx
  exact (min_le_iff.mp h').resolve_left (not_le.mpr hz1)

/-- In the case with direction decay, projecting U itself excludes `q > 2-s`
whenever the Z-rate is below one. -/
theorem middle_upper_of_direction_tests (H : ProjHyp)
    {s q z : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hq2 : q ≤ 2) (hz1 : z < 1)
    (htest : 2 - s < q → ProjectionTests q s z) : q ≤ 2 - s := by
  by_contra hn
  have hq : 2 - s < q := lt_of_not_ge hn
  have h := rate_of_projConfigs H (by linarith) hq2 hs hs1 (htest hq)
  have hmin : (1 : ℝ) ≤ min 1 (min q ((q + s) / 2)) :=
    le_min le_rfl (le_min (by linarith) (by linarith))
  exact (not_le.mpr hz1) (hmin.trans h)

/-- In a parameter strip, the projected scalar coordinate of U has dimension
`q-1`; the mixed `(scalar U,Z)` test gives the same upper bound. -/
theorem middle_upper_of_strip_tests (H : ProjHyp)
    {s q z : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hq2 : q ≤ 2) (hz : 0 ≤ z) (hz1 : z < 1)
    (htest : 2 - s < q → ProjectionTests (q - 1 + z) s z) : q ≤ 2 - s := by
  by_contra hn
  have hq : 2 - s < q := lt_of_not_ge hn
  have h := rate_of_projConfigs H (by linarith) (by linarith) hs hs1 (htest hq)
  have hmin : z < min 1 (min (q - 1 + z) ((q - 1 + z + s) / 2)) :=
    lt_min hz1 (lt_min (by linarith) (by linarith))
  exact (not_lt_of_ge h) hmin

/-- Either geometric alternative supplies precisely the tied rate interface
used by the accepted contact algebra. -/
theorem tiedRates_of_tests (H : ProjHyp)
    {s x q z : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hq : 0 ≤ q) (hq2 : q ≤ 2)
    (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hscalar : 0 < x → s ≤ q)
    (hxz : 0 < x → z < 1 → ProjectionTests (x + z) s z)
    (hqtest : z < 1 → 2 - s < q →
      ProjectionTests q s z ∨ ProjectionTests (q - 1 + z) s z) :
    TiedRates s x q z := by
  refine ⟨hx, hx1, hq, hq2, hz, hz1, hscalar,
    fun hx' hz' => xz_rate_of_tests H hs hs1 hx' hx1 hz hz' (hxz hx' hz'), ?_⟩
  intro hz'
  by_contra hn
  have hq' : 2 - s < q := lt_of_not_ge hn
  rcases hqtest hz' hq' with hd | ht
  · exact hn (middle_upper_of_direction_tests H hs hs1 hq2 hz' (fun _ => hd))
  · exact hn (middle_upper_of_strip_tests H hs hs1 hq2 hz hz' (fun _ => ht))

end Submission.Obl.br3_affine_block_law_closure_rules
