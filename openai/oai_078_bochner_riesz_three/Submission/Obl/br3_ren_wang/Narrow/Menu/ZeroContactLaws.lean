-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/ZeroContactLaws.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/ZeroContactLaws.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit a9ada096,
-- file Submission/Obl/br3_ren_wang/ZeroContactLaws.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Submission.Obl.br3_ren_wang.Narrow.Menu.ScalarProfileGain

/-!
Zero-excess scales forced by the absence of a scalar gain. The deductions
use only actual pencil contacts, positive fine pencils, and point
translations. In particular they do not assume a concave profile or
identify a root lower slope with a point-prefix upper bound.
-/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

/-- The contact identities needed for the subsequent arithmetic reduction. -/
structure ZeroContactLaws (h g : ℝ → ℝ) (s d : ℝ) : Prop where
  same : ∀ t ∈ Set.Icc (0 : ℝ) 1, h t = d * t ↔ g t = s * t
  reflect : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t = s * t →
    g (1 - t) = s * (1 - t)
  sub : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
    x ≤ y → g x = s * x → g y = s * y → g (y - x) = s * (y - x)
  translate : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ c ∈ Set.Icc (0 : ℝ) 1,
    a + c ≤ 1 → h a = d * a → g c = s * c → h (a + c) = d * (a + c)

/-- Failure of every genuine profitable window identifies the two zero
sets, makes them symmetric, and closes them under subtraction. -/
theorem zeroContactLaws_of_no_gain
    {h g : ℝ → ℝ} {s d γ K : ℝ}
    (hs : 0 < s) (hγ : 0 < γ) (hsd : s ≤ d) (hds : d + s ≤ 2)
    (hK : 0 ≤ K) (hhzero : h 0 = 0) (hhone : h 1 = d)
    (hhbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, d * t ≤ h t)
    (hhlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |(h x - d * x) - (h y - d * y)| ≤ K * |x - y|)
    (hgzero : g 0 = 0) (hgcont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hginc : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      u ≤ v → g v - g u ≤ v - u)
    (hgbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, s * t ≤ g t)
    (hno : ¬ ScalarProfileGain h g s d γ) : ZeroContactLaws h g s d := by
  have point_to_reflected (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1)
      (hha : h a = d * a) : g (1 - a) = s * (1 - a) := by
    by_cases ha1 : a = 1
    · simp only [ha1, sub_self, hgzero, mul_zero]
    have ha1' : a < 1 := lt_of_le_of_ne ha.2 ha1
    apply le_antisymm _ (hgbase _ ⟨by linarith [ha.2], by linarith [ha.1]⟩)
    by_contra! hbad
    exact hno (scalarGain_of_pencil_at_point_zero hs hγ hsd hds ha.1 ha1'
      hhzero hhbase hgzero hgcont hginc hgbase hha hbad)
  have pencil_to_point (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1)
      (hgc : g c = s * c) : h c = d * c := by
    by_cases hc1 : c = 1
    · simp only [hc1, hhone, mul_one]
    have hc1' : c < 1 := lt_of_le_of_ne hc.2 hc1
    apply le_antisymm _ (hhbase c hc)
    by_contra! hbad
    have hh := scalarGain_of_contact_translation hs hγ hsd hds hK
      (a := 0) (c := c) le_rfl hc.1 (by simpa only [zero_add] using hc1')
      hhzero hhbase hhlip hgbase hgc (by simpa using hhzero)
      (by simpa only [zero_add] using hbad)
    exact hno hh
  have reflect (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
      (hgt : g t = s * t) : g (1 - t) = s * (1 - t) :=
    point_to_reflected t ht (pencil_to_point t ht hgt)
  have same (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      h t = d * t ↔ g t = s * t := by
    refine ⟨fun hh => ?_, pencil_to_point t ht⟩
    have hgt := point_to_reflected t ht hh
    have hh' := reflect (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ hgt
    simpa only [sub_sub_cancel] using hh'
  have translate (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1)
      (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) (hac : a + c ≤ 1)
      (hha : h a = d * a) (hgc : g c = s * c) : h (a + c) = d * (a + c) := by
    by_cases hac1 : a + c = 1
    · simpa only [hac1, mul_one] using hhone
    have hac1' : a + c < 1 := lt_of_le_of_ne hac hac1
    apply le_antisymm _ (hhbase _ ⟨by linarith [ha.1, hc.1], hac⟩)
    by_contra! hbad
    exact hno (scalarGain_of_contact_translation hs hγ hsd hds hK ha.1 hc.1 hac1'
      hhzero hhbase hhlip hgbase hgc hha hbad)
  refine ⟨same, reflect, ?_, translate⟩
  intro x hx y hy hxy hgx hgy
  have hay : 1 - y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hhy := pencil_to_point (1 - y) hay (reflect y hy hgy)
  have hhadd := translate (1 - y) hay x hx (by linarith only [hxy]) hhy hgx
  have hgb := point_to_reflected (1 - y + x)
    ⟨by linarith [hy.2, hx.1], by linarith only [hxy]⟩ hhadd
  convert hgb using 1 <;> congr 1 <;> ring

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
