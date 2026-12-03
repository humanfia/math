-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/NoGainFiniteContacts.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/NoGainFiniteContacts.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit a9ada096,
-- file Submission/Obl/br3_ren_wang/NoGainFiniteContacts.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Submission.Obl.br3_ren_wang.Narrow.Menu.ZeroContactArithmetic

/-!
A nonflat point profile excludes arbitrarily small pencil contacts when
there is no scalar gain. Combining the contact laws with ordinary floor
approximation therefore leaves only a finite grid of common zeros.
-/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

/-- If all contact multiples are point zeros, a small contact mesh
contradicts a fixed Lipschitz point excess. -/
theorem ZeroContactLaws.no_small_contact
    {h g : ℝ → ℝ} {s d K θ c : ℝ}
    (laws : ZeroContactLaws h g s d) (hgzero : g 0 = 0)
    (hK : 0 ≤ K) (hθ : 0 < θ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hmesh : K * c ≤ θ / 2)
    (hhlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |(h x - d * x) - (h y - d * y)| ≤ K * |x - y|)
    (hexcess : ∃ x ∈ Set.Icc (0 : ℝ) 1, d * x + θ ≤ h x) :
    g c ≠ s * c := by
  intro hgc
  obtain ⟨x, hx, hxx⟩ := hexcess
  let j : ℕ := ⌊x / c⌋₊
  have hjc : (j : ℝ) * c ≤ x :=
    (le_div_iff₀ hc).mp (Nat.floor_le (div_nonneg hx.1 hc.le))
  have hjx : (j : ℝ) * c ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (Nat.cast_nonneg j) hc.le, hjc.trans hx.2⟩
  have hgj := laws.nat_mul hgzero ⟨hc.le, hc1⟩ hgc j hjx.2
  have hhj := (laws.same _ hjx).mpr hgj
  have hnear : x - (j : ℝ) * c ≤ c := by
    have hh := (div_lt_iff₀ hc).mp (Nat.lt_floor_add_one (x / c))
    change x < ((j : ℝ) + 1) * c at hh
    linarith only [hh]
  have hlip := hhlip x hx _ hjx
  rw [hhj, sub_self, sub_zero, abs_of_nonneg (sub_nonneg.mpr hjc)] at hlip
  have hm := mul_le_mul_of_nonneg_left hnear hK
  have hlower := le_abs_self (h x - d * x)
  linarith only [hlip, hm, hlower, hxx, hmesh, hθ]

/-- The point and pencil zero sets of a nonflat no-gain profile are the
same bounded-denominator finite grid. In particular, both excesses are
strictly positive between zero and the least positive contact. This is
a structural reduction, not an exclusion of the remaining profiles. -/
theorem finite_contacts_of_no_gain
    {h g : ℝ → ℝ} {s d γ K θ : ℝ}
    (hs : 0 < s) (hγ : 0 < γ) (hsd : s ≤ d) (hds : d + s ≤ 2)
    (hK : 0 < K) (hθ : 0 < θ) (hhzero : h 0 = 0) (hhone : h 1 = d)
    (hhbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, d * t ≤ h t)
    (hhlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |(h x - d * x) - (h y - d * y)| ≤ K * |x - y|)
    (hexcess : ∃ x ∈ Set.Icc (0 : ℝ) 1, d * x + θ ≤ h x)
    (hgzero : g 0 = 0) (hgcont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hginc : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      u ≤ v → g v - g u ≤ v - u)
    (hgbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, s * t ≤ g t)
    (hno : ¬ ScalarProfileGain h g s d γ) :
    ∃ n : ℕ, 0 < n ∧ min (θ / (2 * K)) 1 * n ≤ 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        (h t = d * t ↔ ∃ j : ℕ, j ≤ n ∧ t = (j : ℝ) / n) ∧
        (g t = s * t ↔ ∃ j : ℕ, j ≤ n ∧ t = (j : ℝ) / n)) ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) (1 / n), d * t < h t ∧ s * t < g t := by
  have laws := zeroContactLaws_of_no_gain hs hγ hsd hds hK.le hhzero hhone hhbase
    hhlip hgzero hgcont hginc hgbase hno
  let δ := min (θ / (2 * K)) 1
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδK : K * δ ≤ θ / 2 := by
    have hh := (le_div_iff₀ (show 0 < 2 * K by positivity)).mp (min_le_left (θ / (2 * K)) 1)
    nlinarith only [hh]
  have hgap (t : ℝ) (ht : 0 < t) (htδ : t < δ) : g t ≠ s * t := by
    exact laws.no_small_contact hgzero hK.le hθ ht (htδ.le.trans hδ1)
      ((mul_le_mul_of_nonneg_left htδ.le hK.le).trans hδK) hhlip hexcess
  obtain ⟨n, hn, hbound, hgrid⟩ := laws.finite_grid hgzero hgcont hδ hδ1 hgap
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨n, hn, hbound, ?_, ?_⟩
  · intro t ht
    exact ⟨(laws.same t ht).trans (hgrid t ht), hgrid t ht⟩
  · intro t ht
    have ht1 : t ≤ 1 := by
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      have hh : 1 / (n : ℝ) ≤ 1 := (div_le_one hnR).mpr hn1
      exact ht.2.le.trans hh
    have hnot : g t ≠ s * t := by
      intro hgt
      obtain ⟨j, hjn, htj⟩ := (hgrid t ⟨ht.1.le, ht1⟩).mp hgt
      have hj : 0 < j := by
        by_contra hh
        have hj0 : j = 0 := Nat.eq_zero_of_not_pos hh
        simp only [hj0, Nat.cast_zero, zero_div] at htj
        linarith only [ht.1, htj]
      have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
      have hlt := (div_lt_div_iff_of_pos_right hnR).mp (show (j : ℝ) / n < 1 / n by
        rw [← htj]; exact ht.2)
      linarith only [hj1, hlt]
    have hgpos : s * t < g t := lt_of_le_of_ne (hgbase t ⟨ht.1.le, ht1⟩) (Ne.symm hnot)
    have hhnot : h t ≠ d * t := fun hh => hnot ((laws.same t ⟨ht.1.le, ht1⟩).mp hh)
    exact ⟨lt_of_le_of_ne (hhbase t ⟨ht.1.le, ht1⟩) (Ne.symm hhnot), hgpos⟩

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
