/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/TimeAnchor.lean.
Earlier source attribution, where present, is preserved below.
-/

/-
Adapted from this LOT tree, obligation o111, session x0400, branch x0400
at 681a76dccef51c90264f9c2c0e1edfd7169cc3b9, file Submission/Obl/br3_critical_packet_repayment_chains/TimeAnchor.lean.
The earlier provenance in the source is preserved below.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.Growth

/-!
A nominal time interval of length `s` must remain inside `[0,1]` before
applying the affine local phase theorem. A dyadic box of width `δ ≤ s` may
meet either endpoint. Clamping its midpoint gives one common anchor for
the whole box, with a controlled shift and without changing the nominal
scale `s` or the exact depth identities.
-/

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.TimeAnchor

noncomputable def containedAnchor (s c : ℝ) : ℝ :=
  max (s / 2) (min c (1 - s / 2))

theorem containedAnchor_mem {s : ℝ} (hs : s ≤ 1) (c : ℝ) :
    containedAnchor s c ∈ Set.Icc (s / 2) (1 - s / 2) := by
  refine ⟨le_max_left _ _, ?_⟩
  exact max_le (by linarith) (min_le_right _ _)

/-- An actual box midpoint moves by at most half the difference between
the nominal interval length and the box width. -/
theorem containedAnchor_shift {s δ c : ℝ} (hs : s ≤ 1) (hδs : δ ≤ s)
    (hc : c ∈ Set.Icc (δ / 2) (1 - δ / 2)) :
    |containedAnchor s c - c| ≤ (s - δ) / 2 := by
  by_cases hlo : c ≤ s / 2
  · have hchi : c ≤ 1 - s / 2 := hlo.trans (by linarith)
    rw [containedAnchor, min_eq_left hchi, max_eq_left hlo,
      abs_of_nonneg (by linarith)]
    linarith [hc.1]
  · by_cases hhi : 1 - s / 2 ≤ c
    · rw [containedAnchor, min_eq_right hhi, max_eq_right (by linarith : s / 2 ≤ 1 - s / 2),
        abs_of_nonpos (by linarith)]
      linarith [hc.2]
    · have hclo : s / 2 ≤ c := (lt_of_not_ge hlo).le
      have hchi : c ≤ 1 - s / 2 := (lt_of_not_ge hhi).le
      rw [containedAnchor, min_eq_left hchi, max_eq_right hclo, sub_self, abs_zero]
      linarith

/-- Every time in the original box belongs to the contained nominal
interval. The new anchor depends on the box, not on this time. -/
theorem time_mem_contained_interval {s δ c x : ℝ}
    (hs : s ≤ 1) (hδs : δ ≤ s) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hxc : |x - c| ≤ δ / 2) :
    |x - containedAnchor s c| ≤ s / 2 := by
  obtain ⟨hloX, hhiX⟩ := abs_le.mp hxc
  by_cases hlo : c ≤ s / 2
  · have hchi : c ≤ 1 - s / 2 := hlo.trans (by linarith)
    rw [containedAnchor, min_eq_left hchi, max_eq_left hlo]
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith⟩
  · by_cases hhi : 1 - s / 2 ≤ c
    · rw [containedAnchor, min_eq_right hhi, max_eq_right (by linarith : s / 2 ≤ 1 - s / 2)]
      exact abs_le.mpr ⟨by linarith, by linarith [hx.2]⟩
    · have hclo : s / 2 ≤ c := (lt_of_not_ge hlo).le
      have hchi : c ≤ 1 - s / 2 := (lt_of_not_ge hhi).le
      rw [containedAnchor, min_eq_left hchi, max_eq_right hclo]
      exact hxc.trans (by linarith)

/-- All times in a box become admissible local times in `[0,1]` for the
same nominal scale. This discharges the phase theorem's time-domain guard. -/
theorem normalized_time_mem {s δ c x : ℝ} (hs0 : 0 < s)
    (hs : s ≤ 1) (hδs : δ ≤ s) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hxc : |x - c| ≤ δ / 2) :
    (x - containedAnchor s c) / s + 1 / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp (time_mem_contained_interval hs hδs hx hxc)
  have hlo' : -(1 / 2 : ℝ) ≤ (x - containedAnchor s c) / s :=
    (le_div_iff₀ hs0).mpr (by linarith)
  have hhi' : (x - containedAnchor s c) / s ≤ (1 / 2 : ℝ) :=
    (div_le_iff₀ hs0).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

theorem physical_time_of_normalized {s c x : ℝ} (hs : s ≠ 0) :
    containedAnchor s c + s *
      (((x - containedAnchor s c) / s + 1 / 2) - 1 / 2) = x := by
  field_simp
  <;> ring

end Submission.Obl.br3_critical_packet_forced_root_reduction.TimeAnchor
