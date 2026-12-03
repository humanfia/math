/- Adapted from same-tree o119, session x0401, commit 19d6f4b3eda81f6d7228948a9996d889733ab672,
   Submission/Obl/k4_finite_width_critical_contradiction/Preparation.lean (namespace renamed; any
   earlier provenance is kept below). -/
import Submission.Obl.k4_finite_width_path_realization.Toolkit.ExtremalSetup

/-! Choosing entire bad exact problems with the required relative profile. -/

namespace Submission.Obl.k4_finite_width_path_realization

theorem NearMaximizer.mono {ds rate S η t t' : ℝ} {p : ExactProblem}
    (hp : NearMaximizer ds rate S η t p) (htt : t ≤ t') :
    NearMaximizer ds rate S η t' p := by
  obtain ⟨hL, hS, hη, hd, hH⟩ := hp
  exact ⟨hL, hS, hη, lt_of_lt_of_le hd (by linarith),
    lt_of_le_of_lt (by linarith) hH⟩

/-- Every prescribed relative-profile accuracy holds on a whole sufficiently
close family of maximizing exact problems. -/
theorem ExtremalSetup.profile_on_near_maximizers {ds rate S η δ : ℝ}
    (es : ExtremalSetup ds rate S η) (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, t ≤ a → ∀ p : ExactProblem,
      NearMaximizer ds rate S η t p →
        ∀ r : ℝ, 0 ≤ r → r ≤ p.1.L →
          |p.1.f r - p.1.f 0 - ds * r| ≤ δ * p.1.L := by
  obtain ⟨a, ha, hprofile⟩ := es.profile δ hδ
  refine ⟨a, ha, fun t ht p hp => ?_⟩
  obtain ⟨hL, hS, hη, hd, hH⟩ := hp
  apply hprofile p hS hη (lt_of_lt_of_le hd (by linarith))
  rw [hL, mul_one]
  exact lt_of_le_of_lt (by linarith) hH

/-- The horizon margin remains fixed before the approximation tolerance,
including after imposing any positive relative-profile accuracy. -/
theorem ExtremalSetup.profiled_bad_family {ds rate S η w δ : ℝ}
    (es : ExtremalSetup ds rate S η) (hδ : 0 < δ)
    (hbad : BoundedNarrowness (NearMaximizer ds rate S η)
      (fun p h w => NarrowTerminal p.1 h w) rate w) :
    ∃ margin : ℝ, 0 < margin ∧ ∀ t : ℝ, 0 < t →
      ∃ p : ExactProblem, NearMaximizer ds rate S η t p ∧
        (∀ r : ℝ, 0 ≤ r → r ≤ p.1.L →
          |p.1.f r - p.1.f 0 - ds * r| ≤ δ * p.1.L) ∧
        ¬ NarrowTerminal p.1 (rate + margin) w := by
  obtain ⟨margin, hmargin, hbad⟩ := hbad
  obtain ⟨a, ha, hprofile⟩ := es.profile_on_near_maximizers hδ
  refine ⟨margin, hmargin, fun t ht => ?_⟩
  obtain ⟨p, hp, hnt⟩ := hbad (min t a) (lt_min ht ha)
  exact ⟨p, hp.mono (min_le_left _ _), hprofile _ (min_le_right _ _) p hp, hnt⟩

end Submission.Obl.k4_finite_width_path_realization
