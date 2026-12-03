-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/WindowCostSplitting.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/WindowCostSplitting.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit a9ada096,
-- file Submission/Obl/br3_ren_wang/WindowCostSplitting.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Submission.Obl.br3_ren_wang.Narrow.Menu.ScalarProfileGain

/-!
An ordinary raw three-branch window cost can always be split at an
intermediate clock. The induced two pairs of cuts give an exact sum.
This permits a later profitable chart to be prefixed with a baseline
ordinary window, without losing the original one-head formulation.
-/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

/-- Split the actual ordered cuts, including cuts on either side of the
joining clock. No convexity or monotonicity assumption on h is needed. -/
theorem windowCost_split (h : ℝ → ℝ) (k : ℝ) {a b c p q : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (hap : a ≤ p) (hpq : p ≤ q) (hqb : q ≤ b) :
    ∃ p₀ q₀ p₁ q₁ : ℝ,
      a ≤ p₀ ∧ p₀ ≤ q₀ ∧ q₀ ≤ c ∧
      c ≤ p₁ ∧ p₁ ≤ q₁ ∧ q₁ ≤ b ∧
      windowCost h k a b p q =
        windowCost h k a c p₀ q₀ + windowCost h k c b p₁ q₁ := by
  by_cases hqc : q ≤ c
  · exact ⟨p, q, c, c, hap, hpq, hqc, le_rfl, le_rfl, hcb, by unfold windowCost; ring⟩
  by_cases hcp : c ≤ p
  · exact ⟨c, c, p, q, hac, le_rfl, le_rfl, hcp, hpq, hqb, by unfold windowCost; ring⟩
  · exact ⟨p, c, c, q, hap, (le_of_not_ge hcp), le_rfl, le_rfl,
      (le_of_not_ge hqc), hqb, by unfold windowCost; ring⟩

/-- Every original head cut pays the baseline prefix and some genuine
remaining head cut. This is a cut-level statement, not just a comparison
of two infima. -/
theorem windowCost_prefix_baseline
    {h : ℝ → ℝ} {d k a b p q : ℝ}
    (hA : 0 ≤ d / 2 - k) (hB : 0 ≤ 1 - d / 2 - k)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ b)
    (hzero : h 0 = 0)
    (hbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, d * t ≤ h t) :
    ∃ P Q : ℝ, a ≤ P ∧ P ≤ Q ∧ Q ≤ b ∧
      (d / 2 + k) * a + windowCost h k a b P Q ≤ windowCost h k 0 b p q := by
  obtain ⟨p₀, q₀, P, Q, hp₀, hpq₀, hq₀, hP, hPQ, hQ, heq⟩ :=
    windowCost_split h k ha hab hp hpq hq
  have hh := windowCost_lower_of_baseline hA hB (hab.trans hb) hp₀ hpq₀ hq₀ hzero hbase
  exact ⟨P, Q, hP, hPQ, hQ, by linarith only [hh, heq]⟩

/-- A change of point clock rescales every ordinary cost by its actual
length. Additive point constants cancel exactly. -/
theorem windowCost_affine (h : ℝ → ℝ) (k a L x y p q : ℝ) (hL : L ≠ 0) :
    windowCost h k (a + L * x) (a + L * y) (a + L * p) (a + L * q) =
      L * windowCost (fun t => (h (a + L * t) - h a) / L) k x y p q := by
  unfold windowCost
  field_simp
  ring

/-- The full nested cost has the same covariance on an arbitrary terminal
clock. This includes the subtraction of the original coarse information. -/
theorem terminalNestedCost_affine (h : ℝ → ℝ)
    (kC kF a L H c u v p q r z : ℝ) (hL : L ≠ 0) :
    terminalNestedCost (fun t => (h (a + L * t) - h a) / L)
      kC kF H c u v p q r z =
      terminalNestedCost (fun t => h (a + t) - h a)
        kC kF (L * H) (L * c) (L * u) (L * v) (L * p) (L * q) (L * r) (L * z) / L := by
  unfold terminalNestedCost unequalNestedCost windowCost
  field_simp
  ring

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
