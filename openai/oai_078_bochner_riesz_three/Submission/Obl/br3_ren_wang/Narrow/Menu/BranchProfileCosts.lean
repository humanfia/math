-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/BranchProfileCosts.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/BranchProfileCosts.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit a9ada096,
-- file Submission/Obl/br3_ren_wang/BranchProfileCosts.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

/-!
Concave classical and endpoint window branches and their exact complement
symmetry. These are scalar costs; their geometric use requires the
corresponding actual incidence rates. No full profile selection is claimed.
-/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

/-- The two branches min(D,alpha), with one actual cut. -/
noncomputable def classicalWindowCost (h : ℝ → ℝ) (α a b p : ℝ) : ℝ :=
  h p - h a + α * (b - p)

/-- The two branches min(1,D+alpha-1), with one actual cut. -/
noncomputable def endpointWindowCost (h : ℝ → ℝ) (α a b p : ℝ) : ℝ :=
  h p - h a + (α - 1) * (p - a) + (b - p)

noncomputable def classicalNestedCost (h : ℝ → ℝ) (α k c u v p r : ℝ) : ℝ :=
  ((h u + classicalWindowCost h α u (u + c) p) +
    (h v + classicalWindowCost h α v (v + c) r)) / 2 +
      k * (v - u) + (1 - c - v)

noncomputable def endpointNestedCost (h : ℝ → ℝ) (α k c u v p r : ℝ) : ℝ :=
  ((h u + endpointWindowCost h α u (u + c) p) +
    (h v + endpointWindowCost h α v (v + c) r)) / 2 +
      k * (v - u) + (1 - c - v)

/-- Complementing the point dimension and reversing the clock preserves
its excess, reflected about the midpoint. -/
noncomputable def complementProfile (h : ℝ → ℝ) (d t : ℝ) : ℝ :=
  2 * t - d + h (1 - t)

theorem complementProfile_excess (h : ℝ → ℝ) (d t : ℝ) :
    complementProfile h d t - (2 - d) * t = h (1 - t) - d * (1 - t) := by
  unfold complementProfile
  ring

theorem complementProfile_involutive (h : ℝ → ℝ) (d t : ℝ) :
    complementProfile (complementProfile h d) (2 - d) t = h t := by
  unfold complementProfile
  simp only [sub_sub_cancel]
  ring

/-- The raw soft window is invariant up to its endpoint dimension cost. -/
theorem windowCost_complement (h : ℝ → ℝ) (d k a b p q : ℝ) :
    windowCost h k a b p q = h b - h a - (b - a) +
      windowCost (complementProfile h d) k (1 - b) (1 - a) (1 - q) (1 - p) := by
  unfold windowCost complementProfile
  simp only [sub_sub_cancel]
  ring

/-- The endpoint branch is the complemented classical branch. -/
theorem endpointWindowCost_complement (h : ℝ → ℝ) (d α a b p : ℝ) :
    endpointWindowCost h α a b p = h b - h a - (b - a) +
      classicalWindowCost (complementProfile h d) α (1 - b) (1 - a) (1 - p) := by
  unfold endpointWindowCost classicalWindowCost complementProfile
  simp only [sub_sub_cancel]
  ring

/-- Complementing both nested windows pays exactly d-1. The same
coarse/fine angular dimensions and actual clock lengths are retained. -/
theorem endpointNestedCost_complement (h : ℝ → ℝ) (d α k c u v p r : ℝ) :
    endpointNestedCost h α k c u v p r = d - 1 +
      classicalNestedCost (complementProfile h d) α k c
        (1 - c - v) (1 - c - u) (1 - r) (1 - p) := by
  unfold endpointNestedCost classicalNestedCost endpointWindowCost classicalWindowCost complementProfile
  simp only [sub_sub_cancel]
  ring

/-- The target exponent has exactly the same endpoint correction. -/
theorem soft_target_complement (s d γ : ℝ) :
    (d + s) / 2 - γ = d - 1 + ((2 - d + s) / 2 - γ) := by ring

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
