-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Scalar/Reductions.lean; prior attribution follows.
-- Fine S1 cost weakened to its raw central branch by o005/x0093, 2026-10-21.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Scalar/Reductions.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Narrow.Scalar.Shapes

/-!
# Every root-menu branch lies in shape S1 or S2

Own code of session x0827 (o209). The five branches of o005/x0114's `RootProfileGainMenu` (ported
in `Menu/`) imply `S1Gain ∨ S2Gain` for the same profile pair. Each comparison uses that the
branch cost is a branch of the accepted `cutCost` at matching cuts. A soft scheme with `c = 0`
is an S2 scheme with an empty last window.
-/

namespace Submission.Obl.br3_ren_wang.Narrow.Scalar

open Submission.Lib.BR3ChartChainCuts (cutCost cutCost_mono)

namespace M
export Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
  (windowCost unequalNestedCost terminalNestedCost ballUnequalCost classicalWindowCost
    endpointWindowCost classicalNestedCost endpointNestedCost ScalarProfileGain ClassicalHeadGain
    ClassicalTubeGain EndpointTailGain EndpointTubeGain RootProfileGainMenu)
end M

theorem menu_windowCost (h : ℝ → ℝ) (k a b u v : ℝ) :
    M.windowCost h k a b u v = windowCost h k a b u v := rfl

theorem windowCost_empty (h : ℝ → ℝ) (k a : ℝ) : windowCost h k a a a a = 0 := by
  unfold windowCost; ring

/-- The soft branch, `c > 0`: S1. The soft branch, `c = 0`: S2 with an empty last window. -/
theorem shapes_of_scalarProfileGain {h g : ℝ → ℝ} {s d γ : ℝ} (hg0 : g 0 = 0)
    (hgain : M.ScalarProfileGain h g s d γ) : S1Gain h g s d γ ∨ S2Gain h g s d γ := by
  obtain ⟨a, c, α, β, e, ha, hc, hac, hα, hα1, hβ, hβ1, he, hcoarse, hfine, hcost⟩ := hgain
  rcases hc.lt_or_eq with hcpos | hc0
  · left
    refine ⟨a, c, α, β, e, ha, hcpos, hac, hα, hα1, hβ, hβ1, he,
      fun t ht0 ht1 => hcoarse t ⟨ht0, ht1⟩, fun t ht0 ht1 => hfine t ⟨ht0, ht1⟩, ?_⟩
    intro oP oQ u v p q r z hcut
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hcut
    have hb := hcost oP oQ u v p q r z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    have hXu := central_le_cutCost (γ := γ) (L := q - p) (A := h (a + p) - h (a + u))
      (B := h (a + q) - h (a + u)) (tail := u + c - q) hα
    have hXv := central_le_cutCost (γ := γ) (L := z - r) (A := h (a + r) - h (a + v))
      (B := h (a + z) - h (a + v)) (tail := v + c - z) hα
    have e1 : M.ballUnequalCost h (s / 2 - γ) (α / 2 - γ) (β / 2 - γ) a c oP oQ u v p q r z =
        windowCost h (s / 2 - γ) 0 a oP oQ +
          (((h (a + u) - h a) + ((h (a + p) - h (a + u)) + (h (a + q) - h (a + u))) / 2 +
              (α / 2 - γ) * (q - p) + (u + c - q)) +
            ((h (a + v) - h a) + ((h (a + r) - h (a + v)) + (h (a + z) - h (a + v))) / 2 +
              (α / 2 - γ) * (z - r) + (v + c - z))) / 2 +
          (β / 2 - γ) * (v - u) + (1 - a - c - v) := by
      simp only [M.ballUnequalCost, M.terminalNestedCost, M.unequalNestedCost, M.windowCost,
        windowCost]
      ring
    unfold s1Cost innerFull tubeOuterCost
    rw [e1] at hb
    linarith
  · right
    subst hc0
    refine ⟨a, 1, β, e, ha, by linarith, le_rfl, hβ, hβ1, he, ?_, ?_⟩
    · intro t ht0 ht1
      have := hfine t ⟨ht0, by linarith⟩
      rwa [zero_add, hg0, sub_zero] at this
    · intro oP oQ p q u v hcut
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hcut
      have hu1 : u = 1 := le_antisymm (h8.trans h9) h7
      have hv1 : v = 1 := le_antisymm h9 (h7.trans h8)
      subst hu1 hv1
      have hb := hcost oP oQ (p - a) (q - a) (p - a) (p - a) (q - a) (q - a) h1 h2 h3
        (by linarith) (by linarith) (by linarith) le_rfl le_rfl (by linarith) le_rfl le_rfl
        (by linarith)
      have hcc := central_le_cutCost (γ := γ) (L := q - p) (A := h p - h a) (B := h q - h a)
        (tail := 1 - q) hβ
      have e1 : M.ballUnequalCost h (s / 2 - γ) (α / 2 - γ) (β / 2 - γ) a 0 oP oQ (p - a) (q - a)
          (p - a) (p - a) (q - a) (q - a) =
          windowCost h (s / 2 - γ) 0 a oP oQ +
            ((h p - h a) + (h q - h a)) / 2 + (β / 2 - γ) * (q - p) + (1 - q) := by
        simp only [M.ballUnequalCost, M.terminalNestedCost, M.unequalNestedCost, M.windowCost,
          windowCost, add_sub_cancel]
        ring
      rw [e1] at hb
      unfold s2Cost
      rw [windowCost_empty]
      linarith

/-- The classical head branch: S2 with an empty first window. -/
theorem s2_of_classicalHeadGain {h g : ℝ → ℝ} {s d γ : ℝ}
    (hgain : M.ClassicalHeadGain h g s d γ) : S2Gain h g s d γ := by
  obtain ⟨c, α, e, hc, hc1, hα, hα1, he, hcert, hcost⟩ := hgain
  refine ⟨0, c, α, e, le_rfl, hc, hc1.le, hα, hα1, he,
    fun t ht0 ht1 => hcert t ⟨ht0, by linarith⟩, ?_⟩
  intro oP oQ p q u v hcut
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hcut
  have hP0 : oP = 0 := le_antisymm (h2.trans h3) h1
  have hQ0 : oQ = 0 := le_antisymm h3 (h1.trans h2)
  subst hP0 hQ0
  have hb := hcost p u v h4 (h5.trans h6) h7 h8 h9
  have hb1 := branch1_le_cutCost (γ := γ) (L := q - p) (A := h p - h 0) (B := h q - h 0)
    (tail := c - q) hα
  have hcl : M.classicalWindowCost h α 0 c p ≤ h p - h 0 + α * (q - p) + (c - q) := by
    simp only [M.classicalWindowCost]
    have : 0 ≤ (c - q) * (1 - α) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  unfold s2Cost
  rw [windowCost_empty]
  rw [menu_windowCost] at hb
  linarith

/-- The classical tube branch: S1 with an empty head. -/
theorem s1_of_classicalTubeGain {h g : ℝ → ℝ} {s d γ : ℝ} (hh0 : h 0 = 0)
    (hgain : M.ClassicalTubeGain h g s d γ) : S1Gain h g s d γ := by
  obtain ⟨c, α, β, e, hc, hc1, hα, hα1, hβ, hβ1, he, hcoarse, hfine, hcost⟩ := hgain
  refine ⟨0, c, α, β, e, le_rfl, hc, by linarith, hα, hα1, hβ, hβ1, he,
    fun t ht0 ht1 => hcoarse t ⟨ht0, ht1⟩,
    fun t ht0 ht1 => hfine t ⟨ht0, by linarith⟩, ?_⟩
  intro oP oQ u v p q r z hcut
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hcut
  have hP0 : oP = 0 := le_antisymm (h2.trans h3) h1
  have hQ0 : oQ = 0 := le_antisymm h3 (h1.trans h2)
  subst hP0 hQ0
  have hb := hcost u v p r h4 h5 (by linarith) h7 (h8.trans h9) h10 (h11.trans h12)
  have hXu := branch1_le_cutCost (γ := γ) (L := q - p) (A := h (0 + p) - h (0 + u))
    (B := h (0 + q) - h (0 + u)) (tail := u + c - q) hα
  have hXv := branch1_le_cutCost (γ := γ) (L := z - r) (A := h (0 + r) - h (0 + v))
    (B := h (0 + z) - h (0 + v)) (tail := v + c - z) hα
  have t1 : 0 ≤ (u + c - q) * (1 - α) := mul_nonneg (by linarith) (by linarith)
  have t2 : 0 ≤ (v + c - z) * (1 - α) := mul_nonneg (by linarith) (by linarith)
  simp only [zero_add] at hXu hXv
  have e1 : M.classicalNestedCost h α (β / 2 - γ) c u v p r =
      ((h u + (h p - h u + α * (u + c - p))) + (h v + (h r - h v + α * (v + c - r)))) / 2 +
        (β / 2 - γ) * (v - u) + (1 - c - v) := by
    simp only [M.classicalNestedCost, M.classicalWindowCost]
  rw [e1] at hb
  unfold s1Cost innerFull tubeOuterCost
  simp only [zero_add, sub_zero]
  rw [windowCost_empty]
  nlinarith

/-- The endpoint tail branch: S2 with an empty last window. -/
theorem s2_of_endpointTailGain {h g : ℝ → ℝ} {s d γ : ℝ}
    (hgain : M.EndpointTailGain h g s d γ) : S2Gain h g s d γ := by
  obtain ⟨a, α, e, ha, ha1, hα, hα1, he, hcert, hcost⟩ := hgain
  refine ⟨a, 1, α, e, ha.le, ha1, le_rfl, hα, hα1, he,
    fun t ht0 ht1 => hcert t ⟨ht0, ht1⟩, ?_⟩
  intro oP oQ p q u v hcut
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hcut
  have hu1 : u = 1 := le_antisymm (h8.trans h9) h7
  have hv1 : v = 1 := le_antisymm h9 (h7.trans h8)
  subst hu1 hv1
  have hb := hcost oP oQ q h1 h2 h3 (h4.trans h5) h6
  have hb4 := branch4_le_cutCost (γ := γ) (L := q - p) (A := h p - h a) (B := h q - h a)
    (tail := 1 - q) hα
  have hen : M.endpointWindowCost h α a 1 q ≤ (h q - h a) + (α - 1) * (q - p) + (1 - q) := by
    simp only [M.endpointWindowCost]
    have : 0 ≤ (p - a) * (1 - α) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  unfold s2Cost
  rw [windowCost_empty]
  rw [menu_windowCost] at hb
  linarith

/-- The endpoint tube branch: S1 with an empty head. -/
theorem s1_of_endpointTubeGain {h g : ℝ → ℝ} {s d γ : ℝ} (hh0 : h 0 = 0)
    (hgain : M.EndpointTubeGain h g s d γ) : S1Gain h g s d γ := by
  obtain ⟨c, α, β, e, hc, hc1, hα, hα1, hβ, hβ1, he, hcoarse, hfine, hcost⟩ := hgain
  refine ⟨0, c, α, β, e, le_rfl, hc, by linarith, hα, hα1, hβ, hβ1, he,
    fun t ht0 ht1 => hcoarse t ⟨ht0, ht1⟩,
    fun t ht0 ht1 => hfine t ⟨ht0, by linarith⟩, ?_⟩
  intro oP oQ u v p q r z hcut
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hcut
  have hP0 : oP = 0 := le_antisymm (h2.trans h3) h1
  have hQ0 : oQ = 0 := le_antisymm h3 (h1.trans h2)
  subst hP0 hQ0
  have hb := hcost u v q z h4 h5 (by linarith) (h7.trans h8) h9 (h10.trans h11) h12
  have hXu := branch4_le_cutCost (γ := γ) (L := q - p) (A := h (0 + p) - h (0 + u))
    (B := h (0 + q) - h (0 + u)) (tail := u + c - q) hα
  have hXv := branch4_le_cutCost (γ := γ) (L := z - r) (A := h (0 + r) - h (0 + v))
    (B := h (0 + z) - h (0 + v)) (tail := v + c - z) hα
  have t1 : 0 ≤ (p - u) * (1 - α) := mul_nonneg (by linarith) (by linarith)
  have t2 : 0 ≤ (r - v) * (1 - α) := mul_nonneg (by linarith) (by linarith)
  simp only [zero_add] at hXu hXv
  have e1 : M.endpointNestedCost h α (β / 2 - γ) c u v q z =
      ((h u + (h q - h u + (α - 1) * (q - u) + (u + c - q))) +
        (h v + (h z - h v + (α - 1) * (z - v) + (v + c - z)))) / 2 +
        (β / 2 - γ) * (v - u) + (1 - c - v) := by
    simp only [M.endpointNestedCost, M.endpointWindowCost]
  rw [e1] at hb
  unfold s1Cost innerFull tubeOuterCost
  simp only [zero_add, sub_zero]
  rw [windowCost_empty]
  nlinarith

/-- The whole root menu lies in the two shapes. -/
theorem shapes_of_rootMenu {h g : ℝ → ℝ} {s d γ : ℝ} (hh0 : h 0 = 0) (hg0 : g 0 = 0)
    (hgain : M.RootProfileGainMenu h g s d γ) : S1Gain h g s d γ ∨ S2Gain h g s d γ := by
  rcases hgain with h1 | h2 | h3 | h4 | h5
  · exact shapes_of_scalarProfileGain hg0 h1
  · exact Or.inr (s2_of_classicalHeadGain h2)
  · exact Or.inl (s1_of_classicalTubeGain hh0 h3)
  · exact Or.inr (s2_of_endpointTailGain h4)
  · exact Or.inl (s1_of_endpointTubeGain hh0 h5)

end Submission.Obl.br3_ren_wang.Narrow.Scalar
