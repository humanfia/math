-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/RelativeRounding.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.FlowRounding
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.SmoothFlow
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.SmoothMaximum

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
section

open Set Filter Topology Manifold
open scoped ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.edgeCorrectionTime, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/RelativeRounding.lean:10-13, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Filter Topology Manifold | open scoped ContDiff
/-- The smooth correction time. Its value on the corner is half the rounding
width, and it replaces the rounded equation by a transverse linear equation. -/
def edgeCorrectionTime (δ s t : ℝ) : ℝ :=
  (roundedAbs δ t + (1 - s) * t) / 2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.contDiff_edgeCorrectionTime, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/RelativeRounding.lean:15-17, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Filter Topology Manifold | open scoped ContDiff
theorem contDiff_edgeCorrectionTime {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    ContDiff ℝ ∞ (edgeCorrectionTime δ s) :=
  ((contDiff_roundedAbs hδ).add (contDiff_const.mul contDiff_id)).div_const 2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.edgeCorrectionTime_zero, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/RelativeRounding.lean:19-21, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Filter Topology Manifold | open scoped ContDiff
theorem edgeCorrectionTime_zero {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    edgeCorrectionTime δ s 0 = δ / 2 := by
  simp [edgeCorrectionTime, roundedAbs, roundingBump_zero, Real.sqrt_sq hδ.le]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.roundingShift_zero, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/RelativeRounding.lean:23-24, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Filter Topology Manifold | open scoped ContDiff
theorem roundingShift_zero {δ : ℝ} (hδ : 0 < δ) : roundingShift δ 0 = δ / 2 := by
  simp [roundingShift, roundedAbs, roundingBump_zero, Real.sqrt_sq hδ.le]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.roundedMax_sub_correction, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/RelativeRounding.lean:26-34, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Filter Topology Manifold | open scoped ContDiff
theorem roundedMax_sub_correction (δ s a b : ℝ) :
    roundedMax δ (a - edgeCorrectionTime δ s (a - b))
      (b - edgeCorrectionTime δ s (a - b)) =
      (a + b - (1 - s) * (a - b)) / 2 := by
  simp only [roundedMax, edgeCorrectionTime]
  have he : a - (roundedAbs δ (a - b) + (1 - s) * (a - b)) / 2 -
      (b - (roundedAbs δ (a - b) + (1 - s) * (a - b)) / 2) = a - b := by ring
  rw [he]
  ring

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.rounded_level_correction_bound, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/RelativeRounding.lean:36-47, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Filter Topology Manifold | open scoped ContDiff
/-- On the chosen side of a rounded corner, a correction moving at speed at
most one keeps the disk in the nonpositive second face. -/
theorem rounded_level_correction_bound {δ s a b : ℝ}
    (hlevel : roundedMax δ a b = 0) (hside : 0 ≤ s * (a - b)) :
    b + max (edgeCorrectionTime δ s (a - b)) 0 ≤ 0 := by
  have hb := (roundedMax_nonpos hlevel.le).2
  have he : b + edgeCorrectionTime δ s (a - b) = -(s * (a - b)) / 2 := by
    dsimp [roundedMax] at hlevel
    dsimp [edgeCorrectionTime]
    nlinarith
  rw [add_max, add_zero]
  exact max_le (by rw [he]; linarith) hb

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.exists_relative_flow_rounding, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/RelativeRounding.lean:49-147, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Filter Topology Manifold | open scoped ContDiff
/-- Relative correction of diagonal rounding. The second flow is a localized
copy of the first near the chosen edge. The result fixes that edge pointwise
and has an explicit smooth transverse equation on an open neighborhood of it. -/
theorem exists_relative_flow_rounding
    {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace F M]
    {a b : M → ℝ}
    (ha : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) ∞ a)
    (hb : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) ∞ b)
    (G J : Flow ℝ M) {χ η : M → ℝ}
    (hJ : ContMDiff ((𝓘(ℝ, F)).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, F)) ∞
      (fun p : M × ℝ => J p.2 p.1))
    (hGa : ∀ x t, HasDerivAt (fun u : ℝ => a (G u x)) (χ (G t x)) t)
    (hGb : ∀ x t, HasDerivAt (fun u : ℝ => b (G u x)) (χ (G t x)) t)
    (hJa : ∀ x t, HasDerivAt (fun u : ℝ => a (J u x)) (η (J t x)) t)
    (hJb : ∀ x t, HasDerivAt (fun u : ℝ => b (J u x)) (η (J t x)) t)
    (hη : ∀ x, η x ∈ Icc 0 1)
    (hV : IsCompact {x | max (a x) (b x) ≤ 0})
    {W : Set M} (hW : IsOpen W) (hCW : {x | a x = 0 ∧ b x = 0} ⊆ W)
    (hχ : ∀ x ∈ W, χ x = 1)
    {K P U N Z : Set M} (hPB : ∀ x ∈ P, max (a x) (b x) = 0)
    (hKC : ∀ x ∈ K, a x = 0 ∧ b x = 0)
    (hU : IsOpen U) (hN : IsCompact N) (hNU : N ⊆ U)
    (hZ : IsOpen Z) (hKZ : K ⊆ Z)
    (hfixed : ∀ x ∉ N, ∀ t, J t x = x)
    {r : ℝ} (hr : 0 < r)
    (hlocal : ∀ x ∈ Z, ∀ t : ℝ, |t| < r →
      J t x = G t x ∧ a (G t x) = a x + t ∧ b (G t x) = b x + t)
    (s : ℝ) (hside : ∀ x ∈ P, x ∈ U → 0 ≤ s * (a x - b x)) :
    ∃ δ > (0 : ℝ), ∃ H : M ≃ₜ M,
      H '' {x | max (a x) (b x) = 0} = {x | roundedMax δ (a x) (b x) = 0} ∧
      (∀ x, roundedMax δ (a x) (b x) = 0 → |a x - b x| ≤ δ → x ∈ W) ∧
      ∃ D : Diffeomorph (𝓘(ℝ, F)) (𝓘(ℝ, F)) M M ∞,
        (∀ x ∈ K, D (H x) = x) ∧ (∀ x ∈ P, b (D (H x)) ≤ 0) ∧
        ∃ O : Set M, IsOpen O ∧ K ⊆ O ∧
          ∀ x ∈ O, roundedMax δ (a (D.symm x)) (b (D.symm x)) =
            (a x + b x - (1 - s) * (a x - b x)) / 2 := by
  obtain ⟨N', hN', hNN', r', hr', hstay⟩ := exists_uniform_flow_neighborhood G hN hU hNU
  have ht : 0 < min r r' := lt_min hr hr'
  obtain ⟨δ, hδ, hδlt, H, hHB, -, hnear, hH, hHi⟩ :=
    exists_flow_rounding_region G ha.continuous hb.continuous hGa hGb hV hW hCW hχ ht
  have hδr : δ < r := hδlt.trans_le (min_le_left _ _)
  have hδr' : δ < r' := hδlt.trans_le (min_le_right _ _)
  let f : M → ℝ := fun x => a x - b x
  have hf : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) ∞ f := ha.sub hb
  have hfG (t : ℝ) (x : M) : f (G t x) = f x := flow_preserves_height_difference G hGa hGb t x
  have hfJ (t : ℝ) (x : M) : f (J t x) = f x := flow_preserves_height_difference J hJa hJb t x
  let τ : M → ℝ := fun x => edgeCorrectionTime δ s (f x)
  have hτ : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) ∞ τ :=
    (contDiff_edgeCorrectionTime hδ s).contMDiff.comp hf
  have hτJ (t : ℝ) (x : M) : τ (J t x) = τ x := by dsimp [τ]; rw [hfJ]
  let D := smoothInvariantFlowShift J hJ τ hτ hτJ
  have hfH (x : M) : f (H x) = f x := by rw [hH]; exact hfG _ _
  have hfix (x : M) (hx : x ∈ K) : D (H x) = x := by
    have hfx : f x = 0 := by dsimp [f]; rw [(hKC x hx).1, (hKC x hx).2, sub_self]
    have ht' : |-(δ / 2)| < r := by rw [abs_neg, abs_of_pos (half_pos hδ)]; linarith
    have he := (hlocal x (hKZ hx) (-(δ / 2)) ht').1
    change J (τ (H x)) (H x) = x
    have hτH : τ (H x) = δ / 2 := by dsimp [τ]; rw [hfH, hfx, edgeCorrectionTime_zero hδ]
    rw [hτH, hH]
    change J (δ / 2) (G (-roundingShift δ (f x)) x) = x
    rw [hfx, roundingShift_zero hδ, ← he, ← J.map_add, add_neg_cancel, J.map_zero_apply]
  have hnonpos (x : M) (hx : x ∈ P) : b (D (H x)) ≤ 0 := by
    have hy : roundedMax δ (a (H x)) (b (H x)) = 0 := by
      have hm : H x ∈ H '' {x | max (a x) (b x) = 0} := ⟨x, hPB x hx, rfl⟩
      rwa [hHB] at hm
    by_cases hn : H x ∈ N
    · have hxU : x ∈ U := by
        have hs : |roundingShift δ (a (H x) - b (H x))| < r' := by
          rw [abs_of_nonneg (roundingShift_nonneg _ _)]
          have hbnd := roundingShift_le hδ.le (a (H x) - b (H x))
          linarith
        have h := hstay (H x) (hNN' hn) _ hs
        rw [← hHi, H.symm_apply_apply] at h
        exact h
      have hsgn : 0 ≤ s * (a (H x) - b (H x)) := by
        change 0 ≤ s * f (H x)
        rw [hfH]
        exact hside x hx hxU
      exact (flow_height_le_positive_time J hJb hη (H x) (τ (H x))).trans
        (rounded_level_correction_bound hy hsgn)
    · change b (J (τ (H x)) (H x)) ≤ 0
      rw [hfixed _ hn]
      exact (roundedMax_nonpos hy.le).2
  let O : Set M := Z ∩ {x | |τ x| < r}
  have hO : IsOpen O := hZ.inter (isOpen_lt hτ.continuous.abs continuous_const)
  have hKO : K ⊆ O := by
    intro x hx
    refine ⟨hKZ hx, ?_⟩
    change |edgeCorrectionTime δ s (a x - b x)| < r
    rw [(hKC x hx).1, (hKC x hx).2, sub_self, edgeCorrectionTime_zero hδ,
      abs_of_pos (half_pos hδ)]
    linarith
  refine ⟨δ, hδ, H, hHB, hnear, D, hfix, hnonpos, O, hO, hKO, ?_⟩
  intro x hx
  have h := hlocal x hx.1 (-τ x) (by rw [abs_neg]; exact hx.2)
  change roundedMax δ (a (J (-τ x) x)) (b (J (-τ x) x)) = _
  rw [h.1, h.2.1, h.2.2]
  exact roundedMax_sub_correction δ s (a x) (b x)

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
