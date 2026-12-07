-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/FlowRounding.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.FlowShift
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.SmoothMaximum

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
section

open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.exists_uniform_flow_neighborhood, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/FlowRounding.lean:12-33, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Topology
/-- A compact set remains in a prescribed open set for a uniform small time,
also for starting points in a neighborhood of the compact set. -/
theorem exists_uniform_flow_neighborhood
    {X : Type*} [TopologicalSpace X] (F : Flow ℝ X)
    {K W : Set X} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ N : Set X, IsOpen N ∧ K ⊆ N ∧ ∃ r > (0 : ℝ),
      ∀ x ∈ N, ∀ t : ℝ, |t| < r → F t x ∈ W := by
  have hO : IsOpen {p : X × ℝ | F p.2 p.1 ∈ W} :=
    hW.preimage (F.continuous continuous_snd continuous_fst)
  have hKO : K ×ˢ ({0} : Set ℝ) ⊆ {p : X × ℝ | F p.2 p.1 ∈ W} := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    change t = 0 at ht
    subst t
    change F 0 x ∈ W
    simpa only [F.map_zero_apply] using hKW hx
  obtain ⟨N, T, hN, hT, hKN, h0T, hNT⟩ :=
    generalized_tube_lemma hK isCompact_singleton hO hKO
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.mp hT 0 (h0T rfl)
  refine ⟨N, hN, hKN, r, hr, ?_⟩
  intro x hx t ht
  have htT : t ∈ T := hrT (by simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht)
  exact hNT (show (x, t) ∈ N ×ˢ T from ⟨hx, htT⟩)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.flow_preserves_height_difference, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/FlowRounding.lean:35-46, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Topology
/-- Equal derivatives along the flow preserve the height difference. -/
theorem flow_preserves_height_difference
    {X : Type*} [TopologicalSpace X] (F : Flow ℝ X) {a b χ : X → ℝ}
    (ha : ∀ x t, HasDerivAt (fun s : ℝ => a (F s x)) (χ (F t x)) t)
    (hb : ∀ x t, HasDerivAt (fun s : ℝ => b (F s x)) (χ (F t x)) t) :
    ∀ t x, a (F t x) - b (F t x) = a x - b x := by
  intro t x
  have hd (s : ℝ) : HasDerivAt (fun u => a (F u x) - b (F u x)) 0 s := by
    convert (ha x s).sub (hb x s) using 1 <;> simp
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa only [F.map_zero_apply] using h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.flow_height_eq_add, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/FlowRounding.lean:48-67, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Topology
/-- A unit height derivative gives exact height translation while the flow
stays in the unit-speed neighborhood. -/
theorem flow_height_eq_add
    {X : Type*} [TopologicalSpace X] (F : Flow ℝ X) {a χ : X → ℝ}
    (ha : ∀ x t, HasDerivAt (fun s : ℝ => a (F s x)) (χ (F t x)) t)
    {W : Set X} (hχ : ∀ x ∈ W, χ x = 1) {x : X} {r : ℝ} (hr : 0 < r)
    (hstay : ∀ t : ℝ, |t| < r → F t x ∈ W) {t : ℝ} (ht : |t| < r) :
    a (F t x) = a x + t := by
  have hd (s : ℝ) (hs : s ∈ Ioo (-r) r) :
      HasDerivAt (fun u => a (F u x)) 1 s := by
    simpa only [hχ _ (hstay s (abs_lt.mpr hs))] using ha x s
  have hlin (s : ℝ) : HasDerivAt (fun u : ℝ => a x + u) 1 s :=
    (hasDerivAt_id s).const_add (a x)
  have heq := isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo (-r) r).isPreconnected
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s _ => (hlin s).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv.trans (hlin s).deriv.symm)
    (show (0 : ℝ) ∈ Ioo (-r) r from ⟨neg_lt_zero.mpr hr, hr⟩)
    (by simp only [F.map_zero_apply, add_zero])
  exact heq (abs_lt.mp ht)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.exists_flow_rounding, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/FlowRounding.lean:69-146, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Topology
/-- Diagonal flow rounds a compact two-face boundary. It is unchanged away
from the corner strip, and the rounded boundary is an exact smooth-max level. -/
theorem exists_flow_rounding
    {X : Type*} [TopologicalSpace X] (F : Flow ℝ X) {a b χ : X → ℝ}
    (hac : Continuous a) (hbc : Continuous b)
    (ha : ∀ x t, HasDerivAt (fun s : ℝ => a (F s x)) (χ (F t x)) t)
    (hb : ∀ x t, HasDerivAt (fun s : ℝ => b (F s x)) (χ (F t x)) t)
    {B W : Set X} (hB : IsCompact B) (hboundary : ∀ x ∈ B, max (a x) (b x) = 0)
    (hW : IsOpen W) (hcorner : {x ∈ B | a x = 0 ∧ b x = 0} ⊆ W)
    (hχ : ∀ x ∈ W, χ x = 1) {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0 : ℝ), δ < η ∧ ∃ H : X ≃ₜ X,
      (∀ x ∈ B, a (H x) = a x - roundingShift δ (a x - b x) ∧
        b (H x) = b x - roundingShift δ (a x - b x)) ∧
      (∀ x ∈ B, roundedMax δ (a (H x)) (b (H x)) = 0) ∧
      (∀ x, δ ≤ |a x - b x| → H x = x) ∧
      (∀ x, a (H x) - b (H x) = a x - b x) ∧
      (∀ x ∈ B, |a x - b x| ≤ δ → H x ∈ W) ∧
      (∀ x, H x = F (-roundingShift δ (a x - b x)) x) ∧
      (∀ x, H.symm x = F (roundingShift δ (a x - b x)) x) := by
  let K := {x ∈ B | a x = 0 ∧ b x = 0}
  have hK : IsCompact K := hB.inter_right
    ((isClosed_eq hac continuous_const).inter (isClosed_eq hbc continuous_const))
  obtain ⟨N, hN, hKN, r, hr, hstay⟩ := exists_uniform_flow_neighborhood F hK hW hcorner
  have hBN : IsCompact (B \ N) := hB.diff hN
  have hpos (x : X) (hx : x ∈ B \ N) : 0 < |a x - b x| := by
    apply abs_pos.mpr
    intro heq
    have hab : a x = b x := sub_eq_zero.mp heq
    have hb0 : b x = 0 := by simpa only [hab, max_self] using hboundary x hx.1
    exact hx.2 (hKN ⟨hx.1, hab.trans hb0, hb0⟩)
  obtain ⟨s, hs, hbound⟩ := hBN.exists_forall_le' (hac.sub hbc).abs.continuousOn hpos
  let δ := min (η / 2) (min r (s / 2))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min hr (by positivity))
  have hδη : δ < η := (min_le_left _ _).trans_lt (by linarith)
  have hδr : δ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hδs : δ < s := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hd := flow_preserves_height_difference F ha hb
  let τ : X → ℝ := fun x => -roundingShift δ (a x - b x)
  have hτ : Continuous τ := ((continuous_roundingShift δ).comp (hac.sub hbc)).neg
  have hτinv (t : ℝ) (x : X) : τ (F t x) = τ x := by dsimp [τ]; rw [hd]
  let H := invariantFlowShift F τ hτ hτinv
  have hfix (x : X) (hx : δ ≤ |a x - b x|) : H x = x := by
    apply invariantFlowShift_fixed
    simp only [τ, roundingShift_eq_zero hδ hx, neg_zero]
  have hshift (x : X) (hx : x ∈ B) :
      a (H x) = a x - roundingShift δ (a x - b x) ∧
      b (H x) = b x - roundingShift δ (a x - b x) := by
    by_cases hgap : δ ≤ |a x - b x|
    · rw [hfix x hgap, roundingShift_eq_zero hδ hgap, sub_zero, sub_zero]
      exact ⟨rfl, rfl⟩
    · have hxN : x ∈ N := by
        by_contra hxN
        exact hgap (hδs.le.trans (hbound x ⟨hx, hxN⟩))
      have ht : |τ x| < r := by
        change |-roundingShift δ (a x - b x)| < r
        rw [abs_neg, abs_of_nonneg (roundingShift_nonneg _ _)]
        have := roundingShift_le hδ.le (a x - b x)
        linarith
      exact ⟨flow_height_eq_add F ha hχ hr (hstay x hxN) ht,
        flow_height_eq_add F hb hχ hr (hstay x hxN) ht⟩
  refine ⟨δ, hδ, hδη, H, hshift, ?_, hfix, (fun x => hd _ _), ?_,
    (fun _ => rfl), (fun x => by change F (- -roundingShift δ (a x - b x)) x = _; rw [neg_neg])⟩
  · intro x hx
    rw [(hshift x hx).1, (hshift x hx).2]
    change roundedMax δ (a x + -roundingShift δ (a x - b x))
      (b x + -roundingShift δ (a x - b x)) = 0
    rw [roundedMax_add, roundedMax_eq_max_add_shift, hboundary x hx]
    ring
  · intro x hx hgap
    have hxN : x ∈ N := by
      by_contra hxN
      exact (hbound x ⟨hx, hxN⟩).not_gt (hgap.trans_lt hδs)
    change F (τ x) x ∈ W
    apply hstay x hxN
    change |-roundingShift δ (a x - b x)| < r
    rw [abs_neg, abs_of_nonneg (roundingShift_nonneg _ _)]
    have := roundingShift_le hδ.le (a x - b x)
    linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.exists_flow_rounding_region, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/FlowRounding.lean:148-233, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Topology
/-- For a compact two-face region, the entire rounded zero level is the
homeomorphic image of its boundary. Its narrow strip stays in the specified
corner neighborhood. -/
theorem exists_flow_rounding_region
    {X : Type*} [TopologicalSpace X] (F : Flow ℝ X) {a b χ : X → ℝ}
    (hac : Continuous a) (hbc : Continuous b)
    (ha : ∀ x t, HasDerivAt (fun s : ℝ => a (F s x)) (χ (F t x)) t)
    (hb : ∀ x t, HasDerivAt (fun s : ℝ => b (F s x)) (χ (F t x)) t)
    (hV : IsCompact {x | max (a x) (b x) ≤ 0})
    {W : Set X} (hW : IsOpen W) (hcorner : {x | a x = 0 ∧ b x = 0} ⊆ W)
    (hχ : ∀ x ∈ W, χ x = 1) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ δ > (0 : ℝ), δ < ζ ∧ ∃ H : X ≃ₜ X,
      H '' {x | max (a x) (b x) = 0} = {y | roundedMax δ (a y) (b y) = 0} ∧
      (∀ x, δ ≤ |a x - b x| → H x = x) ∧
      (∀ y, roundedMax δ (a y) (b y) = 0 → |a y - b y| ≤ δ → y ∈ W) ∧
      (∀ x, H x = F (-roundingShift δ (a x - b x)) x) ∧
      (∀ x, H.symm x = F (roundingShift δ (a x - b x)) x) := by
  let B := {x | max (a x) (b x) = 0}
  let K := {x | a x = 0 ∧ b x = 0}
  have hB : IsCompact B := hV.of_isClosed_subset
    (isClosed_eq (hac.max hbc) continuous_const) (fun x hx => hx.le)
  have hK : IsCompact K := hV.of_isClosed_subset
    ((isClosed_eq hac continuous_const).inter (isClosed_eq hbc continuous_const))
    (fun x hx => by simp only [mem_setOf_eq, hx.1, hx.2, max_self, le_refl])
  obtain ⟨N, hN, hKN, r, hr, hstay⟩ := exists_uniform_flow_neighborhood F hK hW hcorner
  have hpos (x : X) (hx : x ∈ {x | max (a x) (b x) ≤ 0} \ N) :
      0 < |a x| + |b x| := by
    by_contra h
    have hz : |a x| + |b x| = 0 := le_antisymm (le_of_not_gt h)
      (add_nonneg (abs_nonneg _) (abs_nonneg _))
    have haz : a x = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (a x), abs_nonneg (b x)])
    have hbz : b x = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (a x), abs_nonneg (b x)])
    exact hx.2 (hKN ⟨haz, hbz⟩)
  obtain ⟨s, hs, hbound⟩ := (hV.diff hN).exists_forall_le'
    (hac.abs.add hbc.abs).continuousOn hpos
  let η := min ζ (min r (s / 4))
  have hη : 0 < η := lt_min hζ (lt_min hr (by positivity))
  obtain ⟨δ, hδ, hδη, H, -, him, hfix, -, -, hH, hHi⟩ :=
    exists_flow_rounding F hac hbc ha hb hB (fun _ hx => hx) hW
      (fun _ hx => hcorner hx.2) hχ hη
  have hδζ : δ < ζ := hδη.trans_le (min_le_left _ _)
  have hδr : δ < r := hδη.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδs : δ < s / 4 :=
    hδη.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hnear (y : X) (hy : roundedMax δ (a y) (b y) = 0)
      (hgap : |a y - b y| ≤ δ) : y ∈ N := by
    have hab := roundedMax_nonpos hy.le
    have hm : max (a y) (b y) + roundingShift δ (a y - b y) = 0 := by
      rwa [← roundedMax_eq_max_add_shift]
    have hsum : |a y| + |b y| ≤ 2 * δ := by
      rw [abs_of_nonpos hab.1, abs_of_nonpos hab.2]
      have hbnd := roundingShift_le hδ.le (a y - b y)
      obtain ⟨hg₁, hg₂⟩ := abs_le.mp hgap
      rcases le_total (a y) (b y) with hle | hle
      · rw [max_eq_right hle] at hm
        linarith
      · rw [max_eq_left hle] at hm
        linarith
    by_contra hyN
    have hl := hbound y ⟨max_le_iff.mpr hab, hyN⟩
    change s ≤ |a y| + |b y| at hl
    linarith
  refine ⟨δ, hδ, hδζ, H, ?_, hfix, ?_, hH, hHi⟩
  · apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      exact him x hx
    · intro y hy
      change roundedMax δ (a y) (b y) = 0 at hy
      by_cases hgap : δ ≤ |a y - b y|
      · refine ⟨y, ?_, hfix y hgap⟩
        change max (a y) (b y) = 0
        rwa [roundedMax_eq_max hδ hgap] at hy
      · have hyN := hnear y hy (le_of_not_ge hgap)
        have ht : |roundingShift δ (a y - b y)| < r := by
          rw [abs_of_nonneg (roundingShift_nonneg _ _)]
          have := roundingShift_le hδ.le (a y - b y)
          linarith
        have haa := flow_height_eq_add F ha hχ hr (hstay y hyN) ht
        have hbb := flow_height_eq_add F hb hχ hr (hstay y hyN) ht
        refine ⟨H.symm y, ?_, H.apply_symm_apply y⟩
        change max (a (H.symm y)) (b (H.symm y)) = 0
        rw [hHi, haa, hbb, max_add_add_right, ← roundedMax_eq_max_add_shift]
        exact hy
  · intro y hy hgap
    have h := hstay y (hnear y hy hgap) 0 (by simpa using hr)
    simpa only [F.map_zero_apply] using h

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
