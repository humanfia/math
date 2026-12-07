-- Adapted from this LOT tree, o011/x0328 at 573ba9e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Geometry/FlatGaps.lean.
-- Adapted from o108/x0322 964a44b, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Geometry/FlatGaps.lean.
-- Adapted from this LOT tree, o030 at c6c4a31, Submission/Obl/Piccirillo__bandsOfPlanarRibbon/FlatGaps.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.Geometry.FlatRims

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.PolyhedralWindows

open SpatialBands
open Set Function LeanEval.KnotTheory
open Submission.Lib.BandedUnlink Submission.Lib.RibbonSurface
open Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
open Submission.Obl.Piccirillo__inscribedPolygonRoundings (period period_pos)
open ExteriorArcs
noncomputable section

/-- An exterior interval goes from the exit of one oriented long side to the
entry of the next. Its open part avoids all strips in the parameter surface. -/
structure RimGap {d : ℕ} (B : Presentation d) (k : Option (Fin d)) (a b : ℝ) : Prop where
  left : ∃ i side, B.band i (sideLevel (exitsHigh B i side),sideLevel side) = rimParameter k a
  right : ∃ i side, B.band i (sideLevel (!(exitsHigh B i side)),sideLevel side) = rimParameter k b
  openPart : ∀ t ∈ Ioo a b, ∀ i, rimParameter k t ∉ B.band i '' strip

def patch (i : ℕ) (r : Bool) := flat i r '' strip

private theorem patch_closed (i : ℕ) (r : Bool) : IsClosed (patch i r) :=
  ((isCompact_Icc.prod isCompact_Icc).image (flat_smooth i r).continuous).isClosed

private theorem level_mem (s : Bool) : sideLevel s ∈ Icc (0:ℝ) 1 := by cases s <;> simp [sideLevel]

private theorem normal_flip (h : Bool) : normal (!h) = -normal h := by cases h <;> simp [normal]

private theorem supporting_face (i : ℕ) (r high side : Bool) :
    ∀ z ∈ patch i r, normal high z ≤ normal high (flat i r (sideLevel high,sideLevel side)) := by
  rintro _ ⟨p,hp,rfl⟩
  cases high
  · change -(radius i+p.1) ≤ -(radius i+0)
    linarith [hp.1.1]
  · change radius i+p.1 ≤ radius i+1
    linarith [hp.1.2]

variable {d : ℕ} (B : Presentation d) (H : AmbientIsotopy) (rev : Fin B.bands → Bool)
  (place : ∀ i, ∀ p ∈ strip, H.H 1 (B.spatial (B.band i p)) = flat i (rev i) p)

include place in
theorem patch_mem {k : Option (Fin d)} (t : ℝ) (i : Fin B.bands) :
    (placedKnot B H k).curve t ∈ patch i (rev i) ↔ rimParameter k (t/period) ∈ B.band i '' strip := by
  constructor
  · rintro ⟨p,hp,eq⟩
    refine ⟨p,hp,?_⟩
    apply (SpatialBands.spatial_inj_spine B)
      (Or.inr (mem_iUnion_of_mem i (mem_image_of_mem _ hp))) (Or.inl (rimParameter_mem k _).2)
    apply (show LeftInverse (H.Hinv 1) (H.H 1) from H.inv_left 1).injective
    exact (place i p hp).trans eq
  · rintro ⟨p,hp,eq⟩
    refine ⟨p,hp,?_⟩
    change _ = H.H 1 (B.spatial (rimParameter k (t/period)))
    rw [← eq,place i p hp]

private theorem only_patch {i j : Fin B.bands} (ne : j ≠ i) (p : Plane) (hp : p ∈ strip) :
    B.band i p ∉ B.band j '' strip := by
  rintro ⟨q,hq,eq⟩
  exact ne (congrArg Prod.fst (@B.embeddedBands (j,⟨q,hq⟩) (i,⟨p,hp⟩) (congrArg B.spatial eq)))

include place in
/-- The derivative and supporting half-space at each of the actual two corners
give the uniform clearance required for relative polygonal approximation. -/
theorem gap_clearance {k : Option (Fin d)} {a b : ℝ} (gap : RimGap B k a b) :
    Clearance (placedKnot B H k) (a*period) (b*period) (⋃ i : Fin B.bands, patch i (rev i)) := by
  let J := placedKnot B H k
  have unscale (t : ℝ) : t*period/period = t := mul_div_cancel_right₀ _ period_pos.ne'
  have face (i : Fin B.bands) (high s : Bool) (t : ℝ)
      (touch : B.band i (sideLevel high,sideLevel s) = rimParameter k t) :
      ∀ z ∈ patch i (rev i), normal high z ≤ normal high (J.curve (t*period)) := by
    have atEnd : J.curve (t*period) = flat i (rev i) (sideLevel high,sideLevel s) := by
      change H.H 1 (B.spatial (rimParameter k (t*period/period))) = _
      rw [unscale,← touch,place i _ ⟨level_mem _,level_mem _⟩]
    rw [atEnd]
    exact supporting_face i _ high s
  have off (i j : Fin B.bands) (ne : j ≠ i) (high s : Bool) (t : ℝ)
      (touch : B.band i (sideLevel high,sideLevel s) = rimParameter k t) :
      J.curve (t*period) ∉ patch j (rev j) := by
    rw [show J.curve (t*period) ∈ patch j (rev j) ↔ _ from patch_mem B H rev place _ j,unscale,← touch]
    exact only_patch B ne _ ⟨level_mem _,level_mem _⟩
  apply clearance_iUnion
  intro j
  apply clearance_from_faces (patch_closed j (rev j))
  · intro t ht
    rw [patch_mem B H rev place]
    exact gap.openPart (t/period) ⟨(lt_div_iff₀ period_pos).mpr ht.1,(div_lt_iff₀ period_pos).mpr ht.2⟩ j
  · obtain ⟨i,s,touch⟩ := gap.left
    by_cases eq : j=i
    · subst j
      let h := exitsHigh B i s
      apply clearAt_start (normal h) (face i h s a touch)
      exact exit_speed B H rev place i s k (a*period) _ (level_mem _) (by rwa [unscale])
    · exact clearAt_of_misses (patch_closed _ _) (off i j eq _ s a touch)
  · obtain ⟨i,s,touch⟩ := gap.right
    by_cases eq : j=i
    · subst j
      let h := exitsHigh B i s
      apply clearAt_end (normal (!h)) (face i (!h) s b touch)
      have sg := exit_speed B H rev place i s k (b*period) _ (level_mem _) (by rwa [unscale])
      rw [normal_flip]
      change deriv (fun t => -normal h (J.curve t)) _ < 0
      rw [deriv.fun_neg]
      exact neg_neg_of_pos sg
    · exact clearAt_of_misses (patch_closed _ _) (off i j eq _ s b touch)

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.PolyhedralWindows
