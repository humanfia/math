-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/FlatSpokes.lean.
-- Adapted from o004/x0003 7c25b66, Submission/Obl/Piccirillo__rankOneOfSliceBraid/FlatSpokes.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleRays
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.DiamondCut

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge

open Set Function AffineMap LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Lib.RelativeGraphBraiding GraphPerturbation Lib.BandedUnlink
open SaddleReading.SaddleGerm

noncomputable section

abbrev Spoke := Bool × Bool

def spokeRadius (k : Spoke) (t : ℝ) := if k.1 then 1-t else t
def spokeCut (k : Spoke) := if k.1 then 1-tipLength k.1 k.2 else tipLength k.1 k.2
def flatSpoke (k : Spoke) (t : ℝ) := spokePoint k.1 k.2 (spokeRadius k t)
def transformedSpoke (k : Spoke) := saddlePosition.H 1 ∘ flatSpoke k

theorem spokeCut_mem (k : Spoke) : spokeCut k ∈ Ioo (0:ℝ) 1 := by
  rcases k with ⟨_|_,i⟩
  · exact tipLength_mem false i
  · have h := tipLength_mem true i
    change 0 < 1-tipLength true i ∧ 1-tipLength true i < 1
    constructor <;> linarith [h.1,h.2]

theorem radius_mem_interval (k : Spoke) {t : ℝ} (h : t ∈ Icc 0 1) : spokeRadius k t ∈ Icc 0 1 := by
  rcases k with ⟨_|_,i⟩
  · exact h
  · change 0 ≤ 1-t ∧ 1-t ≤ 1; constructor <;> linarith [h.1,h.2]

theorem spoke_at_cut (k : Spoke) : spokeRadius k (spokeCut k) = tipLength k.1 k.2 := by
  rcases k with ⟨_|_,i⟩ <;> simp [spokeRadius,spokeCut]

theorem flatSpoke_injective (k : Spoke) : Injective (flatSpoke k) := by
  intro s t eq
  have h := spokePoint_injective k.1 k.2 eq
  rcases k with ⟨_|_,i⟩
  · exact h
  · change 1-s = 1-t at h; linarith

theorem distinct_rays {k l : Spoke} (ne : k ≠ l) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (e : spokePoint k.1 k.2 r = spokePoint l.1 l.2 s) : r=0 ∧ s=0 := by
  have X := congrArg (fun p : R3 => p 0) e
  have Z := congrArg (fun p : R3 => p 2) e
  clear e
  rcases k with ⟨_|_,_|_⟩ <;> rcases l with ⟨_|_,_|_⟩ <;>
    simp [spokePoint,ray,input,output,sign,mkR3] at X Z ne <;> constructor <;> linarith

theorem ray_ne_zero (k : Spoke) : ray k.1 k.2 ≠ 0 := by
  intro eq
  have he : spokePoint k.1 k.2 1 = spokePoint k.1 k.2 0 := by simp [spokePoint,eq]
  exact one_ne_zero (spokePoint_injective k.1 k.2 he)

theorem zero_not_corner : (0:R3) ∉ corners := by
  rintro (⟨i,eq⟩|⟨i,eq⟩)
  · exact ray_ne_zero (true,i) eq
  · exact ray_ne_zero (false,i) eq

theorem corner_radius {k : Spoke} {r : ℝ} (hr : 0 ≤ r)
    (corner : spokePoint k.1 k.2 r ∈ corners) : r = 1 := by
  have same (l : Spoke) (eq : spokePoint k.1 k.2 r = ray l.1 l.2) : r=1 := by
    have e : spokePoint k.1 k.2 r = spokePoint l.1 l.2 1 := by simpa [spokePoint] using eq
    rcases eq_or_ne k l with rfl|ne
    · exact spokePoint_injective _ _ e
    · exact (one_ne_zero (distinct_rays ne hr zero_le_one e).2).elim
  rcases corner with ⟨i,e⟩|⟨i,e⟩
  · exact same (true,i) e.symm
  · exact same (false,i) e.symm

theorem radius_endpoint {k : Spoke} {t : ℝ} (h : spokeRadius k t = 0 ∨ spokeRadius k t = 1) :
    t=0 ∨ t=1 := by
  rcases k with ⟨_|_,i⟩
  · exact h
  · change 1-t = 0 ∨ 1-t = 1 at h
    rcases h with h|h <;> first | left; linarith | right; linarith

theorem flatSpoke_in_strip (rev : Bool) (k : Spoke) {s : ℝ} (hs : s ∈ Icc 0 1) :
    flatSpoke k s ∈ flatStrip rev '' strip := by
  have zero : (0:R3) ∈ flatStrip rev '' strip :=
    flat_sector rev true true (subset_convexHull ℝ _ (by simp))
  have tip : ray k.1 k.2 ∈ flatStrip rev '' strip := by
    rcases k with ⟨_|_,i⟩
    · exact flat_sector rev true i (subset_convexHull ℝ _ (by simp [ray]))
    · exact flat_sector rev i true (subset_convexHull ℝ _ (by simp [ray]))
  have h := radius_mem_interval k hs
  have mem := (convex_flat rev) zero tip (sub_nonneg.mpr h.2) h.1 (sub_add_cancel 1 _)
  simpa [flatSpoke,spokePoint] using mem

theorem transformed_spoke_cell (k : Spoke) {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) (le : s ≤ t) :
    SegmentOn (transformedSpoke k) s t := by
  let x := if k.1 then ray k.1 k.2 else (0:R3)
  let y := if k.1 then (0:R3) else ray k.1 k.2
  have line (v : ℝ) : flatSpoke k v = lineMap x y v := by
    rcases k with ⟨_|_,i⟩ <;> simp [flatSpoke,spokePoint,spokeRadius,x,y,lineMap_apply_module]
  have raw : flatSpoke k '' Icc s t = segment ℝ (flatSpoke k s) (flatSpoke k t) := by
    rw [funext line,←segment_eq_Icc le,image_segment]
  change (saddlePosition.H 1 ∘ flatSpoke k) '' Icc s t = _
  rw [image_comp,raw]
  exact straight_spoke _ _ (radius_mem_interval k hs) (radius_mem_interval k ht)

def spokeSubdivision (k : Spoke) : SegmentSubdivision (transformedSpoke k) 0 1 :=
  let h := spokeCut_mem k
  SegmentSubdivision.join h.1 h.2
    (.single h.1 (transformed_spoke_cell k (by simp) ⟨h.1.le,h.2.le⟩ h.1.le))
    (.single h.2 (transformed_spoke_cell k ⟨h.1.le,h.2.le⟩ (by simp) h.2.le))

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge
