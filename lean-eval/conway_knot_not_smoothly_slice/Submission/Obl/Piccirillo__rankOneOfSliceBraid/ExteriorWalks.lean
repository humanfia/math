import Submission.Obl.Piccirillo__rankOneOfSliceBraid.AffineSubdivisions
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.DiamondWalks
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.ExteriorGraph
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.DiamondExterior
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.ActualSwitch

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands

open Set Function AffineMap LeanEval.KnotTheory
open Lib.BandedUnlink Lib.RibbonSurface Lib.RelativeGraphBraiding GraphPerturbation
open BraidingEdge SaddleReading.SaddleGerm
noncomputable section

variable {d : ℕ} {B : Presentation d} {L : Listing B} {j : Fin B.bands}
variable (D : DiamondPlacement L j) (T : Finset (Fin B.bands))

def positionedExterior (e : ExteriorEdge j) := D.motion.H 1 ∘ B.spatial ∘ L.exteriorArc T j e

def exteriorSubdivision : (e : ExteriorEdge j) → SegmentSubdivision (positionedExterior D T e) 0 1
  | .inl q => affineSubdivision (D.gaps q)
  | .inr q => SegmentSubdivision.single zero_lt_one (by
      rw [SegmentOn,segment_eq_image_lineMap]
      exact image_congr (fun t ht => D.sides T q.val t ht))

abbrev ExteriorCell := SegmentSubdivision.Cell (exteriorSubdivision D T)
def exteriorFirst := SegmentSubdivision.first (exteriorSubdivision D T)
def exteriorLast := SegmentSubdivision.last (exteriorSubdivision D T)

private theorem positioned_inj {e g : ExteriorEdge j} {s t : ℝ}
    (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
    (eq : positionedExterior D T e s = positionedExterior D T g t) :
    L.exteriorArc T j e s = L.exteriorArc T j g t :=
  spatial_inj_spine B (L.exterior_on_spine T j e hs) (L.exterior_on_spine T j g ht)
    (LeftInverse.injective (D.motion.inv_left 1) eq)

private theorem corner_strip (rev : Bool) : corners ⊆ flatStrip rev '' strip := by
  rintro x (⟨i,rfl⟩|⟨i,rfl⟩)
  · simpa [flatSpoke,spokeRadius,spokePoint,ray] using flatSpoke_in_strip rev (true,i) (s := 0) (by simp)
  · simpa [flatSpoke,spokeRadius,spokePoint,ray] using flatSpoke_in_strip rev (false,i) (s := 1) (by simp)

/-- The original oriented gap and side chains meet the distinguished strip
only at endpoints, even after subdividing the smooth spatial arcs. -/
theorem actual_diamond_exterior :
    DiamondExterior (exteriorFirst D T) (exteriorLast D T) (reverseBandWindow B j) := by
  let C := exteriorSubdivision D T
  have inside (e : ExteriorEdge j) {c : ℝ × ℝ} (hc : c ∈ (C e).cells) :
      Icc c.1 c.2 ⊆ Icc (0:ℝ) 1 :=
    Icc_subset_Icc ((C e).bounds c hc).1 ((C e).bounds c hc).2.2
  refine ⟨SegmentSubdivision.embedded C (fun e s hs t ht eq =>
    L.exterior_simple T j e hs ht (positioned_inj D T hs ht eq))
    (fun e g ne s hs t ht eq => L.exterior_meets T j e g ne hs ht (positioned_inj D T hs ht eq)),?_,?_⟩
  · rintro x ⟨hx,onStrip⟩
    obtain ⟨⟨e,c,hc⟩,seg⟩ := mem_iUnion.mp hx
    obtain ⟨t,ht,et⟩ := ((C e).straight c hc).symm ▸ seg
    have mem := (L.exterior_cover T j) ▸ mem_iUnion_of_mem e (mem_image_of_mem (L.exteriorArc T j e) (inside e hc ht))
    exact placedRest_clear B T j D.motion D.band ⟨et ▸ mem_image_of_mem _ (mem_image_of_mem _ mem),onStrip⟩
  · rintro ⟨e,c,hc⟩ x seg corner
    obtain ⟨t,ht,et⟩ := ((C e).straight c hc).symm ▸ seg
    obtain ⟨p,hp,ep⟩ := corner_strip _ corner
    have onu : B.band j p ∈ spine B := Or.inr (mem_iUnion_of_mem j (mem_image_of_mem (B.band j) hp))
    have onarc := inside e hc ht
    have raw : L.exteriorArc T j e t = B.band j p := spatial_inj_spine B (L.exterior_on_spine T j e onarc) onu
      (LeftInverse.injective (D.motion.inv_left 1) (et.trans (ep.symm.trans (D.band p hp).symm)))
    have edge := (L.exterior_band_contacts T j e onarc hp raw).1
    have ends : t = c.1 ∨ t = c.2 := by
      rcases edge with rfl|rfl
      · exact Or.inl (le_antisymm ((C e).bounds c hc).1 ht.1)
      · exact Or.inr (le_antisymm ht.2 ((C e).bounds c hc).2.2)
    exact ends.imp (fun eq => et.symm.trans (congrArg (positionedExterior D T e) eq))
      (fun eq => et.symm.trans (congrArg (positionedExterior D T e) eq))

theorem placed_exterior_walk (e : ExteriorEdge j) :
    DirectedPath (GraphEdge (diamondFirst (exteriorFirst D T) (exteriorLast D T))
      (diamondLast (exteriorFirst D T) (exteriorLast D T)))
      (saddlePosition.H 1 (positionedExterior D T e 0)) (saddlePosition.H 1 (positionedExterior D T e 1))
      ((saddlePosition.H 1 ∘ positionedExterior D T e) '' Icc 0 1) := by
  rw [image_comp]
  exact diamond_exterior_walk _ _ (SegmentSubdivision.following (exteriorSubdivision D T) e)

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands
