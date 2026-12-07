-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/SaddleReading/TiltedResolution.lean.
-- Adapted from this LOT tree, o011/x0019 at f299c70, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/TiltedResolution.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.DiamondCut
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleCarriers

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm

open Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading

open Function Set LeanEval.KnotTheory
open Submission.Lib.BandedUnlink Submission.Lib.PolygonRounding
open scoped unitInterval
noncomputable section

def bandSides (C : Set R3) (sw : Bool) : Set R3 :=
  C ∪ ⋃ i : Bool, segment ℝ (input i) (output (if sw then !i else i))

/-- The part of the four original spokes lying beyond their protected tips. -/
def outerSpokes (a b : Bool → ℝ) : Set R3 :=
  (⋃ i, (fun r : ℝ => tilt.H 1 (r • input i)) '' Icc (a i) 1) ∪
  (⋃ j, (fun r : ℝ => tilt.H 1 (r • output j)) '' Icc (b j) 1)

private theorem radial_segment (v : R3) {s t : ℝ} (h : s ≤ t) :
    (fun r : ℝ => r • v) '' Icc s t = segment ℝ (s • v) (t • v) := by
  rw [← segment_eq_Icc h]
  exact image_segment ℝ (LinearMap.toSpanSingleton ℝ _ v).toAffineMap s t

private theorem closed_point_range (q : ℝ) (i j : Bool) :
    range (fun h : I => point q i j h) = point q i j '' Icc 0 1 := by
  ext p
  exact ⟨fun ⟨t,ht⟩ => ⟨t,t.2,ht⟩,fun ⟨t,ht,h⟩ => ⟨⟨t,ht⟩,h⟩⟩

private theorem tilted_side {q : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) (i j : Bool) :
    tilt.H 1 '' SaddleBox.cutSide (input i) (output j) (inRadius q i) (outRadius q) =
      ((fun r : ℝ => tilt.H 1 (r • input i)) '' Icc (inRadius q i) 1 ∪
        (fun r : ℝ => tilt.H 1 (r • output j)) '' Icc (outRadius q) 1) ∪
      range (fun h : I => point q i j h) := by
  have a := radial_segment (input i) (radius_mem hq i).1.2.le
  have b := radial_segment (output j) (radius_mem hq j).2.2.le
  rw [one_smul,segment_symm] at a
  rw [one_smul] at b
  rw [SaddleBox.cutSide,image_union,image_union,← a,← b,← image_comp,← image_comp,
    closed_point_range,point_image hq]
  ext p
  simp only [mem_union,comp_apply]
  tauto

private theorem union_bool (S : Bool → Set R3) : (⋃ i, S i) = S false ∪ S true := by
  ext p
  simp only [mem_iUnion,mem_union]
  exact ⟨fun ⟨i,h⟩ => by cases i <;> tauto,fun h => h.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)⟩

private theorem split_shoulders {q : ℝ} (a b : Bool → ℝ)
    (ha : ∀ i, a i ∈ Icc (inRadius q i) 1) (hb : ∀ j, b j ∈ Icc (outRadius q) 1) :
    shoulders q (fun _ => 1) (fun _ => 1) = outerSpokes a b ∪ shoulders q a b := by
  have split (v : R3) {c e : ℝ} (he : e ∈ Icc c 1) :
      (fun r : ℝ => tilt.H 1 (r • v)) '' Icc c 1 =
      (fun r : ℝ => tilt.H 1 (r • v)) '' Icc c e ∪ (fun r : ℝ => tilt.H 1 (r • v)) '' Icc e 1 := by
    rw [← image_union,Icc_union_Icc_eq_Icc he.1 he.2]
  unfold shoulders outerSpokes
  simp only [union_bool]
  rw [split _ (ha false),split _ (ha true),split _ (hb false),split _ (hb true)]
  ext p
  simp only [mem_union]
  tauto

/-- The physical link obtained by resolving a marked flat band is ambient
isotopic to its page normal form, with the parameter on the exterior fixed
through the local truncation. The same outer set works for both resolutions. -/
theorem tilted_resolution_with_edges {C : Set R3} (hC : IsClosed C) {rev : Bool}
    (clear : C ∩ flatStrip rev '' strip ⊆ corners) {q : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ))
    (a b : Bool → ℝ) (ha : ∀ i, a i ∈ Icc (inRadius q i) 1)
    (hb : ∀ j, b j ∈ Icc (outRadius q) 1) (sw : Bool) :
    ∃ H : TopAmbientIsotopy, (∀ t, EqOn (H.H t) (tilt.H t) (C ∪ corners)) ∧
      (∀ i : Bool, let j := if sw then !i else i
        H.H 1 '' segment ℝ (input i) (output j) =
          tilt.H 1 '' SaddleBox.cutSide (input i) (output j) (inRadius q i) (outRadius q)) ∧
      H.H 1 '' bandSides C sw = resolution ((tilt.H 1 '' C) ∪ outerSpokes a b) q a b sw := by
  obtain ⟨F,fix,edge⟩ := truncate_diamond hC clear hq sw
  refine ⟨composeIsotopies F tilt,fun t x hx => congrArg (tilt.H t) (fix t hx),?_,?_⟩
  · intro i
    change (tilt.H 1 ∘ F.H 1) '' _ = _
    rw [image_comp,edge i]
  change (tilt.H 1 ∘ F.H 1) '' _ = _
  have fixC : F.H 1 '' C = C := ((fix 1).mono subset_union_left).image_eq.trans (image_id C)
  have moved (i : Bool) := congrArg (Set.image (tilt.H 1)) (edge i)
  simp only [tilted_side hq] at moved
  rw [bandSides,image_comp,image_union,fixC,image_iUnion,image_union,image_iUnion]
  simp_rw [moved]
  have full := split_shoulders a b ha hb
  have reform : resolution ((tilt.H 1 '' C) ∪ outerSpokes a b) q a b sw =
      ((tilt.H 1 '' C) ∪ shoulders q (fun _ => 1) (fun _ => 1)) ∪ chordPair q sw := by
    simp only [resolution,full,union_assoc]
  rw [reform,shoulders,chordPair]
  simp only [union_bool]
  ext p
  cases sw <;> simp only [mem_union,Bool.not_false,Bool.not_true,ite_true,ite_false,Bool.false_eq_true] <;> tauto

/-- The physical link obtained by resolving a marked flat band is ambient
isotopic to its page normal form, with the parameter on the exterior fixed
through the local truncation. The same outer set works for both resolutions. -/
theorem tilted_resolution {C : Set R3} (hC : IsClosed C) {rev : Bool}
    (clear : C ∩ flatStrip rev '' strip ⊆ corners) {q : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ))
    (a b : Bool → ℝ) (ha : ∀ i, a i ∈ Icc (inRadius q i) 1)
    (hb : ∀ j, b j ∈ Icc (outRadius q) 1) (sw : Bool) :
    ∃ H : TopAmbientIsotopy, (∀ t, EqOn (H.H t) (tilt.H t) (C ∪ corners)) ∧
      H.H 1 '' bandSides C sw = resolution ((tilt.H 1 '' C) ∪ outerSpokes a b) q a b sw := by
  obtain ⟨H,fix,_,all⟩ := tilted_resolution_with_edges hC clear hq a b ha hb sw
  exact ⟨H,fix,all⟩

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleGerm
