import Submission.Obl.Piccirillo__shearedBandToGrid.Charts
import Submission.Obl.Piccirillo__shearedBandToGrid.Drawing

namespace Submission.Obl.Piccirillo__shearedBandToGrid

open Set AffineMap MeshKnots Submission.Lib.KirbyBands

theorem placed_at {fs p q f i} (reg : RegularFaces p fs) (coh : Coherent fs p q)
    (hf : f ∈ fs) (hi : i ∈ f.ids) (z : ℚ) :
    liftChart (chartMap fs p q) (placed p i z) = placed q i z := by
  rw [lift_apply]
  change ![(chartMap fs p q (p i)).1,(chartMap fs p q (p i)).2,z] = _
  rw [chartMap_on coh hf (f.mem_region p hi),Face.chart_at reg q hf hi]
  rfl

theorem chart_segment {fs p q f i j} (reg : RegularFaces p fs) (coh : Coherent fs p q)
    (hf : f ∈ fs) (hi : i ∈ f.ids) (hj : j ∈ f.ids) (y z : ℚ) :
    liftChart (chartMap fs p q) '' segment ℚ (placed p i y) (placed p j z) =
      segment ℚ (placed q i y) (placed q j z) := by
  let A := embedXY.toAffineMap.comp ((f.chart p q).comp projectXY.toAffineMap) + (embedZ.comp projectZ).toAffineMap
  have H : EqOn (liftChart (chartMap fs p q)) A (segment ℚ (placed p i y) (placed p j z)) := by
    intro x hx
    have mx : projectXY x ∈ f.region p := ((convex_convexHull ℚ (f.corners p)).linear_preimage projectXY).segment_subset
      (show projectXY (placed p i y) ∈ f.region p from f.mem_region p hi)
      (show projectXY (placed p j z) ∈ f.region p from f.mem_region p hj) hx
    exact congrArg (fun s => embedXY s + embedZ (projectZ x)) (chartMap_on coh hf mx)
  rw [image_congr H,image_segment,← H (left_mem_segment ℚ _ _),← H (right_mem_segment ℚ _ _),
    placed_at reg coh hf hi,placed_at reg coh hf hj]

theorem mem_mapped_locus {α : Type*} {l : List α} {p : α → Point} {x : Point} :
    x ∈ locus (l.map p) ↔ ∃ e ∈ l.zip (l.rotate 1), x ∈ segment ℚ (p e.1) (p e.2) := by
  unfold locus edges carrier
  rw [← List.map_rotate,List.zip_map]
  constructor
  · rintro ⟨_,hm,hx⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
    exact ⟨e,he,hx⟩
  · rintro ⟨e,he,hx⟩
    exact ⟨_,List.mem_map_of_mem he,hx⟩

theorem transport_edges {α : Type*} (l : List α) (p q : α → Point) (H : Point → Point)
    (each : ∀ e ∈ l.zip (l.rotate 1), H '' segment ℚ (p e.1) (p e.2) = segment ℚ (q e.1) (q e.2)) :
    H '' locus (l.map p) = locus (l.map q) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨e,he,hs⟩ := mem_mapped_locus.mp hx
    exact mem_mapped_locus.mpr ⟨e,he,each e he ▸ mem_image_of_mem H hs⟩
  · intro hy
    obtain ⟨e,he,hs⟩ := mem_mapped_locus.mp hy
    obtain ⟨x,hx,rfl⟩ := (each e he).symm ▸ hs
    exact ⟨x,mem_mapped_locus.mpr ⟨e,he,hx⟩,rfl⟩

end Submission.Obl.Piccirillo__shearedBandToGrid
