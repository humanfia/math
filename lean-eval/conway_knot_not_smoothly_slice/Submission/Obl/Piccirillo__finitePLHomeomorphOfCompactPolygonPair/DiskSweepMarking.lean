import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskSweepTriangles
import Submission.Lib.PolyhedralTorus

open Set Function LeanEval.KnotTheory
open Submission.Lib.PolygonalMoves Submission.Lib.PolyhedralTorus
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskSweep

/-- Sweep a marked embedded disk with a prescribed parametrization on its
rim. The exterior arc and the disk interior are specified in physical space. -/
theorem sweep_marked_chart {a b c : R3} (hi : Independent a b c) {B : Set R3}
    (d : disk a b c ≃ₜ B) (pl : HasAffineFormulas d (disk a b c)) (h : R3 → R3)
    (rim : ∀ x : disk a b c, x.val ∈ (side a b ∪ side a c) ∪ side c b → (d x).val = h x.val)
    (C : Set R3) (arc : PolyArc (h b) (h a) C)
    (clear : ∀ x ∈ C, x ∈ B → x = h a ∨ x = h b) :
    Relation.EqvGen TriangleMove ((h '' side a b) ∪ C) (((h '' side a c) ∪ (h '' side c b)) ∪ C) := by
  let valMap (x : disk a b c) := (d x).val
  let f := Function.extend Subtype.val valMap h
  have eq (x : disk a b c) : f x.val = (d x).val := Subtype.val_injective.extend_apply _ _ x
  have cf : ContinuousOn f (disk a b c) := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp d.continuous).congr (fun x => (eq x).symm))
  have inj : InjOn f (disk a b c) := by
    intro u hu v hv same
    exact congrArg Subtype.val (d.injective (Subtype.ext
      ((eq ⟨u,hu⟩).symm.trans (same.trans (eq ⟨v,hv⟩)))))
  obtain ⟨F,forms⟩ := pl
  obtain ⟨av,bv,cv⟩ := disk_vertices a b c
  have sweep := sweep_chart (f := f) (U := disk a b c) (convex_convexHull ..) cf inj F
    (fun x hx => by simpa only [eq ⟨x,hx⟩] using forms ⟨x,hx⟩ hx) av bv cv hi
  obtain ⟨ab,ac,cb⟩ := disk_sides a b c
  have trace : EqOn f h ((side a b ∪ side a c) ∪ side c b) := by
    intro x hx
    have hd := union_subset (union_subset ab ac) cb hx
    exact (eq ⟨x,hd⟩).trans (rim _ hx)
  have left : EqOn f h (side a b) := trace.mono (subset_union_left.trans subset_union_left)
  have upper : EqOn f h (side a c) := trace.mono (subset_union_right.trans subset_union_left)
  have right : EqOn f h (side c b) := trace.mono subset_union_right
  have fa := left (left_mem_segment ..)
  have fb := left (right_mem_segment ..)
  have interiorImage : f '' disk a b c ⊆ B := by
    rintro _ ⟨x,hx,rfl⟩
    rw [eq ⟨x,hx⟩]
    exact (d ⟨x,hx⟩).property
  have result := sweep C (by simpa only [fa,fb] using arc) (fun x hx hb => by
    simpa only [fa,fb] using clear x hx (interiorImage hb))
  simpa only [image_congr left,image_congr upper,image_congr right] using result

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskSweep
