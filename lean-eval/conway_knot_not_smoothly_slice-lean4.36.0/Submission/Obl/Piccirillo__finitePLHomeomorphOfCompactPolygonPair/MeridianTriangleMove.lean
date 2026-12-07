import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskSweepMarking
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SpatialTriangleCoordinates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ThinTriangle
import Submission.Lib.RelativeDiskApproximation

open Set Function Filter Topology Geometry LeanEval.KnotTheory
open Submission.Lib.PolyhedralTorus Submission.Lib.PolyhedralPairs Submission.Lib.PolygonalMoves
open Submission.Lib.RelativeDiskApproximation (Germ)
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskSweep

/-- The proper meridian disk assertion, stated with ambient affine formulas. -/
def MeridianFilling : Prop :=
  ∀ (t : Fin 4 → R3) (D : Set R3) (h : R3 ≃ₜ R3), AffineIndependent ℝ t →
    D = convexHull ℝ ({midpoint ℝ (t 0) (t 1),t 2,t 3} : Set R3) →
    (∀ x ∈ D ∩ frontier (solid t), Germ h x) →
    ∃ (P : Set R3) (f : D ≃ₜ P), HasAffineFormulas f D ∧
      (∀ x : D, x.val ∈ frontier (solid t) → (f x).val = h x.val) ∧
      (∀ x : D, x.val ∉ frontier (solid t) → (f x).val ∈ h '' interior (solid t))

/-- A proper meridian filling transports an empty triangle through a
homeomorphism that is PL near its three sides. The unchanged arc is only
required to have a polygonal image with the indicated endpoints. -/
theorem move_of_meridian (fill : MeridianFilling) (h : R3 ≃ₜ R3) {a b c : R3} {C : Set R3}
    (hi : Independent a b c) (arc : PolyArc b a C) (attach : Attached C a b c)
    (pl : ∀ x ∈ DiskModel.triangleRim a b c, Germ h x)
    (mapped : PolyArc (h b) (h a) (h '' C)) :
    Relation.EqvGen TriangleMove (h '' (side a b ∪ C)) (h '' ((side a c ∪ side c b) ∪ C)) := by
  obtain ⟨t,ht,mc,ta,tb,empty⟩ := ThinTriangle.exists_clear_tetrahedron hi arc attach
  have rim := DiskModel.midsection_boundary t ht mc ta tb
  have mid : disk a b c = convexHull ℝ ({midpoint ℝ (t 0) (t 1),t 2,t 3} : Set R3) := by
    rw [mc,ta,tb]
    exact ((disk_rotate b c a).trans (disk_rotate a b c)).symm
  obtain ⟨P,d,aff,edge,body⟩ := fill t (disk a b c) h ht mid (fun x hx => pl x (rim ▸ hx))
  have clear : ∀ x ∈ h '' C, x ∈ P → x = h a ∨ x = h b := by
    rintro _ ⟨v,hv,rfl⟩ hvP
    let z := d.symm ⟨h v,hvP⟩
    have value : (d z).val = h v := congrArg Subtype.val (d.apply_symm_apply ⟨h v,hvP⟩)
    by_cases hz : z.val ∈ frontier (solid t)
    · have same : v = z.val := h.injective (value.symm.trans (edge z hz))
      exact (attach v hv (same.symm ▸ z.property)).imp (congrArg h) (congrArg h)
    · have inside := body z hz
      rw [value,h.injective.mem_set_image] at inside
      exact (disjoint_left.mp empty hv inside).elim
  have move := sweep_marked_chart hi d aff h (fun x hx => edge x (rim.symm.subset hx).2) (h '' C) mapped clear
  simpa only [image_union] using move

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskSweep
