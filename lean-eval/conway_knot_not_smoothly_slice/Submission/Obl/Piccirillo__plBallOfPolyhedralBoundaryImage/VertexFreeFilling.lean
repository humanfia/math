-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/VertexFreeFilling.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CylinderHistory
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CylinderFamily

/-! Fill every terminal sphere whose height range contains no original vertex height. -/

open Set Geometry LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

/-- The full vertex-free terminal case of the one-vertex reduction, for a marked
sphere with the cut history produced by its original mesh. -/
theorem fill_vertex_free {b : AffineBasis (Fin 4) ℝ R3} {q : Frame} {B : Mesh}
    (hb : B.faces.Finite) (hT : SurfaceTriangles B) [ChartedSpace SlicePlane B.space]
    {S : Set R3} (hm : Marked b S) (h : CutHistory q B.space S)
    (hv : ∀ v ∈ B.vertices, height q v ∉ height q '' S) : BoundsPLBall S := by
  classical
  obtain ⟨G,a,u,ι,hι,F,d,hG,hm',_,hau,hspan,hsec,ho⟩ := normalize_vertex_free hb hT hm h hv
  let κ := d.caps
  let _ : Finite κ := d.finite_caps.to_subtype
  choose owner howner using fun k : κ => ho k.val k.2
  let plane (k : κ) := k.val.1
  have hi : Function.Injective plane := fun k l he => Subtype.ext (d.distinct_heights k.2 l.2 he)
  let j := q.toContinuousAffineEquiv.toHomeomorph
  let T := j '' (G '' S)
  let g := j.symm.trans G.symm
  have hg : Formulas g := hG.backward.comp (Formulas.affine q.symm.toAffineMap)
  let m := hm'.choose.trans (j.image (G '' S))
  have rim (k : κ) : (F (owner k)).closedRegion ×ˢ ({plane k} : Set ℝ) ⊆ T := by
    rintro ⟨z,t⟩ ⟨hz,ht⟩
    have ht' : t = k.val.1 := ht
    subst t
    have hz' : z ∈ k.val.2.closedRegion := (howner k).symm ▸ hz
    exact ⟨_,d.face_in k.2 (mem_image_of_mem (level q k.val.1) hz'),q.apply_symm_apply (z,k.val.1)⟩
  have covered (p : Prism.Space) (hp : p ∈ T) : (∃ i, p.1 ∈ (F i).carrier) ∨
      ∃ k, p.1 ∈ (F (owner k)).closedRegion ∧ p.2 = plane k := by
    obtain ⟨x,hx,rfl⟩ := hp
    rcases d.cover ▸ hx with hw | hp
    · left
      have hh := hsec (height q x) (Ioo_subset_Icc_self (hspan x hx))
      have hz : flatten q x ∈ (level q (height q x)) ⁻¹' (G '' B.space) := by
        change level q (height q x) (flatten q x) ∈ G '' B.space
        rw [level_flatten q rfl]
        exact d.wall_subset hw
      exact mem_iUnion.mp (hh.cover ▸ hz)
    · right
      obtain ⟨k,hk,z,hz,rfl⟩ := mem_iUnion₂.mp hp
      let w : κ := ⟨k,hk⟩
      change ∃ k', (q (level q k.1 z)).1 ∈ (F (owner k')).closedRegion ∧
        (q (level q k.1 z)).2 = plane k'
      rw [show q (level q k.1 z) = (z,k.1) from q.apply_symm_apply _]
      exact ⟨w,(howner w) ▸ hz,rfl⟩
  have hbound := Prism.bounds_capped_cylinders b m g hg F
    (hsec a (left_mem_Icc.mpr hau.le)).disjoint owner plane hi rim covered
  have heq : g '' T = S := by
    apply Subset.antisymm
    · rintro _ ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
      change G.symm (j.symm (j (G x))) ∈ S
      simpa only [j.symm_apply_apply,G.symm_apply_apply] using hx
    · intro x hx
      exact ⟨j (G x),mem_image_of_mem j (mem_image_of_mem G hx),by simp [g]⟩
  exact heq ▸ hbound

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
