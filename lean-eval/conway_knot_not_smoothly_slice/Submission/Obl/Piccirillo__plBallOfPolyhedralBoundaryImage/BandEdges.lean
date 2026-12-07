-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/BandEdges.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CutRealization
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.MovingSegment

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slab

open Set Geometry LeanEval.KnotTheory AffineMap
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open scoped unitInterval

/-- A unit slab whose two ends and whole interior miss all vertex heights. -/
def AvoidsVertices (B : Mesh) (l : R3 →ᵃ[ℝ] ℝ) : Prop :=
  ∀ p ∈ B.vertices, l p ∉ Icc (0:ℝ) 1

variable {B : Mesh} {l : R3 →ᵃ[ℝ] ℝ}

theorem AvoidsVertices.regular (h : AvoidsVertices B l) (t : unitInterval) : Regular B l t := by
  intro p hp he
  exact h p hp (he.symm ▸ t.2)

private theorem hi_bound (h : AvoidsVertices B l) {t : unitInterval} (e : CutEdge B l t) : 1 < l e.hi := by
  exact lt_of_not_ge fun hi => h _ (vertex_of_face e.edge_face (by simp [nodes]))
    ⟨t.2.1.trans e.above.le,hi⟩

private theorem lo_bound (h : AvoidsVertices B l) {t : unitInterval} (e : CutEdge B l t) : l e.lo < 0 := by
  exact lt_of_not_ge fun lo => h _ (vertex_of_face e.edge_face (by simp [nodes]))
    ⟨lo,e.below.le.trans t.2.2⟩

/-- The same original mesh edges cross every level in the slab. -/
def transferEdge (h : AvoidsVertices B l) (s t : unitInterval) : CutEdge B l s ≃ CutEdge B l t where
  toFun e := ⟨e.lo,e.hi,(lo_bound h e).trans_le t.2.1,t.2.2.trans_lt (hi_bound h e),e.incident⟩
  invFun e := ⟨e.lo,e.hi,(lo_bound h e).trans_le s.2.1,s.2.2.trans_lt (hi_bound h e),e.incident⟩
  left_inv _ := CutEdge.ext' rfl rfl
  right_inv _ := CutEdge.ext' rfl rfl

theorem transfer_adjacency (h : AvoidsVertices B l) (s t : unitInterval) (e f : CutEdge B l s) :
    (cutGraph B l t).Adj (transferEdge h s t e) (transferEdge h s t f) ↔ (cutGraph B l s).Adj e f := Iff.rfl

private theorem cut_motion (l : R3 →ᵃ[ℝ] ℝ) (p q : R3) (z : ℝ) :
    cutPoint l z p q = cutPoint l 0 p q + z • ((l q-l p)⁻¹ • (q-p)) := by
  simp only [cutPoint,lineMap_apply_module',smul_smul]
  rw [show (z-l p)/(l q-l p) = (0-l p)/(l q-l p) + z*(l q-l p)⁻¹ by ring,add_smul]
  abel

private theorem cut_dilate (l : R3 →ᵃ[ℝ] ℝ) (p q : R3) (z : ℝ) (hp : l p ≠ 0) :
    cutPoint l z p q = (1 + z * (-l p)⁻¹) • (cutPoint l 0 p q - p) + p := by
  simp only [cutPoint,lineMap_apply_module',add_sub_cancel_right,smul_smul]
  congr 2
  field_simp
  ring

private theorem endpoints_parallel (h : AvoidsVertices B l) {e f : CutEdge B l 0}
    (ha : (cutGraph B l 0).Adj e f) :
    ∃ k : ℝ, 0 < 1+k ∧ ∀ z : unitInterval,
      position (transferEdge h 0 z f) - position (transferEdge h 0 z e) =
        (1+z.val*k) • (position f - position e) := by
  have dil (p q r : R3) (hp : l p ≠ 0) (z : ℝ) :
      cutPoint l z p r - cutPoint l z p q = (1+z*(-l p)⁻¹) • (cutPoint l 0 p r-cutPoint l 0 p q) := by
    rw [cut_dilate l p r z hp,cut_dilate l p q z hp,add_sub_add_right_eq_sub,← smul_sub]
    congr 1
    abel
  rcases ha with ⟨he,_⟩ | ⟨he,_⟩
  · refine ⟨(-l e.lo)⁻¹,by have := inv_pos.mpr (neg_pos.mpr e.below); linarith,fun z => ?_⟩
    change cutPoint l z f.lo f.hi - cutPoint l z e.lo e.hi = _ • (cutPoint l 0 f.lo f.hi - _)
    rw [he]
    exact dil _ _ _ e.below.ne z
  · have ht : 1 < l e.hi := hi_bound h (t := 0) e
    have hk : 0 < 1+(-l e.hi)⁻¹ := by
      rw [inv_neg,← sub_eq_add_neg,sub_pos,inv_lt_one₀ (zero_lt_one.trans ht)]
      exact ht
    refine ⟨(-l e.hi)⁻¹,hk,fun z => ?_⟩
    change cutPoint l z f.lo f.hi - cutPoint l z e.lo e.hi =
      _ • (cutPoint l 0 f.lo f.hi - cutPoint l 0 e.lo e.hi)
    have com (w : CutEdge B l 0) : cutPoint l z w.lo w.hi = cutPoint l z w.hi w.lo :=
      cutPoint_comm (transferEdge h 0 z w).below (transferEdge h 0 z w).above
    rw [com f,com e,
      cutPoint_comm f.below f.above,cutPoint_comm e.below e.above,he]
    exact dil _ _ _ e.above.ne' z

/-- Each graph edge has the planar moving-segment parametrization in any
affine coordinates with the given height. -/
theorem segment_of_crossing (Q : R3 ≃ᵃ[ℝ] (ModelPlane × ℝ))
    (h : AvoidsVertices B (AffineMap.snd.comp Q.toAffineMap))
    {e f : CutEdge B (AffineMap.snd.comp Q.toAffineMap) 0}
    (ha : (cutGraph B (AffineMap.snd.comp Q.toAffineMap) 0).Adj e f) :
    ∃ m : MovingSegment, ∀ z : unitInterval, ∀ u : ℝ,
      m.point z u = (Q (lineMap (position (transferEdge h 0 z e)) (position (transferEdge h 0 z f)) u)).1 := by
  let H : R3 →ᵃ[ℝ] ℝ := AffineMap.snd.comp Q.toAffineMap
  let A : R3 →ᵃ[ℝ] ModelPlane := AffineMap.fst.comp Q.toAffineMap
  let p := position e
  let q := position f
  let v := (H e.hi-H e.lo)⁻¹ • (e.hi-e.lo)
  obtain ⟨k,hk,hpar⟩ := endpoints_parallel h ha
  have hd : A.linear (q-p) ≠ 0 := by
    intro hz
    have hu : A q = A p := sub_eq_zero.mp ((A.linear_apply_vsub q p).symm.trans hz)
    have hv : (Q q).2 = (Q p).2 := (position_height f).trans (position_height e).symm
    have heq := Q.injective (Prod.ext hu hv)
    exact ha.ne ((position_injective (h.regular 0) heq).symm)
  let m : MovingSegment := ⟨A p,A.linear (q-p),A.linear v,k,hd,hk⟩
  refine ⟨m,fun z u => ?_⟩
  let p' := position (transferEdge h 0 z e)
  let q' := position (transferEdge h 0 z f)
  have hp : p' = p + z.val • v := cut_motion H _ _ z
  have hq : q'-p' = (1+z.val*k) • (q-p) := hpar z
  have hxy (w x : R3) : A (w+x) = A.linear w + A x := A.map_vadd x w
  change A p + z.val • A.linear v + (u*(1+z.val*k)) • A.linear (q-p) = A (lineMap p' q' u)
  rw [lineMap_apply_module',hxy,map_smul,hq,map_smul,hp,add_comm p,hxy]
  simp only [v,map_smul,smul_smul]
  abel

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slab
