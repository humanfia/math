-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/AffineDiskTower.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.DiskTower

/-! Affine singular disks admit finite tower ascent even when a face
collapses to an edge or a vertex in the target triangulation. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Topology Geometry LeanEval.KnotTheory

variable (K : SimplicialComplex ℝ R3)

private def sourceSegment {s : Finset R3} (hs : s ∈ K.faces) (p q : K.space)
    (hp : p.val ∈ convexHull ℝ (s : Set R3)) (hq : q.val ∈ convexHull ℝ (s : Set R3)) :
    C(unitInterval,K.space) where
  toFun t := ⟨AffineMap.lineMap p.val q.val (t:ℝ), K.convexHull_subset_space hs
    ((convex_convexHull ℝ _).lineMap_mem hp hq t.property)⟩
  continuous_toFun := Continuous.subtype_mk
    ((AffineMap.lineMap (k := ℝ) p.val q.val).continuous_of_finiteDimensional.comp continuous_subtype_val) _

private theorem image_sourceSegment {s : Finset R3} (hs : s ∈ K.faces) (p q : K.space)
    (hp : p.val ∈ convexHull ℝ (s : Set R3)) (hq : q.val ∈ convexHull ℝ (s : Set R3))
    (f : C(R3,R3)) (A : R3 →ᵃ[ℝ] R3) (aff : EqOn f A (convexHull ℝ (s : Set R3)))
    (t : unitInterval) : f (sourceSegment K hs p q hp hq t).val =
      AffineMap.lineMap (f p.val) (f q.val) (t:ℝ) := by
  change f (AffineMap.lineMap p.val q.val (t:ℝ)) = _
  rw [aff ((convex_convexHull ℝ _).lineMap_mem hp hq t.property), aff hp, aff hq,
    AffineMap.apply_lineMap]

/-- Two coincidences of affine sheets are joined by simultaneous straight
segments on which the images agree. Uniqueness of lifting propagates equality
along this interval with no rank condition on either affine formula. -/
def rigidCoverOfAffine (f : C(R3,R3))
    (forms : ∀ s ∈ K.faces, ∃ A : R3 →ᵃ[ℝ] R3, EqOn f A (convexHull ℝ (s : Set R3))) :
    RigidFaceCover K.faces (f.restrict K.space) where
  sheet s := Subtype.val ⁻¹' convexHull ℝ (s.val : Set R3)
  covers x := by
    obtain ⟨s,hs,hx⟩ := K.mem_space_iff.mp x.property
    exact ⟨⟨s,hs⟩,hx⟩
  overlap_rigid := by
    intro Y _ _ q loc g lift i j met a ha b hb endEq
    obtain ⟨p,hp,r,hr,startEq⟩ := met
    let left := sourceSegment K i.property p a hp ha
    let right := sourceSegment K j.property r b hr hb
    obtain ⟨A,hA⟩ := forms _ i.property
    obtain ⟨B,hB⟩ := forms _ j.property
    have pEq : f p.val = f r.val := (lift p).symm.trans ((congrArg q startEq).trans (lift r))
    have same : q ∘ ⇑(g.comp left) = q ∘ ⇑(g.comp right) := by
      funext t
      change q (g (left t)) = q (g (right t))
      rw [lift, lift]
      change f (left t).val = f (right t).val
      rw [image_sourceSegment K _ _ _ _ _ _ A hA, image_sourceSegment K _ _ _ _ _ _ B hB,
        pEq, show f a.val = f b.val from endEq]
    have l0 : left 0 = p := Subtype.ext (by simp [left,sourceSegment])
    have r0 : right 0 = r := Subtype.ext (by simp [right,sourceSegment])
    have l1 : left 1 = a := Subtype.ext (by simp [left,sourceSegment])
    have r1 : right 1 = b := Subtype.ext (by simp [right,sourceSegment])
    have all := (T2Space.isSeparatedMap q).eq_of_comp_eq loc (g.comp left).continuous
      (g.comp right).continuous same 0 (show g (left 0) = g (right 0) by rw [l0, r0, startEq])
    exact (congrArg g l1.symm).trans ((congrFun all 1).trans (congrArg g r1))

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
