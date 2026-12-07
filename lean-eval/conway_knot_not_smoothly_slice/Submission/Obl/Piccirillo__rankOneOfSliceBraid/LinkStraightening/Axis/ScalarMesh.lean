-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/ScalarMesh.lean.
import Submission.Lib.EdgeCirclePolygon.EdgeArcs
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CutGraph

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh vertex_of_face)

/-- A geometric simplicial complex admitting an injective continuous real
coordinate has only edges and vertices. On a triangle its middle vertex
would have the same coordinate as a point of the opposite edge. -/
theorem faces_of_scalar_coordinate (K : Mesh) (f : R3 → ℝ) (cf : Continuous f)
    (inj : InjOn f K.space) : ∀ s ∈ K.faces, s.card ≤ 2 := by
  classical
  intro s hs
  by_contra! many
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := Finset.two_lt_card_iff.mp many
  have apart (u v w : R3) (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) (uw : u ≠ w) (vw : v ≠ w) :
      f w ∉ uIcc (f u) (f v) := by
    intro hit
    have pair : ({u,v} : Finset R3) ∈ K.faces := K.down_closed hs
      (by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro hu hv) (Finset.insert_nonempty ..)
    have fill := ((convex_segment u v).isPreconnected.image f cf.continuousOn).ordConnected.uIcc_subset
      (mem_image_of_mem f (left_mem_segment ℝ u v)) (mem_image_of_mem f (right_mem_segment ℝ u v)) hit
    obtain ⟨z,hz,eq⟩ := fill
    have zh : z ∈ convexHull ℝ (({u,v} : Finset R3) : Set R3) := by simpa [convexHull_pair] using hz
    have zw : z = w := inj (K.convexHull_subset_space pair zh) (K.convexHull_subset_space hs (subset_convexHull ℝ _ hw)) eq
    have vertex := vertex_of_face hs hw
    have on := (K.vertex_mem_convexHull_iff vertex pair).mp (zw ▸ zh)
    simp [uw.symm,vw.symm] at on
  have h₁ := apart a b c ha hb hc ac bc
  have h₂ := apart b c a hb hc ha ab.symm ac.symm
  have h₃ := apart a c b ha hc hb ab bc.symm
  simp only [Set.mem_uIcc] at h₁ h₂ h₃
  grind

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
