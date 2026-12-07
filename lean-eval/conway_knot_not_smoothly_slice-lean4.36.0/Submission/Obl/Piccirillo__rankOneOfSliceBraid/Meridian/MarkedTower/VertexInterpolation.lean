-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/VertexInterpolation.lean.
-- Adapted from o150/x0392 at 715ed45, VertexInterpolation.lean.
import Submission.Lib.LiftedPolyhedra
import Submission.Obl.Piccirillo__straightenTriangulatedVertexStars.FaceChart

open Set Geometry LeanEval.KnotTheory
open Submission.Lib.LiftedPolyhedra.MarkedWeights
open Submission.Obl.Piccirillo__straightenTriangulatedVertexStars (face_space)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

private theorem affine_from_samples (s : Finset R3) (hi : AffineIndependent ℝ ((↑) : s → R3))
    (v : R3 → R3) : ∃ L : R3 →ᵃ[ℝ] R3, EqOn L v (s : Set R3) := by
  classical
  let T : Finset s := Finset.univ
  obtain ⟨C,hC⟩ := affine_inverse_on_face (p := ((↑) : s → R3)) (s := T)
    (hi.comp_embedding (Function.Embedding.subtype _))
  let V := evaluate (fun i : s => v i.val)
  refine ⟨V.toAffineMap.comp C, ?_⟩
  intro x hx
  let i : s := ⟨x,hx⟩
  have hc := hC (point i) (point_mem (s := T) (Finset.mem_univ i))
  rw [evaluate_point] at hc
  change V (C i.val) = v i.val
  rw [hc]
  exact evaluate_point _ _

/-- Vertex values interpolate continuously across every face of a finite geometric
complex. Each ambient affine map takes the prescribed values at all its vertices. -/
theorem interpolate_mesh (K : SimplicialComplex ℝ R3) (fin : K.faces.Finite) (v : R3 → R3) :
    ∃ q : R3 → R3, ContinuousOn q K.space ∧
      ∀ s ∈ K.faces, ∃ L : R3 →ᵃ[ℝ] R3, EqOn q L (convexHull ℝ (s : Set R3)) ∧
        EqOn L v (s : Set R3) := by
  classical
  choose A ha using fun s : K.faces => affine_from_samples s.val (K.indep s.property) v
  let hull (s : K.faces) := convexHull ℝ (s.val : Set R3)
  have cover {x : R3} (hx : x ∈ K.space) : ∃ s : K.faces, x ∈ hull s := by
    obtain ⟨s,hs,mem⟩ := K.mem_space_iff.mp hx
    exact ⟨⟨s,hs⟩,mem⟩
  let q (x : R3) := if hx : x ∈ K.space then A (cover hx).choose x else v x
  have eq (s : K.faces) : EqOn q (A s) (hull s) := by
    intro x hx
    have hK := K.convexHull_subset_space s.property hx
    let t := (cover hK).choose
    have ht : x ∈ hull t := (cover hK).choose_spec
    have he : EqOn (A t) (A s) ((t.val : Set R3) ∩ (s.val : Set R3)) :=
      fun _ hp => (ha t hp.1).trans (ha s hp.2).symm
    simp only [q,dite_eq_left hK]
    exact AffineMap.eqOn_affineSpan he (convexHull_subset_affineSpan _
      (K.inter_subset_convexHull t.property s.property ⟨ht,hx⟩))
  refine ⟨q,?_,fun s hs => ⟨A ⟨s,hs⟩,eq ⟨s,hs⟩,ha ⟨s,hs⟩⟩⟩
  let := fin.to_subtype
  rw [face_space]
  exact (locallyFinite_of_finite hull).continuousOn_iUnion
    (fun s => (s.val.finite_toSet.isCompact_convexHull ℝ).isClosed)
    (fun s => (A s).continuous_of_finiteDimensional.continuousOn.congr (eq s))

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
