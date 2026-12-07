import Submission.Obl.Piccirillo__straightenTriangulatedVertexStars.LocalLipschitz
import Submission.Obl.Piccirillo__straightenTriangulatedVertexStars.Tangent
import Submission.Lib.TriangulatedCones
import Submission.Obl.Piccirillo__productTubeOfEdgeCircle.OpenChart

open Set Filter Function Metric LeanEval.KnotTheory Geometry
open Submission.Lib.TriangulatedCones
open scoped Topology NNReal

namespace Submission.Obl.Piccirillo__straightenTriangulatedVertexStars

abbrev closedSimplex (s : Finset R3) := convexHull ℝ (s : Set R3)

theorem face_space {K : SimplicialComplex ℝ R3} :
    K.space = ⋃ s : K.faces, closedSimplex s.1 := by
  ext x
  simp [SimplicialComplex.mem_space_iff, closedSimplex]

theorem compact_face_space {K : SimplicialComplex ℝ R3} (fin : K.faces.Finite) : IsCompact K.space := by
  have := fin.to_subtype
  rw [face_space]
  exact isCompact_iUnion fun i => i.1.finite_toSet.isCompact_convexHull ℝ

theorem continuousOn_of_regularOnFaces {K : SimplicialComplex ℝ R3} {f : R3 → R3}
    (fin : K.faces.Finite) (reg : RegularOnFaces K f) : ContinuousOn f K.space := by
  have := fin.to_subtype
  rw [face_space]
  apply (locallyFinite_of_finite _).continuousOn_iUnion (fun i => (i.1.finite_toSet.isCompact_convexHull ℝ).isClosed)
  intro i
  obtain ⟨u,V,_,hV,eq,sm,_⟩ := reg _ i.2
  exact (sm.continuousOn.mono hV).congr eq

/-- An injective regular map on a finite triangulation is locally bounded
below in the Lipschitz sense on the interior of its underlying space. -/
theorem face_inverse_bound {K : SimplicialComplex ℝ R3} {f : R3 → R3} (fin : K.faces.Finite)
    (hi : InjOn f K.space) (reg : RegularOnFaces K f) {c : R3} (hc : c ∈ interior K.space) :
    ∃ (d : ℝ) (L : ℝ≥0), 0 < d ∧ ∀ x ∈ closedBall c d, ∀ y ∈ closedBall c d,
      dist x y ≤ L * dist (f x) (f y) := by
  have := fin.to_subtype
  have := isCompact_iff_compactSpace.mp (compact_face_space fin)
  have cont := continuousOn_of_regularOnFaces fin reg
  obtain ⟨e,src,eval⟩ := Submission.Obl.Piccirillo__productTubeOfEdgeCircle.TubeModel.open_chart
    (f := fun x : K.space => f x.val)
    ((continuousOn_iff_continuous_domRestrict.mp cont).isClosedEmbedding (injOn_iff_injective.mp hi)).isEmbedding
    isOpen_interior ⟨c,hc⟩ interior_subset
  have hc' : c ∈ e.source := src ▸ hc
  let S (i : K.faces) := closedSimplex i.1
  let I := {i : K.faces // c ∈ S i}
  choose u V Vo cover eq sm inj using fun i : I => reg _ i.1.2
  have inci := eventually_incident S (fun i => (i.1.finite_toSet.isCompact_convexHull ℝ).isClosed) c
  have hsel : ∀ᶠ x in 𝓝 c, ∃ i : I, e x = u i x := by
    filter_upwards [isOpen_interior.mem_nhds hc, inci] with x hx hinc
    obtain ⟨s,hs,hxs⟩ := SimplicialComplex.mem_space_iff.mp (interior_subset hx)
    let i : I := ⟨⟨s,hs⟩,hinc ⟨s,hs⟩ hxs⟩
    exact ⟨i,(eval ⟨x,hx⟩).trans (eq i hxs)⟩
  have hu (i : I) : u i c = e c ∧ ContDiffAt ℝ 1 (u i) c ∧ Injective (fderiv ℝ (u i) c) :=
    ⟨(eq i i.2).symm.trans (eval ⟨c,hc⟩).symm,
     ((sm i).contDiffAt ((Vo i).mem_nhds (cover i i.2))).of_le (by simp),inj i c (cover i i.2)⟩
  obtain ⟨r,L,hr,_,lip⟩ := inverse_lipschitz_near e hc' u hu hsel
  have img : ∀ᶠ x in 𝓝 c, e x ∈ closedBall (e c) r :=
    (e.continuousAt hc').eventually (closedBall_mem_nhds _ hr)
  obtain ⟨d,hd,sub⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem (isOpen_interior.mem_nhds hc) img)
  refine ⟨d,L,hd,fun x hx y hy => ?_⟩
  obtain ⟨xs,xb⟩ := sub hx
  obtain ⟨ys,yb⟩ := sub hy
  have h := lip.dist_le_mul _ xb _ yb
  rw [e.left_inv (src ▸ xs), e.left_inv (src ▸ ys), eval ⟨x,xs⟩, eval ⟨y,ys⟩] at h
  exact h

end Submission.Obl.Piccirillo__straightenTriangulatedVertexStars
