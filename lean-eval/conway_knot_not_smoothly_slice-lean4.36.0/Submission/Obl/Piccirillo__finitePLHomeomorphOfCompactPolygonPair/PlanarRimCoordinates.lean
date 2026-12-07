import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PrescribedDiskRim

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

open Set Function Geometry LeanEval.KnotTheory

/-- Prescribe the boundary of a spatial triangulated disk using coordinates
in the Euclidean plane. The image complex stays inside the specified set. -/
theorem triangulated_disk_of_plane_rim {P : PLKnot} {W : Set R3} (disk : TriangulatedDiskIn P W)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (compact : IsCompact A) (convex : Convex ℝ A)
    (full : (interior A).Nonempty) {j : EuclideanSpace ℝ (Fin 2) → R3}
    (continuous : ContinuousOn j (frontier A)) (injective : InjOn j (frontier A))
    (edge : j '' frontier A = P.image) :
    ∃ (T : SimplicialComplex ℝ R3) (_ : T.faces.Finite) (d : A ≃ₜ T.space),
      P.image ⊆ T.space ∧ T.space ⊆ W ∧
      ∀ x : A, x.val ∈ frontier A → (d x).val = j x.val := by
  let u := Complex.orthonormalBasisOneI.repr
  let w := u.toHomeomorph
  let B := w.symm '' A
  have wb : w '' B = A := w.toEquiv.image_symm_image A
  have wf : w '' frontier B = frontier A := (w.image_frontier B).trans (congrArg frontier wb)
  have inside : (interior B).Nonempty := by
    rw [← w.symm.image_interior]
    exact full.image _
  have cb : Convex ℝ B := convex.linear_image u.symm.toLinearMap
  obtain ⟨T,E,fin,_,_,_,inW,d,rim,_⟩ := triangulated_disk_with_boundary disk
    (compact.image w.symm.continuous) cb inside
    (continuous.comp w.continuous.continuousOn (image_subset_iff.mp wf.subset))
    (injective.comp w.injective.injOn (image_subset_iff.mp wf.subset))
    ((image_comp j w _).trans ((congrArg (j '' ·) wf).trans edge))
  let e := (w.symm.image A).trans d
  have marking (x : A) (hx : x.val ∈ frontier A) : (e x).val = j x.val := by
    have hx' : w.symm x.val ∈ frontier B :=
      (w.symm.image_frontier A) ▸ mem_image_of_mem w.symm hx
    exact (rim ((w.symm.image A) x) hx').trans (congrArg j (w.apply_symm_apply _))
  refine ⟨T,fin,e,?_,inW,marking⟩
  rintro y hy
  obtain ⟨x,hx,rfl⟩ := edge.symm ▸ hy
  let z : A := ⟨x,compact.isClosed.frontier_subset hx⟩
  exact (marking z hx) ▸ (e z).property

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
