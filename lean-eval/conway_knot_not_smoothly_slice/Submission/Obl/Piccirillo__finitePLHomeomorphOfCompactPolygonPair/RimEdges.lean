import Submission.Lib.EdgeCirclePolygon
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.InverseDisplacement

open Set Function Metric Topology Geometry LeanEval.KnotTheory MeasureTheory
open scoped NNReal

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- Hausdorff dimension bounds the number of vertices of every face of
an embedded finite-dimensional geometric complex. -/
theorem face_card_of_dimH (T : SimplicialComplex ℝ R3) {n : ℕ} (dim : dimH T.space ≤ n)
    {s : Finset R3} (hs : s ∈ T.faces) : s.card ≤ n+1 := by
  have ne : (s : Set R3).Nonempty := Finset.coe_nonempty.mpr (T.nonempty_of_mem_faces hs)
  have ind : AffineIndepOn ℝ id (s : Set R3) := T.indep hs
  have rk := ind.finrank_vectorSpan s.finite_toSet ne
  have h := (dimH_mono (T.convexHull_subset_space hs)).trans dim
  rw [Real.Convex.dimH_eq_finrank_vectorSpan (convex_convexHull ..) (ne.mono (subset_convexHull ..)),
    ←direction_affineSpan,affineSpan_convexHull,direction_affineSpan,rk] at h
  simp only [Set.ncard_coe_finset] at h
  have bound : s.card - 1 ≤ n := by exact_mod_cast h
  omega

/-- The topological rim of a disk is a circle in the physical chart,
including after an arbitrary ambient homeomorphism. -/
theorem circle_image_of_disk_rim {d : ↥(closedBall (0:ℂ) 1) → R3}
    (cd : Continuous d) (inj : Injective d) (H : R3 ≃ₜ R3) :
    Nonempty (Circle ≃ₜ H ⁻¹' (d '' {z | ‖z.val‖ = 1})) := by
  let j (u : Circle) : ↥(closedBall (0:ℂ) 1) := ⟨u,mem_closedBall_zero_iff.mpr (Circle.norm_coe u).le⟩
  have cj : Continuous j := continuous_subtype_val.subtype_mk _
  have ij : Injective j := fun u v h => Subtype.ext (congrArg (fun z : ↥(closedBall (0:ℂ) 1) => z.val) h)
  let f := H.symm ∘ d ∘ j
  have cf : Continuous f := H.symm.continuous.comp (cd.comp cj)
  have fi : Injective f := H.symm.injective.comp (inj.comp ij)
  have eq : range f = H ⁻¹' (d '' {z | ‖z.val‖ = 1}) := by
    ext y
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨j u,Circle.norm_coe u,(H.apply_symm_apply _).symm⟩
    · rintro ⟨z,hz,h⟩
      let u : Circle := ⟨z.val,mem_sphere_zero_iff_norm.mpr hz⟩
      exact ⟨u,H.injective ((H.apply_symm_apply _).trans h)⟩
  exact ⟨((cf.isClosedEmbedding fi).isEmbedding.toHomeomorph).trans (Homeomorph.setCongr eq)⟩

/-- A triangulated rim obtained by a small Lipschitz change of a smooth
knot is the image of a simple polygon. -/
theorem polygon_of_triangulated_rim (R : SimplicialComplex ℝ R3) (finite : R.faces.Finite)
    {d : ↥(closedBall (0:ℂ) 1) → R3} (cd : Continuous d) (inj : Injective d)
    (J : Knot) (rim : range J.curve = d '' {z | ‖z.val‖ = 1}) (H : R3 ≃ₜ R3)
    {k : ℝ≥0} (lip : LipschitzWith k H.symm) (space : R.space = H ⁻¹' (d '' {z | ‖z.val‖ = 1})) :
    ∃ Q : PLKnot, Q.IsSimple ∧ Q.image = R.space := by
  have eq : R.space = H.symm '' range J.curve := by
    rw [space,rim]
    exact (H.toEquiv.image_symm_eq_preimage _).symm
  have dim : dimH R.space ≤ 1 := by
    rw [eq]
    exact (lip.dimH_image_le _).trans (by simpa using (J.smooth.differentiable (by simp)).dimH_range_le)
  apply Submission.Lib.EdgeCirclePolygon.exists_simple_polygon_of_edgeCircle
    (D := R.space) ⟨R,R,finite,rfl,le_rfl,fun _ hs => face_card_of_dimH R (n := 1) dim hs,rfl⟩
  rw [space]
  exact circle_image_of_disk_rim cd inj H

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
