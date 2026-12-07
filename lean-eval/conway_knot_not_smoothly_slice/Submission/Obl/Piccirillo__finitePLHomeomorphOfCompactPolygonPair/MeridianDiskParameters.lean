import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianParameters

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

open Set Metric Function LeanEval.KnotTheory

/-- Parametrize the actual tetrahedral midsection by the complex unit disk, with
the three edges exactly the image of its unit circle. -/
theorem meridian_disk_parameters (t : Fin 4 → R3) (ind : AffineIndependent ℝ t)
    (D : Set R3) (mid : D = convexHull ℝ ({midpoint ℝ (t 0) (t 1),t 2,t 3} : Set R3)) :
    ∃ d : C(↥(closedBall (0 : ℂ) 1),R3), Injective d ∧ range d = D ∧
      d '' {z | ‖z.val‖ = 1} = D ∩ frontier (Submission.Lib.PolyhedralPairs.solid t) := by
  obtain ⟨a,m,inj,im,loc⟩ := tetrahedron_meridian_chart t ind
  let A := convexHull ℝ (range a)
  have ca : IsCompact A := (finite_range a).isCompact_convexHull ℝ
  have full : (interior A).Nonempty := ⟨_,a.centroid_mem_interior_convexHull⟩
  obtain ⟨g,_,body,edge⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_convexHull ℝ (range a)) full ca.isBounded
  rw [ca.isClosed.closure_eq] at body
  let G := (g.image A).trans (Homeomorph.setCongr body)
  let d : C(↥(closedBall (0 : ℂ) 1),R3) := ⟨fun z => m (G.symm z).val,
    m.continuous_of_finiteDimensional.comp (continuous_subtype_val.comp G.symm.continuous)⟩
  have ran : range d = D := by
    rw [← im.trans mid.symm]
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact mem_image_of_mem m (G.symm z).property
    · rintro ⟨v,hv,rfl⟩
      refine ⟨G ⟨v,hv⟩,?_⟩
      change m (G.symm (G ⟨v,hv⟩)).val = m v
      rw [G.symm_apply_apply]
  have rim (z : ↥(closedBall (0 : ℂ) 1)) :
      ‖z.val‖ = 1 ↔ (G.symm z).val ∈ frontier A := by
    obtain ⟨x,rfl⟩ := G.surjective z
    rw [G.symm_apply_apply]
    change ‖g x.val‖ = 1 ↔ x.val ∈ frontier A
    rw [← mem_sphere_zero_iff_norm, ← edge]
    exact g.injective.mem_set_image
  refine ⟨d,fun x y eq => G.symm.injective (Subtype.ext (inj eq)),ran,?_⟩
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨ran ▸ mem_range_self z,(loc _ (G.symm z).property).2.mpr ((rim z).mp hz)⟩
  · rintro ⟨hx,he⟩
    obtain ⟨z,rfl⟩ := show x ∈ range d from ran.symm ▸ hx
    exact ⟨z,(rim z).mpr ((loc _ (G.symm z).property).2.mp he),rfl⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
