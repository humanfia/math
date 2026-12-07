import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MarkedPolyhedralDisk
import LeanPool.ClassificationOfSurfaces.PolygonCellRadial

open Set Function Metric Topology Geometry LeanEval.KnotTheory
open LeanEval.Topology.ClassificationOfSurfaces.Circle
  (radialMap continuous_radialMap norm_radialMap radialMap_symm_apply radialMap_coe)

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

noncomputable section

private abbrev UnitDisk := ↥(closedBall (0 : ℂ) 1)

private def rimPoint (z : Circle) : UnitDisk :=
  ⟨z, sphere_subset_closedBall z.property⟩

private theorem continuous_rimPoint : Continuous rimPoint :=
  continuous_subtype_val.subtype_mk _

private theorem range_rimPoint : range rimPoint = {z : UnitDisk | ‖z.val‖ = 1} := by
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    exact w.norm_coe
  · intro hz
    exact ⟨⟨z.val, mem_sphere_zero_iff_norm.mpr hz⟩, Subtype.ext rfl⟩

private def extendRim (h : Circle ≃ₜ Circle) : UnitDisk ≃ₜ UnitDisk where
  toFun z := ⟨radialMap h z.val, by
    simpa only [mem_closedBall,dist_zero_right,
      norm_radialMap] using z.property⟩
  invFun z := ⟨radialMap h.symm z.val, by
    simpa only [mem_closedBall,dist_zero_right,
      norm_radialMap] using z.property⟩
  left_inv z := Subtype.ext
    (radialMap_symm_apply h z.val)
  right_inv z := Subtype.ext
    (radialMap_symm_apply h.symm z.val)
  continuous_toFun := ((continuous_radialMap h).comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_radialMap h.symm).comp
    continuous_subtype_val).subtype_mk _

/-- A prescribed embedding of the rim onto the boundary of an embedded disk is
realized pointwise by reparametrizing the disk. The reparametrization preserves radius. -/
theorem prescribe_disk_rim {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {d : ↥(closedBall (0 : ℂ) 1) → Y} (cd : Continuous d) (idisk : Injective d)
    {j : Circle → Y} (cj : Continuous j) (ij : Injective j)
    (boundary : range j = d '' {z | ‖z.val‖ = 1}) :
    ∃ u : ↥(closedBall (0 : ℂ) 1) ≃ₜ ↥(closedBall (0 : ℂ) 1),
      (∀ z, ‖(u z).val‖ = ‖z.val‖) ∧
      ∀ w : Circle, d (u ⟨w.val, sphere_subset_closedBall w.property⟩) = j w := by
  let a : Circle → Y := d ∘ rimPoint
  have ia : Injective a := idisk.comp fun _ _ h => Circle.ext (congrArg (Subtype.val : UnitDisk → ℂ) h)
  have ca : Continuous a := cd.comp continuous_rimPoint
  have same : range j = range a := by
    rw [← range_rimPoint, ← range_comp] at boundary
    exact boundary
  let A := (ca.isClosedEmbedding ia).isEmbedding.toHomeomorph
  let J := (cj.isClosedEmbedding ij).isEmbedding.toHomeomorph
  let h := (J.trans (Homeomorph.setCongr same)).trans A.symm
  refine ⟨extendRim h, fun z =>
    norm_radialMap h z.val, fun w => ?_⟩
  have rim : extendRim h (rimPoint w) = rimPoint (h w) := Subtype.ext
    (radialMap_coe h w)
  change d (extendRim h (rimPoint w)) = j w
  rw [rim]
  exact congrArg Subtype.val (A.apply_symm_apply (Homeomorph.setCongr same (J w)))

/-- A compact convex planar body parametrizes the disk with any prescribed
continuous, injective boundary map onto its rim. Interior points correspond exactly. -/
theorem prescribe_convex_disk_boundary {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {A : Set ℂ} (compact : IsCompact A) (convex : Convex ℝ A) (full : (interior A).Nonempty)
    {d : ↥(closedBall (0 : ℂ) 1) → Y} (cd : Continuous d) (idisk : Injective d)
    {j : ℂ → Y} (cj : ContinuousOn j (frontier A)) (ij : InjOn j (frontier A))
    (boundary : j '' frontier A = d '' {z | ‖z.val‖ = 1}) :
    ∃ u : A ≃ₜ ↥(closedBall (0 : ℂ) 1),
      (∀ x : A, x.val ∈ interior A ↔ ‖(u x).val‖ < 1) ∧
      ∀ x : A, x.val ∈ frontier A → d (u x) = j x.val := by
  obtain ⟨g, gint, gbody, grim⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall convex full compact.isBounded
  rw [compact.isClosed.closure_eq] at gbody
  let H := (g.image A).trans (Homeomorph.setCongr gbody)
  let R : frontier A ≃ₜ Circle := (g.image (frontier A)).trans (Homeomorph.setCongr grim)
  let b : Circle → Y := (frontier A).domRestrict j ∘ R.symm
  have cb : Continuous b := cj.domRestrict.comp R.symm.continuous
  have ib : Injective b := ij.injective.comp R.symm.injective
  have same : range b = j '' frontier A := by
    rw [show range b = range ((frontier A).domRestrict j) from
      R.symm.surjective.range_comp _]
    exact range_domRestrict j (frontier A)
  obtain ⟨v, norms, edge⟩ := prescribe_disk_rim cd idisk cb ib (same.trans boundary)
  refine ⟨H.trans v, fun x => ?_, fun x hx => ?_⟩
  · rw [Homeomorph.trans_apply, norms]
    change x.val ∈ interior A ↔ ‖g x.val‖ < 1
    rw [← mem_ball_zero_iff, ← gint]
    exact (g.injective.mem_set_image).symm
  · let z : frontier A := ⟨x.val,hx⟩
    have h : H x = rimPoint (R z) := Subtype.ext rfl
    change d (v (H x)) = j x.val
    rw [h]
    calc
      d (v (rimPoint (R z))) = b (R z) := edge (R z)
      _ = j x.val := by change j (R.symm (R z)).val = j x.val; rw [R.symm_apply_apply]

/-- A finite simplicial spanning disk admits the original boundary marking pointwise.
The whole interior maps to the complement of the polygon in the disk. -/
theorem triangulated_disk_with_boundary {P : PLKnot} {W : Set R3} (d : TriangulatedDiskIn P W)
    {A : Set ℂ} (compact : IsCompact A) (convex : Convex ℝ A) (full : (interior A).Nonempty)
    {j : ℂ → R3} (cj : ContinuousOn j (frontier A)) (ij : InjOn j (frontier A))
    (boundary : j '' frontier A = P.image) :
    ∃ T E : SimplicialComplex ℝ R3, T.faces.Finite ∧ E ≤ T ∧
      (∀ s ∈ E.faces, s.card ≤ 2) ∧ E.space = P.image ∧ T.space ⊆ W ∧
      ∃ f : A ≃ₜ T.space, (∀ x : A, x.val ∈ frontier A → (f x).val = j x.val) ∧
        ∀ x : A, x.val ∈ interior A ↔ (f x).val ∉ P.image := by
  obtain ⟨T,E,finite,sub,edges,carrier,inside,emb,continuous,inj,maps,rim⟩ := d
  obtain ⟨u,inter,edge⟩ := prescribe_convex_disk_boundary compact convex full continuous inj
    cj ij (boundary.trans rim.symm)
  let e := ((continuous.isClosedEmbedding inj).isEmbedding.toHomeomorph).trans (Homeomorph.setCongr maps)
  refine ⟨T,E,finite,sub,edges,carrier,inside,u.trans e,edge,fun x => ?_⟩
  rw [inter,← rim]
  change ‖(u x).val‖ < 1 ↔ emb (u x) ∉ emb '' {z | ‖z.val‖ = 1}
  rw [inj.mem_set_image]
  exact lt_iff_le_and_ne.trans ⟨fun h => h.2, fun h =>
    ⟨by simpa only [mem_closedBall,dist_zero_right] using (u x).property,h⟩⟩

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
