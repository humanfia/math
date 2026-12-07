import Submission.Obl.Piccirillo__axialMarkingOfPiercedTriangle.Clearance
import Submission.Obl.Piccirillo__axialMarkingOfPiercedTriangle.Frame
import Submission.Lib.RelativePolygonRounding

namespace Submission.Obl.Piccirillo__axialMarkingOfPiercedTriangle

open Set Function Filter Metric LeanEval.KnotTheory
open Submission.Lib.KirbyBands Submission.Lib.MarkedHandles Submission.Lib.KirbyMeridians
open scoped ContDiff Topology

noncomputable section

/-- Jointly round the attaching polygons in the complement of a neighborhood of
the entire flat meridian disk, including a straight neighborhood of its piercing. -/
theorem smooth_link_at_disk {r b g : Loop} (hd : Diagram.Valid ⟨r,b,g⟩)
    (m : MeridianDisk r b g) (clearance : ∀ x ∈ b ++ g, realPoint x ∉ convexHull ℝ (loopImage r)) :
    ∃ (J K : Knot) (H : TopAmbientIsotopy) (U : Set R3), IsOpen U ∧
      convexHull ℝ ({m.a,m.b,m.c} : Set R3) ⊆ U ∧ (∀ t, EqOn (H.H t) id U) ∧
      H.H 1 '' loopImage b = range J.curve ∧ H.H 1 '' loopImage g = range K.curve := by
  classical
  let P : PLKnot := ⟨b.map realPoint,by simpa using hd.2.1.1⟩
  let Q : PLKnot := ⟨g.map realPoint,by simpa using hd.2.2.1.1⟩
  have ep : loopImage b = P.image := loopImage_eq rfl
  have eq : loopImage g = Q.image := loopImage_eq rfl
  let S := (b ++ g).toFinset.image realPoint
  let D := convexHull ℝ ({m.a,m.b,m.c} : Set R3)
  have cl : IsCompact D := (toFinite _).isCompact_convexHull ℝ
  have dis : D ⊆ (S : Set R3)ᶜ := by
    intro x hx hS
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hS
    apply clearance y (List.mem_toFinset.mp hy)
    rwa [m.red,triangle_rim_hull]
  obtain ⟨O,ho,hs,hoS⟩ := exists_compact_between cl S.finite_toSet.isClosed.isOpen_compl dis
  have clear {x : R3} (hx : x ∈ (b ++ g).map realPoint) : x ∉ O := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact fun mem => hoS mem (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hy))
  obtain ⟨J,K,H,hJ,hK,hfix⟩ := Lib.RelativePolygonRounding.relative_pair P Q
    ((Lib.KirbyRealization.simple_iff_rationalSimple rfl).mpr hd.2.1)
    ((Lib.KirbyRealization.simple_iff_rationalSimple rfl).mpr hd.2.2.1)
    (by rw [← ep,← eq]; exact disjoint_loopImage hd.2.2.2.2.2) ho.isClosed
    (fun x hx => clear (by rw [List.map_append]; exact List.mem_append_left _ hx))
    (fun x hx => clear (by rw [List.map_append]; exact List.mem_append_right _ hx))
  exact ⟨J,K,H,interior O,isOpen_interior,hs,fun t => (hfix t).mono interior_subset,
    ep ▸ hJ,eq ▸ hK⟩

theorem mem_image_of_fixed (H : TopAmbientIsotopy) {U S : Set R3} (hf : EqOn (H.H 1) id U)
    {x : R3} (hx : x ∈ U) : x ∈ H.H 1 '' S ↔ x ∈ S := by
  have eq : H.H 1 x = x := hf hx
  rw [← eq, (LeftInverse.injective (H.inv_left 1)).mem_set_image, eq]

/-- A neighborhood of the piercing has exactly one straight strand. In normalized
linear coordinates its axis is independent of the edge length and orientation. -/
theorem axis_neighborhood {r b g : Loop} (m : MeridianDisk r b g) (A : R3 ≃L[ℝ] R3)
    {k : ℝ} (hk : k ≠ 0) (hA : A (m.v-m.u) = k • vertical)
    {U : Set R3} (hu : IsOpen U) (hcenter : m.center ∈ U) :
    ∀ᶠ x in 𝓝 (0 : R3), let y := A.symm x + m.center
      y ∈ U ∧ (y ∈ loopImage b ↔ x = (x 2) • vertical) ∧ y ∉ loopImage g := by
  let w := m.v - m.u
  have line := m.center_in_edge
  rw [openSegment_eq_image_lineMap] at line
  obtain ⟨t,ht,eq⟩ := line
  have cen : m.center = t • w + m.u := eq.symm.trans (AffineMap.lineMap_apply_module' ..)
  have centerDisk := (show m.center ∈ convexHull ℝ ({m.a,m.b,m.c} : Set R3) ∩ loopImage b from
    m.disk_inter_killed ▸ mem_singleton m.center).1
  have apart := Set.disjoint_left.mp m.clearance centerDisk
  have co : IsClosed (loopImage g) := by rw [Lib.KirbyIsotopy.loopImage_closure]; exact isClosed_closure
  have yc : Continuous (fun x : R3 => A.symm x + m.center) := A.symm.continuous.add continuous_const
  have near := yc.continuousAt (x := 0) |>.preimage_mem_nhds
    ((hu.inter (m.closed_rest.union co).isOpen_compl).mem_nhds (by simpa using And.intro hcenter apart))
  have ct : Continuous (fun x : R3 => t + x 2/k) :=
    continuous_const.add ((EuclideanSpace.proj 2 (𝕜 := ℝ) (ι := Fin 3)).continuous.div_const k)
  have tm := ct.continuousAt (x := 0) |>.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by simpa using ht))
  filter_upwards [near,tm] with x hxy hxt
  let y := A.symm x + m.center
  have hy : y ∈ U ∧ y ∉ m.rest ∪ loopImage g := hxy
  refine ⟨hy.1,?_,fun h => hy.2 (Or.inr h)⟩
  rw [m.killed_eq]
  constructor
  · rintro (h | h)
    · rw [segment_eq_image_lineMap] at h
      obtain ⟨s,_,he⟩ := h
      have dx : y - m.center = (s-t) • w := by
        change (AffineMap.lineMap m.u m.v) s = y at he
        rw [← he,AffineMap.lineMap_apply_module',cen,sub_smul]
        dsimp [w]
        abel
      have e : x = ((s-t)*k) • vertical := by
        have ee := congrArg A dx
        simpa [y,w,hA,map_smul,smul_smul] using ee
      conv_lhs => rw [e]
      congr 1
      simpa [vertical] using (congrArg (EuclideanSpace.proj 2) e).symm
    · exact (hy.2 (Or.inl h)).elim
  · intro e
    left
    rw [segment_eq_image_lineMap]
    refine ⟨t + x 2/k, ⟨hxt.1.le,hxt.2.le⟩,?_⟩
    have we : (x 2/k) • w = A.symm x := by
      apply A.injective
      rw [map_smul,hA,smul_smul,div_mul_cancel₀ _ hk,A.apply_symm_apply,e.symm]
    rw [AffineMap.lineMap_apply_module',add_smul]
    change _ = A.symm x + m.center
    rw [← we,cen]
    dsimp only [w]
    abel

/-- Affine normalization of the ambient space preserves smooth knot
parametrizations and transforms their precise images. -/
def map_knot (A : R3 ≃L[ℝ] R3) (center : R3) (s : ℝ) (hs : s ≠ 0) (J : Knot) : Knot where
  curve t := s • A (J.curve t - center)
  smooth := (A.contDiff.comp (J.smooth.sub contDiff_const)).const_smul s
  periodic t := by rw [J.periodic]
  injOn := by
    intro a ha b hb he
    apply J.injOn ha hb
    exact sub_left_inj.mp (A.injective ((smul_right_injective _ hs) he))
  immersion := by
    intro t
    have hd := ((J.smooth.differentiable (by decide) t).hasDerivAt.sub_const center)
    have hd' := (A.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ hd).const_smul s
    rw [show deriv (fun t => s • A (J.curve t - center)) t = s • A (deriv J.curve t) from hd'.deriv]
    exact smul_ne_zero hs (A.injective.ne (J.immersion t) |>.trans_eq (map_zero A))

end
end Submission.Obl.Piccirillo__axialMarkingOfPiercedTriangle
