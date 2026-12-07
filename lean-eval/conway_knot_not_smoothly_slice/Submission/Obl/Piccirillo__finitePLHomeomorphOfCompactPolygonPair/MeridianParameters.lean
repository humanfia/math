import Submission.Lib.PolyhedralPairs
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PrescribedDiskRim

open Set Metric Function LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs (solid)

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

noncomputable section

private def interpolateVertices {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : AffineBasis ι ℝ E) (v : ι → F) : E →ᵃ[ℝ] F :=
  ∑ i, ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (v i)).toAffineMap.comp (a.coord i)

private theorem interpolate_vertex {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : AffineBasis ι ℝ E) (v : ι → F) (j : ι) : interpolateVertices a v (a j) = v j := by
  classical
  simp [interpolateVertices,AffineBasis.coord_apply,ite_smul]

private def sectionVertex (b : AffineBasis (Fin 4) ℝ R3) : Fin 3 → R3 :=
  ![midpoint ℝ (b 0) (b 1),b 2,b 3]

private def sectionWeight (a : AffineBasis (Fin 3) ℝ ℂ) : Fin 4 → ℂ →ᵃ[ℝ] ℝ :=
  ![(1 / 2 : ℝ) • a.coord 0,(1 / 2 : ℝ) • a.coord 0,a.coord 1,a.coord 2]

private theorem section_coordinate (a : AffineBasis (Fin 3) ℝ ℂ) (b : AffineBasis (Fin 4) ℝ R3)
    (i : Fin 4) : (b.coord i).comp (interpolateVertices a (sectionVertex b)) = sectionWeight a i := by
  classical
  apply AffineMap.ext_on a.tot
  rintro _ ⟨j,rfl⟩
  rw [AffineMap.comp_apply,interpolate_vertex]
  fin_cases i <;> fin_cases j <;>
    simp [sectionVertex,sectionWeight,AffineMap.map_midpoint] <;>
    norm_num [midpoint_eq_smul_add]

/-- Affine plane coordinates for the midsection of a tetrahedron.
The frontier in the plane corresponds to the three edges on the boundary of the solid. -/
theorem tetrahedron_meridian_chart (t : Fin 4 → R3) (ind : AffineIndependent ℝ t) :
    ∃ (a : AffineBasis (Fin 3) ℝ ℂ) (m : ℂ →ᵃ[ℝ] R3), Injective m ∧
      m '' convexHull ℝ (range a) = convexHull ℝ ({midpoint ℝ (t 0) (t 1),t 2,t 3} : Set R3) ∧
      ∀ z ∈ convexHull ℝ (range a),
        (m z ∈ interior (solid t) ↔ z ∈ interior (convexHull ℝ (range a))) ∧
        (m z ∈ frontier (solid t) ↔ z ∈ frontier (convexHull ℝ (range a))) := by
  classical
  let b : AffineBasis (Fin 4) ℝ R3 :=
    ⟨t,ind,ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [R3])⟩
  obtain ⟨a⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional
    (ι := Fin 3) (k := ℝ) (P := ℂ) (by simp)
  let m := interpolateVertices a (sectionVertex b)
  have coord (i : Fin 4) (z : ℂ) : b.coord i (m z) = sectionWeight a i z :=
    DFunLike.congr_fun (section_coordinate a b i) z
  have inject : Injective m := by
    intro x y he
    apply a.ext_elem
    intro j
    have h (i : Fin 4) := (coord i x).symm.trans ((congrArg (b.coord i) he).trans (coord i y))
    fin_cases j
    · have h₀ := h 0
      change (1 / 2 : ℝ) * a.coord 0 x = (1 / 2 : ℝ) * a.coord 0 y at h₀
      change a.coord 0 x = a.coord 0 y
      linarith
    · exact h 2
    · exact h 3
  have img : m '' range a = {midpoint ℝ (t 0) (t 1),t 2,t 3} := by
    rw [← range_comp]
    have h : m ∘ a = sectionVertex b := funext (interpolate_vertex a _)
    rw [h]
    change range ![midpoint ℝ (t 0) (t 1),t 2,t 3] = _
    ext x
    simp [Matrix.range_cons,or_comm,or_left_comm,or_assoc]
  have inside (z : ℂ) : m z ∈ interior (solid t) ↔ z ∈ interior (convexHull ℝ (range a)) := by
    change m z ∈ interior (convexHull ℝ (range b)) ↔ _
    rw [b.interior_convexHull,a.interior_convexHull]
    change (∀ i, 0 < b.coord i (m z)) ↔ ∀ j, 0 < a.coord j z
    simp_rw [coord]
    simp [Fin.forall_fin_succ,sectionWeight]
  refine ⟨a,m,inject,(m.image_convexHull _).trans (congrArg (convexHull ℝ) img),fun z hz => ⟨inside z,?_⟩⟩
  have mt : m z ∈ solid t := by
    change m z ∈ convexHull ℝ (range b)
    rw [b.convexHull_eq_nonneg_coord]
    have ha : ∀ j, 0 ≤ a.coord j z := (congrArg (z ∈ ·) a.convexHull_eq_nonneg_coord).mp hz
    change ∀ i, 0 ≤ b.coord i (m z)
    intro i
    rw [coord]
    fin_cases i
    · exact mul_nonneg (by norm_num) (ha 0)
    · exact mul_nonneg (by norm_num) (ha 0)
    · exact ha 1
    · exact ha 2
  have ct := ((finite_range t).isCompact_convexHull ℝ).isClosed
  have ca := ((finite_range a).isCompact_convexHull ℝ).isClosed
  change m z ∈ frontier (convexHull ℝ (range t)) ↔ _
  rw [ct.frontier_eq, ca.frontier_eq]
  change (m z ∈ solid t ∧ m z ∉ interior (solid t)) ↔
    z ∈ convexHull ℝ (range a) ∧ z ∉ interior (convexHull ℝ (range a))
  rw [inside]
  simp [mt,hz]

/-- A geometric spanning disk in the allowed part of the image tetrahedron
admits a parametrization of the original midsection. It agrees with the ambient
map at every rim point and sends all remaining points into the open image solid. -/
theorem meridian_parametrization_of_triangulated_disk (t : Fin 4 → R3)
    (ind : AffineIndependent ℝ t) (h : R3 ≃ₜ R3) (P : PLKnot) (D : Set R3)
    (mid : D = convexHull ℝ ({midpoint ℝ (t 0) (t 1),t 2,t 3} : Set R3))
    (rim : h '' (D ∩ frontier (solid t)) = P.image)
    (disk : TriangulatedDiskIn P (P.image ∪ h '' interior (solid t))) :
    ∃ T E : Geometry.SimplicialComplex ℝ R3, T.faces.Finite ∧ E ≤ T ∧
      (∀ s ∈ E.faces, s.card ≤ 2) ∧ E.space = P.image ∧
      ∃ f : D ≃ₜ T.space,
        (∀ x : D, x.val ∈ frontier (solid t) → (f x).val = h x.val) ∧
        ∀ x : D, x.val ∉ frontier (solid t) → (f x).val ∈ h '' interior (solid t) := by
  obtain ⟨a,m,inj,im,loc⟩ := tetrahedron_meridian_chart t ind
  let A := convexHull ℝ (range a)
  have compact : IsCompact A := (finite_range a).isCompact_convexHull ℝ
  have maps : m '' A = D := im.trans mid.symm
  have rim_map : m '' frontier A = D ∩ frontier (solid t) := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      have ha : z ∈ A := compact.isClosed.frontier_subset hz
      exact ⟨maps ▸ mem_image_of_mem m ha,(loc z ha).2.mpr hz⟩
    · rintro ⟨hy,hr⟩
      obtain ⟨z,hz,rfl⟩ := maps.symm ▸ hy
      exact ⟨z,(loc z hz).2.mp hr,rfl⟩
  let : CompactSpace A := isCompact_iff_compactSpace.mp compact
  let w : A → R3 := m ∘ Subtype.val
  have ri : range w = D := (range_domRestrict m A).trans maps
  let e := ((m.continuous_of_finiteDimensional.comp continuous_subtype_val).isClosedEmbedding
    (inj.comp Subtype.val_injective)).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr ri)
  have inv (x : D) : m (e.symm x).val = x.val := congrArg Subtype.val (e.apply_symm_apply x)
  have ending : (h ∘ m) '' frontier A = P.image :=
    (image_image h m (frontier A)).symm.trans ((congrArg (fun S : Set R3 => h '' S) rim_map).trans rim)
  obtain ⟨T,E,finite,sub,edges,carrier,body,f,edge,inside⟩ := triangulated_disk_with_boundary
    disk compact (convex_convexHull ..) ⟨_,a.centroid_mem_interior_convexHull⟩
    (h.continuous.comp m.continuous_of_finiteDimensional).continuousOn
    (h.injective.comp inj).injOn ending
  refine ⟨T,E,finite,sub,edges,carrier,e.symm.trans f,fun x hx => ?_,fun x hx => ?_⟩
  · have zrim := (loc (e.symm x).val (e.symm x).property).2.mp ((inv x).symm ▸ hx)
    exact (edge (e.symm x) zrim).trans (congrArg h (inv x))
  · have hz : (e.symm x).val ∉ frontier A := fun hfront =>
      hx ((inv x) ▸ (loc _ (e.symm x).property).2.mpr hfront)
    have hi : (e.symm x).val ∈ interior A := by
      by_contra notin
      apply hz
      rw [compact.isClosed.frontier_eq]
      exact ⟨(e.symm x).property,notin⟩
    exact (body (f (e.symm x)).property).resolve_left ((inside (e.symm x)).mp hi)

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
