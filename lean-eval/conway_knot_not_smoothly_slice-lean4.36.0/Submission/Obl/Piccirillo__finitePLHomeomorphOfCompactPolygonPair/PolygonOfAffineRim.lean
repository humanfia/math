import Submission.Lib.EdgeCirclePolygon
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.TraceSegments
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MarkedMesh
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianParameters

open Set Function Metric Topology Filter LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs (HasEdgeTriangulation)
open AffineMap

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

noncomputable section

/-- The local affine selectors along a compact rim come from one finite
family on an open neighborhood of the whole rim. -/
theorem compact_rim_formula_neighborhood {S : Set R3} (compact : IsCompact S) {f : R3 → R3}
    (nearby : ∀ x ∈ S, ∃ F : Finset (R3 →ᵃ[ℝ] R3),
      ∀ᶠ y in 𝓝 x, ∃ L ∈ F, f y = L y) :
    ∃ (W : Set R3) (F : Finset (R3 →ᵃ[ℝ] R3)), IsOpen W ∧ S ⊆ W ∧
      ∀ x ∈ W, ∃ L ∈ F, f x = L x := by
  classical
  choose F hF using fun x : S => nearby x x.property
  let U (x : S) := interior {y | ∃ L ∈ F x, f y = L y}
  have cover : S ⊆ ⋃ x : S, U x := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩, mem_interior_iff_mem_nhds.mpr (hF ⟨x,hx⟩)⟩
  obtain ⟨I,hI⟩ := compact.elim_finite_subcover U (fun _ => isOpen_interior) cover
  refine ⟨⋃ a ∈ I, U a,I.biUnion F,isOpen_iUnion (fun _ => isOpen_iUnion fun _ => isOpen_interior),hI,?_⟩
  intro x hx
  obtain ⟨a,ha,hxa⟩ := mem_iUnion₂.mp hx
  obtain ⟨L,hL,e⟩ := interior_subset hxa
  exact ⟨L,Finset.mem_biUnion.mpr ⟨a,ha,hL⟩,e⟩

theorem compact_rim_formulas {S : Set R3} (compact : IsCompact S) {f : R3 → R3}
    (nearby : ∀ x ∈ S, ∃ F : Finset (R3 →ᵃ[ℝ] R3),
      ∀ᶠ y in 𝓝 x, ∃ L ∈ F, f y = L y) :
    ∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ x ∈ S, ∃ L ∈ F, f x = L x := by
  obtain ⟨W,F,_,inc,sel⟩ := compact_rim_formula_neighborhood compact nearby
  exact ⟨F,fun x hx => sel x (inc hx)⟩

/-- A finite affine selection maps one straight segment onto finitely many straight segments. -/
theorem affine_segment_image {a b : R3} {f : R3 → R3} (cf : ContinuousOn f (segment ℝ a b))
    (F : Finset (R3 →ᵃ[ℝ] R3)) (sel : ∀ x ∈ segment ℝ a b, ∃ L ∈ F, f x = L x) :
    ∃ J : Finset (R3 × R3), (⋃ e ∈ J, segment ℝ e.1 e.2) = f '' segment ℝ a b := by
  classical
  obtain ⟨K,parts,side⟩ := segment_pieces (traceCuts F) a b
  have sub (e : R3 × R3) (he : e ∈ K) : segment ℝ e.1 e.2 ⊆ segment ℝ a b := by
    rw [← parts]
    exact fun x hx => mem_iUnion₂.mpr ⟨e,he,hx⟩
  have img (e : R3 × R3) (he : e ∈ K) :
      f '' segment ℝ e.1 e.2 = segment ℝ (f e.1) (f e.2) := by
    obtain ⟨L,hL⟩ := formula_on_uncut_segment (cf.mono (sub e he)) F
      (fun x hx => sel x (sub e he hx)) (side e he)
    rw [hL.image_eq,image_segment ℝ L,hL (left_mem_segment ..),hL (right_mem_segment ..)]
  let ends (e : R3 × R3) := (f e.1,f e.2)
  refine ⟨K.image ends,?_⟩
  rw [← parts,image_iUnion₂]
  ext x
  simp only [mem_iUnion,Finset.mem_image,exists_prop,exists_exists_and_eq_and,ends]
  constructor
  · rintro ⟨e,he,hx⟩
    exact ⟨e,he,(img e he) ▸ hx⟩
  · rintro ⟨e,he,hx⟩
    exact ⟨e,he,(img e he).symm ▸ hx⟩

/-- A topological circle given by a finite spatial segment family is the image of a simple polygon. -/
theorem polygon_of_segment_union (S : Set R3) (K : Finset (R3 × R3))
    (parts : (⋃ e ∈ K, segment ℝ e.1 e.2) = S) (circle : Nonempty (Circle ≃ₜ S)) :
    ∃ P : PLKnot, P.IsSimple ∧ P.image = S := by
  have compact : IsCompact S := parts ▸ K.finite_toSet.isCompact_biUnion
    (fun e _ => by
      rw [← convexHull_pair]
      exact ((finite_singleton _).insert _).isCompact_convexHull ℝ)
  have same : (⋃ e : K, segment ℝ e.val.1 e.val.2) = S := by
    simpa only [iUnion_subtype] using parts
  obtain ⟨b,hb⟩ := exists_enclosing_tetrahedron compact.isBounded
  obtain ⟨T,E,finite,outer,sub,carrier,edges⟩ := segment_triangulation b
    (fun e : K => e.val.1) (fun e : K => e.val.2) (same.symm ▸ hb.trans interior_subset)
  exact Submission.Lib.EdgeCirclePolygon.exists_simple_polygon_of_edgeCircle
    (D := solid b) ⟨T,E,finite,outer,sub,edges,carrier.trans same⟩ circle

private theorem triangle_rim_edges (a : AffineBasis (Fin 3) ℝ ℂ) :
    frontier (convexHull ℝ (range a)) = ⋃ i : Fin 3, ⋃ j : Fin 3, segment ℝ (a i) (a j) := by
  classical
  let A := convexHull ℝ (range a)
  have cs : IsClosed A := ((finite_range a).isCompact_convexHull ℝ).isClosed
  ext x
  change x ∈ frontier A ↔ _
  rw [cs.frontier_eq, Set.mem_sdiff, mem_iUnion₂]
  constructor
  · rintro ⟨hx,hn⟩
    have w (q : Fin 3) : 0 ≤ a.coord q x :=
      (show ∀ i, 0 ≤ a.coord i x from (congrArg (x ∈ ·) a.convexHull_eq_nonneg_coord).mp hx) q
    have neg : ¬ ∀ i, 0 < a.coord i x := by exact fun h => hn ((congrArg (x ∈ ·) a.interior_convexHull).mpr h)
    obtain ⟨k,hk⟩ := not_forall.mp neg
    have zero := le_antisymm (not_lt.mp hk) (w k)
    let i : Fin 3 := k + 1
    let j : Fin 3 := k + 2
    have d : i ≠ j ∧ k ≠ i ∧ k ≠ j :=
      (by decide : ∀ k : Fin 3, k + 1 ≠ k + 2 ∧ k ≠ k + 1 ∧ k ≠ k + 2) k
    have all (l : Fin 3) : l = k ∨ l = i ∨ l = j :=
      (by decide : ∀ k l : Fin 3, l = k ∨ l = k+1 ∨ l = k+2) k l
    have cycle (f : Fin 3 → ℝ) (l : Fin 3) : f l + f (l+1) + f (l+2) = ∑ n, f n := by
      fin_cases l <;> simp [Fin.sum_univ_succ] <;> ring
    have one : a.coord i x + a.coord j x = 1 := by
      have h := (cycle (fun l => a.coord l x) k).trans (a.sum_coord_apply_eq_one x)
      simpa only [zero,zero_add,i,j] using h
    have ht : a.coord j x ∈ Icc (0:ℝ) 1 := ⟨w j,by linarith [w i]⟩
    have value : AffineMap.lineMap (a i) (a j) (a.coord j x) = x := by
      apply a.ext_elem
      intro l
      rw [(a.coord l).apply_lineMap,AffineMap.lineMap_apply_module]
      rcases all l with rfl | rfl | rfl
      · simp [a.coord_apply_ne d.2.1,a.coord_apply_ne d.2.2,zero]
      · rw [a.coord_apply_eq,a.coord_apply_ne d.1]
        simp only [smul_eq_mul,mul_one,mul_zero,add_zero]
        linarith
      · rw [a.coord_apply_ne d.1.symm,a.coord_apply_eq]
        simp
    exact ⟨i,j,value ▸ lineMap_mem_segment ℝ (a i) (a j) ht⟩
  · rintro ⟨i,j,hx⟩
    have ha (k : Fin 3) : a k ∈ A := subset_convexHull ℝ _ ⟨k,rfl⟩
    refine ⟨(convex_convexHull ℝ _).segment_subset (ha i) (ha j) hx,?_⟩
    obtain ⟨k,hki,hkj⟩ := (by decide : ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j) i j
    have hz : a.coord k x ∈ segment ℝ (a.coord k (a i)) (a.coord k (a j)) := by
      rw [← image_segment ℝ (a.coord k)]
      exact mem_image_of_mem _ hx
    have zero : a.coord k x = 0 := by
      simpa only [a.coord_apply_ne hki,a.coord_apply_ne hkj,segment_same,mem_singleton_iff] using hz
    intro hi
    have pos : ∀ l, 0 < a.coord l x := (congrArg (x ∈ ·) a.interior_convexHull).mp hi
    exact (pos k).ne' zero

/-- A local finite affine selection on a polygonal circle sends it to a simple polygon. -/
theorem polygon_of_locally_affine_rim (S : Set R3) (K : Finset (R3 × R3))
    (parts : (⋃ e ∈ K, segment ℝ e.1 e.2) = S) (compact : IsCompact S)
    (circle : Nonempty (Circle ≃ₜ S)) (h : R3 ≃ₜ R3)
    (nearby : ∀ x ∈ S, ∃ F : Finset (R3 →ᵃ[ℝ] R3),
      ∀ᶠ y in 𝓝 x, ∃ L ∈ F, h y = L y) :
    ∃ P : PLKnot, P.IsSimple ∧ P.image = h '' S := by
  classical
  obtain ⟨F,select⟩ := compact_rim_formulas compact nearby
  have piece (e : K) : segment ℝ e.val.1 e.val.2 ⊆ S := fun x hx =>
    parts ▸ mem_iUnion₂.mpr ⟨e.val,e.property,hx⟩
  choose J cover using fun e : K => affine_segment_image h.continuous.continuousOn F
    (fun x hx => select x (piece e hx))
  let union := (Finset.univ : Finset K).biUnion J
  obtain ⟨c⟩ := circle
  apply polygon_of_segment_union _ union _ ⟨c.trans (h.image S)⟩
  have same : (⋃ e : K, segment ℝ e.val.1 e.val.2) = S := by
    simpa only [iUnion_subtype] using parts
  rw [← same,image_iUnion]
  ext x
  simp only [union,Finset.mem_biUnion,Finset.mem_univ,true_and,mem_iUnion,exists_prop]
  constructor
  · rintro ⟨e,⟨i,hi⟩,hx⟩
    exact ⟨i,cover i ▸ mem_iUnion₂.mpr ⟨e,hi,hx⟩⟩
  · rintro ⟨i,hx⟩
    obtain ⟨e,he,hxe⟩ := mem_iUnion₂.mp ((cover i).symm ▸ hx)
    exact ⟨e,⟨i,he⟩,hxe⟩

/-- The rim of the tetrahedral meridian has a simple polygonal image when the
ambient homeomorphism has finitely many affine formulas locally along the rim. -/
theorem meridian_polygon_of_local_formulas (t : Fin 4 → R3) (ind : AffineIndependent ℝ t)
    (D : Set R3) (mid : D = convexHull ℝ ({midpoint ℝ (t 0) (t 1),t 2,t 3} : Set R3))
    (h : R3 ≃ₜ R3) (nearby : ∀ x ∈ D ∩ frontier (solid t), ∃ F : Finset (R3 →ᵃ[ℝ] R3),
      ∀ᶠ y in 𝓝 x, ∃ L ∈ F, h y = L y) :
    ∃ P : PLKnot, P.IsSimple ∧ P.image = h '' (D ∩ frontier (solid t)) := by
  classical
  obtain ⟨a,m,inj,im,loc⟩ := tetrahedron_meridian_chart t ind
  let A := convexHull ℝ (range a)
  have compact : IsCompact A := (finite_range a).isCompact_convexHull ℝ
  have maps : m '' A = D := im.trans mid.symm
  have rim : m '' frontier A = D ∩ frontier (solid t) := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      have ha : z ∈ A := compact.isClosed.frontier_subset hz
      exact ⟨maps ▸ mem_image_of_mem m ha,(loc z ha).2.mpr hz⟩
    · rintro ⟨hy,hr⟩
      obtain ⟨z,hz,rfl⟩ := maps.symm ▸ hy
      exact ⟨z,(loc z hz).2.mp hr,rfl⟩
  let edge (ij : Fin 3 × Fin 3) := (m (a ij.1),m (a ij.2))
  let K := (Finset.univ : Finset (Fin 3 × Fin 3)).image edge
  have parts : (⋃ e ∈ K, segment ℝ e.1 e.2) = D ∩ frontier (solid t) := by
    rw [← rim,show frontier A = _ from triangle_rim_edges a,image_iUnion₂]
    simp_rw [image_segment ℝ m]
    ext x
    simp [K,edge]
  obtain ⟨g,_,_,gf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_convexHull ℝ (range a)) ⟨_,a.centroid_mem_interior_convexHull⟩ compact.isBounded
  let C : frontier A ≃ₜ Circle := (g.image (frontier A)).trans (Homeomorph.setCongr gf)
  have cr : IsCompact (frontier A) := compact.of_isClosed_subset isClosed_frontier compact.isClosed.frontier_subset
  let : CompactSpace (frontier A) := isCompact_iff_compactSpace.mp cr
  let f := (frontier A).domRestrict m
  have cf : Continuous f := m.continuous_of_finiteDimensional.comp continuous_subtype_val
  let R := (cf.isClosedEmbedding (inj.comp Subtype.val_injective)).isEmbedding.toHomeomorph
  have range_f : range f = D ∩ frontier (solid t) := (range_domRestrict m _).trans rim
  have circle := C.symm.trans (R.trans (Homeomorph.setCongr range_f))
  exact polygon_of_locally_affine_rim _ K parts (rim ▸ cr.image m.continuous_of_finiteDimensional)
    ⟨circle⟩ h nearby

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
