-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TerminalModel/DiskTriangles.lean.
-- Adapted from o150/x0392 at 715ed45, TerminalModel/DiskTriangles.lean.
-- Adapted from this LOT tree, o022/x0272 f0d0cb5, Submission/Obl/Piccirillo__finitePLHomeomorphOfCompactPolygonPair/DiskTriangles.lean.
-- Adapted from same-tree o014, x0025/x0405 at 04837b3, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/DiskTriangles.lean.
import Submission.Obl.Piccirillo__collarTriangulatedRegion.OpenDisk

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskTriangles

open Set Function Geometry LeanEval.KnotTheory Metric
open Piccirillo__collarTriangulatedRegion (ModelPlane)
open scoped Topology

private theorem open_range_three {U : Set R3} (op : IsOpen U) (f : U → R3)
    (cf : Continuous f) (fi : Injective f) : IsOpen (range f) := by
  classical
  let g (x : R3) := if hx : x ∈ U then f ⟨x,hx⟩ else 0
  have agree (x : U) : g x = f x := dite_eq_left x.property
  have cg : ContinuousOn g U := continuousOn_iff_continuous_domRestrict.mpr
    (cf.congr fun x => (agree x).symm)
  have gi : InjOn g U := by
    intro x hx y hy he
    exact congrArg Subtype.val (fi ((agree ⟨x,hx⟩).symm.trans (he.trans (agree ⟨y,hy⟩))))
  have im : g '' U = range f := by
    ext y
    exact ⟨fun ⟨x,hx,he⟩ => ⟨⟨x,hx⟩,(agree ⟨x,hx⟩).symm.trans he⟩,
      fun ⟨x,he⟩ => ⟨x,x.2,(agree x).trans he⟩⟩
  rw [← im]
  exact Piccirillo__productTubeOfEdgeCircle.TubeModel.open_image op cg gi

theorem empty_of_dimension_drop {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : (F × ℝ) ≃L[ℝ] E)
    (openImage : ∀ {U : Set E}, IsOpen U → ∀ g : U → E, Continuous g → Injective g → IsOpen (range g))
    {U : Set E} (op : IsOpen U) (f : U → F) (cf : Continuous f) (fi : Injective f) : U = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  intro hn
  let g (x : U) := e (f x, (0:ℝ))
  have cg : Continuous g := e.continuous.comp (cf.prodMk continuous_const)
  have gi : Injective g := fun _ _ he => fi (congrArg Prod.fst (e.injective he))
  have nh : (range g).Nonempty := ⟨_,mem_range_self (⟨_,hn.choose_spec⟩ : U)⟩
  let L := ((ContinuousLinearMap.snd ℝ F ℝ).comp e.symm.toContinuousLinearMap).toLinearMap.toAffineMap
  have equal : L = AffineMap.const ℝ E 0 := by
    apply AffineMap.ext_on ((openImage op g cg gi).affineSpan_eq_top nh)
    rintro _ ⟨x,rfl⟩
    change (e.symm (e (f x,0))).2 = 0
    simp
  have v := congrArg (fun l : E →ᵃ[ℝ] ℝ => l (e (0,1))) equal
  change (e.symm (e ((0:F),1))).2 = 0 at v
  simp at v

theorem empty_interior_of_plane_embedding {D : Set R3} (p : D → ModelPlane)
    (cp : Continuous p) (ip : Injective p) : interior D = ∅ := by
  let e := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := ModelPlane × ℝ) (F := R3)
    (by simp [ModelPlane,Module.finrank_prod,R3])
  let j : interior D → D := inclusion interior_subset
  exact empty_of_dimension_drop e open_range_three isOpen_interior (p ∘ j)
    (cp.comp (continuous_inclusion _)) (ip.comp (inclusion_injective _))

private theorem dist_injective_segment (a b : R3) : InjOn (dist a) (segment ℝ a b) := by
  by_cases same : a = b
  · subst b
    simp
  rw [segment_eq_image_lineMap]
  rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩ eq
  rw [dist_left_lineMap,dist_left_lineMap,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hs.1,abs_of_nonneg ht.1] at eq
  exact congrArg _ (mul_right_cancel₀ (dist_ne_zero.mpr same) eq)

private theorem empty_open_in_segment {U : Set ModelPlane} (op : IsOpen U) (f : U → R3)
    (cf : Continuous f) (fi : Injective f) (a b : R3) (inside : ∀ x, f x ∈ segment ℝ a b) : U = ∅ := by
  let e := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := ℝ × ℝ) (F := ModelPlane)
    (by simp [ModelPlane,Module.finrank_prod])
  exact empty_of_dimension_drop e (fun h g c i => Piccirillo__collarTriangulatedRegion.open_range_disk h g c i)
    op (dist a ∘ f) (continuous_const.dist cf)
    (fun x y eq => fi (dist_injective_segment a b (inside x) (inside y) eq))

private theorem hull_low_in_segment (s : Finset R3) (hs : s.card ≤ 2) :
    ∃ a b : R3, convexHull ℝ (s : Set R3) ⊆ segment ℝ a b := by
  rcases Nat.eq_zero_or_pos s.card with h|h
  · obtain rfl := Finset.card_eq_zero.mp h
    exact ⟨0,0,by simp⟩
  by_cases one : s.card = 1
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp one
    exact ⟨a,a,by simp⟩
  · obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp (by omega : s.card = 2)
    exact ⟨a,b,by simp [convexHull_pair]⟩

/-- A finite complex whose space is a topological planar disk is the union
of its triangular faces, even at boundary points. The planar parameter set
may be any compact closure of its interior. -/
theorem triangle_cover (K : SimplicialComplex ℝ R3) (fin : K.faces.Finite)
    {C : Set ModelPlane} (compact : IsCompact C) (regular : closure (interior C) = C)
    (f : ModelPlane → R3) (cf : ContinuousOn f C) (fi : InjOn f C) (onto : f '' C = K.space) :
    ∀ x ∈ K.space, ∃ s ∈ K.faces, s.card = 3 ∧ x ∈ convexHull ℝ (s : Set R3) := by
  classical
  let _ := isCompact_iff_compactSpace.mp compact
  let e := ((continuousOn_iff_continuous_domRestrict.mp cf).isClosedEmbedding (injOn_iff_injective.mp fi)).isEmbedding.toHomeomorph
  have re : range (C.domRestrict f) = K.space := (range_domRestrict ..).trans onto
  let p := (e.trans (Homeomorph.setCongr re)).symm
  have emptyInt := empty_interior_of_plane_embedding (Subtype.val ∘ p) (continuous_subtype_val.comp p.continuous)
    (Subtype.val_injective.comp p.injective)
  have dim {s : Finset R3} (hs : s ∈ K.faces) : s.card ≤ 3 := by
    have hi := K.indep hs
    have h4 : s.card ≤ 4 := by simpa [R3] using
      hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    by_contra! hn
    have card : Fintype.card s = Module.finrank ℝ R3 + 1 := by simp [R3]; omega
    have span := hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr card
    rw [Subtype.range_coe] at span
    exact (interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr span).not_subset_empty
      ((interior_mono (K.convexHull_subset_space hs)).trans_eq emptyInt)
  let tris : Set (Finset R3) := {s ∈ K.faces | s.card = 3}
  let body := ⋃ s ∈ tris, convexHull ℝ (s : Set R3)
  have closedBody : IsClosed body := (fin.subset (fun _ (h : _ ∈ tris) => h.1)).isClosed_biUnion
    (fun s _ => (s.finite_toSet.isCompact_convexHull ℝ).isClosed)
  let low : Set (Finset R3) := {s ∈ K.faces | s.card ≤ 2}
  let _ := (fin.subset (fun _ (h : _ ∈ low) => h.1)).to_subtype
  let B (s : low) := C ∩ f ⁻¹' convexHull ℝ (s.val : Set R3)
  have closedB (s : low) : IsClosed (B s) :=
    cf.preimage_isClosed_of_isClosed compact.isClosed (s.val.finite_toSet.isCompact_convexHull ℝ).isClosed
  have small (s : low) : IsNowhereDense (B s) := by
    apply (closedB s).isNowhereDense_iff.mpr
    obtain ⟨a,b,inside⟩ := hull_low_in_segment s.val s.property.2
    let j : interior (B s) → ModelPlane := Subtype.val
    have inC (x : interior (B s)) : j x ∈ C := (interior_subset x.property).1
    exact empty_open_in_segment isOpen_interior (f ∘ j) (cf.comp_continuous continuous_subtype_val inC)
      (fun x y h => Subtype.ext (fi (inC x) (inC y) h)) a b (fun x => inside (interior_subset x.2).2)
  have nd : IsNowhereDense (⋃ s, B s) := IsNowhereDense.iUnion small
  have closedMark : IsClosed (C ∩ f ⁻¹' body) := cf.preimage_isClosed_of_isClosed compact.isClosed closedBody
  let W := interior C \ (C ∩ f ⁻¹' body)
  have contained : W ⊆ ⋃ s, B s := by
    intro x hx
    have hxC := interior_subset hx.1
    have hm : f x ∈ K.space := onto ▸ mem_image_of_mem f hxC
    obtain ⟨s,hs,inside⟩ := SimplicialComplex.mem_space_iff.mp hm
    have hn : s.card ≠ 3 := fun eq => hx.2 ⟨hxC,mem_iUnion₂.mpr ⟨s,⟨hs,eq⟩,inside⟩⟩
    exact mem_iUnion.mpr ⟨⟨s,hs,by have := dim hs; omega⟩,hxC,inside⟩
  have Wempty : W = ∅ := by
    have oW : IsOpen W := isOpen_interior.sdiff closedMark
    apply eq_empty_of_subset_empty
    rw [← oW.interior_eq]
    exact (interior_mono contained).trans_eq (isClosed_iUnion_of_finite closedB |>.isNowhereDense_iff.mp nd)
  have sub : interior C ⊆ C ∩ f ⁻¹' body := sdiff_eq_empty.mp Wempty
  have all := closedMark.closure_subset_iff.mpr sub
  rw [regular] at all
  intro x hx
  obtain ⟨y,hy,rfl⟩ := onto.symm ▸ hx
  obtain ⟨s,hs,hy'⟩ := mem_iUnion₂.mp (all hy).2
  exact ⟨s,hs.1,hs.2,hy'⟩

/-- List the nondegenerate triangles of a spatial disk together with the
face-to-face intersection law for their actual spatial vertices. -/
theorem triangle_family (K : SimplicialComplex ℝ R3) (fin : K.faces.Finite)
    {C : Set ModelPlane} (compact : IsCompact C) (regular : closure (interior C) = C)
    (f : ModelPlane → R3) (cf : ContinuousOn f C) (fi : InjOn f C) (onto : f '' C = K.space) :
    ∃ T : Finset (Fin 3 → R3), (∀ t ∈ T, AffineIndependent ℝ t) ∧
      (∀ t ∈ T, ∀ u ∈ T, convexHull ℝ (range t) ∩ convexHull ℝ (range u) =
        convexHull ℝ (range t ∩ range u)) ∧ K.space = ⋃ t ∈ T, convexHull ℝ (range t) := by
  classical
  let I : Set (Finset R3) := {s ∈ K.faces | s.card = 3}
  let _ := (fin.subset (fun _ (h : _ ∈ I) => h.1)).fintype
  let v (s : I) : Fin 3 → R3 := Subtype.val ∘ (Finset.equivFinOfCardEq s.property.2).symm
  have hv (s : I) : range (v s) = (s.val : Set R3) := (EquivLike.range_comp _ _).trans Subtype.range_coe
  refine ⟨Finset.univ.image v,?_,?_,Subset.antisymm ?_ ?_⟩
  · intro t ht
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp ht
    exact (affineIndependent_equiv _).mpr (K.indep s.property.1)
  · intro t ht u hu
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hu
    simpa only [hv] using K.convexHull_inter_convexHull s.property.1 q.property.1
  · intro x hx
    obtain ⟨s,hs,card,atFace⟩ := triangle_cover K fin compact regular f cf fi onto x hx
    let i : I := ⟨s,hs,card⟩
    exact mem_iUnion₂.mpr ⟨v i,Finset.mem_image_of_mem v (Finset.mem_univ i),(hv i).symm ▸ atFace⟩
  · refine iUnion₂_subset fun t ht => ?_
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp ht
    rw [hv]
    exact K.convexHull_subset_space s.property.1

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskTriangles
