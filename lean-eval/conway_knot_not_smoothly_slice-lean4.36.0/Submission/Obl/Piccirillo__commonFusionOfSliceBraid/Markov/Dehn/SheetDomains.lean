import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.RelativeMesh

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Function Topology Geometry LeanEval.KnotTheory
open Lib.PolyhedralRegions Lib.AffineArrangement Lib.LiftedPolyhedra Lib.LiftedPolyhedra.MarkedWeights

private theorem convex_off_marked_face {V : Type*} [Fintype V] [DecidableEq V] (s M : Finset V) :
    Convex ℝ (face s \ face M) := by
  classical
  let l : (V → ℝ) →ₗ[ℝ] ℝ := ∑ i ∈ Mᶜ, LinearMap.proj i
  have eq : face s \ face M = face s ∩ {w | 0 < l w} := by
    ext w
    change (w ∈ face s ∧ w ∉ face M) ↔ w ∈ face s ∧ 0 < l w
    apply and_congr_right
    intro hs
    have val : l w = ∑ i ∈ Mᶜ, w i := by simp [l,LinearMap.sum_apply]
    rw [val]
    have nonneg (i : V) (_ : i ∈ Mᶜ) := hs.1.1 i
    have nn := Finset.sum_nonneg nonneg
    rw [lt_iff_le_and_ne, and_iff_right nn,ne_comm]
    apply not_congr
    constructor
    · exact fun hm => Finset.sum_eq_zero fun i hi => hm.2 i (Finset.mem_compl.mp hi)
    · intro zero
      exact ⟨hs.1,fun i hi => (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp zero i (Finset.mem_compl.mpr hi)⟩
  rw [eq]
  exact (convex_face s).inter (convex_halfSpace_gt l.isLinear 0)

private theorem preconnected_avoids_frontier {X Z : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [TopologicalSpace Z] (f : X → Z) (cf : Continuous f) {K : Set Z} (closed : IsClosed K)
    (miss : ∀ w, f w ∉ frontier K) (x : X) (hit : f x ∈ K) : ∀ w, f w ∈ K := by
  have choices : range f ⊆ interior K ∪ Kᶜ := by
    rintro _ ⟨w,rfl⟩
    by_cases hw : f w ∈ K
    · exact Or.inl (by_contra fun outside => miss w (closed.frontier_eq.symm ▸ ⟨hw,outside⟩))
    · exact Or.inr hw
  rcases (isPreconnected_range cf).subset_or_subset isOpen_interior closed.isOpen_compl
    (Set.disjoint_left.mpr (fun _ h hn => hn (interior_subset h))) choices with a | b
  · exact fun w => interior_subset (a (mem_range_self w))
  · exact False.elim (b (mem_range_self x) hit)

/-- A closed part of a finite sheet complex whose intrinsic frontier is a
finite subfamily of lifted polyhedra is itself a finite union of such sheets.
The domain can occupy either side of each marked boundary component. -/
theorem sheets_of_closed_domain {Y ι κ : Type} [TopologicalSpace Y] [T2Space Y] [Finite ι] [Finite κ]
    {q : Y → R3} (hq : IsLocalHomeomorph q) {Q : Set Y} (B : ι → PolyhedralSheet q)
    (cover : (⋃ i, (B i).image) = Q) (K : Set Q) (closed : IsClosed K)
    (R : κ → PolyhedralSheet q) (rim : (⋃ j, (R j).image) = Subtype.val '' frontier K) :
    ∃ (n : ℕ) (P : Fin n → PolyhedralSheet q), (⋃ j, (P j).image) = Subtype.val '' K := by
  classical
  let I := ι ⊕ κ
  let P : I → PolyhedralSheet q := Sum.elim B R
  let J : Set I := range Sum.inr
  have marked : (⋃ i ∈ J, (P i).image) = Subtype.val '' frontier K := by simpa [J,P] using rim
  have all : (⋃ i, (P i).image) = Q := by
    apply Subset.antisymm
    · apply iUnion_subset
      rintro (i|j)
      · exact (subset_iUnion (fun i => (B i).image) i).trans cover.subset
      · intro y hy
        obtain ⟨z,_,eq⟩ := rim.subset (mem_iUnion.mpr ⟨j,hy⟩)
        exact eq ▸ z.property
    · intro y hy
      obtain ⟨i,hi⟩ := mem_iUnion.mp (cover.symm.subset hy)
      exact mem_iUnion.mpr ⟨Sum.inl i,hi⟩
  obtain ⟨G,fit⟩ := HasCutPlanes.finite_family (fun i => (P i).base) (fun i => (P i).cuts)
  let T := ofForms G
  have cells := fit T (fun _ hx => mem_ofForms hx)
  let F := PolyhedralSheet.triangulate P T cells
  let : Fintype I := Fintype.ofFinite _
  let (i : I) : Fintype (complex T (P i).base).faces := (faces_finite ..).fintype
  let I' := PolyhedralSheet.SimplexIndex P T
  let : Fintype I' := inferInstanceAs (Fintype (Σ i : I, (complex T (P i).base).faces))
  let : Fintype F.vertices := F.finite_vertices.fintype
  have space : F.space = Q := (PolyhedralSheet.triangulate_space P T cells).trans all
  obtain ⟨e,_,form⟩ := F.realization hq.isLocallyInjective
  let E := e.trans (Homeomorph.setCongr space)
  let M := Finset.univ.filter (fun v : F.vertices => v.val ∈ Subtype.val '' frontier K)
  have mark (w : body F.faces) : w.val ∈ face M ↔ E w ∈ frontier K := by
    have h := PolyhedralSheet.induced_subfamily P T cells hq.isLocallyInjective J M (fun v => by simp [M,marked]) e form w
    rw [marked] at h
    exact h.trans (show (E w).val ∈ Subtype.val '' frontier K ↔ E w ∈ frontier K from Subtype.val_injective.mem_set_image)
  let sheet (i : I') : PolyhedralSheet q := {
    base := F.hull i
    compact := (F.simplex i).finite_toSet.isCompact_convexHull ℝ
    cuts := cuts_convexHull _
    sectionMap := F.sheet i
    continuous := F.continuous i
    project := F.section_eq i }
  have wb (i : I') : face (F.lifts i) ⊆ body F.faces := fun _ hw => mem_iUnion₂.mpr ⟨_,F.in_faces.mpr ⟨i,rfl⟩,hw⟩
  have read (i : I') {w} (hw : w ∈ face (F.lifts i)) :
      (E ⟨w,wb i hw⟩).val = F.sheet i (evaluate F.pos w) := form i _ hw
  let K' := Subtype.val '' K
  have includeSheet (i : I') {w : body F.faces} (wi : w.val ∈ face (F.lifts i)) (wk : E w ∈ K)
      (off : E w ∉ frontier K) : (sheet i).image ⊆ K' := by
    let V := face (F.lifts i) \ face M
    let := isPreconnected_iff_preconnectedSpace.mp (convex_off_marked_face (F.lifts i) M).isPreconnected
    let g (v : V) := E ⟨v.val,wb i v.property.1⟩
    have allIn := preconnected_avoids_frontier g (E.continuous.comp (continuous_subtype_val.subtype_mk _)) closed
      (fun v hv => v.property.2 ((mark _).mpr hv)) ⟨w.val,wi,fun wm => off ((mark w).mp wm)⟩ wk
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨v,hv,rfl⟩ := (F.image_weights i).symm.subset hz
    let u : body F.faces := ⟨v,wb i hv⟩
    refine ⟨E u,?_,read i hv⟩
    by_cases vm : v ∈ face M
    · exact closed.frontier_subset ((mark u).mp vm)
    · exact allIn ⟨v,hv,vm⟩
  let L := {i : I' // (sheet i).image ⊆ K'} ⊕ κ
  let H : L → PolyhedralSheet q := Sum.elim (fun i => sheet i.val) R
  have disks : (⋃ j, (H j).image) = K' := by
    apply Subset.antisymm
    · apply iUnion_subset
      rintro (i|j)
      · exact i.property
      · exact ((subset_iUnion (fun a => (R a).image) j).trans rim.subset).trans (image_mono closed.frontier_subset)
    · rintro _ ⟨y,yk,rfl⟩
      by_cases yr : y ∈ frontier K
      · obtain ⟨j,hj⟩ := mem_iUnion.mp (rim.symm.subset (mem_image_of_mem _ yr))
        exact mem_iUnion.mpr ⟨Sum.inr j,hj⟩
      obtain ⟨w,rfl⟩ := E.surjective y
      obtain ⟨s,hs,hw⟩ := mem_iUnion₂.mp w.property
      obtain ⟨i,rfl⟩ := F.in_faces.mp hs
      exact mem_iUnion.mpr ⟨Sum.inl ⟨i,includeSheet i hw yk yr⟩,evaluate F.pos w.val,
        (F.image_weights i).subset (mem_image_of_mem _ hw),(read i hw).symm⟩
  let := Fintype.ofFinite L
  let k := (Fintype.equivFin L).symm
  exact ⟨_,fun j => H (k j),(k.surjective.iUnion_comp (fun j => (H j).image)).trans disks⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
