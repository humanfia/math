import Submission.Lib.PolyhedralPairs

/-! Affine realizations of simplicial vertex maps on finite three-dimensional
complexes, with prescribed subcomplex and boundary values in a tetrahedron. -/

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SimplicialPairs

open Set Geometry LeanEval.KnotTheory Submission.Lib.PolyhedralPairs

theorem finrank_r3 : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin

theorem solid_eq_hull (t : Fin 4 → R3) : solid t = convexHull ℝ (range t) := rfl

/-- In a finite triangulation of a region which is the closure of its interior,
the closed tetrahedra already cover the entire region, including its frontier. -/
theorem cover_by_full_faces (T : SimplicialComplex ℝ R3) (hT : T.faces.Finite)
    (hreg : T.space ⊆ closure (interior T.space)) :
    T.space = ⋃ s ∈ {s ∈ T.faces | s.card = 4}, convexHull ℝ (s : Set R3) := by
  classical
  let small := {s ∈ T.faces | s.card < 4}
  let full := {s ∈ T.faces | s.card = 4}
  let good := ⋂ s : small, (convexHull ℝ (s.val : Set R3))ᶜ
  let U := ⋃ s ∈ full, convexHull ℝ (s : Set R3)
  have : Finite small := (hT.sep _).to_subtype
  have closedHull (s : Finset R3) : IsClosed (convexHull ℝ (s : Set R3)) :=
    (s.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hdense : Dense good := by
    apply dense_iInter_of_isOpen (f := fun s : small => (convexHull ℝ (s.val : Set R3))ᶜ)
      (fun s => (closedHull s.val).isOpen_compl)
    intro s
    apply interior_eq_empty_iff_dense_compl.mp
    apply not_nonempty_iff_eq_empty.mp
    rw [interior_convexHull_nonempty_iff_affineSpan_eq_top]
    have hcard : s.val.card ≤ 3 := Nat.le_of_lt_succ s.property.2
    have hn : ENat.card s.val ≤ Module.finrank ℝ R3 := by
      simpa [ENat.card_eq_coe_fintype_card, finrank_r3] using hcard
    simpa using affineSpan_range_ne_top_of_card_le_finrank ℝ hn ((↑) : s.val → R3)
  have hclosed : IsClosed U := (hT.sep _).isClosed_biUnion (fun s _ => closedHull s)
  have hsub : interior T.space ∩ good ⊆ U := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp (interior_subset hx.1)
    have hmax : s.card ≤ 4 := by
      have hc := (T.indep hs).card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      simpa [finrank_r3] using hc
    have hs4 : s.card = 4 := by
      by_contra h
      exact (mem_iInter.mp hx.2 (⟨s, hs, lt_of_le_of_ne hmax h⟩ : small)) hxs
    exact mem_iUnion₂_of_mem (show s ∈ full from ⟨hs, hs4⟩) hxs
  refine subset_antisymm (hreg.trans (hclosed.closure_subset_iff.mpr ?_)) ?_
  · exact (hdense.open_subset_closure_inter isOpen_interior).trans
      (hclosed.closure_subset_iff.mpr hsub)
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
    exact T.convexHull_subset_space hs.1 hxs

/-- Facewise affine formulas on a triangulated solid give the finite cover by
nondegenerate tetrahedra used to extend a relative PL homeomorphism. -/
theorem affineCoverOn_of_triangulation (T : SimplicialComplex ℝ R3)
    (hT : T.faces.Finite) {D : Set R3} (hD : T.space = D)
    (hreg : D ⊆ closure (interior D)) (f : R3 → R3)
    (hface : ∀ s ∈ T.faces, ∃ A : R3 →ᵃ[ℝ] R3, EqOn f A (convexHull ℝ (s : Set R3))) :
    Submission.Lib.PolyhedralPairs.AffineCoverOn f D := by
  classical
  let full := {s ∈ T.faces | s.card = 4}
  let : Fintype full := (hT.sep _).fintype
  let e (s : full) : Fin 4 ≃ s.val := Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, s.property.2])
  let t (s : full) : Fin 4 → R3 := Subtype.val ∘ e s
  have hr (s : full) : range (t s) = s.val := by
    change range (Subtype.val ∘ e s) = _
    rw [(e s).surjective.range_comp]
    exact Subtype.range_coe
  have hU := (cover_by_full_faces T hT (hD ▸ hreg)).symm.trans hD
  refine ⟨Finset.univ.image t, ?_, ?_⟩
  · rw [← hU]
    ext x
    constructor
    · intro hx
      obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp hx
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hu
      exact mem_iUnion₂_of_mem s.property (by simpa only [solid_eq_hull, hr] using hxu)
    · intro hx
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
      let p : full := ⟨s, hs⟩
      exact mem_iUnion₂_of_mem (Finset.mem_image_of_mem t (Finset.mem_univ p))
        (by simpa only [solid_eq_hull, hr] using hxs)
  · intro u hu
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hu
    refine ⟨(affineIndependent_equiv (e s)).mpr (T.indep s.property.1), ?_⟩
    simpa only [solid_eq_hull, hr] using hface s.val s.property.1

/-- Every solid affine tetrahedron is the closure of its interior. -/
theorem solid_subset_closure_interior (b : AffineBasis (Fin 4) ℝ R3) :
    solid b ⊆ closure (interior (solid b)) := by
  rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior
    ⟨_, b.centroid_mem_interior_convexHull⟩]
  exact subset_closure

/-- The affine interpolation of the vertex assignment v on each face of T. -/
def Realizes {W : Type*} [AddCommGroup W] [Module ℝ W]
    (T : SimplicialComplex ℝ R3) (v f : R3 → W) : Prop :=
  ∀ s ∈ T.faces, ∃ A : R3 →ᵃ[ℝ] W, EqOn A v (s : Set R3) ∧
    EqOn f A (convexHull ℝ (s : Set R3))

theorem interpolate_vertices {W : Type*} [AddCommGroup W] [Module ℝ W] (s : Finset R3)
    (hs : AffineIndependent ℝ ((↑) : s → R3)) (v : R3 → W) :
    ∃ A : R3 →ᵃ[ℝ] W, EqOn A v (s : Set R3) := by
  classical
  obtain ⟨u, hu, hind, hspan⟩ := exists_subset_affineIndependent_affineSpan_eq_top hs
  let b : AffineBasis u ℝ R3 := ⟨Subtype.val, hind, by simpa using hspan⟩
  let : Fintype u := b.setFinite.fintype
  let A (i : u) := (AffineMap.lineMap (0 : W) (v (b i))).comp (b.coord i)
  refine ⟨∑ i, A i, fun x hx => ?_⟩
  let j : u := ⟨x, hu hx⟩
  let ev : (R3 →ᵃ[ℝ] W) →+ W := ⟨⟨(fun L => L (b j)), rfl⟩, fun _ _ => rfl⟩
  change ev (∑ i, A i) = v (b j)
  rw [map_sum, Finset.sum_eq_single j]
  · simp [ev, A, b.coord_apply_eq]
  · intro i _ h
    simp [ev, A, b.coord_apply_ne h]
  · simp

/-- The affine formulas agree on the whole intersection of two geometric faces,
so any assignment of values to the vertices has a realization. -/
theorem exists_supported_realization {W : Type*} [AddCommGroup W] [Module ℝ W]
    (T : SimplicialComplex ℝ R3) (v : R3 → W) :
    ∃ f : R3 → W, Realizes T v f ∧ EqOn f 0 T.spaceᶜ := by
  classical
  choose A hA using fun s : T.faces => interpolate_vertices s.val (T.indep s.property) v
  have covered (x : T.space) : ∃ s : T.faces, x.val ∈ convexHull ℝ (s.val : Set R3) := by
    obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.mp x.property
    exact ⟨⟨s, hs⟩, hx⟩
  choose cell hcell using covered
  let f (x : R3) := if hx : x ∈ T.space then A (cell ⟨x, hx⟩) x else 0
  refine ⟨f, fun s hs => ⟨A ⟨s, hs⟩, hA _, ?_⟩, fun x hx => dite_eq_right hx⟩
  intro x hx
  have hxt := T.convexHull_subset_space hs hx
  rw [show f x = A (cell ⟨x, hxt⟩) x by simp [f, hxt]]
  let c := cell ⟨x, hxt⟩
  have heq : EqOn (A c) (A ⟨s, hs⟩) ((c.val : Set R3) ∩ (s : Set R3)) :=
    fun _ h => ((hA c) h.1).trans ((hA ⟨s, hs⟩) h.2).symm
  exact AffineMap.eqOn_affineSpan heq (convexHull_subset_affineSpan _
    (T.inter_subset_convexHull c.property hs ⟨hcell ⟨x, hxt⟩, hx⟩))

theorem exists_realization {W : Type*} [AddCommGroup W] [Module ℝ W]
    (T : SimplicialComplex ℝ R3) (v : R3 → W) : ∃ f : R3 → W, Realizes T v f := by
  obtain ⟨f, hf, _⟩ := exists_supported_realization T v
  exact ⟨f, hf⟩

theorem Realizes.eqOn_of_vertices {T : SimplicialComplex ℝ R3} {v w f g : R3 → R3}
    (hf : Realizes T v f) (hg : Realizes T w g) (hv : EqOn v w T.vertices) :
    EqOn f g T.space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
  obtain ⟨A, hAv, hAf⟩ := hf s hs
  obtain ⟨B, hBw, hBg⟩ := hg s hs
  have hvertices : (s : Set R3) ⊆ T.vertices := by
    rw [T.vertices_eq]
    exact subset_biUnion_of_mem hs
  have heq : EqOn A B (s : Set R3) := hAv.trans ((hv.mono hvertices).trans hBw.symm)
  exact (hAf hxs).trans ((AffineMap.eqOn_affineSpan heq
    (convexHull_subset_affineSpan _ hxs)).trans (hBg hxs).symm)

theorem Realizes.image_hull {T : SimplicialComplex ℝ R3} {v f : R3 → R3}
    (hf : Realizes T v f) {s : Finset R3} (hs : s ∈ T.faces) :
    f '' convexHull ℝ (s : Set R3) = convexHull ℝ (v '' (s : Set R3)) := by
  obtain ⟨A, hAv, hAf⟩ := hf s hs
  rw [hAf.image_eq, A.image_convexHull, hAv.image_eq]

theorem Realizes.mapsTo {T S : SimplicialComplex ℝ R3} {v f : R3 → R3} (hf : Realizes T v f)
    (hv : ∀ s ∈ T.faces, s.image v ∈ S.faces) : MapsTo f T.space S.space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
  apply S.convexHull_subset_space (hv s hs)
  rw [Finset.coe_image, ← hf.image_hull hs]
  exact mem_image_of_mem _ hxs

theorem Realizes.comp {T S : SimplicialComplex ℝ R3} {v w f g : R3 → R3}
    (hf : Realizes T v f) (hg : Realizes S w g) (hv : ∀ s ∈ T.faces, s.image v ∈ S.faces) :
    Realizes T (w ∘ v) (g ∘ f) := by
  intro s hs
  obtain ⟨A, hAv, hAf⟩ := hf s hs
  obtain ⟨B, hBw, hBg⟩ := hg _ (hv s hs)
  refine ⟨B.comp A, ?_, ?_⟩
  · intro x hx
    change B (A x) = w (v x)
    rw [hAv hx]
    exact hBw (Finset.mem_image_of_mem v hx)
  · intro x hx
    have hy : f x ∈ convexHull ℝ ((s.image v : Finset R3) : Set R3) := by
      rw [Finset.coe_image, ← hf.image_hull hs]
      exact mem_image_of_mem _ hx
    exact (hBg hy).trans (congrArg B (hAf hx))

theorem realizes_id (T : SimplicialComplex ℝ R3) : Realizes T id id :=
  fun _ _ => ⟨AffineMap.id ℝ R3, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Mutually inverse simplicial vertex maps realize a bijection of carriers.
The realization supplies the prescribed affine interpolation on every face. -/
theorem bijection_of_vertex_maps (T S : SimplicialComplex ℝ R3) (v w : R3 → R3)
    (hv : ∀ s ∈ T.faces, s.image v ∈ S.faces) (hw : ∀ s ∈ S.faces, s.image w ∈ T.faces)
    (hwv : EqOn (w ∘ v) id T.vertices) (hvw : EqOn (v ∘ w) id S.vertices) :
    ∃ f : R3 → R3, BijOn f T.space S.space ∧ Realizes T v f := by
  obtain ⟨f, hf⟩ := exists_realization T v
  obtain ⟨g, hg⟩ := exists_realization S w
  have hgf := (hf.comp hg hv).eqOn_of_vertices (realizes_id T) hwv
  have hfg := (hg.comp hf hw).eqOn_of_vertices (realizes_id S) hvw
  exact ⟨f, (show InvOn g f T.space S.space from ⟨hgf, hfg⟩).bijOn (hf.mapsTo hv) (hg.mapsTo hw), hf⟩

theorem Realizes.on_face {W : Type*} [AddCommGroup W] [Module ℝ W]
    {T : SimplicialComplex ℝ R3} {v f : R3 → W} (hf : Realizes T v f)
    {s : Finset R3} (hs : s ∈ T.faces) {A : R3 →ᵃ[ℝ] W} (hv : EqOn v A (s : Set R3)) :
    EqOn f A (convexHull ℝ (s : Set R3)) := by
  obtain ⟨L, hLv, hfL⟩ := hf s hs
  exact hfL.trans ((AffineMap.eqOn_affineSpan (hLv.trans hv)).mono (convexHull_subset_affineSpan _))

theorem Realizes.restrict {T E : SimplicialComplex ℝ R3} {v f : R3 → R3}
    (hf : Realizes T v f) (hE : E ≤ T) : Realizes E v f :=
  fun s hs => hf s (hE hs)

theorem Realizes.affineCoverOn {T : SimplicialComplex ℝ R3} {v f : R3 → R3}
    (hf : Realizes T v f) (hT : T.faces.Finite) (hreg : T.space ⊆ closure (interior T.space)) :
    Submission.Lib.PolyhedralPairs.AffineCoverOn f T.space :=
  affineCoverOn_of_triangulation T hT rfl hreg f fun s hs => by
    obtain ⟨A, _, hA⟩ := hf s hs
    exact ⟨A, hA⟩

/-- A supporting hyperplane cuts the convex hull of a finite vertex set in the
convex hull of the vertices lying in that hyperplane. -/
theorem mem_hull_zero_face (s : Finset R3) (L : R3 →ᵃ[ℝ] ℝ)
    (hpos : ∀ y ∈ s, 0 ≤ L y) {x : R3} (hx : x ∈ convexHull ℝ (s : Set R3)) (hzero : L x = 0) :
    x ∈ convexHull ℝ ((s.filter (fun y => L y = 0) : Finset R3) : Set R3) := by
  classical
  obtain ⟨w, hw, hsum, hcomb⟩ := Finset.mem_convexHull'.mp hx
  have hweighted := s.map_affineCombination id w hsum L
  simp only [Finset.affineCombination_eq_linear_combination _ _ _ hsum, id_eq,
    Function.comp_apply, smul_eq_mul, hcomb, hzero] at hweighted
  have hsupport {y : R3} (hy : y ∈ s) (hwy : w y ≠ 0) : L y = 0 :=
    (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun z hz => mul_nonneg (hw z hz) (hpos z hz))).mp hweighted.symm y hy)).resolve_left hwy
  refine Finset.mem_convexHull'.mpr ⟨w, fun y hy => hw y (Finset.mem_filter.mp hy).1, ?_, ?_⟩
  · rw [Finset.sum_filter_of_ne fun _ hy => hsupport hy]
    exact hsum
  · rw [Finset.sum_filter_of_ne fun y hy hn => hsupport hy (by rintro he; simp [he] at hn)]
    exact hcomb

/-- Every point of the boundary of a triangulated solid tetrahedron belongs to
a face whose vertices all lie on that boundary. -/
theorem exists_boundary_face (b : AffineBasis (Fin 4) ℝ R3) (T : SimplicialComplex ℝ R3)
    (hT : T.space = solid b) {x : R3} (hx : x ∈ frontier (solid b)) :
    ∃ s ∈ T.faces, (s : Set R3) ⊆ frontier (solid b) ∧ x ∈ convexHull ℝ (s : Set R3) := by
  classical
  have closed : IsClosed (solid b) := ((finite_range _).isCompact_convexHull ℝ).isClosed
  have hxs := closed.frontier_subset hx
  have hcoord {y : R3} (hy : y ∈ solid b) (i : Fin 4) : 0 ≤ b.coord i y := by
    change y ∈ convexHull ℝ (range b) at hy
    rw [b.convexHull_eq_nonneg_coord] at hy
    exact hy i
  have hnon : ¬ ∀ i, 0 < b.coord i x := by
    simpa only [solid_eq_hull, b.interior_convexHull, mem_ofPred_eq] using hx.2
  obtain ⟨i, hi⟩ := not_forall.mp hnon
  have hzi : b.coord i x = 0 := (not_lt.mp hi).antisymm (hcoord hxs i)
  obtain ⟨s, hs, hxc⟩ := SimplicialComplex.mem_space_iff.mp (hT ▸ hxs)
  let z := s.filter (fun y => b.coord i y = 0)
  have hxz : x ∈ convexHull ℝ (z : Set R3) := mem_hull_zero_face s _ (fun y hy =>
    hcoord (hT ▸ T.subset_space hs hy) i) hxc hzi
  refine ⟨z, T.down_closed hs (Finset.filter_subset ..) (convexHull_nonempty_iff.mp ⟨x, hxz⟩), ?_, hxz⟩
  intro y hy
  obtain ⟨hys, hyi⟩ := Finset.mem_filter.mp hy
  refine ⟨subset_closure (hT ▸ T.subset_space hs hys), ?_⟩
  intro hyint
  have hypos : ∀ j, 0 < b.coord j y := by
    simpa only [solid_eq_hull, b.interior_convexHull, mem_ofPred_eq] using hyint
  exact (hypos i).ne' hyi

/-- Fixing every boundary vertex fixes the whole frontier under simplicial
interpolation. No matching of the interior vertices is needed for this step. -/
theorem Realizes.fixes_frontier {T : SimplicialComplex ℝ R3} {v f : R3 → R3}
    (hf : Realizes T v f) (b : AffineBasis (Fin 4) ℝ R3) (hT : T.space = solid b)
    (hv : EqOn v id (T.vertices ∩ frontier (solid b))) : EqOn f id (frontier (solid b)) := by
  intro x hx
  obtain ⟨s, hs, hsub, hxs⟩ := exists_boundary_face b T hT hx
  apply hf.on_face hs (A := AffineMap.id ℝ R3) _ hxs
  intro y hy
  apply hv
  exact ⟨T.down_closed hs (Finset.singleton_subset_iff.mpr hy) (Finset.singleton_nonempty _), hsub hy⟩

/-- A simplicial isomorphism of two triangulations of a solid tetrahedron extends
the given affine formulas on a subcomplex whenever it has their vertex values.
It suffices to check the boundary condition on boundary vertices. -/
theorem relative_extension_of_vertex_maps (b : AffineBasis (Fin 4) ℝ R3)
    (T S N : SimplicialComplex ℝ R3) (hT : T.faces.Finite) (hTD : T.space = solid b)
    (hSD : S.space = solid b) (hN : N ≤ T) (v w k : R3 → R3)
    (hv : ∀ s ∈ T.faces, s.image v ∈ S.faces) (hw : ∀ s ∈ S.faces, s.image w ∈ T.faces)
    (hwv : EqOn (w ∘ v) id T.vertices) (hvw : EqOn (v ∘ w) id S.vertices)
    (hfix : EqOn v id (T.vertices ∩ frontier (solid b))) (hk : Realizes N v k) :
    ∃ f : R3 → R3, BijOn f (solid b) (solid b) ∧ EqOn f id (frontier (solid b)) ∧
      EqOn f k N.space ∧ AffineCoverOn f (solid b) := by
  obtain ⟨f, hbij, hf⟩ := bijection_of_vertex_maps T S v w hv hw hwv hvw
  refine ⟨f, by simpa only [hTD, hSD] using hbij, hf.fixes_frontier b hTD hfix,
    (hf.restrict hN).eqOn_of_vertices hk (fun _ _ => rfl), ?_⟩
  rw [← hTD]
  exact hf.affineCoverOn hT (hTD ▸ solid_subset_closure_interior b)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SimplicialPairs
