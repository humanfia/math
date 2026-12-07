-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/LocallyFiniteSubdivisionEdgeEnds.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34EdgeCarriers.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexLink.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PuncturedLink.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34LinkPropagation.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34MouthConnectivity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.SubdivisionEdgeEnds
import Submission.DG.Topology.PiecewiseLinear.DiskBallNeighborhoodImage
import Submission.DG.Topology.PiecewiseLinear.Section34IncidentEdges
import Submission.DG.Topology.PiecewiseLinear.LinkGraphConnectivity
import Submission.DG.Topology.PiecewiseLinear.LocallyFiniteManifoldCofaces
import Submission.DG.Topology.PiecewiseLinear.ManifoldConnectivity
import Submission.DG.Topology.PiecewiseLinear.PLCellBoundaryComplement
import Submission.DG.Topology.PiecewiseLinear.PLCellIntersectionBoundary
import Submission.DG.Topology.PiecewiseLinear.Section34TargetCells

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LocallyFiniteSubdivisionEdgeEnds.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

theorem LocallyFinitePLPieceIn.exists_unique_neighbor_in_segment
    {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] {Y : Set X}
    (T : LocallyFinitePLPieceIn E 3 X Y) {K : Geometry.SimplicialComplex ℝ E}
    (hsub : IsSubdivision T.complex K)
    {a b : E} (hab : a ≠ b) (he : ({a, b} : Finset E) ∈ K.faces)
    (ha : ({a} : Finset E) ∈ T.complex.faces) :
    ∃ c, c ≠ a ∧ ({a, c} : Finset E) ∈ T.complex.faces ∧ c ∈ segment ℝ a b ∧
      ∀ d, d ≠ a → ({a, d} : Finset E) ∈ T.complex.faces → d ∈ segment ℝ a b → d = c := by
  classical
  let L := simplexComplex ({a, b} : Finset E) (K.indep he)
  have hLK : L.faces ⊆ K.faces := fun s hs => K.down_closed he hs.2 hs.1
  have hLs : L.space = segment ℝ a b := by
    rw [simplexComplex_space _ _ (by simp), Finset.coe_pair, convexHull_pair]
  let R := PiecewiseLinear.restrict T.complex L.space
  have hRsub : IsSubdivision R L := hsub.restrict L hLK
  have hRs : R.space = segment ℝ a b := hRsub.space_eq.trans hLs
  have hLc : IsCompact L.space := by
    rw [hLs, ← convexHull_pair]
    exact (Set.toFinite {a, b}).isCompact_convexHull ℝ
  have hLKspace : L.space ⊆ T.complex.space := by
    rw [hsub.space_eq, hLs, ← convexHull_pair, ← Finset.coe_pair]
    exact K.convexHull_subset_space he
  have hRfin : R.faces.Finite := by
    refine (T.finite_faces_inter_of_isCompact hLc hLKspace).subset ?_
    rintro σ ⟨hσ, hσL⟩
    obtain ⟨z, hz⟩ := T.complex.nonempty_of_mem_faces hσ
    exact ⟨hσ, z, subset_convexHull ℝ _ (Finset.mem_coe.mpr hz),
      hσL (subset_convexHull ℝ _ (Finset.mem_coe.mpr hz))⟩
  have : Finite R.faces := hRfin.to_subtype
  have hdim : ∀ s ∈ R.faces, s.card ≤ 2 := fun s hs =>
    hRsub.card_le (fun t ht => (Finset.card_le_card ht.2).trans Finset.card_le_two) hs
  have haR : ({a} : Finset E) ∈ R.faces := by
    refine ⟨ha, ?_⟩
    rw [Finset.coe_singleton, convexHull_singleton, singleton_subset_iff, hLs]
    exact left_mem_segment ℝ a b
  have hray : ∀ t ∈ Ioc (0 : ℝ) 1, a + t • (b - a) ∈ R.space := by
    intro t ht
    rw [hRs]
    exact (convex_segment a b).add_smul_sub_mem (left_mem_segment ℝ a b)
      (right_mem_segment ℝ a b) ⟨ht.1.le, ht.2⟩
  obtain ⟨c, _, hca, hac, -⟩ := exists_pair_mem_faces_of_forall_add_smul_mem_space hdim haR
    (sub_ne_zero.mpr hab.symm) one_pos hray
  have hc : c ∈ segment ℝ a b := hLs ▸ hac.2 (subset_convexHull ℝ _ (by simp))
  have hac' : ({a, c} : Finset E) ∈ T.complex.faces := by
    convert hac.1 using 1
    ext y
    simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨c, hca, hac', hc, fun d hda had hd =>
    eq_of_neighbors_on_segment T.complex hda hca had hac' hd hc⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LocallyFiniteSubdivisionEdgeEnds.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34EdgeCarriers.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}

omit [FiniteDimensional ℝ Ea] in
open Classical in
theorem exists_coarse_edge_of_section34_edge (hsub : IsSubdivision 𝒦'.complex 𝒦.complex)
    (hmap : 𝒦'.map = 𝒦.map) (e : Section34EdgeIndex 𝒦 𝒦') :
    ∃ E ∈ 𝒦.complex.faces, E.card = 2 ∧ Section34Incident e.1 E := by
  let Γ : Set Ea := ⋃ t ∈ {t : Finset Ea | t ∈ 𝒦.complex.faces ∧ t.card ≤ 2},
    convexHull ℝ (t : Set Ea)
  have hΓ (t : Finset Ea) (ht : t ∈ 𝒦.complex.faces) (hc : t.card ≤ 2) :
      convexHull ℝ (t : Set Ea) ⊆ Γ := fun x hx => mem_iUnion₂.mpr ⟨t, ⟨ht, hc⟩, hx⟩
  have hΓspace : (restrict 𝒦.complex Γ).space = Γ := by
    refine Subset.antisymm (restrict_space_subset _ _) ?_
    rintro x hx
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
    exact (restrict 𝒦.complex Γ).convexHull_subset_space ⟨ht.1, hΓ t ht.1 ht.2⟩ hxt
  have heΓ : convexHull ℝ (e.1 : Set Ea) ⊆ Γ := by
    intro x hx
    have hxg := e.2.2.2 ⟨x, hx, rfl⟩
    change 𝒦'.map x ∈ graphSkeletonSpace 𝒦 at hxg
    rw [hmap] at hxg
    obtain ⟨t, ht, y, hyt, hyx⟩ := mem_iUnion₂.mp hxg
    have hxy : y = x := 𝒦.bijOn.injOn (𝒦.complex.convexHull_subset_space ht.1 hyt)
      (hsub.space_eq ▸ 𝒦'.complex.convexHull_subset_space e.2.1 hx) hyx
    exact hxy ▸ hΓ t ht.1 ht.2 hyt
  have hg := hsub.restrict (restrict 𝒦.complex Γ) (restrict_faces_subset _ _)
  rw [hΓspace] at hg
  obtain ⟨E, hE, heE⟩ := hg.exists_face_subset ⟨e.2.1, heΓ⟩
  have hne := 𝒦.complex.nonempty_of_mem_faces hE.1
  obtain ⟨t, ht, hEt⟩ := mem_iUnion₂.mp
    (hE.2 (openSimplex_subset_convexHull E (centroid_mem_openSimplex hne)))
  have hEt' := face_subset_of_mem_openSimplex_of_mem_convexHull 𝒦.complex hE.1 ht.1
    (centroid_mem_openSimplex hne) hEt
  have hle := (𝒦'.complex.indep e.2.1).card_le_card_of_subset_affineSpan
    ((subset_convexHull ℝ _).trans (heE.trans (convexHull_subset_affineSpan _)))
  have hcard := (Finset.card_le_card hEt').trans ht.2
  refine ⟨E, hE.1, ?_, (subset_convexHull ℝ _).trans heE⟩
  rw [e.2.2.1] at hle
  omega

omit [FiniteDimensional ℝ Ea] in
open Classical in
theorem exists_unique_section34_edge_at_coarse_edge
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (w : Section34VertexIndex 𝒦 𝒦') {a : Ea} (hwa : w.1 = {a}) {E : Finset Ea}
    (hE : E ∈ 𝒦.complex.faces) (hcard : E.card = 2) (ha : a ∈ E) :
    ∃ e : Section34EdgeIndex 𝒦 𝒦', w.1 ⊆ e.1 ∧ Section34Incident e.1 E ∧
      ∀ d : Section34EdgeIndex 𝒦 𝒦', w.1 ⊆ d.1 → Section34Incident d.1 E → d = e := by
  have herase : (E.erase a).card = 1 := by rw [Finset.card_erase_of_mem ha, hcard]
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp herase
  have hbE : b ∈ E.erase a := hb.symm ▸ Finset.mem_singleton_self b
  have hab : a ≠ b := (Finset.mem_erase.mp hbE).1.symm
  have hEb : E = {a, b} := by rw [← Finset.insert_erase ha, hb]
  rw [hEb]
  have he : ({a, b} : Finset Ea) ∈ 𝒦.complex.faces := hEb ▸ hE
  obtain ⟨c, hca, hac, hc, huniq⟩ :=
    𝒦'.exists_unique_neighbor_in_segment hsub hab he (hwa ▸ w.2.1)
  have hacE : (({a, c} : Finset Ea) : Set Ea) ⊆
      convexHull ℝ (({a, b} : Finset Ea) : Set Ea) := by
    rw [Finset.coe_pair, Finset.coe_pair, convexHull_pair]
    exact insert_subset_iff.mpr ⟨left_mem_segment ℝ a b, singleton_subset_iff.mpr hc⟩
  let e : Section34EdgeIndex 𝒦 𝒦' :=
    ⟨{a, c}, hac, Finset.card_pair hca.symm, by
      rintro _ ⟨z, hz, rfl⟩
      rw [hmap]
      exact mem_iUnion₂.mpr ⟨{a, b}, ⟨he, Finset.card_le_two⟩,
        z, convexHull_min hacE (convex_convexHull ℝ _) hz, rfl⟩⟩
  refine ⟨e, ?_, hacE, fun d hwd hdE => ?_⟩
  · rw [hwa]
    exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a {c})
  · have had : a ∈ d.1 := hwd (hwa.symm ▸ Finset.mem_singleton_self a)
    have hcard : (d.1.erase a).card = 1 := by rw [Finset.card_erase_of_mem had, d.2.2.1]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
    have hze : z ∈ d.1.erase a := hz.symm ▸ Finset.mem_singleton_self z
    have hza : z ≠ a := (Finset.mem_erase.mp hze).1
    have hdz : d.1 = {a, z} := by rw [← Finset.insert_erase had, hz]
    have hzseg : z ∈ segment ℝ a b := by
      rw [← convexHull_pair, ← Finset.coe_pair]
      exact hdE (Finset.mem_erase.mp hze).2
    have hzc := huniq z hza (hdz ▸ d.2.1) hzseg
    apply Subtype.ext
    change d.1 = {a, c}
    rw [hdz, hzc]

omit [FiniteDimensional ℝ Ea] in
open Classical in
theorem exists_other_section34_face_of_edge_subset
    {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M}
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (s : Section34SimplexIndex 𝒦 3) {E : Finset Ea}
    (hEcard : E.card = 2) (hEs : E ⊆ s.1) :
    ∃ t : Section34SimplexIndex 𝒦 3, t ≠ s ∧ E ⊆ t.1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, htetra⟩ := hcut
  obtain ⟨T, hsT⟩ := htetra s
  have hsT' : s.1 ⊆ T.1 := fun x hx =>
    mem_of_mem_convexHull_of_singleton_mem 𝒦.complex
      (𝒦.complex.down_closed s.2.1 (Finset.singleton_subset_iff.mpr hx)
        (Finset.singleton_nonempty x)) T.2.1 (hsT hx)
  have hnot : ¬ T.1 ⊆ s.1 := by
    intro h
    have := Finset.card_le_card h
    rw [T.2.2, s.2.2] at this
    omega
  obtain ⟨a, haT, has⟩ := Finset.not_subset.mp hnot
  have haE : a ∉ E := fun ha => has (hEs ha)
  let t : Section34SimplexIndex 𝒦 3 :=
    ⟨insert a E, 𝒦.complex.down_closed T.2.1
      (Finset.insert_subset_iff.mpr ⟨haT, hEs.trans hsT'⟩) (Finset.insert_nonempty a E),
      by rw [Finset.card_insert_of_notMem haE, hEcard]⟩
  refine ⟨t, fun hts => has ?_, Finset.subset_insert a E⟩
  have ha : a ∈ t.1 := Finset.mem_insert_self a E
  rwa [hts] at ha

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34EdgeCarriers.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexLink.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}

omit [FiniteDimensional ℝ Ea] in
theorem coarse_edge_subset_of_incident_section34_edge (e : Section34EdgeIndex 𝒦 𝒦')
    {E F : Finset Ea} (hE : E ∈ 𝒦.complex.faces) (hF : F ∈ 𝒦.complex.faces) (hEcard : E.card = 2)
    (heE : Section34Incident e.1 E) (heF : Section34Incident e.1 F) : E ⊆ F := by
  classical
  have hsub : (e.1 : Set Ea) ⊆ affineSpan ℝ ((E ∩ F : Finset Ea) : Set Ea) := by
    intro x hx
    apply convexHull_subset_affineSpan _
    rw [Finset.coe_inter]
    exact 𝒦.complex.inter_subset_convexHull hE hF ⟨heE hx, heF hx⟩
  have hcard := (𝒦'.complex.indep e.2.1).card_le_card_of_subset_affineSpan hsub
  rw [e.2.2.1] at hcard
  have hleft : E ∩ F = E := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by
    rw [hEcard]
    exact hcard)
  exact Finset.inter_eq_left.mp hleft

omit [FiniteDimensional ℝ Ea] in
theorem coarse_edges_eq_of_section34_edge (e : Section34EdgeIndex 𝒦 𝒦')
    {E F : Finset Ea} (hE : E ∈ 𝒦.complex.faces) (hF : F ∈ 𝒦.complex.faces)
    (hEcard : E.card = 2) (hFcard : F.card = 2)
    (heE : Section34Incident e.1 E) (heF : Section34Incident e.1 F) : E = F :=
  Finset.eq_of_subset_of_card_le
    (coarse_edge_subset_of_incident_section34_edge e hE hF hEcard heE heF)
    (by rw [hEcard, hFcard])

omit [FiniteDimensional ℝ Ea] in
theorem exists_coarse_edge_at_section34_subdivision_vertex
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex)
    (hmap : 𝒦'.map = 𝒦.map) (w : Section34VertexIndex 𝒦 𝒦') {v : Ea}
    (hwv : w.1 = {v}) (hv : {v} ∉ 𝒦.complex.faces)
    (e : Section34EdgeIndex 𝒦 𝒦') (hwe : w.1 ⊆ e.1) :
    ∃ E ∈ 𝒦.complex.faces, E.card = 2 ∧ v ∈ openSimplex E ∧
      ∀ d : Section34EdgeIndex 𝒦 𝒦', w.1 ⊆ d.1 → Section34Incident d.1 E := by
  classical
  obtain ⟨E, hE, hEcard, heE⟩ := exists_coarse_edge_of_section34_edge hsub hmap e
  have hvw : v ∈ w.1 := hwv.symm ▸ Finset.mem_singleton_self v
  obtain ⟨σ, hσ, hvσ⟩ := exists_face_mem_openSimplex 𝒦.complex
    (𝒦.complex.convexHull_subset_space hE (heE (hwe hvw)))
  have hσE := face_subset_of_mem_openSimplex_of_mem_convexHull 𝒦.complex hσ hE hvσ (heE (hwe hvw))
  have hσcard : σ.card = 2 := by
    have hle : σ.card ≤ 2 := hEcard ▸ Finset.card_le_card hσE
    have hpos := Finset.card_pos.mpr (𝒦.complex.nonempty_of_mem_faces hσ)
    have hne : σ.card ≠ 1 := by
      intro h1
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      have hva : v = a := by
        have hvc := openSimplex_subset_convexHull σ hvσ
        simpa only [ha, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using hvc
      exact hv (by simpa only [ha, hva] using hσ)
    omega
  refine ⟨σ, hσ, hσcard, hvσ, fun d hwd => ?_⟩
  obtain ⟨D, hD, hDcard, hdD⟩ := exists_coarse_edge_of_section34_edge hsub hmap d
  have hσD := face_subset_of_mem_openSimplex_of_mem_convexHull 𝒦.complex hσ hD hvσ (hdD (hwd hvw))
  have heq : σ = D := Finset.eq_of_subset_of_card_le hσD (by rw [hσcard, hDcard])
  rwa [← heq] at hdD
omit [FiniteDimensional ℝ Ea] in
theorem exists_section34_edge_parametrization_of_vertex_link [DecidableEq Ea]
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (w : Section34VertexIndex 𝒦 𝒦') {v : Ea} (hwv : w.1 = {v})
    (hv : ({v} : Finset Ea) ∈ 𝒦.complex.faces) :
    ∃ f : (SimplicialComplex.geometricLink 𝒦.complex {v}).vertices → Section34EdgeIndex 𝒦 𝒦',
      (∀ x, w.1 ⊆ (f x).1) ∧
      (∀ x, Section34Incident (f x).1 {v, (x : Ea)}) ∧ Function.Injective f ∧
      ∀ e : Section34EdgeIndex 𝒦 𝒦', w.1 ⊆ e.1 → ∃ x, f x = e := by
  classical
  let L := SimplicialComplex.geometricLink 𝒦.complex {v}
  have hneighbor : ∀ x : L.vertices, (x : Ea) ≠ v ∧
      ({v, (x : Ea)} : Finset Ea) ∈ 𝒦.complex.faces := by
    intro x
    obtain ⟨-, hvx, hpair⟩ :=
      (SimplicialComplex.mem_geometricLink_singleton 𝒦.complex v {(x : Ea)}).mp x.2
    exact ⟨fun h => hvx (by simp [h]), by simpa using hpair⟩
  choose f hfw hfE hfuniq using fun x : L.vertices =>
    exists_unique_section34_edge_at_coarse_edge hsub hmap w hwv
      (hneighbor x).2 (Finset.card_pair (hneighbor x).1.symm) (by simp)
  refine ⟨f, hfw, hfE, ?_, ?_⟩
  · intro x y hxy
    have heq := coarse_edges_eq_of_section34_edge (f x) (hneighbor x).2 (hneighbor y).2
      (Finset.card_pair (hneighbor x).1.symm) (Finset.card_pair (hneighbor y).1.symm)
      (hfE x) (by rw [hxy]; exact hfE y)
    have hset : ({v, (x : Ea)} : Set Ea) = {v, (y : Ea)} := by
      simpa only [Finset.coe_pair] using congrArg (fun z : Finset Ea => (z : Set Ea)) heq
    rcases Set.pair_eq_pair_iff.mp hset with ⟨-, hxy⟩ | ⟨hvy, -⟩
    · exact Subtype.ext hxy
    · exact ((hneighbor y).1 hvy.symm).elim
  · intro e hwe
    obtain ⟨E, hE, hEcard, heE⟩ := exists_coarse_edge_of_section34_edge hsub hmap e
    have hvE : v ∈ E := mem_of_mem_convexHull_of_singleton_mem 𝒦.complex hv hE
      (heE (hwe (hwv.symm ▸ Finset.mem_singleton_self v)))
    have hcard : (E.erase v).card = 1 := by rw [Finset.card_erase_of_mem hvE, hEcard]
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    have hAE : a ∈ E.erase v := ha.symm ▸ Finset.mem_singleton_self a
    have hEa : E = {v, a} := by rw [← Finset.insert_erase hvE, ha]
    have haL : ({a} : Finset Ea) ∈ L.faces := by
      apply (SimplicialComplex.mem_geometricLink_singleton 𝒦.complex v {a}).mpr
      refine ⟨by simp, ?_, ?_⟩
      · simpa only [Finset.mem_singleton] using (Finset.mem_erase.mp hAE).1.symm
      · simpa only [hEa] using hE
    exact ⟨⟨a, haL⟩, (hfuniq ⟨a, haL⟩ e hwe (by rwa [← hEa])).symm⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexLink.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PuncturedLink.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M} {α : Type*}

theorem Section34CutFrame.eq_on_other_edges_of_eq_on_faces_avoiding_edge
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (w : Section34VertexIndex 𝒦 𝒦') (e₀ : Section34EdgeIndex 𝒦 𝒦')
    (hwe₀ : w.1 ⊆ e₀.1) (c : Section34EdgeIndex 𝒦 𝒦' → α)
    (hface : ∀ t : Section34SimplexIndex 𝒦 3, ¬ Section34Incident e₀.1 t.1 →
      ∀ e d : Section34EdgeIndex 𝒦 𝒦', w.1 ⊆ e.1 → w.1 ⊆ d.1 →
        Section34Incident e.1 t.1 → Section34Incident d.1 t.1 → c e = c d) :
    ∀ e d : Section34EdgeIndex 𝒦 𝒦', w.1 ⊆ e.1 → w.1 ⊆ d.1 →
      e ≠ e₀ → d ≠ e₀ → c e = c d := by
  classical
  let _ : DecidableEq Ea := fun a b => Classical.propDecidable (a = b)
  obtain ⟨hKm, hsub, hmap, -⟩ := id hcut
  obtain ⟨v, hwv⟩ := Finset.card_eq_one.mp w.2.2.1
  by_cases hv : ({v} : Finset Ea) ∈ 𝒦.complex.faces
  swap
  · obtain ⟨E, hE, hEcard, -, hEd⟩ :=
      exists_coarse_edge_at_section34_subdivision_vertex hsub hmap w hwv hv e₀ hwe₀
    obtain ⟨T, hT, hET, hTcard⟩ := 𝒦.exists_tetrahedron_superset hKm hE
    have hnot : ¬ T ⊆ E := by
      intro h
      have := Finset.card_le_card h
      rw [hTcard, hEcard] at this
      omega
    obtain ⟨a, haT, haE⟩ := Finset.not_subset.mp hnot
    let t : Section34SimplexIndex 𝒦 3 :=
      ⟨insert a E, 𝒦.complex.down_closed hT (Finset.insert_subset_iff.mpr ⟨haT, hET⟩)
        (Finset.insert_nonempty a E), by rw [Finset.card_insert_of_notMem haE, hEcard]⟩
    have hall : ∀ e : Section34EdgeIndex 𝒦 𝒦', w.1 ⊆ e.1 →
        Section34Incident e.1 t.1 := fun e hwe => (hEd e hwe).trans
          (convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert a E)))
    have hwt : Section34Incident w.1 t.1 := (Finset.coe_subset.mpr hwe₀).trans (hall e₀ hwe₀)
    obtain ⟨e₁, e₂, -, -, -, -, -, honly⟩ :=
      exists_section34EdgeIndex_pair_of_incident hsub hmap t w hwt
    intro e d hwe hwd he₀ hd₀
    rcases honly e₀ (hall e₀ hwe₀) hwe₀ with h₀ | h₀
    · have he₂ : e = e₂ := (honly e (hall e hwe) hwe).resolve_left
        (fun he₁ => he₀ (he₁.trans h₀.symm))
      have hd₂ : d = e₂ := (honly d (hall d hwd) hwd).resolve_left
        (fun hd₁ => hd₀ (hd₁.trans h₀.symm))
      exact congrArg c (he₂.trans hd₂.symm)
    · have he₁ : e = e₁ := (honly e (hall e hwe) hwe).resolve_right
        (fun he₂ => he₀ (he₂.trans h₀.symm))
      have hd₁ : d = e₁ := (honly d (hall d hwd) hwd).resolve_right
        (fun hd₂ => hd₀ (hd₂.trans h₀.symm))
      exact congrArg c (he₁.trans hd₁.symm)
  let L := SimplicialComplex.geometricLink 𝒦.complex {v}
  have : Finite L.faces := (𝒦.geometricLink_faces_finite hv).to_subtype
  have hL : IsCombinatorialManifoldWithBoundary 2 L ∧ IsConnected L.space := by
    have hS := hKm v hv
    exact ⟨hS.isCombinatorialManifold.isCombinatorialManifoldWithBoundary, hS.isConnected⟩
  obtain ⟨f, hfw, hfE, -, hsurj⟩ :=
    exists_section34_edge_parametrization_of_vertex_link hsub hmap w hwv hv
  obtain ⟨z, hz⟩ := hsurj e₀ hwe₀
  have hneighbor : ∀ x : L.vertices, (x : Ea) ≠ v ∧
      ({v, (x : Ea)} : Finset Ea) ∈ 𝒦.complex.faces := by
    intro x
    obtain ⟨-, hvx, hpair⟩ :=
      (SimplicialComplex.mem_geometricLink_singleton 𝒦.complex v {(x : Ea)}).mp x.2
    exact ⟨fun h => hvx (by simp [h]), by simpa using hpair⟩
  let G := (SimplicialComplex.edgeGraph L).induce {x : L.vertices | x ≠ z}
  have hG : G.Connected :=
    edgeGraph_connected_delete_vertex_of_isCombinatorialManifoldWithBoundary L hL.1 hL.2
  have hstep : ∀ p q : {x : L.vertices // x ≠ z}, G.Adj p q → c (f p.1) = c (f q.1) := by
    intro p q hpq
    have hadj : (SimplicialComplex.edgeGraph L).Adj p.1 q.1 := hpq
    have hpq' : (p.1 : Ea) ≠ (q.1 : Ea) := fun h => hadj.1 (Subtype.ext h)
    obtain ⟨-, hvpq, htri⟩ :=
      (SimplicialComplex.mem_geometricLink_singleton 𝒦.complex v {(p.1 : Ea), (q.1 : Ea)}).mp hadj.2
    let t : Section34SimplexIndex 𝒦 3 :=
      ⟨insert v {(p.1 : Ea), (q.1 : Ea)}, htri,
        by rw [Finset.card_insert_of_notMem hvpq, Finset.card_pair hpq']⟩
    have hnot : ¬ Section34Incident e₀.1 t.1 := by
      intro he₀t
      have hzt := coarse_edge_subset_of_incident_section34_edge e₀ (hneighbor z).2 htri
        (Finset.card_pair (hneighbor z).1.symm) (by rw [← hz]; exact hfE z) he₀t
      have hzmem := hzt (Finset.mem_insert_of_mem (Finset.mem_singleton_self (z : Ea)))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzmem
      rcases hzmem with hzv | hzp | hzq
      · exact (hneighbor z).1 hzv
      · exact p.2 (Subtype.ext hzp.symm)
      · exact q.2 (Subtype.ext hzq.symm)
    apply hface t hnot (f p.1) (f q.1) (hfw p.1) (hfw q.1)
    · refine (hfE p.1).trans (convexHull_mono ?_)
      rw [Finset.coe_pair]
      exact insert_subset_iff.mpr ⟨by simp [t], singleton_subset_iff.mpr (by simp [t])⟩
    · refine (hfE q.1).trans (convexHull_mono ?_)
      rw [Finset.coe_pair]
      exact insert_subset_iff.mpr ⟨by simp [t], singleton_subset_iff.mpr (by simp [t])⟩
  have hpath : ∀ p q : {x : L.vertices // x ≠ z}, G.Reachable p q → c (f p.1) = c (f q.1) := by
    intro p q ⟨path⟩
    induction path with
    | nil => rfl
    | @cons p r q hpr path ih => exact (hstep p r hpr).trans ih
  intro e d hwe hwd he₀ hd₀
  obtain ⟨p, hp⟩ := hsurj e hwe
  obtain ⟨q, hq⟩ := hsurj d hwd
  have hpz : p ≠ z := fun h => he₀ (hp.symm.trans ((congrArg f h).trans hz))
  have hqz : q ≠ z := fun h => hd₀ (hq.symm.trans ((congrArg f h).trans hz))
  have h := hpath ⟨p, hpz⟩ ⟨q, hqz⟩ (hG.preconnected _ _)
  simpa only [hp, hq] using h

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PuncturedLink.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34LinkPropagation.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M} {α : Type*}

omit [FiniteDimensional ℝ Ea] in
private theorem section34_incident_edges_share_other_face
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (s : Section34SimplexIndex 𝒦 3) (w : Section34VertexIndex 𝒦 𝒦')
    (hws : Section34Incident w.1 s.1) {v : Ea} (hwv : w.1 = {v}) (hv : {v} ∉ 𝒦.complex.faces)
    {e : Section34EdgeIndex 𝒦 𝒦'} (hwe : w.1 ⊆ e.1) :
    ∃ t : Section34SimplexIndex 𝒦 3, t ≠ s ∧
      ∀ d : Section34EdgeIndex 𝒦 𝒦', w.1 ⊆ d.1 → Section34Incident d.1 t.1 := by
  classical
  have hsub := hcut.2.1
  have hmap := hcut.2.2.1
  obtain ⟨E, hE, hEcard, heE⟩ := exists_coarse_edge_of_section34_edge hsub hmap e
  have hvw : v ∈ w.1 := hwv.symm ▸ Finset.mem_singleton_self v
  obtain ⟨σ, hσ, hvσ⟩ := exists_face_mem_openSimplex 𝒦.complex
    (𝒦.complex.convexHull_subset_space hE (heE (hwe hvw)))
  have hσE := face_subset_of_mem_openSimplex_of_mem_convexHull 𝒦.complex hσ hE hvσ (heE (hwe hvw))
  have hσcard : σ.card = 2 := by
    have hle : σ.card ≤ 2 := hEcard ▸ Finset.card_le_card hσE
    have hpos := Finset.card_pos.mpr (𝒦.complex.nonempty_of_mem_faces hσ)
    have hne : σ.card ≠ 1 := by
      intro h1
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      have hva : v = a := by
        have hvc := openSimplex_subset_convexHull σ hvσ
        simpa only [ha, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using hvc
      exact hv (by simpa only [ha, hva] using hσ)
    omega
  have hσs := face_subset_of_mem_openSimplex_of_mem_convexHull 𝒦.complex hσ s.2.1 hvσ (hws hvw)
  obtain ⟨t, hts, hσt⟩ := exists_other_section34_face_of_edge_subset hcut s hσcard hσs
  refine ⟨t, hts, fun d hwd => ?_⟩
  obtain ⟨D, hD, hDcard, hdD⟩ := exists_coarse_edge_of_section34_edge hsub hmap d
  have hσD := face_subset_of_mem_openSimplex_of_mem_convexHull 𝒦.complex hσ hD hvσ (hdD (hwd hvw))
  have heq : σ = D := Finset.eq_of_subset_of_card_le hσD (by rw [hσcard, hDcard])
  rw [← heq] at hdD
  exact hdD.trans (convexHull_mono (Finset.coe_subset.mpr hσt))

theorem Section34CutFrame.eq_on_incident_edges_of_eq_on_other_faces
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (s : Section34SimplexIndex 𝒦 3) (w : Section34VertexIndex 𝒦 𝒦')
    (hws : Section34Incident w.1 s.1) (c : Section34EdgeIndex 𝒦 𝒦' → α)
    (hface : ∀ t : Section34SimplexIndex 𝒦 3, t ≠ s →
      ∀ e d : Section34EdgeIndex 𝒦 𝒦', w.1 ⊆ e.1 → w.1 ⊆ d.1 →
        Section34Incident e.1 t.1 → Section34Incident d.1 t.1 → c e = c d) :
    ∀ e d : Section34EdgeIndex 𝒦 𝒦', w.1 ⊆ e.1 → w.1 ⊆ d.1 → c e = c d := by
  classical
  let _ : DecidableEq Ea := fun a b => Classical.propDecidable (a = b)
  obtain ⟨v, hwv⟩ := Finset.card_eq_one.mp w.2.2.1
  by_cases hv : ({v} : Finset Ea) ∈ 𝒦.complex.faces
  swap
  · intro e d hwe hwd
    obtain ⟨t, hts, ht⟩ :=
      section34_incident_edges_share_other_face hcut s w hws hwv hv hwe
    exact hface t hts e d hwe hwd (ht e hwe) (ht d hwd)
  obtain ⟨hKm, hsub, hmap, -⟩ := id hcut
  let L := SimplicialComplex.geometricLink 𝒦.complex {v}
  have : Finite L.faces := (𝒦.geometricLink_faces_finite hv).to_subtype
  have hL : IsCombinatorialManifoldWithBoundary 2 L ∧ IsConnected L.space := by
    have hS := hKm v hv
    exact ⟨hS.isCombinatorialManifold.isCombinatorialManifoldWithBoundary, hS.isConnected⟩
  have hneighbor : ∀ x : L.vertices, (x : Ea) ≠ v ∧
      ({v, (x : Ea)} : Finset Ea) ∈ 𝒦.complex.faces := by
    intro x
    obtain ⟨-, hvx, hpair⟩ :=
      (SimplicialComplex.mem_geometricLink_singleton 𝒦.complex v {(x : Ea)}).mp x.2
    exact ⟨fun h => hvx (by simp [h]), by simpa using hpair⟩
  choose f hfw hfE hfuniq using fun x : L.vertices =>
    exists_unique_section34_edge_at_coarse_edge hsub hmap w hwv
      (hneighbor x).2 (Finset.card_pair (hneighbor x).1.symm) (by simp)
  have hsurj : ∀ e : Section34EdgeIndex 𝒦 𝒦', w.1 ⊆ e.1 → ∃ x, e = f x := by
    intro e hwe
    obtain ⟨E, hE, hEcard, heE⟩ := exists_coarse_edge_of_section34_edge hsub hmap e
    have hvE : v ∈ E := mem_of_mem_convexHull_of_singleton_mem 𝒦.complex hv hE
      (heE (hwe (hwv.symm ▸ Finset.mem_singleton_self v)))
    have hcard : (E.erase v).card = 1 := by rw [Finset.card_erase_of_mem hvE, hEcard]
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    have hAE : a ∈ E.erase v := ha.symm ▸ Finset.mem_singleton_self a
    have hEa : E = {v, a} := by rw [← Finset.insert_erase hvE, ha]
    have haL : ({a} : Finset Ea) ∈ L.faces := by
      apply (SimplicialComplex.mem_geometricLink_singleton 𝒦.complex v {a}).mpr
      refine ⟨by simp, ?_, ?_⟩
      · simpa only [Finset.mem_singleton] using (Finset.mem_erase.mp hAE).1.symm
      · simpa only [hEa] using hE
    exact ⟨⟨a, haL⟩, hfuniq ⟨a, haL⟩ e hwe (by rwa [← hEa])⟩
  have hvs : v ∈ s.1 := mem_of_mem_convexHull_of_singleton_mem 𝒦.complex hv s.2.1
    (hws (hwv.symm ▸ Finset.mem_singleton_self v))
  have hcard : (s.1.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvs, s.2.2]
  obtain ⟨a, b, hab, hsab⟩ := Finset.card_eq_two.mp hcard
  have habL : ({a, b} : Finset Ea) ∈ L.faces := by
    apply (SimplicialComplex.mem_geometricLink_singleton 𝒦.complex v {a, b}).mpr
    refine ⟨by simp, ?_, ?_⟩
    · rw [← hsab]
      exact Finset.notMem_erase v s.1
    · rw [← hsab, Finset.insert_erase hvs]
      exact s.2.1
  let a' : L.vertices := ⟨a, L.down_closed habL (by simp) (Finset.singleton_nonempty a)⟩
  let b' : L.vertices := ⟨b, L.down_closed habL (by simp) (Finset.singleton_nonempty b)⟩
  have habG : (SimplicialComplex.edgeGraph L).Adj a' b' :=
    ⟨fun h => hab (congrArg Subtype.val h), habL⟩
  let G := (SimplicialComplex.edgeGraph L).deleteEdges {s(a', b')}
  have hG : G.Connected :=
    edgeGraph_connected_delete_edge_of_isCombinatorialManifoldWithBoundary L hL.1 hL.2 habG
  have hstep : ∀ p q : L.vertices, G.Adj p q → c (f p) = c (f q) := by
    intro p q hpq
    rw [SimpleGraph.deleteEdges_adj] at hpq
    have hpq' : (p : Ea) ≠ (q : Ea) := fun h => hpq.1.1 (Subtype.ext h)
    obtain ⟨-, hvpq, htri⟩ :=
      (SimplicialComplex.mem_geometricLink_singleton 𝒦.complex v {(p : Ea), (q : Ea)}).mp hpq.1.2
    let t : Section34SimplexIndex 𝒦 3 :=
      ⟨insert v {(p : Ea), (q : Ea)}, htri,
        by rw [Finset.card_insert_of_notMem hvpq, Finset.card_pair hpq']⟩
    have hts : t ≠ s := by
      intro hts
      have heq := congrArg (fun z : Finset Ea => z.erase v) (congrArg Subtype.val hts)
      change (insert v ({(p : Ea), (q : Ea)} : Finset Ea)).erase v = s.1.erase v at heq
      rw [Finset.erase_insert hvpq, hsab] at heq
      have hset : ({(p : Ea), (q : Ea)} : Set Ea) = {a, b} := by
        simpa only [Finset.coe_pair] using congrArg (fun z : Finset Ea => (z : Set Ea)) heq
      apply hpq.2
      rw [mem_singleton_iff, Sym2.eq_iff]
      rcases Set.pair_eq_pair_iff.mp hset with ⟨hpa, hqb⟩ | ⟨hpb, hqa⟩
      · exact Or.inl ⟨Subtype.ext hpa, Subtype.ext hqb⟩
      · exact Or.inr ⟨Subtype.ext hpb, Subtype.ext hqa⟩
    apply hface t hts (f p) (f q) (hfw p) (hfw q)
    · refine (hfE p).trans (convexHull_mono ?_)
      rw [Finset.coe_pair]
      exact insert_subset_iff.mpr ⟨by simp [t], singleton_subset_iff.mpr (by simp [t])⟩
    · refine (hfE q).trans (convexHull_mono ?_)
      rw [Finset.coe_pair]
      exact insert_subset_iff.mpr ⟨by simp [t], singleton_subset_iff.mpr (by simp [t])⟩
  have hpath : ∀ p q : L.vertices, G.Reachable p q → c (f p) = c (f q) := by
    intro p q ⟨path⟩
    induction path with
    | nil => rfl
    | @cons p r q hpr path ih => exact (hstep p r hpr).trans ih
  intro e d hwe hwd
  obtain ⟨p, rfl⟩ := hsurj e hwe
  obtain ⟨q, rfl⟩ := hsurj d hwd
  exact hpath p q (hG.preconnected p q)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34LinkPropagation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34MouthConnectivity.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {f₁ h : M₁ → M₂}
  {H : Finset Ea → Set M₂} {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}

omit [FiniteDimensional ℝ Ea] in
theorem Section34CutFrame.splitDiskImage_subset_vertexBallBoundary
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : IsPLHomeomorphInto 3 f₁ (section34CutNeighborhood src))
    (w : Section34VertexIndex 𝒦 𝒦') (e : Section34EdgeIndex 𝒦 𝒦') (hwe : w.1 ⊆ e.1) :
    section34SplitDiskImage src f₁ e ⊆ section34VertexBallImage srcBd f₁ w := by
  obtain ⟨a, b, -, heab, heq⟩ := hcut.splitDiskImage_eq_inter hf₁.injOn e
  have hI := hcut.isPLCellOn_splitDiskImage hf₁ e
  rw [heq] at hI ⊢
  rcases eq_or_eq_of_section34VertexIndex_subset e heab hwe with ha | hb
  · rw [ha]
    exact (hcut.isPLCellOn_vertexBallImage hf₁ a).inter_subset_boundary_of_isPLCellOn
      (hcut.isPLCellOn_vertexBallImage hf₁ b) hI
  · rw [hb, inter_comm]
    rw [inter_comm] at hI
    exact (hcut.isPLCellOn_vertexBallImage hf₁ b).inter_subset_boundary_of_isPLCellOn
      (hcut.isPLCellOn_vertexBallImage hf₁ a) hI

omit [FiniteDimensional ℝ Ea] in
theorem Section34FaceBallInvariants.disjoint_splitDiskImage_of_not_incident
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : IsPLHomeomorphInto 3 f₁ (section34CutNeighborhood src))
    (s : Section34SimplexIndex 𝒦 3) (e : Section34EdgeIndex 𝒦 𝒦')
    (he : ¬ Section34Incident e.1 s.1) :
    Disjoint (fbl s) (section34SplitDiskImage src f₁ e) := by
  apply Set.disjoint_left.mpr
  intro x hxP hxE
  obtain ⟨a, b, -, heab, heq⟩ := hcut.splitDiskImage_eq_inter hf₁.injOn e
  have hinc : ∀ w : Section34VertexIndex 𝒦 𝒦',
      x ∈ section34VertexBallImage src f₁ w → Section34Incident w.1 s.1 := by
    intro w hxw
    by_contra hnot
    exact Set.notMem_empty x (hinv.2.2.1 s w hnot ▸ ⟨hxP, hxw⟩)
  apply he
  change (e.1 : Set Ea) ⊆ convexHull ℝ (s.1 : Set Ea)
  rw [heab]
  exact union_subset (hinc a (heq.subset hxE).1) (hinc b (heq.subset hxE).2)

open Classical in
theorem exists_section34_connected_set_containing_split_disks
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : IsPLHomeomorphInto 3 f₁ (section34CutNeighborhood src))
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (s : Section34SimplexIndex 𝒦 3) (w : Section34VertexIndex 𝒦 𝒦')
    (hws : Section34Incident w.1 s.1) {J : Set M₂} (hJP : J ⊆ fblBd s)
    (hJN : J ⊆ frontier (⋃ v, section34VertexBallImage src f₁ v))
    (hJE : ∀ e : Section34EdgeIndex 𝒦 𝒦', Disjoint J (section34SplitDiskImage src f₁ e))
    (hfill : ∀ t : Section34SimplexIndex 𝒦 3, Section34Incident w.1 t.1 →
      Disjoint J (fblBd t) →
      (∀ e : Section34EdgeIndex 𝒦 𝒦', Section34Incident e.1 t.1 →
        Disjoint J (section34SplitDiskImage srcBd f₁ e)) →
      ∃ D : Set M₂, IsPLCellOn 2 D J ∧ D ⊆ section34VertexBallImage srcBd f₁ w ∧
        ∀ e : Section34EdgeIndex 𝒦 𝒦', Section34Incident e.1 t.1 →
          Disjoint D (section34SplitDiskImage src f₁ e)) :
    ∃ Y : Set M₂, IsConnected Y ∧ Y ⊆ section34VertexBallImage srcBd f₁ w \ J ∧
      ∀ e : Section34EdgeIndex 𝒦 𝒦', w.1 ⊆ e.1 →
        section34SplitDiskImage src f₁ e ⊆ Y := by
  have hV := hcut.isPLCellOn_vertexBallImage hf₁ w
  choose p hp using fun e : Section34EdgeIndex 𝒦 𝒦' =>
    (hcut.isPLCellOn_splitDiskImage hf₁ e).nonempty
  let S := section34VertexBallImage srcBd f₁ w \ J
  let c := fun e : Section34EdgeIndex 𝒦 𝒦' => connectedComponentIn S (p e)
  have hES : ∀ e : Section34EdgeIndex 𝒦 𝒦', w.1 ⊆ e.1 →
      section34SplitDiskImage src f₁ e ⊆ S := by
    intro e hwe x hx
    exact ⟨hcut.splitDiskImage_subset_vertexBallBoundary hf₁ w e hwe hx,
      fun hxJ => Set.disjoint_left.mp (hJE e) hxJ hx⟩
  have hface : ∀ t : Section34SimplexIndex 𝒦 3, t ≠ s →
      ∀ e d : Section34EdgeIndex 𝒦 𝒦', w.1 ⊆ e.1 → w.1 ⊆ d.1 →
        Section34Incident e.1 t.1 → Section34Incident d.1 t.1 → c e = c d := by
    intro t hts e d hwe hwd het hdt
    have hJt : Disjoint J (fblBd t) := Set.disjoint_left.mpr fun x hxJ hxt =>
      (hJN hxJ).2 (hinv.2.2.2.1 s t hts.symm
        ⟨(hinv.1 s).boundary_subset (hJP hxJ), (hinv.1 t).boundary_subset hxt⟩)
    obtain ⟨D, hD, hDS, hDE⟩ :=
      hfill t ((Finset.coe_subset.mpr hwe).trans het) hJt (fun e _ =>
        (hJE e).mono_right (hcut.isPLCellOn_splitDiskImage hf₁ e).boundary_subset)
    have hconn := hV.isConnected_boundary_sdiff_of_isPLCellOn hD hDS
    have hsub : section34VertexBallImage srcBd f₁ w \ D ⊆ S :=
      fun x hx => ⟨hx.1, fun hxJ => hx.2 (hD.boundary_subset hxJ)⟩
    have hpe : p e ∈ section34VertexBallImage srcBd f₁ w \ D :=
      ⟨(hES e hwe (hp e)).1, fun hxD => Set.disjoint_left.mp (hDE e het) hxD (hp e)⟩
    have hpd : p d ∈ section34VertexBallImage srcBd f₁ w \ D :=
      ⟨(hES d hwd (hp d)).1, fun hxD => Set.disjoint_left.mp (hDE d hdt) hxD (hp d)⟩
    exact connectedComponentIn_eq (hconn.isPreconnected.subset_connectedComponentIn hpe hsub hpd)
  have hconstant := hcut.eq_on_incident_edges_of_eq_on_other_faces s w hws c hface
  obtain ⟨e₀, _, -, -, -, hwe₀, -⟩ :=
    exists_section34EdgeIndex_pair_of_incident hcut.2.1 hcut.2.2.1 s w hws
  refine ⟨c e₀, ⟨⟨p e₀, mem_connectedComponentIn (hES e₀ hwe₀ (hp e₀))⟩,
    isPreconnected_connectedComponentIn⟩, connectedComponentIn_subset _ _, ?_⟩
  intro e hwe x hx
  have hmem := (hcut.isPLCellOn_splitDiskImage hf₁ e).isConnected.isPreconnected
    |>.subset_connectedComponentIn (hp e) (hES e hwe) hx
  change x ∈ c e at hmem
  change x ∈ c e₀
  rwa [hconstant e e₀ hwe hwe₀] at hmem

open Classical in
theorem exists_section34_connected_set_containing_other_split_disks
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : IsPLHomeomorphInto 3 f₁ (section34CutNeighborhood src))
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (s : Section34SimplexIndex 𝒦 3) (w : Section34VertexIndex 𝒦 𝒦')
    (e₀ : Section34EdgeIndex 𝒦 𝒦') (hwe₀ : w.1 ⊆ e₀.1)
    (he₀s : Section34Incident e₀.1 s.1) {J : Set M₂}
    (hJP : J ⊆ fblBd s ∪ section34SplitDiskImage srcBd f₁ e₀)
    (hJN : J ⊆ frontier (⋃ v, section34VertexBallImage src f₁ v))
    (hJE : ∀ e : Section34EdgeIndex 𝒦 𝒦', e ≠ e₀ →
      Disjoint J (section34SplitDiskImage src f₁ e))
    (hfill : ∀ t : Section34SimplexIndex 𝒦 3, Section34Incident w.1 t.1 →
      Disjoint J (fblBd t) →
      (∀ e : Section34EdgeIndex 𝒦 𝒦', Section34Incident e.1 t.1 →
        Disjoint J (section34SplitDiskImage srcBd f₁ e)) →
      ∃ D : Set M₂, IsPLCellOn 2 D J ∧ D ⊆ section34VertexBallImage srcBd f₁ w ∧
        ∀ e : Section34EdgeIndex 𝒦 𝒦', Section34Incident e.1 t.1 →
          Disjoint D (section34SplitDiskImage src f₁ e)) :
    ∃ Y : Set M₂, IsConnected Y ∧ Y ⊆ section34VertexBallImage srcBd f₁ w \ J ∧
      ∀ e : Section34EdgeIndex 𝒦 𝒦', w.1 ⊆ e.1 → e ≠ e₀ →
        section34SplitDiskImage src f₁ e ⊆ Y := by
  have hV := hcut.isPLCellOn_vertexBallImage hf₁ w
  choose p hp using fun e : Section34EdgeIndex 𝒦 𝒦' =>
    (hcut.isPLCellOn_splitDiskImage hf₁ e).nonempty
  let S := section34VertexBallImage srcBd f₁ w \ J
  let c := fun e : Section34EdgeIndex 𝒦 𝒦' => connectedComponentIn S (p e)
  have hES : ∀ e : Section34EdgeIndex 𝒦 𝒦', w.1 ⊆ e.1 → e ≠ e₀ →
      section34SplitDiskImage src f₁ e ⊆ S := by
    intro e hwe he x hx
    exact ⟨hcut.splitDiskImage_subset_vertexBallBoundary hf₁ w e hwe hx,
      fun hxJ => Set.disjoint_left.mp (hJE e he) hxJ hx⟩
  have hface : ∀ t : Section34SimplexIndex 𝒦 3, ¬ Section34Incident e₀.1 t.1 →
      ∀ e d : Section34EdgeIndex 𝒦 𝒦', w.1 ⊆ e.1 → w.1 ⊆ d.1 →
        Section34Incident e.1 t.1 → Section34Incident d.1 t.1 → c e = c d := by
    intro t ht e d hwe hwd het hdt
    have he₀ : e ≠ e₀ := fun h => ht (h ▸ het)
    have hd₀ : d ≠ e₀ := fun h => ht (h ▸ hdt)
    have hst : s ≠ t := fun h => ht (h ▸ he₀s)
    have hJt : Disjoint J (fblBd t) := by
      apply Set.disjoint_left.mpr
      intro x hxJ hxt
      rcases hJP hxJ with hxs | hxe
      · exact (hJN hxJ).2 (hinv.2.2.2.1 s t hst
          ⟨(hinv.1 s).boundary_subset hxs, (hinv.1 t).boundary_subset hxt⟩)
      · exact Set.disjoint_left.mp
          (hinv.disjoint_splitDiskImage_of_not_incident hcut hf₁ t e₀ ht)
          ((hinv.1 t).boundary_subset hxt)
          ((hcut.isPLCellOn_splitDiskImage hf₁ e₀).boundary_subset hxe)
    obtain ⟨D, hD, hDS, hDE⟩ :=
      hfill t ((Finset.coe_subset.mpr hwe).trans het) hJt (fun a hat =>
        (hJE a (fun h => ht (h ▸ hat))).mono_right
          (hcut.isPLCellOn_splitDiskImage hf₁ a).boundary_subset)
    have hconn := hV.isConnected_boundary_sdiff_of_isPLCellOn hD hDS
    have hsub : section34VertexBallImage srcBd f₁ w \ D ⊆ S :=
      fun x hx => ⟨hx.1, fun hxJ => hx.2 (hD.boundary_subset hxJ)⟩
    have hpe : p e ∈ section34VertexBallImage srcBd f₁ w \ D :=
      ⟨(hES e hwe he₀ (hp e)).1, fun hxD => Set.disjoint_left.mp (hDE e het) hxD (hp e)⟩
    have hpd : p d ∈ section34VertexBallImage srcBd f₁ w \ D :=
      ⟨(hES d hwd hd₀ (hp d)).1, fun hxD => Set.disjoint_left.mp (hDE d hdt) hxD (hp d)⟩
    exact connectedComponentIn_eq (hconn.isPreconnected.subset_connectedComponentIn hpe hsub hpd)
  have hconstant := hcut.eq_on_other_edges_of_eq_on_faces_avoiding_edge w e₀ hwe₀ c hface
  have hws : Section34Incident w.1 s.1 := (Finset.coe_subset.mpr hwe₀).trans he₀s
  obtain ⟨e₁, e₂, h₁₂, -, -, hw₁, hw₂, -⟩ :=
    exists_section34EdgeIndex_pair_of_incident hcut.2.1 hcut.2.2.1 s w hws
  obtain ⟨b, hwb, hb₀⟩ : ∃ b : Section34EdgeIndex 𝒦 𝒦', w.1 ⊆ b.1 ∧ b ≠ e₀ := by
    by_cases h₁₀ : e₁ = e₀
    · exact ⟨e₂, hw₂, fun h₂₀ => h₁₂ (h₁₀.trans h₂₀.symm)⟩
    · exact ⟨e₁, hw₁, h₁₀⟩
  refine ⟨c b, ⟨⟨p b, mem_connectedComponentIn (hES b hwb hb₀ (hp b))⟩,
    isPreconnected_connectedComponentIn⟩, connectedComponentIn_subset _ _, ?_⟩
  intro e hwe he₀ x hx
  have hmem := (hcut.isPLCellOn_splitDiskImage hf₁ e).isConnected.isPreconnected
    |>.subset_connectedComponentIn (hp e) (hES e hwe he₀) hx
  change x ∈ c e at hmem
  change x ∈ c b
  rwa [hconstant e b hwe hwb he₀ hb₀] at hmem

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34MouthConnectivity.lean ======
