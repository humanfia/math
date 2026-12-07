-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTriangleEndpoints.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualTriangleEndpoints.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactEdgeEndpoints.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualEdgeEndpoints.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualArcBoundary.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.BallPairTwoSimplices
import Submission.DG.Topology.PiecewiseLinear.DerivedIntervalLink
import Submission.DG.Topology.PiecewiseLinear.Section34CompactTriangleBoundary
import Submission.DG.Topology.PiecewiseLinear.Section34CompactDualTriangleBoundary
import Submission.DG.Topology.PiecewiseLinear.BoundaryFacets
import Submission.DG.Topology.PiecewiseLinear.Section34CompactDualTraces
import Submission.DG.Topology.PiecewiseLinear.UpperLinkBoundary
import Submission.DG.Topology.PiecewiseLinear.Section34CompactIncidentEdges

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTriangleEndpoints.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem triangle_vertex_trace_inter_eq_mark (K L : Geometry.SimplicialComplex ℝ E)
    {s : Finset E} (hs : s ∈ K.faces) (hcard : s.card = 3)
    (hmax : ∀ r ∈ K.faces, r ⊆ s)
    (hL : ∀ r, r ∈ L.faces ↔ r ∈ K.faces ∧ r ≠ s)
    {v w : E} (hvs : v ∈ s) (hws : w ∈ s) (hvw : v ≠ w) :
    ((graphDualCell K L v).space ∩ (derivedNeighborhoodCell K s).space) ∩
        ((graphDualCell K L w).space ∩ (derivedNeighborhoodCell K s).space) =
      {({({v, w} : Finset E).centroid ℝ id, s.centroid ℝ id} : Finset E).centroid ℝ id} := by
  have hpair : ({v, w} : Finset E) ⊆ s := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hvs
    · rcases Finset.mem_singleton.mp hx with rfl
      exact hws
  have he := K.down_closed hs hpair (Finset.insert_nonempty _ _)
  have hec : ({v, w} : Finset E).card = 2 := Finset.card_pair hvw
  have heL : {v, w} ∈ L.faces := (hL _).mpr ⟨he, fun h => by
    have hc := congrArg Finset.card h
    rw [hec, hcard] at hc
    omega⟩
  have hLK : L.faces ⊆ K.faces := fun r hr => ((hL r).mp hr).1
  have hLc : ∀ r ∈ L.faces, r.card ≤ 2 := by
    intro r hr
    have hrK := hLK hr
    have hlt := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hmax r hrK, ((hL r).mp hr).2⟩)
    omega
  calc
    _ = ((graphDualCell K L v).space ∩ (graphDualCell K L w).space) ∩
        (derivedNeighborhoodCell K s).space := by
      ext x
      simp only [mem_inter_iff]
      tauto
    _ = (splittingDisk K {v, w} he).space ∩ (derivedNeighborhoodCell K s).space := by
      rw [graphDualCell_space_inter K L hLK hLc hvw heL]
    _ = _ := splittingDisk_inter_derivedNeighborhoodCell_eq_singleton K he hs hpair
      (by omega) hmax

open Classical in
theorem triangle_mark_ne_of_distinct_edges (K : Geometry.SimplicialComplex ℝ E)
    {e f s : Finset E} (he : e ∈ K.faces) (hf : f ∈ K.faces) (hs : s ∈ K.faces)
    (hes : e ⊆ s) (hfs : f ⊆ s) (hec : e.card < s.card) (hef : e ≠ f) :
    ({e.centroid ℝ id, s.centroid ℝ id} : Finset E).centroid ℝ id ≠
      ({f.centroid ℝ id, s.centroid ℝ id} : Finset E).centroid ℝ id := by
  have heS := pair_centroid_mem_barycentricSubdivision_of_subset_or_subset K he hs (Or.inl hes)
  have hfS := pair_centroid_mem_barycentricSubdivision_of_subset_or_subset K hf hs (Or.inl hfs)
  intro h
  have hp := injOn_faces_of_mem_openSimplex (barycentricSubdivision K)
    (centroid_mem_openSimplex_of_mem_faces _) heS hfS h
  have hm : e.centroid ℝ id ∈ ({f.centroid ℝ id, s.centroid ℝ id} : Finset E) :=
    hp ▸ Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp hm with h | h
  · exact hef (injOn_faces_of_mem_openSimplex K
      (centroid_mem_openSimplex_of_mem_faces K) he hf h)
  · have heq := injOn_faces_of_mem_openSimplex K
      (centroid_mem_openSimplex_of_mem_faces K) he hs (Finset.mem_singleton.mp h)
    have hc := congrArg Finset.card heq
    omega

open Classical in
theorem boundaryComplex_interval_eq_pair_of_subset [FiniteDimensional ℝ E]
    (A : Geometry.SimplicialComplex ℝ E) [Finite A.faces] (hA : IsPLBall 1 A.space)
    {p q : E} (hpq : p ≠ q) (hp : p ∈ (boundaryComplex 1 A).space)
    (hq : q ∈ (boundaryComplex 1 A).space) :
    (boundaryComplex 1 A).space = {p, q} := by
  obtain ⟨γ, hγ⟩ := exists_isPLHomeomorphOn_Icc_of_isPLBall_one hA
  have hbd := boundaryComplex_space_of_parametrized_Icc A zero_lt_one hγ
  rw [hbd] at hp hq ⊢
  simp only [mem_insert_iff, mem_singleton_iff] at hp hq
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact (hpq (hp.trans hq.symm)).elim
  · rw [← hp, ← hq]
  · rw [← hq, ← hp, pair_comm]
  · exact (hpq (hp.trans hq.symm)).elim

open Classical in
theorem boundaryComplex_triangle_vertex_trace_eq_pair [FiniteDimensional ℝ E]
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {s : Finset E} (hs : s ∈ K.faces) (hcard : s.card = 3)
    (hmax : ∀ r ∈ K.faces, r ⊆ s)
    (hL : ∀ r, r ∈ L.faces ↔ r ∈ K.faces ∧ r ≠ s)
    {v w z : E} (hv : {v} ∈ K.faces) (hvs : v ∈ s) (hws : w ∈ s) (hzs : z ∈ s)
    (hvw : v ≠ w) (hvz : v ≠ z) (hwz : w ≠ z) :
    (boundaryComplex 1 (upperLink (dualCell K {v} hv) {s.centroid ℝ id})).space =
      {({({v, w} : Finset E).centroid ℝ id, s.centroid ℝ id} : Finset E).centroid ℝ id,
        ({({v, z} : Finset E).centroid ℝ id, s.centroid ℝ id} : Finset E).centroid ℝ id} := by
  let D := derivedNeighborhoodCell K s
  let R := boundaryComplex 2 D
  let A := upperLink (dualCell K {v} hv) {s.centroid ℝ id}
  let _ : Finite D.faces := (derivedNeighborhoodCell_faces_finite K s).to_subtype
  let _ : Finite R.faces := (boundaryComplex_faces_finite 2 D).to_subtype
  let _ : Finite (dualCell K {v} hv).faces := (dualCell_faces_finite K hv).to_subtype
  let _ : Finite A.faces := (upperLink_faces_finite _ _).to_subtype
  have hKsp : K.space = convexHull ℝ (s : Set E) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨r, hr, hxr⟩ := K.mem_space_iff.mp hx
      exact convexHull_mono (Finset.coe_subset.mpr (hmax r hr)) hxr
    · exact K.convexHull_subset_space hs
  have hKball : IsPLBall 2 K.space := by
    rw [hKsp]
    exact isPLBall_convexHull_of_affineIndependent s (K.indep hs) hcard
  have hD : IsPLBall 2 D.space :=
    hKball.isCombinatorialManifoldWithBoundary.isPLBall_derivedNeighborhoodCell hs
  have hRman := (isPLSphere_boundaryComplex_space_of_isPLBall D hD).isCombinatorialManifold
  have hR : IsCombinatorialManifoldWithBoundary 1 R := hRman.isCombinatorialManifoldWithBoundary
  have hAeq : (graphDualCell K L v).space ∩ D.space = A.space :=
    graphDualCell_inter_derivedNeighborhoodCell_eq_upperLink K L hv hs hL
  have hA : IsPLBall 1 A.space := hAeq ▸
    isPLBall_graphDualCell_inter_triangleCell K L hs hvs hcard hmax hL
  have htraceR (a : E) (ha : a ∈ s) :
      (graphDualCell K L a).space ∩ D.space ⊆ R.space := by
    change _ ⊆ (boundaryComplex 2 (derivedNeighborhoodCell K s)).space
    rw [boundaryComplex_triangleCell_eq_iUnion_graphDualCell K L hs hcard hmax hL]
    change (graphDualCell K L a).space ∩ (derivedNeighborhoodCell K s).space ⊆ _
    exact subset_biUnion_of_mem (u := fun b =>
      (graphDualCell K L b).space ∩ (derivedNeighborhoodCell K s).space) ha
  have hAR : A.space ⊆ R.space := hAeq ▸ htraceR v hvs
  have hmark (a : E) (ha : a ∈ s) (hva : v ≠ a) :
      ({({v, a} : Finset E).centroid ℝ id, s.centroid ℝ id} : Finset E).centroid ℝ id ∈
        (boundaryComplex 1 A).space := by
    let Q := (graphDualCell K L a).space ∩ D.space
    have hQ : IsPLBall 1 Q :=
      isPLBall_graphDualCell_inter_triangleCell K L hs ha hcard hmax hL
    have hI : A.space ∩ Q =
        {({({v, a} : Finset E).centroid ℝ id, s.centroid ℝ id} : Finset E).centroid ℝ id} := by
      rw [← hAeq]
      exact triangle_vertex_trace_inter_eq_mark K L hs hcard hmax hL hvs ha hva
    have hIball : IsPLBall 0 (A.space ∩ Q) := by
      rw [hI]
      exact isPLBall_zero_singleton _
    have hbound := hR.inter_subset_boundaryComplex_of_isPLBall A hA hAR hQ
      (htraceR a ha) hIball
    apply hbound
    rw [hI]
    exact mem_singleton _
  have hedge (a : E) (ha : a ∈ s) : ({v, a} : Finset E) ⊆ s := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hvs
    · rcases Finset.mem_singleton.mp hx with rfl
      exact ha
  have hevw := K.down_closed hs (hedge w hws) (Finset.insert_nonempty _ _)
  have hevz := K.down_closed hs (hedge z hzs) (Finset.insert_nonempty _ _)
  have hene : ({v, w} : Finset E) ≠ {v, z} := by
    intro h
    have hm : w ∈ ({v, z} : Finset E) :=
      h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hm with h | h
    · exact hvw h.symm
    · exact hwz (Finset.mem_singleton.mp h)
  have hpq := triangle_mark_ne_of_distinct_edges K hevw hevz hs (hedge w hws)
    (hedge z hzs) (by rw [Finset.card_pair hvw, hcard]; omega) hene
  exact boundaryComplex_interval_eq_pair_of_subset A hA hpq
    (hmark w hws hvw) (hmark z hzs hvz)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTriangleEndpoints.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualTriangleEndpoints.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem compactDualCutBoundary_faceArc_eq_pair
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (a : Section34CompactArcIndex K K)
    {w z : E3} (hws : w ∈ a.1.1.1) (hzs : z ∈ a.1.1.1)
    (hvw : a.1.2.1.centroid ℝ id ≠ w) (hvz : a.1.2.1.centroid ℝ id ≠ z)
    (hwz : w ≠ z) :
    compactDualCutBoundary M K hKM (.faceArc a) =
      {({({a.1.2.1.centroid ℝ id, w} : Finset E3).centroid ℝ id,
          a.1.1.1.centroid ℝ id} : Finset E3).centroid ℝ id,
        ({({a.1.2.1.centroid ℝ id, z} : Finset E3).centroid ℝ id,
          a.1.1.1.centroid ℝ id} : Finset E3).centroid ℝ id} := by
  let s := a.1.1
  let v := a.1.2.1.centroid ℝ id
  let S := restrict M (convexHull ℝ (s.1 : Set E3))
  let H := restrict (restrict K (section34CompactGraphSkeleton K)) S.space
  let _ : Finite S.faces := (restrict_faces_finite M _).to_subtype
  have hsS : s.1 ∈ S.faces := ⟨hKM s.2.1, subset_rfl⟩
  have hmax : ∀ r ∈ S.faces, r ⊆ s.1 :=
    fun r hr => ((mem_restrict_convexHull_faces_iff M (hKM s.2.1)).mp hr).2
  have hH : ∀ r, r ∈ H.faces ↔ r ∈ S.faces ∧ r ≠ s.1 :=
    mem_compactTriangleGraph_faces_iff M K hKM s
  have hvK : {v} ∈ K.faces := by
    rw [show ({v} : Finset E3) = a.1.2.1 from
      singleton_centroid_eq_compactVertexIndex a.1.2]
    exact a.1.2.2.1
  have hvConv : v ∈ convexHull ℝ (s.1 : Set E3) := a.2 (by
    rw [← singleton_centroid_eq_compactVertexIndex a.1.2]
    exact Finset.mem_singleton_self _)
  have hvS : {v} ∈ S.faces := ⟨hKM hvK, by
    simpa only [Finset.coe_singleton, convexHull_singleton, singleton_subset_iff] using hvConv⟩
  have hvs : v ∈ s.1 := hmax {v} hvS (Finset.mem_singleton_self _)
  let G := @upperLink E3 _ _ (Classical.decEq E3) (dualCell S {v} hvS)
    {s.1.centroid ℝ id}
  let _ : Finite (dualCell S {v} hvS).faces := (dualCell_faces_finite S hvS).to_subtype
  let _ : Finite G.faces :=
    (@upperLink_faces_finite E3 _ _ (Classical.decEq E3) _ _ _).to_subtype
  have htrace : compactDualCutCell M K hKM (.faceArc a) = G.space :=
    (compactDualFaceArc_eq_localTrace M K hKM a).trans
      (graphDualCell_inter_derivedNeighborhoodCell_eq_upperLink S H hvS hsS hH)
  have hball : IsPLBall 1 G.space := by
    rw [← graphDualCell_inter_derivedNeighborhoodCell_eq_upperLink S H hvS hsS hH]
    exact isPLBall_graphDualCell_inter_triangleCell S H hsS hvs s.2.2 hmax hH
  obtain ⟨q, hq⟩ := hball
  have hlocal := isPLCellOn_id_of_isPLBall hq
  rw [hq.image_stdSimplexBoundary_eq_boundaryComplex G rfl] at hlocal
  have hglobal := isPLCellOn_compactDualFaceArc M K hKM a
  rw [htrace] at hglobal
  rw [hglobal.boundary_eq hlocal]
  have hb := boundaryComplex_triangle_vertex_trace_eq_pair S H hsS s.2.2 hmax hH hvS
    hvs hws hzs hvw hvz hwz
  have htransport := congrArg (fun d : DecidableEq E3 =>
    letI : DecidableEq E3 := d
    (@boundaryComplex E3 _ _ d 1 G).space =
      ({({({v, w} : Finset E3).centroid ℝ id, s.1.centroid ℝ id} : Finset E3).centroid ℝ id,
        ({({v, z} : Finset E3).centroid ℝ id, s.1.centroid ℝ id} : Finset E3).centroid ℝ id} :
        Set E3)) (Subsingleton.elim (Classical.decEq E3) (inferInstance : DecidableEq E3))
  exact htransport.mp hb

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualTriangleEndpoints.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactEdgeEndpoints.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
private theorem triple_centroid_mem_dualCell (K : Geometry.SimplicialComplex ℝ E)
    {e s t : Finset E} (he : e ∈ K.faces) (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (hes : e ⊆ s) (hst : s ⊆ t) :
    {e.centroid ℝ id, s.centroid ℝ id, t.centroid ℝ id} ∈ (dualCell K e he).faces := by
  have hflag : IsFlag K {e, s, t} := by
    refine ⟨?_, ?_⟩
    · intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> assumption
    · intro r hr u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr hu
      rcases hr with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl
      all_goals first | exact Or.inl subset_rfl | exact Or.inl hes | exact Or.inr hes |
        exact Or.inl hst | exact Or.inr hst | exact Or.inl (hes.trans hst) |
        exact Or.inr (hes.trans hst)
  have h := (mem_dualCell_faces_iff_of_flag he hflag (Finset.insert_nonempty _ _)).mpr
    (fun r hr => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact subset_rfl
      · exact hes
      · exact hes.trans hst)
  simpa only [Finset.image_insert, Finset.image_singleton] using h

open Classical in
theorem pair_centroid_mem_boundaryComplex_dualCell_of_facet [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {e s t : Finset E}
    (he : e ∈ K.faces) (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (hec : e.card = 2) (hsc : s.card = 3) (htc : t.card = 4)
    (hes : e ⊆ s) (hst : s ⊆ t) (hmax : ∀ r ∈ K.faces, r ⊆ t) :
    {e.centroid ℝ id, s.centroid ℝ id} ∈ (boundaryComplex 2 (dualCell K e he)).faces := by
  let A := dualCell K e he
  let P : Finset E := {e.centroid ℝ id, s.centroid ℝ id}
  let _ : Finite A.faces := (dualCell_faces_finite K he).to_subtype
  have hA : IsPLBall 2 A.space := hK.isPLBall_dualCell K he (k := 1) hec (by omega)
  have hcent : e.centroid ℝ id ≠ s.centroid ℝ id := by
    intro h
    have heq := injOn_faces_of_mem_openSimplex K
      (centroid_mem_openSimplex_of_mem_faces K) he hs h
    have hc := congrArg Finset.card heq
    rw [hec, hsc] at hc
    omega
  have hPc : P.card = 2 := Finset.card_pair hcent
  apply (hA.isCombinatorialManifoldWithBoundary.mem_boundaryComplex_iff_unique_coface A hPc).mpr
  refine ⟨t.centroid ℝ id, ?_⟩
  ext z
  change (z ∉ P ∧ insert z P ∈ A.faces) ↔ z = t.centroid ℝ id
  constructor
  · rintro ⟨hzP, hzA⟩
    obtain ⟨d, hd, hdne, hde, himage⟩ := (mem_dualCell_faces_iff K he).mp hzA
    have hzi : z ∈ d.image (fun r => r.centroid ℝ id) :=
      himage ▸ Finset.mem_insert_self _ _
    obtain ⟨r, hr, hctr⟩ := Finset.mem_image.mp hzi
    have hrK := hd.mem_faces hr
    have her := hde r hr
    have hrs : r ⊆ s ∨ s ⊆ r := subset_or_subset_of_centroid_mem_face K hrK hs
      (dualCell_faces_subset K he hzA) (by rw [hctr]; exact Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hre : r ≠ e := by
      intro h
      apply hzP
      rw [← hctr, h]
      exact Finset.mem_insert_self _ _
    have hrne : r ≠ s := by
      intro h
      apply hzP
      rw [← hctr, h]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hrt : r = t := by
      have hrt := hmax r hrK
      have hrc := Finset.card_le_card hrt
      have herc := Finset.card_le_card her
      rcases hrs with hrs | hsr
      · have hrsc := Finset.card_le_card hrs
        by_cases hc : r.card = 2
        · exact (hre (Finset.eq_of_subset_of_card_le her (by omega)).symm).elim
        · exact (hrne (Finset.eq_of_subset_of_card_le hrs (by omega))).elim
      · have hlt := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hsr, hrne.symm⟩)
        exact Finset.eq_of_subset_of_card_le hrt (by omega)
    rw [← hctr, hrt]
  · rintro rfl
    constructor
    · intro hmem
      rcases Finset.mem_insert.mp hmem with h | h
      · have heq := injOn_faces_of_mem_openSimplex K
          (centroid_mem_openSimplex_of_mem_faces K) ht he h
        have hc := congrArg Finset.card heq
        rw [htc, hec] at hc
        omega
      · have heq := injOn_faces_of_mem_openSimplex K
          (centroid_mem_openSimplex_of_mem_faces K) ht hs (Finset.mem_singleton.mp h)
        have hc := congrArg Finset.card heq
        rw [htc, hsc] at hc
        omega
    · have h := triple_centroid_mem_dualCell K he hs ht hes hst
      have hperm : insert (t.centroid ℝ id) P =
          ({e.centroid ℝ id, s.centroid ℝ id, t.centroid ℝ id} : Finset E) := by
        ext z
        simp only [P, Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [hperm]
      exact h

open Classical in
theorem boundaryComplex_tetra_edge_trace_eq_pair [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {e s f t : Finset E}
    (he : e ∈ K.faces) (hs : s ∈ K.faces) (hf : f ∈ K.faces) (ht : t ∈ K.faces)
    (hec : e.card = 2) (hsc : s.card = 3) (hfc : f.card = 3) (htc : t.card = 4)
    (hes : e ⊆ s) (hef : e ⊆ f) (hst : s ⊆ t) (hft : f ⊆ t) (hsf : s ≠ f)
    (hmax : ∀ r ∈ K.faces, r ⊆ t) :
    (boundaryComplex 1 (upperLink (dualCell K e he) {e.centroid ℝ id})).space =
      {({e.centroid ℝ id, s.centroid ℝ id} : Finset E).centroid ℝ id,
        ({e.centroid ℝ id, f.centroid ℝ id} : Finset E).centroid ℝ id} := by
  let A := dualCell K e he
  let G := upperLink A {e.centroid ℝ id}
  let _ : Finite A.faces := (dualCell_faces_finite K he).to_subtype
  let _ : Finite G.faces := (upperLink_faces_finite _ _).to_subtype
  have hA : IsPLBall 2 A.space := hK.isPLBall_dualCell K he (k := 1) hec (by omega)
  have hAs := pair_centroid_mem_boundaryComplex_dualCell_of_facet K hK he hs ht
    hec hsc htc hes hst hmax
  have hAf := pair_centroid_mem_boundaryComplex_dualCell_of_facet K hK he hf ht
    hec hfc htc hef hft hmax
  have hvB : {e.centroid ℝ id} ∈ (boundaryComplex 2 A).faces :=
    (boundaryComplex 2 A).down_closed hAs (by simp) (Finset.singleton_nonempty _)
  have hG : IsPLBall 1 G.space :=
    hA.isCombinatorialManifoldWithBoundary.isPLBall_upperLink_of_mem_boundaryComplex A hvB
      (k := 0) (Finset.card_singleton _)
  have hmark (u : Finset E) (hu : u ∈ K.faces) (huc : u.card = 3)
      (hAu : {e.centroid ℝ id, u.centroid ℝ id} ∈ (boundaryComplex 2 A).faces) :
      ({e.centroid ℝ id, u.centroid ℝ id} : Finset E).centroid ℝ id ∈
        (boundaryComplex 1 G).space := by
    let P : Finset E := {e.centroid ℝ id, u.centroid ℝ id}
    have hcent : e.centroid ℝ id ≠ u.centroid ℝ id := by
      intro h
      have heq := injOn_faces_of_mem_openSimplex K
        (centroid_mem_openSimplex_of_mem_faces K) he hu h
      have hc := congrArg Finset.card heq
      rw [hec, huc] at hc
      omega
    have hlt : ({e.centroid ℝ id} : Finset E) ⊂ P := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨by simp [P], ?_⟩
      intro hp
      have hm : u.centroid ℝ id ∈ ({e.centroid ℝ id} : Finset E) :=
        hp.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact hcent (Finset.mem_singleton.mp hm).symm
    change _ ∈ (boundaryComplex 1 (upperLink A {e.centroid ℝ id})).space
    rw [boundaryComplex_upperLink_singleton A hA.isCombinatorialManifoldWithBoundary hvB]
    apply (upperLink (boundaryComplex 2 A) {e.centroid ℝ id}).subset_space
      (s := {P.centroid ℝ id}) ?_ (Finset.mem_singleton_self _)
    refine ⟨{P}, ?_, Finset.singleton_nonempty _, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro r hr
        rw [Finset.mem_singleton.mp hr]
        exact hAu
      · intro r hr q hq
        rw [Finset.mem_singleton.mp hr, Finset.mem_singleton.mp hq]
        exact Or.inl subset_rfl
    · intro r hr
      rw [Finset.mem_singleton.mp hr]
      exact hlt
    · simp only [Finset.image_singleton]
  have hpq : ({e.centroid ℝ id, s.centroid ℝ id} : Finset E).centroid ℝ id ≠
      ({e.centroid ℝ id, f.centroid ℝ id} : Finset E).centroid ℝ id := by
    intro h
    have hpair := injOn_faces_of_mem_openSimplex (barycentricSubdivision K)
      (centroid_mem_openSimplex_of_mem_faces _)
      (pair_centroid_mem_barycentricSubdivision_of_subset_or_subset K he hs (Or.inl hes))
      (pair_centroid_mem_barycentricSubdivision_of_subset_or_subset K he hf (Or.inl hef)) h
    have hm : s.centroid ℝ id ∈ ({e.centroid ℝ id, f.centroid ℝ id} : Finset E) :=
      hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hm with h | h
    · have heq := injOn_faces_of_mem_openSimplex K
        (centroid_mem_openSimplex_of_mem_faces K) hs he h
      have hc := congrArg Finset.card heq
      rw [hsc, hec] at hc
      omega
    · exact hsf (injOn_faces_of_mem_openSimplex K
        (centroid_mem_openSimplex_of_mem_faces K) hs hf (Finset.mem_singleton.mp h))
  exact boundaryComplex_interval_eq_pair_of_subset G hG hpq
    (hmark s hs hsc hAs) (hmark f hf hfc hAf)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactEdgeEndpoints.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualEdgeEndpoints.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem compactDualCutBoundary_edgeArc_eq_pair
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (i : Section34CompactEdgeArcIndex K K)
    (s f : Section34CompactSimplexIndex K 3)
    (hes : Section34Incident i.1.2.1 s.1) (hef : Section34Incident i.1.2.1 f.1)
    (hst : Section34Incident s.1 i.1.1.1) (hft : Section34Incident f.1 i.1.1.1)
    (hsf : s ≠ f) :
    compactDualCutBoundary M K hKM (.edgeArc i) =
      {({i.1.2.1.centroid ℝ id, s.1.centroid ℝ id} : Finset E3).centroid ℝ id,
        ({i.1.2.1.centroid ℝ id, f.1.centroid ℝ id} : Finset E3).centroid ℝ id} := by
  have hsub {a b : Finset E3} (ha : a ∈ K.faces) (hb : b ∈ K.faces)
      (hab : Section34Incident a b) : a ⊆ b := by
    intro v hv
    have hvK := K.down_closed ha (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty _)
    exact mem_of_mem_convexHull_of_singleton_mem K hvK hb (hab hv)
  let t := i.1.1
  let e := i.1.2
  let S := restrict M (convexHull ℝ (t.1 : Set E3))
  let _ : Finite S.faces := (restrict_faces_finite M _).to_subtype
  have htM := hKM t.2.1
  have hSM : S.faces ⊆ M.faces := restrict_faces_subset _ _
  have htS : t.1 ∈ S.faces := ⟨htM, subset_rfl⟩
  have hes' : e.1 ⊆ s.1 := hsub e.2.1 s.2.1 hes
  have hef' : e.1 ⊆ f.1 := hsub e.2.1 f.2.1 hef
  have hst' : s.1 ⊆ t.1 := hsub s.2.1 t.2.1 hst
  have hft' : f.1 ⊆ t.1 := hsub f.2.1 t.2.1 hft
  have heS : e.1 ∈ S.faces := (mem_restrict_convexHull_faces_iff M htM).mpr
    ⟨K.nonempty_of_mem_faces e.2.1, hes'.trans hst'⟩
  have hsS : s.1 ∈ S.faces := (mem_restrict_convexHull_faces_iff M htM).mpr
    ⟨K.nonempty_of_mem_faces s.2.1, hst'⟩
  have hfS : f.1 ∈ S.faces := (mem_restrict_convexHull_faces_iff M htM).mpr
    ⟨K.nonempty_of_mem_faces f.2.1, hft'⟩
  have hmax : ∀ r ∈ S.faces, r ⊆ t.1 :=
    fun r hr => ((mem_restrict_convexHull_faces_iff M htM).mp hr).2
  have hSball : IsPLBall 3 S.space := by
    rw [show S.space = convexHull ℝ (t.1 : Set E3) from restrict_convexHull_space htM]
    exact isPLBall_convexHull_of_affineIndependent t.1 (M.indep htM) t.2.2
  let G := @upperLink E3 _ _ (Classical.decEq E3) (dualCell S e.1 heS)
    {e.1.centroid ℝ id}
  let _ : Finite (dualCell S e.1 heS).faces := (dualCell_faces_finite S heS).to_subtype
  let _ : Finite G.faces :=
    (@upperLink_faces_finite E3 _ _ (Classical.decEq E3) _ _ _).to_subtype
  let R := (derivedNeighborhoodCell S t.1).space ∪
    ⋃ r ∈ t.1.powersetCard 3, (derivedNeighborhoodCell S r).space
  have hRS : R ⊆ S.space := union_subset (derivedNeighborhoodCell_space_subset S t.1)
    (iUnion₂_subset fun r _ => derivedNeighborhoodCell_space_subset S r)
  have htrace : compactDualCutCell M K hKM (.edgeArc i) = G.space := by
    change compactDualResidualCell M K t.1 ∩ (splittingDisk M e.1 (hKM e.2.1)).space = _
    rw [compactDualResidualCell_eq_derived_tetrahedron M K hKM t, inter_comm]
    change (splittingDisk M e.1 (hKM e.2.1)).space ∩ R = _
    calc
      _ = ((splittingDisk M e.1 (hKM e.2.1)).space ∩ S.space) ∩ R := by
        ext x
        exact ⟨fun h => ⟨⟨h.1, hRS h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
      _ = (splittingDisk S e.1 heS).space ∩ R := by
        rw [splittingDisk_space_inter_subcomplex M S hSM heS]
      _ = _ := splittingDisk_inter_tetraResidual_eq_upperLink S heS htS e.2.2.1 t.2.2 hmax
  obtain ⟨B, -, hB, hball⟩ := exists_subcomplex_compactDualEdgeArc M K hKM i
  have hG : IsPLBall 1 G.space := (hB.trans htrace) ▸ hball
  obtain ⟨q, hq⟩ := hG
  have hlocal := isPLCellOn_id_of_isPLBall hq
  rw [hq.image_stdSimplexBoundary_eq_boundaryComplex G rfl] at hlocal
  have hglobal := isPLCellOn_compactDualEdgeArc M K hKM i
  rw [htrace] at hglobal
  rw [hglobal.boundary_eq hlocal]
  have hb := boundaryComplex_tetra_edge_trace_eq_pair S hSball.isCombinatorialManifoldWithBoundary
    heS hsS hfS htS e.2.2.1 s.2.2 f.2.2 t.2.2 hes' hef' hst' hft'
    (fun h => hsf (Subtype.ext h)) hmax
  have htransport := congrArg (fun d : DecidableEq E3 =>
    letI : DecidableEq E3 := d
    (@boundaryComplex E3 _ _ d 1 G).space =
      ({({e.1.centroid ℝ id, s.1.centroid ℝ id} : Finset E3).centroid ℝ id,
        ({e.1.centroid ℝ id, f.1.centroid ℝ id} : Finset E3).centroid ℝ id} : Set E3))
    (Subsingleton.elim (Classical.decEq E3) (inferInstance : DecidableEq E3))
  exact htransport.mp hb

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualEdgeEndpoints.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualArcBoundary.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem compact_subset_of_incident (K : Geometry.SimplicialComplex ℝ E3)
    {s t : Finset E3} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (h : Section34Incident s t) : s ⊆ t := by
  intro v hv
  have hvK := K.down_closed hs (Finset.singleton_subset_iff.mpr hv)
    (Finset.singleton_nonempty v)
  exact mem_of_mem_convexHull_of_singleton_mem K hvK ht (h hv)

open Classical in
private theorem compact_edge_other_vertex (e : Finset E3) (hc : e.card = 2)
    {v : E3} (hv : v ∈ e) : ∃ u, v ≠ u ∧ e = {v, u} := by
  obtain ⟨u, hu, huv⟩ := Finset.exists_mem_ne (by omega : 1 < e.card) v
  have hsub : ({v, u} : Finset E3) ⊆ e :=
    Finset.insert_subset_iff.mpr ⟨hv, Finset.singleton_subset_iff.mpr hu⟩
  have heq : ({v, u} : Finset E3) = e :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv.symm, hc])
  exact ⟨u, huv.symm, heq.symm⟩

open Classical in
private theorem compact_triangles_at_edge (K : Geometry.SimplicialComplex ℝ E3)
    (i : Section34CompactEdgeArcIndex K K) :
    ∃ s f : Section34CompactSimplexIndex K 3, s ≠ f ∧
      Section34Incident i.1.2.1 s.1 ∧ Section34Incident i.1.2.1 f.1 ∧
      Section34Incident s.1 i.1.1.1 ∧ Section34Incident f.1 i.1.1.1 ∧
      ∀ g : Section34CompactSimplexIndex K 3,
        Section34Incident i.1.2.1 g.1 → Section34Incident g.1 i.1.1.1 → g = s ∨ g = f := by
  let t := i.1.1
  let e := i.1.2
  have het : e.1 ⊆ t.1 := compact_subset_of_incident K e.2.1 t.2.1 i.2
  have hc : (t.1 \ e.1).card = 2 := by
    rw [Finset.card_sdiff_of_subset het, t.2.2, e.2.2.1]
  obtain ⟨u, v, huv, hrest⟩ := Finset.card_eq_two.mp hc
  have hu : u ∈ t.1 \ e.1 := by rw [hrest]; simp
  have hv : v ∈ t.1 \ e.1 := by rw [hrest]; simp
  have hut := (Finset.mem_sdiff.mp hu).1
  have hue := (Finset.mem_sdiff.mp hu).2
  have hvt := (Finset.mem_sdiff.mp hv).1
  have hve := (Finset.mem_sdiff.mp hv).2
  have hsu : insert u e.1 ⊆ t.1 := Finset.insert_subset_iff.mpr ⟨hut, het⟩
  have hfv : insert v e.1 ⊆ t.1 := Finset.insert_subset_iff.mpr ⟨hvt, het⟩
  have hsc : (insert u e.1).card = 3 := by rw [Finset.card_insert_of_notMem hue, e.2.2.1]
  have hfc : (insert v e.1).card = 3 := by rw [Finset.card_insert_of_notMem hve, e.2.2.1]
  let s : Section34CompactSimplexIndex K 3 :=
    ⟨insert u e.1, K.down_closed t.2.1 hsu (Finset.insert_nonempty _ _), hsc⟩
  let f : Section34CompactSimplexIndex K 3 :=
    ⟨insert v e.1, K.down_closed t.2.1 hfv (Finset.insert_nonempty _ _), hfc⟩
  have hsf : s ≠ f := by
    intro h
    have hval : insert u e.1 = insert v e.1 := congrArg Subtype.val h
    have humem : u ∈ insert v e.1 := hval ▸ Finset.mem_insert_self u e.1
    rcases Finset.mem_insert.mp humem with huv' | hue'
    · exact huv huv'
    · exact hue hue'
  have hinc {a b : Finset E3} (hab : a ⊆ b) : Section34Incident a b :=
    (Finset.coe_subset.mpr hab).trans (subset_convexHull ℝ _)
  refine ⟨s, f, hsf, hinc (Finset.subset_insert _ _), hinc (Finset.subset_insert _ _),
    hinc hsu, hinc hfv, ?_⟩
  intro g heg hgt
  have heg' : e.1 ⊆ g.1 := compact_subset_of_incident K e.2.1 g.2.1 heg
  have hgt' : g.1 ⊆ t.1 := compact_subset_of_incident K g.2.1 t.2.1 hgt
  have hgc : (g.1 \ e.1).card = 1 := by
    rw [Finset.card_sdiff_of_subset heg', g.2.2, e.2.2.1]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hgc
  have hzg : z ∈ g.1 \ e.1 := by rw [hz]; exact Finset.mem_singleton_self z
  have hzg' := (Finset.mem_sdiff.mp hzg).1
  have hze := (Finset.mem_sdiff.mp hzg).2
  have hzt : z ∈ t.1 \ e.1 := Finset.mem_sdiff.mpr ⟨hgt' hzg', hze⟩
  have hgeq : insert z e.1 = g.1 := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨hzg', heg'⟩)
    (by rw [Finset.card_insert_of_notMem hze, e.2.2.1, g.2.2])
  rw [hrest] at hzt
  rcases Finset.mem_insert.mp hzt with hzu | hzv
  · left
    apply Subtype.ext
    change g.1 = insert u e.1
    rw [← hgeq, hzu]
  · right
    apply Subtype.ext
    change g.1 = insert v e.1
    rw [← hgeq, Finset.mem_singleton.mp hzv]

open Classical in
theorem compactDualCutBoundary_faceArc_eq_iUnion_markedPoint
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (a : Section34CompactArcIndex K K) :
    compactDualCutBoundary M K hKM (.faceArc a) =
      ⋃ (p : Section34CompactMarkIndex K K)
        (_ : Section34CompactCutStep (.markedPoint p) (.faceArc a)),
          compactDualCutCell M K hKM (.markedPoint p) := by
  obtain ⟨e, f, hef, hes, hfs, hwe, hwf, hall⟩ :=
    exists_section34CompactEdgeIndex_pair_of_incident (IsSubdivision.refl K)
      ((Set.toFinite M.faces).subset hKM) a.1.1 a.1.2 a.2
  let v := a.1.2.1.centroid ℝ id
  have hvw : v ∈ a.1.2.1 := by
    rw [← singleton_centroid_eq_compactVertexIndex a.1.2]
    exact Finset.mem_singleton_self _
  obtain ⟨u, hvu, heu⟩ := compact_edge_other_vertex e.1 e.2.2.1 (hwe hvw)
  obtain ⟨z, hvz, hfz⟩ := compact_edge_other_vertex f.1 f.2.2.1 (hwf hvw)
  have hus : u ∈ a.1.1.1 :=
    compact_subset_of_incident K e.2.1 a.1.1.2.1 hes (by rw [heu]; simp)
  have hzs : z ∈ a.1.1.1 :=
    compact_subset_of_incident K f.2.1 a.1.1.2.1 hfs (by rw [hfz]; simp)
  have huz : u ≠ z := by
    intro h
    apply hef
    apply Subtype.ext
    rw [heu, hfz, h]
  let p : Section34CompactMarkIndex K K := ⟨(a.1.1, e), hes⟩
  let q : Section34CompactMarkIndex K K := ⟨(a.1.1, f), hfs⟩
  have hpstep : Section34CompactCutStep (.markedPoint p) (.faceArc a) := ⟨rfl, hwe⟩
  have hqstep : Section34CompactCutStep (.markedPoint q) (.faceArc a) := ⟨rfl, hwf⟩
  have hbd : compactDualCutBoundary M K hKM (.faceArc a) =
      compactDualCutCell M K hKM (.markedPoint p) ∪
        compactDualCutCell M K hKM (.markedPoint q) := by
    rw [compactDualCutBoundary_faceArc_eq_pair M K hKM a hus hzs hvu hvz huz,
      compactDualCutCell_markedPoint_eq_singleton M K hKM p,
      compactDualCutCell_markedPoint_eq_singleton M K hKM q]
    simp only [p, q, heu, hfz, v]
    ext x
    simp only [mem_insert_iff, mem_singleton_iff, mem_union]
  rw [hbd]
  apply Subset.antisymm
  · exact union_subset (subset_iUnion₂_of_subset p hpstep subset_rfl)
      (subset_iUnion₂_of_subset q hqstep subset_rfl)
  · refine iUnion₂_subset fun r hr => ?_
    change r.1.1 = a.1.1 ∧ a.1.2.1 ⊆ r.1.2.1 at hr
    have hin : Section34Incident r.1.2.1 a.1.1.1 := by simpa only [hr.1] using r.2
    rcases hall r.1.2 hin hr.2 with he | hf
    · have hrp : r = p := Subtype.ext (Prod.ext hr.1 he)
      rw [hrp]
      exact subset_union_left
    · have hrq : r = q := Subtype.ext (Prod.ext hr.1 hf)
      rw [hrq]
      exact subset_union_right

open Classical in
theorem compactDualCutBoundary_edgeArc_eq_iUnion_markedPoint
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (i : Section34CompactEdgeArcIndex K K) :
    compactDualCutBoundary M K hKM (.edgeArc i) =
      ⋃ (p : Section34CompactMarkIndex K K)
        (_ : Section34CompactCutStep (.markedPoint p) (.edgeArc i)),
          compactDualCutCell M K hKM (.markedPoint p) := by
  obtain ⟨s, f, hsf, hes, hef, hst, hft, hall⟩ := compact_triangles_at_edge K i
  let p : Section34CompactMarkIndex K K := ⟨(s, i.1.2), hes⟩
  let q : Section34CompactMarkIndex K K := ⟨(f, i.1.2), hef⟩
  have hpstep : Section34CompactCutStep (.markedPoint p) (.edgeArc i) := ⟨rfl, hst⟩
  have hqstep : Section34CompactCutStep (.markedPoint q) (.edgeArc i) := ⟨rfl, hft⟩
  have hbd : compactDualCutBoundary M K hKM (.edgeArc i) =
      compactDualCutCell M K hKM (.markedPoint p) ∪
        compactDualCutCell M K hKM (.markedPoint q) := by
    rw [compactDualCutBoundary_edgeArc_eq_pair M K hKM i s f hes hef hst hft hsf,
      compactDualCutCell_markedPoint_eq_singleton M K hKM p,
      compactDualCutCell_markedPoint_eq_singleton M K hKM q]
    ext x
    simp only [p, q, mem_insert_iff, mem_singleton_iff, mem_union]
  rw [hbd]
  apply Subset.antisymm
  · exact union_subset (subset_iUnion₂_of_subset p hpstep subset_rfl)
      (subset_iUnion₂_of_subset q hqstep subset_rfl)
  · refine iUnion₂_subset fun r hr => ?_
    change r.1.2 = i.1.2 ∧ Section34Incident r.1.1.1 i.1.1.1 at hr
    have hin : Section34Incident i.1.2.1 r.1.1.1 := by simpa only [hr.1] using r.2
    rcases hall r.1.1 hin hr.2 with hs | hf
    · have hrp : r = p := Subtype.ext (Prod.ext hs hr.1)
      rw [hrp]
      exact subset_union_left
    · have hrq : r = q := Subtype.ext (Prod.ext hf hr.1)
      rw [hrq]
      exact subset_union_right

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualArcBoundary.lean ======
