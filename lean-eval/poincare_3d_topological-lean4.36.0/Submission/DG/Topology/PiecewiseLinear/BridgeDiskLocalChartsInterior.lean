-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/BridgeDiskTriangulation.lean, DifferentialGeometry/Topology/PiecewiseLinear/BridgeDiskLinks.lean, DifferentialGeometry/Topology/PiecewiseLinear/BridgeDiskLinkTraces.lean, DifferentialGeometry/Topology/PiecewiseLinear/BridgeDiskLocalCharts.lean, DifferentialGeometry/Topology/PiecewiseLinear/BridgeDiskLocalChartsInterior.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.BridgeArcShrinking
import Submission.DG.Topology.PiecewiseLinear.ComplexUnion
import Submission.DG.Topology.PiecewiseLinear.LinkSubspace

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BridgeDiskTriangulation.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem singleton_mem_faces_of_restrict_space_singleton
    (K : Geometry.SimplicialComplex ℝ E) {x : E}
    (hx : (restrict K {x}).space = {x}) : {x} ∈ K.faces := by
  obtain ⟨s, hs, _⟩ := (restrict K {x}).mem_space_iff.mp (hx.symm ▸ mem_singleton x)
  obtain ⟨v, hv⟩ := (restrict K {x}).nonempty_of_mem_faces hs
  have hvx : v = x := hs.2 (subset_convexHull ℝ (s : Set E) hv)
  subst v
  exact K.down_closed hs.1 (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty x)

open Classical in
theorem IsBridgeDisk.exists_compatible_triangulation
    {C A B : Set E} {a b x : E} (h : IsBridgeDisk C A B a b)
    (hC : IsPolyhedron C) (hx : x ∈ B ∩ frontier C) :
    ∃ T : Geometry.SimplicialComplex ℝ E, T.faces.Finite ∧ C ⊆ interior T.space ∧
      (restrict T C).space = C ∧ (restrict T B).space = B ∧
      (restrict T A).space = A ∧ (restrict T (B ∩ frontier C)).space = B ∩ frontier C ∧
      {a} ∈ T.faces ∧ {b} ∈ T.faces ∧ {x} ∈ T.faces := by
  have hcopy := h
  obtain ⟨q, hq, hBC, hbase, _, _, _⟩ := hcopy
  have hB : IsPLBall 2 B := ⟨q, hq⟩
  obtain ⟨γ, hγ, _, _⟩ := h.exists_parametrization
  have hA : IsPLBall 1 A := (isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hγ
  have hAB : A ⊆ B := by
    rw [← hbase]
    exact (image_mono (s := standardTriangleBase) (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (fun _ hz => hz.1)).trans hq.image_eq.subset
  have ha : a ∈ C := h.subset (h.inter_frontier.symm.subset (Or.inl rfl)).1
  have hb : b ∈ C := h.subset (h.inter_frontier.symm.subset (Or.inr rfl)).1
  obtain ⟨N, hN, hCN, _⟩ := exists_isPolyhedron_neighborhood hC.isCompact isOpen_univ
    (subset_univ C)
  obtain ⟨K, hKfin, hKN⟩ := hN.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  let Q : Fin 7 → Set E := ![C, B, A, B ∩ frontier C, {a}, {b}, {x}]
  have hQ : ∀ i, IsPolyhedron (Q i) := by
    intro i
    fin_cases i <;> dsimp [Q]
    · exact hC
    · exact hB.isPolyhedron
    · exact hA.isPolyhedron
    · exact h.isPLBall_inter_frontier.isPolyhedron
    · exact (isPLBall_zero_iff.mpr ⟨a, rfl⟩).isPolyhedron
    · exact (isPLBall_zero_iff.mpr ⟨b, rfl⟩).isPolyhedron
    · exact (isPLBall_zero_iff.mpr ⟨x, rfl⟩).isPolyhedron
  have hQC : ∀ i, Q i ⊆ C := by
    intro i
    fin_cases i <;> dsimp [Q]
    · exact Subset.rfl
    · exact hBC
    · exact hAB.trans hBC
    · exact inter_subset_left.trans hBC
    · exact singleton_subset_iff.mpr ha
    · exact singleton_subset_iff.mpr hb
    · exact singleton_subset_iff.mpr (hBC hx.1)
  obtain ⟨T, hTK, hTfin, hQT⟩ := exists_isSubdivision_subcomplexes K Q hQ
    (fun i => (hQC i).trans (hCN.trans (interior_subset.trans hKN.symm.subset)))
  have hres : ∀ i, (restrict T (Q i)).space = Q i :=
    fun i => restrict_space_of_eq_biUnion T (Q i) (hQT i)
  refine ⟨T, hTfin, ?_, hres 0, hres 1, hres 2, hres 3,
    singleton_mem_faces_of_restrict_space_singleton T (hres 4),
    singleton_mem_faces_of_restrict_space_singleton T (hres 5),
    singleton_mem_faces_of_restrict_space_singleton T (hres 6)⟩
  rw [hTK.space_eq, hKN]
  exact hCN

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BridgeDiskTriangulation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BridgeDiskLinks.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem geometricLink_space_inter_of_subcomplex_space_eq
    (T K L R : Geometry.SimplicialComplex ℝ E)
    (hKT : K.faces ⊆ T.faces) (hLT : L.faces ⊆ T.faces) (hRT : R.faces ⊆ T.faces)
    (hR : R.space = K.space ∩ L.space) (x : E) :
    (SimplicialComplex.geometricLink R {x}).space =
      (SimplicialComplex.geometricLink K {x}).space ∩
        (SimplicialComplex.geometricLink L {x}).space := by
  have hcompat := fun s (hs : s ∈ K.faces) t (ht : t ∈ L.faces) =>
    T.inter_subset_convexHull (hKT hs) (hLT ht)
  have heq : R = intersectionComplex K L := eq_of_faces_subset_of_space_eq R _ T hRT
    (fun _ hs => hKT hs.1) (hR.trans (intersectionComplex_space K L hcompat).symm)
  rw [heq, geometricLink_intersectionComplex]
  apply intersectionComplex_space
  intro s hs t ht
  exact (SimplicialComplex.geometricLink T {x}).inter_subset_convexHull
    ⟨hs.1, hs.2.1, hKT hs.2.2⟩ ⟨ht.1, ht.2.1, hLT ht.2.2⟩

open Classical in
theorem geometricLink_space_union_of_subcomplex_space_eq
    (T K L R : Geometry.SimplicialComplex ℝ E)
    (hKT : K.faces ⊆ T.faces) (hLT : L.faces ⊆ T.faces) (hRT : R.faces ⊆ T.faces)
    (hR : R.space = K.space ∪ L.space) (x : E) :
    (SimplicialComplex.geometricLink R {x}).space =
      (SimplicialComplex.geometricLink K {x}).space ∪
        (SimplicialComplex.geometricLink L {x}).space := by
  have hcompat := fun s (hs : s ∈ K.faces) t (ht : t ∈ L.faces) =>
    T.inter_subset_convexHull (hKT hs) (hLT ht)
  have heq : R = unionComplex K L hcompat := eq_of_faces_subset_of_space_eq R _ T hRT
    (fun _ hs => hs.elim (fun hs => hKT hs) (fun hs => hLT hs))
    (hR.trans (unionComplex_space K L hcompat).symm)
  rw [heq]
  exact geometricLink_space_unionComplex K L hcompat {x}

open Classical in
theorem geometricLink_space_eq_empty_of_finite_space
    (K : Geometry.SimplicialComplex ℝ E) (hK : K.space.Finite) (x : E) :
    (SimplicialComplex.geometricLink K {x}).space = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  have hseg : segment ℝ x y ⊆ K.space := by
    rw [segment_eq_image_lineMap]
    rintro z ⟨t, ht, rfl⟩
    simpa only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm] using
      mem_convexHull_insert_of_mem_geometricLink_space K hy ht.1 ht.2
  have hsingle := (convex_segment x y).isPreconnected.isDiscrete_iff_subsingleton.mp
    (hK.subset hseg).isDiscrete
  have hxy := hsingle (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  exact notMem_geometricLink_space K (hxy ▸ hy)

open Classical in
theorem geometricLink_space_eq_empty_of_notMem_space
    (K : Geometry.SimplicialComplex ℝ E) {x : E} (hx : x ∉ K.space) :
    (SimplicialComplex.geometricLink K {x}).space = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  exact hx (by simpa only [zero_smul, add_zero] using
    mem_convexHull_insert_of_mem_geometricLink_space K hy (t := 0) le_rfl zero_le_one)

variable [FiniteDimensional ℝ E]

theorem IsBridgeDisk.exists_frontier_parametrization
    {C A B : Set E} {a b : E} (h : IsBridgeDisk C A B a b) :
    ∃ δ : ℝ → E, IsPLHomeomorphOn δ (Icc 0 1) (B ∩ frontier C) ∧ δ 0 = a ∧ δ 1 = b := by
  classical
  have hcopy := h
  obtain ⟨q, hq, _, _, _, _, _⟩ := hcopy
  have hB : IsPLBall 2 B := ⟨q, hq⟩
  obtain ⟨K, hKfin, hKB⟩ := hB.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := h.exists_parametrization
  have hbd := h.boundary_eq K hKB
  obtain ⟨R, δ, hδ, hδ0, hδ1, hAR, hmeet⟩ := exists_complementary_arc_of_isPLSphere_one
    (isPLSphere_boundaryComplex_space_of_isPLBall K (hKB.symm ▸ hB)) hγ
    (hbd.symm ▸ subset_union_left)
  have hAB : A ⊆ B := (subset_union_left.trans hbd.symm.subset).trans
    ((boundaryComplex_space_subset 2 K).trans hKB.subset)
  have hR : R = B ∩ frontier C := by
    rw [hγ0, hγ1] at hmeet
    ext x
    have hc := Set.ext_iff.mp (hAR.trans hbd) x
    have hm := Set.ext_iff.mp hmeet x
    have hi := Set.ext_iff.mp h.inter_frontier x
    simp only [mem_union, mem_inter_iff] at hc hm hi ⊢
    constructor
    · intro hx
      by_cases hxA : x ∈ A
      · exact ⟨hAB hxA, (hi.mpr (hm.mp ⟨hxA, hx⟩)).2⟩
      · exact (hc.mp (Or.inr hx)).resolve_left hxA
    · intro hx
      by_cases hxA : x ∈ A
      · exact (hm.mpr (hi.mp ⟨hxA, hx.2⟩)).2
      · exact (hc.mpr (Or.inr hx)).resolve_left hxA
  exact ⟨δ, hR ▸ hδ, hδ0.trans hγ0, hδ1.trans hγ1⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BridgeDiskLinks.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BridgeDiskLinkTraces.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsBridgeDisk.geometricLink_traces
    {C A B : Set E} {a b x : E} (h : IsBridgeDisk C A B a b)
    (hdim : Module.finrank ℝ E = 3) (hC : IsPLBall 3 C)
    (T K L M R : Geometry.SimplicialComplex ℝ E) [Finite T.faces]
    (hKT : K.faces ⊆ T.faces) (hLT : L.faces ⊆ T.faces)
    (hMT : M.faces ⊆ T.faces) (hRT : R.faces ⊆ T.faces)
    (hKC : K.space = C) (hLB : L.space = B) (hMA : M.space = A)
    (hRβ : R.space = B ∩ frontier C) (hCT : C ⊆ interior T.space)
    (hxT : {x} ∈ T.faces) (hxβ : x ∈ B ∩ frontier C) :
    IsPLSphere 2 (SimplicialComplex.geometricLink T {x}).space ∧
    IsPLBall 2 (SimplicialComplex.geometricLink K {x}).space ∧
    IsPLBall 1 (SimplicialComplex.geometricLink L {x}).space ∧
    (SimplicialComplex.geometricLink L {x}).space ⊆
      (SimplicialComplex.geometricLink K {x}).space ∧
    (SimplicialComplex.geometricLink L {x}).space ∩
      (boundaryComplex 2 (SimplicialComplex.geometricLink K {x})).space =
        (SimplicialComplex.geometricLink R {x}).space ∧
    (boundaryComplex 1 (SimplicialComplex.geometricLink L {x})).space =
      (SimplicialComplex.geometricLink M {x}).space ∪
        (SimplicialComplex.geometricLink R {x}).space ∧
    Disjoint (SimplicialComplex.geometricLink M {x}).space
      (SimplicialComplex.geometricLink R {x}).space ∧
    (x ∈ ({a, b} : Set E) →
      IsPLBall 0 (SimplicialComplex.geometricLink M {x}).space ∧
      IsPLBall 0 (SimplicialComplex.geometricLink R {x}).space) ∧
    (x ∉ ({a, b} : Set E) →
      (SimplicialComplex.geometricLink M {x}).space = ∅ ∧
      (SimplicialComplex.geometricLink R {x}).space =
        (boundaryComplex 1 (SimplicialComplex.geometricLink L {x})).space) := by
  let _ : Finite K.faces := ((Set.toFinite T.faces).subset hKT).to_subtype
  let _ : Finite L.faces := ((Set.toFinite T.faces).subset hLT).to_subtype
  let _ : Finite M.faces := ((Set.toFinite T.faces).subset hMT).to_subtype
  let _ : Finite R.faces := ((Set.toFinite T.faces).subset hRT).to_subtype
  have hcopy := h
  obtain ⟨q, hq, hBC, _, _, _, _⟩ := hcopy
  have hL : IsPLBall 2 L.space := hLB.symm ▸ (show IsPLBall 2 B from ⟨q, hq⟩)
  have hK : IsPLBall 3 K.space := hKC.symm ▸ hC
  have hbdK : (boundaryComplex 3 K).space = frontier C := by
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank hdim K
      hK.isCombinatorialManifoldWithBoundary, hKC]
  have hbdL := h.boundary_eq L hLB
  have hvertex (S : Geometry.SimplicialComplex ℝ E) (hST : S.faces ⊆ T.faces)
      (hxS : x ∈ S.space) : {x} ∈ S.faces := by
    by_contra hnot
    exact notMem_space_of_notMem_faces hST hxT hnot (mem_openSimplex_singleton x) hxS
  have hxK : {x} ∈ K.faces := hvertex K hKT (hKC.symm ▸ hBC hxβ.1)
  have hxL : {x} ∈ L.faces := hvertex L hLT (hLB.symm ▸ hxβ.1)
  have hxR : {x} ∈ R.faces := hvertex R hRT (hRβ.symm ▸ hxβ)
  have hKlink : IsPLBall 2 (SimplicialComplex.geometricLink K {x}).space := by
    apply (isPLBall_geometricLink_iff_mem_boundaryComplex_of_isSubdivision K K
      hK.isCombinatorialManifoldWithBoundary (IsSubdivision.refl K) hxK).mpr
    exact hbdK.symm ▸ hxβ.2
  have hLlink : IsPLBall 1 (SimplicialComplex.geometricLink L {x}).space := by
    apply (isPLBall_geometricLink_iff_mem_boundaryComplex_of_isSubdivision L L
      hL.isCombinatorialManifoldWithBoundary (IsSubdivision.refl L) hxL).mpr
    exact hbdL.symm.subset (Or.inr hxβ)
  have hLK : L.faces ⊆ K.faces := by
    intro s hs
    by_contra hnot
    exact notMem_space_of_notMem_faces hKT (hLT hs) hnot
      (centroid_mem_openSimplex (L.nonempty_of_mem_faces hs))
      (hKC.symm.subset (hBC (hLB.subset
        (L.convexHull_subset_space hs (s.centroid_mem_convexHull
          (L.nonempty_of_mem_faces hs))))))
  have hlinksub : (SimplicialComplex.geometricLink L {x}).space ⊆
      (SimplicialComplex.geometricLink K {x}).space :=
    space_mono_of_faces_subset (fun _ hs => ⟨hs.1, hs.2.1, hLK hs.2.2⟩)
  have htrace : (SimplicialComplex.geometricLink L {x}).space ∩
      (boundaryComplex 2 (SimplicialComplex.geometricLink K {x})).space =
        (SimplicialComplex.geometricLink R {x}).space := by
    rw [← geometricLink_boundaryComplex (n := 2)]
    exact (geometricLink_space_inter_of_subcomplex_space_eq T L (boundaryComplex 3 K) R
      hLT ((boundaryComplex_faces_subset 3 K).trans hKT) hRT
      (by rw [hRβ, hLB, hbdK]) x).symm
  have hlinkbd : (boundaryComplex 1 (SimplicialComplex.geometricLink L {x})).space =
      (SimplicialComplex.geometricLink M {x}).space ∪
        (SimplicialComplex.geometricLink R {x}).space := by
    rw [← geometricLink_boundaryComplex (n := 1)]
    exact geometricLink_space_union_of_subcomplex_space_eq T M R (boundaryComplex 2 L)
      hMT hRT ((boundaryComplex_faces_subset 2 L).trans hLT)
      (by rw [hbdL, hMA, hRβ]) x
  have hAB : A ⊆ B := (subset_union_left.trans hbdL.symm.subset).trans
    ((boundaryComplex_space_subset 2 L).trans hLB.subset)
  have hAβ : A ∩ (B ∩ frontier C) = {a, b} := by
    calc
      A ∩ (B ∩ frontier C) = A ∩ frontier C := by
        ext y
        exact ⟨fun hy => ⟨hy.1, hy.2.2⟩, fun hy => ⟨hy.1, hAB hy.1, hy.2⟩⟩
      _ = {a, b} := h.inter_frontier
  have hdis : Disjoint (SimplicialComplex.geometricLink M {x}).space
      (SimplicialComplex.geometricLink R {x}).space := by
    let I := restrict M R.space
    have hI : I.space = M.space ∩ R.space :=
      restrict_space_eq_inter_of_faces_subset T M R hMT hRT
    have hIfin : I.space.Finite := by
      rw [hI, hMA, hRβ, hAβ]
      exact (finite_singleton b).insert a
    rw [disjoint_iff_inter_eq_empty,
      ← geometricLink_space_inter_of_subcomplex_space_eq T M R I hMT hRT
        ((restrict_faces_subset M R.space).trans hMT) hI x]
    exact geometricLink_space_eq_empty_of_finite_space I hIfin x
  refine ⟨isPLSphere_geometricLink_of_mem_nhds hdim T hxT
    (mem_interior_iff_mem_nhds.mp (hCT (hBC hxβ.1))), hKlink, hLlink,
    hlinksub, htrace, hlinkbd, hdis, ?_, ?_⟩
  · intro hxends
    obtain ⟨γ, hγ, hγ0, hγ1⟩ := h.exists_parametrization
    obtain ⟨δ, hδ, hδ0, hδ1⟩ := h.exists_frontier_parametrization
    have hM : IsPLBall 1 M.space := hMA.symm ▸
      (isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hγ
    have hR : IsPLBall 1 R.space := hRβ.symm ▸ h.isPLBall_inter_frontier
    have hMbd : (boundaryComplex 1 M).space = {a, b} := by
      rw [boundaryComplex_space_of_parametrized_Icc M zero_lt_one (hMA.symm ▸ hγ), hγ0, hγ1]
    have hRbd : (boundaryComplex 1 R).space = {a, b} := by
      rw [boundaryComplex_space_of_parametrized_Icc R zero_lt_one (hRβ.symm ▸ hδ), hδ0, hδ1]
    have hxM : {x} ∈ M.faces := hvertex M hMT (boundaryComplex_space_subset 1 M
      (hMbd.symm ▸ hxends))
    exact ⟨(isPLBall_geometricLink_iff_mem_boundaryComplex_of_isSubdivision M M
      hM.isCombinatorialManifoldWithBoundary (IsSubdivision.refl M) hxM).mpr
        (hMbd.symm ▸ hxends),
      (isPLBall_geometricLink_iff_mem_boundaryComplex_of_isSubdivision R R
        hR.isCombinatorialManifoldWithBoundary (IsSubdivision.refl R) hxR).mpr
        (hRbd.symm ▸ hxends)⟩
  · intro hxends
    have hxM : x ∉ M.space := by
      intro hx
      exact hxends (h.inter_frontier.subset ⟨hMA.subset hx, hxβ.2⟩)
    have hempty := geometricLink_space_eq_empty_of_notMem_space M hxM
    exact ⟨hempty, by simpa only [hempty, empty_union] using hlinkbd.symm⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BridgeDiskLinkTraces.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BridgeDiskLocalCharts.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
open Classical in
theorem eventually_mem_cone_geometricLink_iff
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {x : E} (hx : {x} ∈ K.faces) :
    ∀ᶠ z in 𝓝 x, z ∈ coneSet x (SimplicialComplex.geometricLink K {x}).space ↔ z ∈ K.space := by
  rw [← coneComplex_space_eq_coneSet (isConeBase_geometricLink K),
    ← closedStar_eq_coneComplex_space K hx]
  exact eventually_mem_closedStar_iff K x

open Classical in
theorem IsBridgeDisk.exists_conical_endpoint_model
    {C A B : Set E} {a b x : E} (h : IsBridgeDisk C A B a b)
    (hdim : Module.finrank ℝ E = 3) (hC : IsPLBall 3 C) (hxends : x ∈ ({a, b} : Set E)) :
    ∃ (S : Geometry.SimplicialComplex ℝ E) (D J : Set E)
      (r : (Fin 3 → ℝ) → E) (η : ℝ → E),
      S.faces.Finite ∧ IsConeBase x S ∧ IsPLSphere 2 S.space ∧ coneSet x S.space ∈ 𝓝 x ∧
      D ⊆ S.space ∧ IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
      IsPLHomeomorphOn η (Icc 0 1) J ∧ J ⊆ D ∧
      J ∩ (r '' stdSimplexBoundary 2) = {η 0} ∧
      (∀ᶠ z in 𝓝 x, z ∈ coneSet x D ↔ z ∈ C) ∧
      (∀ᶠ z in 𝓝 x, z ∈ coneSet x (r '' stdSimplexBoundary 2) ↔ z ∈ frontier C) ∧
      (∀ᶠ z in 𝓝 x, z ∈ coneSet x J ↔ z ∈ B) ∧
      (∀ᶠ z in 𝓝 x, z ∈ segment ℝ x (η 0) ↔ z ∈ B ∩ frontier C) ∧
      (∀ᶠ z in 𝓝 x, z ∈ segment ℝ x (η 1) ↔ z ∈ A) := by
  have hxA : x ∈ A := (h.inter_frontier.symm.subset hxends).1
  have hxfront : x ∈ frontier C := (h.inter_frontier.symm.subset hxends).2
  have hcopy := h
  obtain ⟨q, hq, hBC, hbase, _, _, _⟩ := hcopy
  have hAB : A ⊆ B := by
    rw [← hbase]
    exact (image_mono (s := standardTriangleBase) (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (fun _ hz => hz.1)).trans hq.image_eq.subset
  have hxβ : x ∈ B ∩ frontier C := ⟨hAB hxA, hxfront⟩
  obtain ⟨T, hTfin, hCT, hTC, hTB, hTA, hTβ, _, _, hxT⟩ :=
    h.exists_compatible_triangulation hC.isPolyhedron hxβ
  let _ : Finite T.faces := hTfin.to_subtype
  let K := restrict T C
  let L := restrict T B
  let M := restrict T A
  let R := restrict T (B ∩ frontier C)
  let _ : Finite K.faces := (restrict_faces_finite T C).to_subtype
  let _ : Finite L.faces := (restrict_faces_finite T B).to_subtype
  let _ : Finite M.faces := (restrict_faces_finite T A).to_subtype
  let _ : Finite R.faces := (restrict_faces_finite T (B ∩ frontier C)).to_subtype
  obtain ⟨hS, hD, hJ, hJD, htrace, hbdJ, hdis, hends, _⟩ := h.geometricLink_traces hdim hC
    T K L M R (restrict_faces_subset T C) (restrict_faces_subset T B)
    (restrict_faces_subset T A) (restrict_faces_subset T (B ∩ frontier C))
    hTC hTB hTA hTβ hCT hxT hxβ
  obtain ⟨hM0, hR0⟩ := hends hxends
  obtain ⟨u, hu⟩ := isPLBall_zero_iff.mp hR0
  obtain ⟨v, hv⟩ := isPLBall_zero_iff.mp hM0
  have huv : u ≠ v := by
    intro heq
    exact Set.disjoint_left.mp hdis (hv.symm ▸ mem_singleton v)
      (hu.symm ▸ (show v ∈ ({u} : Set E) from heq ▸ mem_singleton u))
  have hbd : (boundaryComplex 1 (SimplicialComplex.geometricLink L {x})).space = {u, v} := by
    rw [hbdJ, hv, hu]
    ext z
    simp only [mem_union, mem_singleton_iff, mem_insert_iff]
    exact or_comm
  obtain ⟨η, hη, hη0, hη1⟩ := exists_isPLHomeomorphOn_Icc_with_boundary_endpoints
    (SimplicialComplex.geometricLink L {x}) hJ hbd
  obtain ⟨r, hr⟩ := hD
  have hrbd := hr.image_stdSimplexBoundary_eq_boundaryComplex
    (SimplicialComplex.geometricLink K {x}) rfl
  have hxK : {x} ∈ K.faces := ⟨hxT, by simpa using hBC hxβ.1⟩
  have hxL : {x} ∈ L.faces := ⟨hxT, by simpa using hxβ.1⟩
  have hxM : {x} ∈ M.faces := ⟨hxT, by simpa using hxA⟩
  have hxR : {x} ∈ R.faces := ⟨hxT, by simpa using hxβ⟩
  have hK : IsPLBall 3 K.space := hTC.symm ▸ hC
  have hfront : (boundaryComplex 3 K).space = frontier C := by
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank hdim K
      hK.isCombinatorialManifoldWithBoundary, hTC]
  have hxfrontK : {x} ∈ (boundaryComplex 3 K).faces := by
    by_contra hnot
    exact notMem_space_of_notMem_faces (boundaryComplex_faces_subset 3 K) hxK hnot
      (mem_openSimplex_singleton x) (hfront.symm ▸ hxfront)
  have hsegR : coneSet x (SimplicialComplex.geometricLink R {x}).space = segment ℝ x (η 0) := by
    rw [hu, hη0, coneSet_eq_iUnion_segment (singleton_nonempty u), biUnion_singleton]
  have hsegM : coneSet x (SimplicialComplex.geometricLink M {x}).space = segment ℝ x (η 1) := by
    rw [hv, hη1, coneSet_eq_iUnion_segment (singleton_nonempty v), biUnion_singleton]
  refine ⟨SimplicialComplex.geometricLink T {x},
    (SimplicialComplex.geometricLink K {x}).space,
    (SimplicialComplex.geometricLink L {x}).space, r, η,
    (hTfin.subset (geometricLink_faces_subset T {x})), isConeBase_geometricLink T,
    hS, ?_, space_mono_of_faces_subset (fun _ hs => ⟨hs.1, hs.2.1, hs.2.2.1⟩),
    hr, hη, hJD, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← coneComplex_space_eq_coneSet (isConeBase_geometricLink T),
      ← closedStar_eq_coneComplex_space T hxT]
    exact closedStar_mem_nhds T (mem_interior_iff_mem_nhds.mp (hCT (hBC hxβ.1)))
  · rw [hrbd, htrace, hu, hη0]
  · simpa only [K, hTC] using eventually_mem_cone_geometricLink_iff K hxK
  · rw [hrbd, ← geometricLink_boundaryComplex (n := 2)]
    simpa only [hfront] using eventually_mem_cone_geometricLink_iff (boundaryComplex 3 K) hxfrontK
  · simpa only [L, hTB] using eventually_mem_cone_geometricLink_iff L hxL
  · rw [← hsegR]
    simpa only [R, hTβ] using eventually_mem_cone_geometricLink_iff R hxR
  · rw [← hsegM]
    simpa only [M, hTA] using eventually_mem_cone_geometricLink_iff M hxM

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BridgeDiskLocalCharts.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BridgeDiskLocalChartsInterior.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsBridgeDisk.exists_conical_frontier_model
    {C A B : Set E} {a b x : E} (h : IsBridgeDisk C A B a b)
    (hdim : Module.finrank ℝ E = 3) (hC : IsPLBall 3 C)
    (hxβ : x ∈ B ∩ frontier C) (hxends : x ∉ ({a, b} : Set E)) :
    ∃ (S : Geometry.SimplicialComplex ℝ E) (D J : Set E)
      (r : (Fin 3 → ℝ) → E) (η : ℝ → E),
      S.faces.Finite ∧ IsConeBase x S ∧ IsPLSphere 2 S.space ∧ coneSet x S.space ∈ 𝓝 x ∧
      D ⊆ S.space ∧ IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
      IsPLHomeomorphOn η (Icc 0 1) J ∧ J ⊆ D ∧
      J ∩ (r '' stdSimplexBoundary 2) = {η 0, η 1} ∧
      (∀ᶠ z in 𝓝 x, z ∈ coneSet x D ↔ z ∈ C) ∧
      (∀ᶠ z in 𝓝 x, z ∈ coneSet x (r '' stdSimplexBoundary 2) ↔ z ∈ frontier C) ∧
      (∀ᶠ z in 𝓝 x, z ∈ coneSet x J ↔ z ∈ B) ∧
      (∀ᶠ z in 𝓝 x, z ∈ segment ℝ x (η 0) ∪ segment ℝ x (η 1) ↔
        z ∈ B ∩ frontier C) ∧ Aᶜ ∈ 𝓝 x := by
  obtain ⟨T, hTfin, hCT, hTC, hTB, hTA, hTβ, _, _, hxT⟩ :=
    h.exists_compatible_triangulation hC.isPolyhedron hxβ
  let _ : Finite T.faces := hTfin.to_subtype
  let K := restrict T C
  let L := restrict T B
  let M := restrict T A
  let R := restrict T (B ∩ frontier C)
  let _ : Finite K.faces := (restrict_faces_finite T C).to_subtype
  let _ : Finite L.faces := (restrict_faces_finite T B).to_subtype
  let _ : Finite M.faces := (restrict_faces_finite T A).to_subtype
  let _ : Finite R.faces := (restrict_faces_finite T (B ∩ frontier C)).to_subtype
  obtain ⟨hS, hD, hJ, hJD, htrace, _, _, _, hinner⟩ := h.geometricLink_traces hdim hC
    T K L M R (restrict_faces_subset T C) (restrict_faces_subset T B)
    (restrict_faces_subset T A) (restrict_faces_subset T (B ∩ frontier C))
    hTC hTB hTA hTβ hCT hxT hxβ
  obtain ⟨_, hRbd⟩ := hinner hxends
  obtain ⟨η, hη⟩ := exists_isPLHomeomorphOn_Icc_of_isPLBall_one hJ
  have hηbd := boundaryComplex_space_of_parametrized_Icc
    (SimplicialComplex.geometricLink L {x}) zero_lt_one hη
  obtain ⟨r, hr⟩ := hD
  have hrbd := hr.image_stdSimplexBoundary_eq_boundaryComplex
    (SimplicialComplex.geometricLink K {x}) rfl
  have hcopy := h
  obtain ⟨q, hq, hBC, _, _, _, _⟩ := hcopy
  have hxK : {x} ∈ K.faces := ⟨hxT, by simpa using hBC hxβ.1⟩
  have hxL : {x} ∈ L.faces := ⟨hxT, by simpa using hxβ.1⟩
  have hxR : {x} ∈ R.faces := ⟨hxT, by simpa using hxβ⟩
  have hK : IsPLBall 3 K.space := hTC.symm ▸ hC
  have hfront : (boundaryComplex 3 K).space = frontier C := by
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank hdim K
      hK.isCombinatorialManifoldWithBoundary, hTC]
  have hxfrontK : {x} ∈ (boundaryComplex 3 K).faces := by
    by_contra hnot
    exact notMem_space_of_notMem_faces (boundaryComplex_faces_subset 3 K) hxK hnot
      (mem_openSimplex_singleton x) (hfront.symm ▸ hxβ.2)
  have hsegR : coneSet x (SimplicialComplex.geometricLink R {x}).space =
      segment ℝ x (η 0) ∪ segment ℝ x (η 1) := by
    rw [hRbd, hηbd, coneSet_eq_iUnion_segment (show ({η 0, η 1} : Set E).Nonempty from
      ⟨η 0, Or.inl rfl⟩), biUnion_pair]
  refine ⟨SimplicialComplex.geometricLink T {x},
    (SimplicialComplex.geometricLink K {x}).space,
    (SimplicialComplex.geometricLink L {x}).space, r, η,
    (hTfin.subset (geometricLink_faces_subset T {x})), isConeBase_geometricLink T,
    hS, ?_, space_mono_of_faces_subset (fun _ hs => ⟨hs.1, hs.2.1, hs.2.2.1⟩),
    hr, hη, hJD, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← coneComplex_space_eq_coneSet (isConeBase_geometricLink T),
      ← closedStar_eq_coneComplex_space T hxT]
    exact closedStar_mem_nhds T (mem_interior_iff_mem_nhds.mp (hCT (hBC hxβ.1)))
  · rw [hrbd, htrace, hRbd, hηbd]
  · simpa only [K, hTC] using eventually_mem_cone_geometricLink_iff K hxK
  · rw [hrbd, ← geometricLink_boundaryComplex (n := 2)]
    simpa only [hfront] using eventually_mem_cone_geometricLink_iff (boundaryComplex 3 K) hxfrontK
  · simpa only [L, hTB] using eventually_mem_cone_geometricLink_iff L hxL
  · rw [← hsegR]
    simpa only [R, hTβ] using eventually_mem_cone_geometricLink_iff R hxR
  · obtain ⟨γ, hγ, _, _⟩ := h.exists_parametrization
    exact ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hγ).isPolyhedron.isClosed.isOpen_compl
      |>.mem_nhds
      (fun hx => hxends (h.inter_frontier.subset ⟨hx, hxβ.2⟩))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BridgeDiskLocalChartsInterior.lean ======
