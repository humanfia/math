-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/CommonCircleDerivedNeighborhood.lean, DifferentialGeometry/Topology/PiecewiseLinear/CircleArcNeighborhood.lean, DifferentialGeometry/Topology/PiecewiseLinear/CrossingTraceArcNeighborhood.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.DerivedNeighborhoodRestriction
import Submission.DG.Topology.PiecewiseLinear.SubcomplexMesh
import Submission.DG.Topology.PiecewiseLinear.DerivedNeighborhoodPolygon
import Submission.DG.Topology.PiecewiseLinear.DisplacedArcConnected
import Submission.DG.Topology.PiecewiseLinear.ManifoldRelativeTopology
import Submission.DG.Topology.PiecewiseLinear.CrossingTraceCircles
import Submission.DG.Topology.PiecewiseLinear.PLSphereLocallyPlanar
import Submission.DG.Topology.PiecewiseLinear.ExistsGeneralPositionSolidTorusRelative
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.BranchDeletion

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CommonCircleDerivedNeighborhood.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_common_derivedNeighborhood_with_surface_traces
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {J S₀ S₁ U : Set E}
    (hJ : IsPolyhedron J) (hS₀ : IsPolyhedron S₀) (hS₁ : IsPolyhedron S₁)
    (hJK : J ⊆ K.space) (hS₀K : S₀ ⊆ K.space) (hS₁K : S₁ ⊆ K.space)
    (hJS₀ : J ⊆ S₀) (hJS₁ : J ⊆ S₁) (hU : IsOpen U) (hJU : J ⊆ U) :
    ∃ R L P₀ P₁ : Geometry.SimplicialComplex ℝ E,
      R.faces.Finite ∧ L.faces.Finite ∧ P₀.faces.Finite ∧ P₁.faces.Finite ∧
      IsSubdivision R K ∧ L.space = J ∧ P₀.space = S₀ ∧ P₁.space = S₁ ∧
      P₀.faces ⊆ R.faces ∧ P₁.faces ⊆ R.faces ∧
      L.faces ⊆ P₀.faces ∧ L.faces ⊆ P₁.faces ∧
      (derivedNeighborhood R L).space ⊆ U ∧
      (derivedNeighborhood R L).space ∈ nhdsSetWithin J K.space ∧
      (derivedNeighborhood R L).space ∩ S₀ = (derivedNeighborhood P₀ L).space ∧
      (derivedNeighborhood R L).space ∩ S₁ = (derivedNeighborhood P₁ L).space := by
  classical
  obtain ⟨K₀, hK₀, hK₀fin, hS₀space⟩ :=
    exists_isSubdivision_restrict_space K hS₀ hS₀K
  let _ : Finite K₀.faces := hK₀fin.to_subtype
  have hS₁K₀ : S₁ ⊆ K₀.space := hS₁K.trans hK₀.space_eq.symm.subset
  obtain ⟨K₁, hK₁, hK₁fin, hS₁space⟩ :=
    exists_isSubdivision_restrict_space K₀ hS₁ hS₁K₀
  let _ : Finite K₁.faces := hK₁fin.to_subtype
  have hJK₁ : J ⊆ K₁.space :=
    hJK.trans (hK₀.space_eq.symm.subset.trans hK₁.space_eq.symm.subset)
  obtain ⟨R₀, hR₀, hR₀fin, hJspace⟩ :=
    exists_isSubdivision_restrict_space K₁ hJ hJK₁
  let _ : Finite R₀.faces := hR₀fin.to_subtype
  let L₀ := restrict R₀ J
  let T₀ := restrict K₀ S₀
  let T₁ := restrict K₁ S₁
  let Q₀ := restrict R₀ T₀.space
  let Q₁ := restrict R₀ T₁.space
  have hQ₀sub : IsSubdivision Q₀ T₀ :=
    (hR₀.trans hK₁).restrict T₀ (restrict_faces_subset K₀ S₀)
  have hQ₁sub : IsSubdivision Q₁ T₁ :=
    hR₀.restrict T₁ (restrict_faces_subset K₁ S₁)
  have hQ₀space : Q₀.space = S₀ := hQ₀sub.space_eq.trans hS₀space
  have hQ₁space : Q₁.space = S₁ := hQ₁sub.space_eq.trans hS₁space
  obtain ⟨δ, hδ, hthick⟩ :=
    hJ.isCompact.exists_cthickening_subset_open hU hJU
  obtain ⟨R, hR, hRfin, hdiam, hLsub⟩ :=
    exists_isSubdivision_diam_lt_restrict_isSubdivision R₀ L₀
      (restrict_faces_subset R₀ J) hδ
  let _ : Finite R.faces := hRfin.to_subtype
  let L := restrict R L₀.space
  let P₀ := restrict R Q₀.space
  let P₁ := restrict R Q₁.space
  have hLfin := restrict_faces_finite R L₀.space
  have hP₀fin := restrict_faces_finite R Q₀.space
  have hP₁fin := restrict_faces_finite R Q₁.space
  have hP₀sub : IsSubdivision P₀ Q₀ :=
    hR.restrict Q₀ (restrict_faces_subset R₀ T₀.space)
  have hP₁sub : IsSubdivision P₁ Q₁ :=
    hR.restrict Q₁ (restrict_faces_subset R₀ T₁.space)
  have hLspace : L.space = J := hLsub.space_eq.trans hJspace
  have hP₀space : P₀.space = S₀ := hP₀sub.space_eq.trans hQ₀space
  have hP₁space : P₁.space = S₁ := hP₁sub.space_eq.trans hQ₁space
  have hLP₀ : L.faces ⊆ P₀.faces := by
    rintro s ⟨hsR, hsL⟩
    exact ⟨hsR, hsL.trans (hJspace.subset.trans (hJS₀.trans hQ₀space.symm.subset))⟩
  have hLP₁ : L.faces ⊆ P₁.faces := by
    rintro s ⟨hsR, hsL⟩
    exact ⟨hsR, hsL.trans (hJspace.subset.trans (hJS₁.trans hQ₁space.symm.subset))⟩
  have hRK : IsSubdivision R K := hR.trans (hR₀.trans (hK₁.trans hK₀))
  have hNsubU : (derivedNeighborhood R L).space ⊆ U := by
    apply derivedNeighborhood_space_subset_of_forall_face
    intro s hs t ht hst z hzt
    apply hthick
    apply Metric.mem_cthickening_of_dist_le z (s.centroid ℝ id) δ J
      (hLspace.subset (L.convexHull_subset_space hs
        (s.centroid_mem_convexHull (L.nonempty_of_mem_faces hs))))
    exact ((Metric.dist_le_diam_of_mem (t.finite_toSet.isCompact_convexHull ℝ).isBounded
      hzt hst).trans_lt (hdiam t ht)).le
  have hNnhdsPoint : ∀ x ∈ J, (derivedNeighborhood R L).space ∈ 𝓝[K.space] x := by
    intro x hx
    rw [← hRK.space_eq]
    exact derivedNeighborhood_mem_nhdsWithin (restrict_faces_subset R L₀.space)
      (hLspace.symm.subset hx)
  have hNnhds : (derivedNeighborhood R L).space ∈ nhdsSetWithin J K.space := by
    choose O hOopen hxO hOsub using fun x : J => mem_nhdsWithin.mp (hNnhdsPoint x x.2)
    refine mem_nhdsSetWithin.mpr ⟨⋃ x : J, O x, isOpen_iUnion hOopen, ?_, ?_⟩
    · intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxO ⟨x, hx⟩⟩
    · rintro x ⟨hxO, hxK⟩
      obtain ⟨y, hxy⟩ := mem_iUnion.mp hxO
      exact hOsub y ⟨hxy, hxK⟩
  have htrace₀ :
      (derivedNeighborhood R L).space ∩ S₀ = (derivedNeighborhood P₀ L).space := by
    rw [← hP₀space]
    exact derivedNeighborhood_space_inter_subcomplex R P₀ L
      (restrict_faces_subset R Q₀.space)
  have htrace₁ :
      (derivedNeighborhood R L).space ∩ S₁ = (derivedNeighborhood P₁ L).space := by
    rw [← hP₁space]
    exact derivedNeighborhood_space_inter_subcomplex R P₁ L
      (restrict_faces_subset R Q₁.space)
  exact ⟨R, L, P₀, P₁, hRfin, hLfin, hP₀fin, hP₁fin, hRK, hLspace,
    hP₀space, hP₁space, restrict_faces_subset R Q₀.space,
    restrict_faces_subset R Q₁.space, hLP₀, hLP₁, hNsubU, hNnhds, htrace₀, htrace₁⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CommonCircleDerivedNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CircleArcNeighborhood.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLSphere.exists_isPLBall_one_neighborhood {S F U : Set E}
    (hS : IsPLSphere 1 S) (hF : IsPLBall 1 F) (hFS : F ⊆ S)
    (hU : IsOpen U) (hFU : F ⊆ U) :
    ∃ (A : Set E) (q : (Fin 2 → ℝ) → E),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) A ∧ A ⊆ S ∩ U ∧
      F ⊆ A ∧ A ∈ 𝓝ˢ[S] F ∧ Disjoint F (q '' stdSimplexBoundary 1) := by
  classical
  let _ : DecidableEq E := Classical.decEq _
  obtain ⟨z, hzS, hzF⟩ : ∃ z ∈ S, z ∉ F := by
    by_contra! h
    exact hF.not_isPLSphere (Subset.antisymm hFS h ▸ hS)
  let W := U \ {z}
  have hW : IsOpen W := hU.sdiff isClosed_singleton
  have hFW : F ⊆ W := fun x hx => ⟨hFU hx, fun h => hzF (h ▸ hx)⟩
  obtain ⟨K, hKfin, hKS⟩ := hS.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hFK : F ⊆ K.space := hFS.trans hKS.symm.subset
  obtain ⟨R, L, P₀, P₁, hRfin, hLfin, -, -, hRK, hLF, -, -, hP₀R, -, hLP₀, -, hNW,
      hnhds, -, -⟩ := exists_common_derivedNeighborhood_with_surface_traces K hF.isPolyhedron
      hS.isPolyhedron hS.isPolyhedron hFK hKS.symm.subset hKS.symm.subset hFS hFS hW hFW
  let _ : Finite R.faces := hRfin.to_subtype
  let _ : Finite L.faces := hLfin.to_subtype
  have hLR : L.faces ⊆ R.faces := hLP₀.trans hP₀R
  let N := derivedNeighborhood R L
  let _ : Finite N.faces := (derivedNeighborhood_faces_finite R L).to_subtype
  have hRS : R.space = S := hRK.space_eq.trans hKS
  have hNS : N.space ⊆ S := (derivedNeighborhood_space_subset R L).trans hRS.subset
  have hFN : F ⊆ N.space := by
    rw [← hLF]
    exact subcomplex_space_subset_derivedNeighborhood hLR
  have hNconn : IsConnected N.space :=
    isConnected_derivedNeighborhood_space hLR (hLF.symm ▸ hF.isConnected)
  have hNproper : N.space ⊂ S := by
    refine ⟨hNS, fun h => ?_⟩
    exact (hNW (h hzS)).2 rfl
  have hNball : IsPLBall 1 N.space :=
    hS.isPLBall_one_of_isClosed_of_isConnected_of_ssubset (isPolyhedron_space N).isClosed
      hNconn (hF.nontrivial.mono hFN) hNproper
  obtain ⟨q, hq⟩ := id hNball
  have hRman : IsCombinatorialManifold 1 R := (hRS.symm ▸ hS).isCombinatorialManifold
  have hNman : IsCombinatorialManifoldWithBoundary 1 N :=
    (show IsPLBall 1 N.space from ⟨q, hq⟩).isCombinatorialManifoldWithBoundary
  have hRbd : (boundaryComplex 1 R).space = ∅ := by
    change (⋃ t ∈ (boundaryComplex 1 R).faces, convexHull ℝ (t : Set E)) = ∅
    rw [hRman.boundaryComplex_faces_eq_empty]
    simp
  have hNbd : (boundaryComplex 1 N).space = q '' stdSimplexBoundary 1 := by
    simpa only [simplexBoundary_stdVertices_space] using
      boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex N hq
  refine ⟨N.space, q, hq, fun x hx => ⟨hNS hx, (hNW hx).1⟩, hFN, ?_, ?_⟩
  · rwa [hKS] at hnhds
  · refine disjoint_left.mpr fun x hxF hxJ => ?_
    have hlocal := derivedNeighborhood_mem_nhdsWithin hLR (hLF.symm ▸ hxF)
    have hxRbd := (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin R N
      hRman.isCombinatorialManifoldWithBoundary hNman
        (derivedNeighborhood_space_subset R L) (hFN hxF) hlocal).mp (hNbd.symm ▸ hxJ)
    simp only [hRbd, mem_empty_iff_false] at hxRbd

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CircleArcNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CrossingTraceArcNeighborhood.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_arc_neighborhood_of_finite_circle_union
    {ι : Type*} [Finite ι] (C : ι → Set E) (hC : ∀ i, IsPLSphere 1 (C i))
    (hdis : Pairwise fun i j => Disjoint (C i) (C j))
    {D F U : Set E} (hF : IsPLBall 1 F) (hDF : D ∩ (⋃ i, C i) = F)
    (hU : IsOpen U) (hDU : D ⊆ U) :
    ∃ (A : Set E) (q : (Fin 2 → ℝ) → E) (O : Set E),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) A ∧ A ⊆ (⋃ i, C i) ∩ U ∧
      D ∩ A = F ∧ Disjoint D (q '' stdSimplexBoundary 1) ∧
      IsOpen O ∧ D ⊆ O ∧ O ⊆ U ∧ O ∩ (⋃ i, C i) = O ∩ A := by
  classical
  have hFD : F ⊆ D := fun x hx => (hDF.symm ▸ hx).1
  have hFC : F ⊆ ⋃ i, C i := fun x hx => (hDF.symm ▸ hx).2
  obtain ⟨i, hFi⟩ := subset_of_isPreconnected_of_iUnion_isClosed
    (fun i => (hC i).isPolyhedron.isClosed) hdis hF.isConnected.isPreconnected hF.nonempty hFC
  obtain ⟨A, q, hq, hAi, hFA, hnhds, hends⟩ :=
    (hC i).exists_isPLBall_one_neighborhood hF hFi hU (hFD.trans hDU)
  have hAC : A ⊆ ⋃ j, C j := hAi.trans (inter_subset_left.trans (subset_iUnion C i))
  obtain ⟨V, hV, hFV, hVA⟩ := mem_nhdsSetWithin.mp hnhds
  let R := ⋃ j ∈ {j : ι | j ≠ i}, C j
  have hR : IsClosed R := (Set.toFinite {j : ι | j ≠ i}).isClosed_biUnion
    (fun j _ => (hC j).isPolyhedron.isClosed)
  let W := V \ R
  have hW : IsOpen W := hV.sdiff hR
  have hFW : F ⊆ W := by
    intro x hx
    refine ⟨hFV hx, ?_⟩
    intro hxR
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxR
    exact disjoint_left.mp (hdis hj) hxj (hFi hx)
  have hWA : W ∩ (⋃ j, C j) ⊆ A := by
    rintro x ⟨hxW, hxC⟩
    obtain ⟨j, hxj⟩ := mem_iUnion.mp hxC
    by_cases hji : j = i
    · exact hVA ⟨hxW.1, hji ▸ hxj⟩
    · exact (hxW.2 (mem_iUnion₂.mpr ⟨j, hji, hxj⟩)).elim
  have hclW : closure ((⋃ j, C j) \ A) ⊆ Wᶜ :=
    closure_minimal (fun x hx hxW => hx.2 (hWA ⟨hxW, hx.1⟩)) hW.isClosed_compl
  have hclC : closure ((⋃ j, C j) \ A) ⊆ ⋃ j, C j :=
    closure_minimal sdiff_subset (isClosed_iUnion_of_finite fun j => (hC j).isPolyhedron.isClosed)
  have hDcl : Disjoint D (closure ((⋃ j, C j) \ A)) := by
    refine disjoint_left.mpr fun x hxD hxcl => ?_
    have hxF : x ∈ F := hDF ▸ ⟨hxD, hclC hxcl⟩
    exact hclW hxcl (hFW hxF)
  let O := U \ closure ((⋃ j, C j) \ A)
  refine ⟨A, q, O, hq, fun x hx => ⟨hAC hx, (hAi hx).2⟩, ?_, ?_,
    hU.sdiff isClosed_closure, ?_, fun x hx => hx.1, ?_⟩
  · exact subset_antisymm (fun x hx => hDF ▸ ⟨hx.1, hAC hx.2⟩)
      (fun x hx => ⟨hFD hx, hFA hx⟩)
  · refine disjoint_left.mpr fun x hxD hxend => ?_
    have hxA : x ∈ A := by
      obtain ⟨z, hz, rfl⟩ := hxend
      exact hq.bijOn.mapsTo hz.1
    exact disjoint_left.mp hends (hDF ▸ ⟨hxD, hAC hxA⟩) hxend
  · exact fun x hx => ⟨hDU hx, fun h => disjoint_left.mp hDcl hx h⟩
  · ext x
    constructor
    · rintro ⟨hxO, hxC⟩
      exact ⟨hxO, by_contra fun hxA => hxO.2 (subset_closure ⟨hxC, hxA⟩)⟩
    · exact fun hx => ⟨hx.1, hAC hx.2⟩

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPLSphere.exists_arc_neighborhood_of_crossing_trace {S X D F U : Set E3}
    (hS : IsPLSphere 2 S) (hX : IsPolyhedron X) (hreg : X ⊆ closure (interior X))
    (hcross : ∀ x ∈ S ∩ frontier X, HasPLCrossingAt S (frontier X) x)
    (hF : IsPLBall 1 F) (hDF : D ∩ (S ∩ frontier X) = F)
    (hU : IsOpen U) (hDU : D ⊆ U) :
    ∃ (A : Set E3) (q : (Fin 2 → ℝ) → E3) (O : Set E3),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) A ∧ A ⊆ (S ∩ frontier X) ∩ U ∧
      D ∩ A = F ∧ Disjoint D (q '' stdSimplexBoundary 1) ∧
      IsOpen O ∧ D ⊆ O ∧ O ⊆ U ∧ O ∩ (S ∩ frontier X) = O ∩ A := by
  obtain ⟨ι, hι, C, hC, hdis, heq⟩ := exists_iUnion_isPLSphere_one_of_forall_lineChart
    (hS.isPolyhedron.inter hX.frontier) hcross (fun x hx =>
      (hcross x hx).exists_lineChart hx.1 (hS.exists_isOpen_inter_homeomorph_of_two hx.1)
        hX.isClosed (hreg (hX.isClosed.frontier_subset hx.2)))
  let _ : Finite ι := hι
  rw [heq] at hDF ⊢
  exact exists_arc_neighborhood_of_finite_circle_union C hC hdis hF hDF hU hDU

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CrossingTraceArcNeighborhood.lean ======
