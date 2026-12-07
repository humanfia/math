-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/ChartBallGeneralPosition.lean, DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCurveTriangulation.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SplitDiskIntersection.lean, DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodOpenRetraction.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34FaceTorusHomology.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34TerminalFaceBalls.lean, DifferentialGeometry/Topology/PiecewiseLinear/LocallyFiniteSeparatingNeighborhoods.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34FaceBallNeighborhoods.lean, DifferentialGeometry/Topology/PiecewiseLinear/TetrahedronStarComplement.lean, DifferentialGeometry/Topology/PiecewiseLinear/SubdivisionSegmentStep.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ExteriorComponent.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34FaceBalls.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.BallFrontier
import Submission.DG.Topology.PiecewiseLinear.CurveCrossingGeneralPosition
import Submission.DG.Topology.PiecewiseLinear.ManifoldInvariance
import Submission.DG.Topology.PiecewiseLinear.ManifoldSubdivision
import Submission.DG.Topology.PiecewiseLinear.Subcomplex
import Submission.DG.Topology.PiecewiseLinear.Triangulation
import Submission.DG.Topology.PiecewiseLinear.DualCells
import Submission.DG.Topology.PiecewiseLinear.LocalSurfaceLink
import Submission.DG.Topology.PiecewiseLinear.LocallyPolyhedral
import Submission.DG.Topology.PiecewiseLinear.SubcomplexMesh
import Submission.DG.Topology.PiecewiseLinear.Section34Frame
import Submission.DG.Topology.PiecewiseLinear.DerivedNeighborhoodRetraction
import Submission.DG.Topology.PiecewiseLinear.CellTraceFirstHomology
import Submission.DG.Topology.PiecewiseLinear.DiskBallNeighborhoodImage
import Submission.DG.Topology.PiecewiseLinear.Section34VertexBallStar
import Submission.DG.Topology.PiecewiseLinear.SimplexBoundary
import Submission.DG.Topology.PiecewiseLinear.SphericalDiskComplement
import Submission.DG.Topology.PiecewiseLinear.Section34FaceBallVocabulary
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Submission.DG.Topology.PiecewiseLinear.Section34Control
import Submission.DG.Topology.PiecewiseLinear.SurfaceComponents
import Submission.DG.Topology.PiecewiseLinear.SimplexComplex
import Submission.DG.Topology.PiecewiseLinear.SubdivisionEndPoints
import Submission.DG.Topology.PiecewiseLinear.BallInterior
import Submission.DG.Topology.PiecewiseLinear.IsPLHomeomorphIntoMonoOfIsPLCellOn
import Submission.DG.Topology.PiecewiseLinear.LinkSubdivision
import Submission.DG.Topology.PiecewiseLinear.PLCellOnBoundary
import Submission.DG.Topology.Homeomorph.SubsetImage
import Submission.DG.Topology.PiecewiseLinear.BallUnionFrontier
import Submission.DG.Topology.PiecewiseLinear.ChartImagePLCell
import Submission.DG.Topology.PiecewiseLinear.SimplexBoundaryImage

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ChartBallGeneralPosition.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem subsingleton_convexHull_inter_convexHull_of_sup_eq_top {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdimE : Module.finrank ℝ E = 3) (K L : Geometry.SimplicialComplex ℝ E) {s t : Finset E}
    (hs : s ∈ K.faces) (ht : t ∈ L.faces) (hscard : s.card ≤ 3) (htcard : t.card ≤ 2)
    (hst : vectorSpan ℝ (s : Set E) ⊔ vectorSpan ℝ (t : Set E) = ⊤) :
    (convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E)).Subsingleton := by
  have h1 := finrank_vectorSpan_add_one_of_mem_faces K hs
  have h2 := finrank_vectorSpan_add_one_of_mem_faces L ht
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ (s : Set E))
    (vectorSpan ℝ (t : Set E))
  rw [hst, finrank_top, hdimE] at h3
  have h4 : Module.finrank ℝ ↥(vectorSpan ℝ (s : Set E) ⊓ vectorSpan ℝ (t : Set E)) = 0 := by
    omega
  have hbot := Submodule.finrank_eq_zero.mp h4
  rintro x ⟨hxs, hxt⟩ y ⟨hys, hyt⟩
  have hA : x -ᵥ y ∈ vectorSpan ℝ (s : Set E) := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction (convexHull_subset_affineSpan _ hxs)
      (convexHull_subset_affineSpan _ hys)
  have hB : x -ᵥ y ∈ vectorSpan ℝ (t : Set E) := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction (convexHull_subset_affineSpan _ hxt)
      (convexHull_subset_affineSpan _ hyt)
  have hAB : x -ᵥ y ∈ vectorSpan ℝ (s : Set E) ⊓ vectorSpan ℝ (t : Set E) := ⟨hA, hB⟩
  rw [hbot, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hAB
  exact hAB

open Classical in
theorem exists_isPLBall_transverse_of_isPLBall {P A U : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : IsPLBall 3 P) (hA : IsCompact A) (hAP : A ⊆ interior P) (hU : IsOpen U)
    (hPU : P ⊆ U) (L C : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [Finite L.faces] (hL : IsCombinatorialManifoldWithBoundary 2 L) (hCL : C.faces ⊆ L.faces)
    (hC : ∀ t ∈ C.faces, t.card ≤ 2)
    (hCB : ∀ t ∈ C.faces, t.card = 2 → t ∉ (boundaryComplex 2 L).faces) :
    ∃ P' : Set (EuclideanSpace ℝ (Fin 3)), IsPLBall 3 P' ∧ A ⊆ interior P' ∧ P' ⊆ U ∧
      (∀ x ∈ frontier P' ∩ L.space, HasPLCrossingAt (frontier P') L.space x) ∧
      (∀ x ∈ frontier P' ∩ C.space,
        HasPLCurveCrossingOnAt L.space (frontier P' ∩ L.space) C.space x) ∧
      (frontier P' ∩ C.space).Finite ∧
      ∃ M N : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)), M.faces.Finite ∧
        N.faces ⊆ M.faces ∧ M.space = frontier P' ∧ N.space = frontier P' ∩ L.space ∧
        ∀ σ ∈ M.faces, σ ∉ N.faces → Disjoint (openSimplex σ) L.space := by
  classical
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hS : IsPLSphere 2 (frontier P) := hP.isPLSphere_frontier
  obtain ⟨K, hKfin, hKspace⟩ := hS.isPolyhedron.exists_simplicialComplex
  have : Finite K.faces := hKfin.to_subtype
  have hKman : IsCombinatorialManifold 2 K :=
    IsPLSphere.isCombinatorialManifold (n := 1) (by rw [hKspace]; exact hS)
  have hPc : IsCompact P := hP.isPolyhedron.isCompact
  obtain ⟨ε₁, hε₁, hε₁U⟩ := hPc.exists_thickening_subset_open hU hPU
  obtain ⟨ε₂, hε₂, hε₂A⟩ := hA.exists_thickening_subset_open isOpen_interior hAP
  have hBK : (⊥ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))).faces ⊆ K.faces := by
    rw [Geometry.SimplicialComplex.faces_bot]
    exact empty_subset _
  obtain ⟨h, M, hh, hclose, -, -, hMfin, hMman, hMspace, htrans⟩ :=
    exists_small_homeomorph_transverse_relative K ⊥ L hBK
      hKman.isCombinatorialManifoldWithBoundary (by omega)
      (fun s hs => by rw [Geometry.SimplicialComplex.faces_bot] at hs; exact hs.elim)
      isOpen_univ (subset_univ _) (lt_min hε₁ hε₂)
  have : Finite M.faces := hMfin.to_subtype
  have hcont : Continuous h := continuousOn_univ.mp hh.isPiecewiseAffineOn.continuousOn
  have hcont' : Continuous (Function.invFunOn h univ) :=
    continuousOn_univ.mp hh.isPiecewiseAffineOn_invFunOn.continuousOn
  let Hh : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    { toFun := h
      invFun := Function.invFunOn h univ
      left_inv := fun x => hh.bijOn.invOn_invFunOn.1 (mem_univ x)
      right_inv := fun y => hh.bijOn.invOn_invFunOn.2 (mem_univ y)
      continuous_toFun := hcont
      continuous_invFun := hcont' }
  have hP' : IsPLBall 3 (Hh '' P) := hP.of_isPLHomeomorphOn (hh.restrict hP.isPolyhedron
    (subset_univ _))
  have hfr : frontier (Hh '' P) = M.space := by
    rw [← Hh.image_frontier, hMspace, hKspace]
    rfl
  refine ⟨Hh '' P, hP', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [← Hh.image_interior]
    refine ⟨Hh.symm y, hε₂A (Metric.mem_thickening_iff.mpr ⟨y, hy, ?_⟩), Hh.apply_symm_apply y⟩
    have hd := hclose (Hh.symm y)
    change dist (Hh (Hh.symm y)) (Hh.symm y) < min ε₁ ε₂ at hd
    rw [Hh.apply_symm_apply, dist_comm] at hd
    exact hd.trans_le (min_le_right _ _)
  · rintro _ ⟨x, hx, rfl⟩
    exact hε₁U (Metric.mem_thickening_iff.mpr ⟨x, hx, (hclose x).trans_le (min_le_left _ _)⟩)
  · intro x hx
    rw [hfr] at hx ⊢
    exact hasPLCrossingAt_of_transverse_faces M L hMman hL hdim htrans hx
  · intro x hx
    rw [hfr] at hx ⊢
    exact hasPLCurveCrossingOnAt_of_transverse_faces M L C
      (fun s hs => by have := hMman.card_le M hs; omega) hL hdim hCL hC (by convert hCB)
      htrans hx
  · rw [hfr]
    have hCfin : C.faces.Finite := (Set.toFinite L.faces).subset hCL
    have hfin : (⋃ s ∈ M.faces, ⋃ τ ∈ C.faces,
        convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ∩
          convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin 3)))).Finite := by
      refine hMfin.biUnion fun s hs => hCfin.biUnion fun τ hτ => ?_
      rcases (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ∩
        convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin 3)))).eq_empty_or_nonempty with he | hne
      · rw [he]
        exact finite_empty
      · exact (subsingleton_convexHull_inter_convexHull_of_sup_eq_top hdim M L hs (hCL hτ)
          (by have := hMman.card_le M hs; omega) (hC τ hτ) (htrans s hs τ (hCL hτ) hne)).finite
    refine hfin.subset ?_
    · rintro x ⟨hxM, hxC⟩
      obtain ⟨s, hs, hxs⟩ := M.mem_space_iff.mp hxM
      obtain ⟨τ, hτ, hxτ⟩ := C.mem_space_iff.mp hxC
      exact mem_iUnion₂.mpr ⟨s, hs, mem_iUnion₂.mpr ⟨τ, hτ, hxs, hxτ⟩⟩
  · obtain ⟨M', hM'M, hM'fin, hM'eq⟩ := exists_isSubdivision_subcomplexes M
      (fun _ : Unit => M.space ∩ L.space)
      (fun _ => (isPolyhedron_space M).inter (isPolyhedron_space L)) (fun _ => inter_subset_left)
    have hX := hM'eq ()
    refine ⟨M', restrict M' (M.space ∩ L.space), hM'fin, restrict_faces_subset _ _, ?_, ?_, ?_⟩
    · rw [hM'M.space_eq, hfr]
    · rw [restrict_space_of_eq_biUnion M' _ hX, hfr]
    · intro σ hσ hσN
      rw [Set.disjoint_left]
      intro x hxσ hxL
      apply hσN
      have hxM : x ∈ M.space := by
        rw [← hM'M.space_eq]
        exact M'.convexHull_subset_space hσ (openSimplex_subset_convexHull σ hxσ)
      have hxX : x ∈ M.space ∩ L.space := ⟨hxM, hxL⟩
      rw [hX] at hxX
      obtain ⟨τ, ⟨hτ, hτX⟩, hxτ⟩ := mem_iUnion₂.mp hxX
      have hστ := face_subset_of_mem_openSimplex_of_mem_convexHull _ hσ hτ hxσ hxτ
      exact ⟨hσ, (convexHull_mono (Finset.coe_subset.mpr hστ)).trans hτX⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ChartBallGeneralPosition.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCurveTriangulation.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem notMem_boundaryComplex_two_of_two_cofaces {L : Geometry.SimplicialComplex ℝ E}
    (hL : ∀ u ∈ L.faces, u.card ≤ 3) {τ : Finset E} (hτc : τ.card = 2) {c d : E} (hcd : c ≠ d)
    (hc : c ∉ τ) (hd : d ∉ τ) (hcL : insert c τ ∈ L.faces) (hdL : insert d τ ∈ L.faces) :
    τ ∉ (boundaryComplex 2 L).faces := by
  intro hB
  obtain ⟨-, t, -, hτt, htc, hball⟩ := (mem_boundaryComplex_faces_iff 2 L).mp hB
  obtain rfl : τ = t := Finset.eq_of_subset_of_card_le hτt (by omega)
  rw [hτc, Nat.sub_self, geometricLink_space_eq_coface_vertices_of_card_le L τ
    (fun u hu _ => by have := hL u hu; omega), isPLBall_zero_iff] at hball
  obtain ⟨p, hp⟩ := hball
  have hcp : c ∈ ({p} : Set E) := by
    rw [← hp]
    exact ⟨hc, hcL⟩
  have hdp : d ∈ ({p} : Set E) := by
    rw [← hp]
    exact ⟨hd, hdL⟩
  exact hcd ((mem_singleton_iff.mp hcp).trans (mem_singleton_iff.mp hdp).symm)

open Classical in
theorem exists_isCombinatorialManifoldWithBoundary_two_curve_eventually_mem_iff {S Q : Set E}
    (hS : ∀ x ∈ S, ∃ W : Set E, IsOpen W ∧ x ∈ W ∧ ∃ U : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen U ∧ Nonempty (↥(W ∩ S) ≃ₜ U))
    (hloc : IsLocallyPolyhedral S) (G : Geometry.SimplicialComplex ℝ E) [Finite G.faces]
    (hGdim : ∀ t ∈ G.faces, t.card ≤ 2) (hGS : G.space ⊆ S) (hQ : IsCompact Q) (hQS : Q ⊆ S) :
    ∃ L C : Geometry.SimplicialComplex ℝ E, L.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 2 L ∧ C.faces ⊆ L.faces ∧
        (∀ t ∈ C.faces, t.card ≤ 2) ∧
        (∀ t ∈ C.faces, t.card = 2 → t ∉ (boundaryComplex 2 L).faces) ∧
        ∀ x ∈ Q, ∀ᶠ y in 𝓝 x, (y ∈ L.space ↔ y ∈ S) ∧ (y ∈ C.space ↔ y ∈ G.space) := by
  obtain ⟨P, hP, hQP, hPS, hPn⟩ := hloc.exists_isPolyhedron_neighborhood_of_isCompact hQ hQS
  obtain ⟨T₀, hT₀fin, hT₀⟩ := (hP.union (isPolyhedron_space G)).exists_simplicialComplex
  have : Finite T₀.faces := hT₀fin.to_subtype
  obtain ⟨T, hT, hTfin, hGT⟩ := exists_isSubdivision_restrict_isSubdivision T₀ G
    (by rw [hT₀]; exact subset_union_right)
  have : Finite T.faces := hTfin.to_subtype
  have hTspace : T.space = P ∪ G.space := hT.space_eq.trans hT₀
  have hTS : T.space ⊆ S := by
    rw [hTspace]
    exact union_subset hPS hGS
  have hO : IsOpen {x | ∀ᶠ y in 𝓝 x, y ∈ T.space ↔ y ∈ S} := isOpen_setOfPred_eventually_nhds
  have hQO : Q ⊆ {x | ∀ᶠ y in 𝓝 x, y ∈ T.space ↔ y ∈ S} := by
    intro x hx
    obtain ⟨V, hV, hVP⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hPn x hx)
    filter_upwards [hV] with y hyV
    refine ⟨fun hy => hTS hy, fun hy => ?_⟩
    rw [hTspace]
    exact Or.inl (hVP ⟨hyV, hy⟩)
  obtain ⟨δ, hδ, hδO⟩ := hQ.exists_cthickening_subset_open hO hQO
  obtain ⟨T', hT', hT'fin, hT'diam, hGT'⟩ := exists_isSubdivision_diam_lt_restrict_isSubdivision
    T (restrict T G.space) (restrict_faces_subset T G.space) (by positivity : (0 : ℝ) < δ / 4)
  have : Finite T'.faces := hT'fin.to_subtype
  have hGspace : (restrict T G.space).space = G.space := hGT.space_eq
  rw [hGspace] at hGT'
  have hT'space : T'.space = T.space := hT'.space_eq
  have hQ₁ : IsCompact (cthickening (δ / 2) Q ∩ T.space) :=
    hQ.cthickening.inter_right (isPolyhedron_space T).isClosed
  have hQ₁O : cthickening (δ / 2) Q ∩ T.space ⊆ {x | ∀ᶠ y in 𝓝 x, y ∈ T.space ↔ y ∈ S} :=
    fun x hx => hδO (cthickening_mono (by linarith) Q hx.1)
  have hQ₁T : cthickening (δ / 2) Q ∩ T.space ⊆ T'.space := by
    rw [hT'space]
    exact inter_subset_right
  have hlink : ∀ J : Geometry.SimplicialComplex ℝ E, IsSubdivision J T' → J.faces.Finite →
      ∀ v ∈ {x | ∀ᶠ y in 𝓝 x, y ∈ T.space ↔ y ∈ S}, ({v} : Finset E) ∈ J.faces →
        IsPLSphere 1 (SimplicialComplex.geometricLink J {v}).space ∨
          IsPLBall 1 (SimplicialComplex.geometricLink J {v}).space := by
    intro J hJ hJfin v hv hvJ
    have : Finite J.faces := hJfin.to_subtype
    have hvJs : v ∈ J.space := J.convexHull_subset_space hvJ (by simp)
    have hvS : v ∈ S := hTS (by rw [← hT'space, ← hJ.space_eq]; exact hvJs)
    obtain ⟨W, hW, hvW, U, hU, ⟨ψ⟩⟩ := hS v hvS
    refine Or.inl (isPLSphere_one_geometricLink_of_homeomorph J hU ψ hvJ ?_)
    have hv' : ∀ᶠ y in 𝓝 v, y ∈ T.space ↔ y ∈ S := hv
    filter_upwards [hv', hW.mem_nhds hvW] with y hy hyW
    rw [hJ.space_eq, hT'space]
    exact hy.trans ⟨fun h => ⟨hyW, h⟩, fun h => h.2⟩
  obtain ⟨K', L, hK', hK'fin, hLK', hL, -, hLn⟩ :=
    exists_isSubdivision_neighborhood_of_forall_geometricLink hQ₁ hQ₁T hO hQ₁O hlink
  have : Finite K'.faces := hK'fin.to_subtype
  have hK'T : K'.space = T.space := hK'.space_eq.trans hT'space
  have hLfin : L.faces.Finite := hK'fin.subset hLK'
  have : Finite L.faces := hLfin.to_subtype
  have hLT : L.space ⊆ T.space := hK'T ▸ space_mono_of_faces_subset hLK'
  have hK'diam : ∀ s ∈ K'.faces, diam (convexHull ℝ (s : Set E)) < δ / 4 := by
    intro s hs
    obtain ⟨t, ht, hst⟩ := hK'.exists_face_subset hs
    exact (diam_mono hst (t.finite_toSet.isCompact_convexHull ℝ).isBounded).trans_lt
      (hT'diam t ht)
  have hGK' : IsSubdivision (restrict K' G.space) (restrict T' G.space) := by
    have h := hK'.restrict (restrict T' G.space) (restrict_faces_subset T' G.space)
    rwa [hGT'.space_eq, hGspace] at h
  have hK'G : (restrict K' G.space).space = G.space :=
    hGK'.space_eq.trans (hGT'.space_eq.trans hGspace)
  have hcardG : ∀ s ∈ (restrict K' G.space).faces, s.card ≤ 2 :=
    fun s hs => (hGK'.trans (hGT'.trans hGT)).card_le hGdim hs
  have hLcard : ∀ u ∈ L.faces, u.card ≤ 3 := by
    intro u hu
    have := hL.card_le L hu
    omega
  refine ⟨L, restrict L (G.space ∩ (cthickening (δ / 2) Q ∩ T.space)), hLfin, hL,
    restrict_faces_subset L _, fun s hs => hcardG s ⟨hLK' hs.1, hs.2.trans inter_subset_left⟩,
    ?_, ?_⟩
  · intro τ hτ hτc
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hτc
    have haτ : a ∈ convexHull ℝ (({a, b} : Finset E) : Set E) := subset_convexHull ℝ _ (by simp)
    have haQ₁ : a ∈ cthickening (δ / 2) Q ∩ T.space := (hτ.2 haτ).2
    have haG : a ∈ G.space := (hτ.2 haτ).1
    obtain ⟨V, hV, hVL⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hLn a haQ₁)
    have hstar : ∀ σ ∈ K'.faces, a ∈ σ → σ ∈ L.faces := by
      intro σ hσ haσ
      obtain ⟨y, hy, hyV⟩ := exists_mem_openSimplex_mem_of_mem (K'.nonempty_of_mem_faces hσ) haσ hV
      have hyT : y ∈ T.space := by
        rw [← hK'T]
        exact K'.convexHull_subset_space hσ (openSimplex_subset_convexHull σ hy)
      exact mem_faces_of_mem_openSimplex_of_mem_space hLK' hσ hy
        (hVL ⟨hyV, by rw [hT'space]; exact hyT⟩)
    have hcard3 : ∀ s ∈ K'.faces, a ∈ s → s.card ≤ 3 :=
      fun s hs has => hLcard s (hstar s hs has)
    obtain ⟨W₀, hW₀, haW₀, U, hU, ⟨ψ⟩⟩ := hS a (hGS haG)
    obtain ⟨V', hV'p, hV'o, haV'⟩ := _root_.eventually_nhds_iff.mp (hQ₁O haQ₁)
    have hW : IsOpen (W₀ ∩ V') := hW₀.inter hV'o
    have hWK : (W₀ ∩ V') ∩ K'.space = (W₀ ∩ V') ∩ (W₀ ∩ S) := by
      ext y
      constructor
      · rintro ⟨⟨hy₀, hy'⟩, hyK⟩
        exact ⟨⟨hy₀, hy'⟩, hy₀, (hV'p y hy').mp (by rw [← hK'T]; exact hyK)⟩
      · rintro ⟨⟨hy₀, hy'⟩, -, hyS⟩
        exact ⟨⟨hy₀, hy'⟩, by rw [hK'T]; exact (hV'p y hy').mpr hyS⟩
    have haW : a ∈ W₀ ∩ V' := ⟨haW₀, haV'⟩
    obtain ⟨t₁, ht₁, hτt₁, ht₁c⟩ :=
      exists_card_three_superset_of_inter_eq K' hU ψ hW hWK haW hcard3 (hLK' hτ.1) (by simp)
    obtain ⟨c, hc⟩ : ∃ c, t₁ \ {a, b} = {c} :=
      Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset hτt₁, ht₁c, hτc])
    have hcmem : c ∈ t₁ \ {a, b} := by
      rw [hc]
      exact Finset.mem_singleton_self c
    rw [Finset.mem_sdiff] at hcmem
    have hca : a ≠ c := fun h => hcmem.2 (by simp [h])
    have hcb : b ≠ c := fun h => hcmem.2 (by simp [h])
    have ht₁eq : t₁ = {a, b, c} := by
      ext z
      constructor
      · intro hz
        by_cases hzab : z ∈ ({a, b} : Finset E)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hzab ⊢
          tauto
        · have hz' : z ∈ t₁ \ {a, b} := Finset.mem_sdiff.mpr ⟨hz, hzab⟩
          rw [hc, Finset.mem_singleton] at hz'
          simp [hz']
      · intro hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hτt₁ (by simp)
        · exact hτt₁ (by simp)
        · exact hcmem.1
    rw [ht₁eq] at ht₁
    obtain ⟨d, hda, hdb, hdc, hd⟩ :=
      exists_second_triangle_of_inter_eq K' hU ψ hW hWK hab hca hcb ht₁ haW
    have hinsc : insert c ({a, b} : Finset E) = {a, b, c} := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hinsd : insert d ({a, b} : Finset E) = {a, b, d} := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    refine notMem_boundaryComplex_two_of_two_cofaces hLcard hτc (Ne.symm hdc)
      (by simp [hca.symm, hcb.symm]) (by simp [hda, hdb]) ?_ ?_
    · rw [hinsc]
      exact hstar _ ht₁ (by simp)
    · rw [hinsd]
      exact hstar _ hd (by simp)
  · intro x hx
    have hxQ₁ : x ∈ cthickening (δ / 2) Q ∩ T.space :=
      ⟨self_subset_cthickening Q hx, by rw [hTspace]; exact Or.inl (hQP hx)⟩
    obtain ⟨V, hV, hVL⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hLn x hxQ₁)
    filter_upwards [hV, hQO hx, ball_mem_nhds x (by positivity : (0 : ℝ) < δ / 4)]
      with y hyV hyTS hyball
    refine ⟨⟨fun hyL => hTS (hLT hyL), fun hyS => hVL ⟨hyV, by rw [hT'space]; exact hyTS.mpr hyS⟩⟩,
      fun hyC => (restrict_space_subset L _ hyC).1, fun hyG => ?_⟩
    have hyT : y ∈ T.space := by
      rw [hTspace]
      exact Or.inr hyG
    have hyL : y ∈ L.space := hVL ⟨hyV, by rw [hT'space]; exact hyT⟩
    obtain ⟨σ, hσ, hyσ⟩ := exists_face_mem_openSimplex K' (by rw [hK'T]; exact hyT)
    have hσL : σ ∈ L.faces := mem_faces_of_mem_openSimplex_of_mem_space hLK' hσ hyσ hyL
    have hσG : σ ∈ (restrict K' G.space).faces :=
      mem_faces_of_mem_openSimplex_of_mem_space (restrict_faces_subset K' _) hσ hyσ
        (by rw [hK'G]; exact hyG)
    have hσQ₁ : convexHull ℝ (σ : Set E) ⊆ cthickening (δ / 2) Q ∩ T.space := by
      intro z hz
      refine ⟨?_, by rw [← hK'T]; exact K'.convexHull_subset_space hσ hz⟩
      have hzy : dist z y ≤ diam (convexHull ℝ (σ : Set E)) :=
        dist_le_diam_of_mem (σ.finite_toSet.isCompact_convexHull ℝ).isBounded hz
          (openSimplex_subset_convexHull σ hyσ)
      have hyx : dist y x < δ / 4 := hyball
      apply mem_cthickening_of_dist_le z x (δ / 2) Q hx
      linarith [dist_triangle z y x, hK'diam σ hσ]
    exact (restrict L _).convexHull_subset_space ⟨hσL, subset_inter hσG.2 hσQ₁⟩
      (openSimplex_subset_convexHull σ hyσ)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCurveTriangulation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SplitDiskIntersection.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section Leaves

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {h : M₁ → M₂} {η : M₁ → ℝ} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {H : Finset Ea → Set M₂}
  {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea} {f₁ : M₁ → M₂}

omit [FiniteDimensional ℝ Ea] in
theorem exists_splitDisk_src_eq_inter_vertexBall
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) {w w' : Section34VertexIndex 𝒦 𝒦'}
    (hww : w ≠ w')
    (hmeet : (src (Section34Label.vertexBall w) ∩
      src (Section34Label.vertexBall w')).Nonempty) :
    ∃ e : Section34EdgeIndex 𝒦 𝒦', src (Section34Label.splitDisk e) =
      src (Section34Label.vertexBall w) ∩ src (Section34Label.vertexBall w') := by
  classical
  obtain ⟨-, -, -, hcell, -, hinter, hdim, -, -, harc, hmark, hpatch, hedge,
    hfaceVertex, -, htetraVertex, -, -, -, -, -, hvertexEdge, hends, -, -⟩ := id hcut
  have hsameDim (l m : Section34CutLabelOf 𝒦 𝒦')
      (hd : section34Dim l = section34Dim m) (hsub : src l ⊆ src m) : l = m := by
    rcases hdim m l hsub with heq | hlt
    · exact heq
    · rw [hd] at hlt
      exact (Nat.lt_irrefl _ hlt).elim
  have hfaceNotSubset (s : Section34SimplexIndex 𝒦 3)
      (v : Section34VertexIndex 𝒦 𝒦') :
      ¬ src (Section34Label.faceDisk s) ⊆ src (Section34Label.vertexBall v) := by
    intro hsub
    obtain ⟨x, hx⟩ := (hcell (Section34Label.faceDisk s)).nonempty
    have hi : Section34Incident v.1 s.1 := by
      by_contra hi
      have hx' : x ∈ src (Section34Label.faceDisk s) ∩
          src (Section34Label.vertexBall v) := ⟨hx, hsub hx⟩
      rw [hfaceVertex s v hi] at hx'
      exact hx'
    let a : Section34ArcIndex 𝒦 𝒦' := ⟨(s, v), hi⟩
    have hsubArc : src (Section34Label.faceDisk s) ⊆ src (Section34Label.faceArc a) := by
      rw [harc a]
      exact fun y hy => ⟨hsub hy, hy⟩
    rcases hdim (Section34Label.faceArc a) (Section34Label.faceDisk s) hsubArc with heq | hlt
    · cases heq
    · simp only [section34Dim] at hlt
      omega
  have hpatchVertex (p : Section34PatchIndex 𝒦 𝒦')
      (v : Section34VertexIndex 𝒦 𝒦')
      (hsub : src (Section34Label.patch p) ⊆ src (Section34Label.vertexBall v)) :
      p.1.2 = v := by
    have hsubT : src (Section34Label.patch p) ⊆
        src (Section34Label.tetraBall p.1.1) := by
      rw [hpatch p]
      exact inter_subset_left
    obtain ⟨x, hx⟩ := (hcell (Section34Label.patch p)).nonempty
    have hi : Section34Incident v.1 p.1.1.1 := by
      by_contra hi
      have hx' : x ∈ src (Section34Label.tetraBall p.1.1) ∩
          src (Section34Label.vertexBall v) := ⟨hsubT hx, hsub hx⟩
      rw [htetraVertex p.1.1 v hi] at hx'
      exact hx'
    let q : Section34PatchIndex 𝒦 𝒦' := ⟨(p.1.1, v), hi⟩
    have hpq : src (Section34Label.patch p) ⊆ src (Section34Label.patch q) := by
      rw [hpatch q]
      exact fun y hy => ⟨hsubT hy, hsub hy⟩
    have hpq' := hsameDim (Section34Label.patch p) (Section34Label.patch q) rfl hpq
    exact congrArg (fun r : Section34PatchIndex 𝒦 𝒦' => r.1.2)
      (Section34Label.patch.inj hpq')
  have harcVertex (a : Section34ArcIndex 𝒦 𝒦')
      (v : Section34VertexIndex 𝒦 𝒦')
      (hsub : src (Section34Label.faceArc a) ⊆ src (Section34Label.vertexBall v)) :
      a.1.2 = v := by
    have hsubF : src (Section34Label.faceArc a) ⊆ src (Section34Label.faceDisk a.1.1) := by
      rw [harc a]
      exact inter_subset_right
    obtain ⟨x, hx⟩ := (hcell (Section34Label.faceArc a)).nonempty
    have hi : Section34Incident v.1 a.1.1.1 := by
      by_contra hi
      have hx' : x ∈ src (Section34Label.faceDisk a.1.1) ∩
          src (Section34Label.vertexBall v) := ⟨hsubF hx, hsub hx⟩
      rw [hfaceVertex a.1.1 v hi] at hx'
      exact hx'
    let b : Section34ArcIndex 𝒦 𝒦' := ⟨(a.1.1, v), hi⟩
    have hab : src (Section34Label.faceArc a) ⊆ src (Section34Label.faceArc b) := by
      rw [harc b]
      exact fun y hy => ⟨hsub hy, hsubF hy⟩
    have hab' := hsameDim (Section34Label.faceArc a) (Section34Label.faceArc b) rfl hab
    exact congrArg (fun r : Section34ArcIndex 𝒦 𝒦' => r.1.2)
      (Section34Label.faceArc.inj hab')
  obtain ⟨x, hxw, hxw'⟩ := hmeet
  have hx : x ∈ src (Section34Label.vertexBall w) ∩
      src (Section34Label.vertexBall w') := ⟨hxw, hxw'⟩
  rw [hinter] at hx
  obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.mp hx
  have hlw : src l ⊆ src (Section34Label.vertexBall w) := hl.1
  have hlw' : src l ⊆ src (Section34Label.vertexBall w') := hl.2
  have hsplit : ∃ e : Section34EdgeIndex 𝒦 𝒦', x ∈ src (Section34Label.splitDisk e) := by
    cases l with
    | vertexBall v =>
      have hvw := hsameDim (Section34Label.vertexBall v) (Section34Label.vertexBall w) rfl hlw
      have hvw' :=
        hsameDim (Section34Label.vertexBall v) (Section34Label.vertexBall w') rfl hlw'
      exact (hww (Section34Label.vertexBall.inj (hvw.symm.trans hvw'))).elim
    | tetraBall t =>
      have htv := hsameDim (Section34Label.tetraBall t) (Section34Label.vertexBall w) rfl hlw
      cases htv
    | splitDisk e => exact ⟨e, hxl⟩
    | faceDisk s => exact (hfaceNotSubset s w hlw).elim
    | patch p => exact (hww ((hpatchVertex p w hlw).symm.trans (hpatchVertex p w' hlw'))).elim
    | faceArc a => exact (hww ((harcVertex a w hlw).symm.trans (harcVertex a w' hlw'))).elim
    | edgeArc i =>
      rw [hedge i] at hxl
      exact ⟨i.1.2, hxl.2⟩
    | markedPoint p =>
      rw [hmark p] at hxl
      exact ⟨p.1.2, hxl.1⟩
  obtain ⟨e, hxe⟩ := hsplit
  have hwe := hvertexEdge w e ⟨x, hxw, hxe⟩
  have hw'e := hvertexEdge w' e ⟨x, hxw', hxe⟩
  obtain ⟨a, b, -, hab, he⟩ := hends e
  have hvertexEq {v v' : Section34VertexIndex 𝒦 𝒦'} {z : Ea}
      (hz : z ∈ v.1) (hz' : z ∈ v'.1) : v = v' := by
    apply Subtype.ext
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp v.2.2.1
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp v'.2.2.1
    have hpq : p = q := (Finset.mem_singleton.mp (hp ▸ hz)).symm.trans
      (Finset.mem_singleton.mp (hq ▸ hz'))
    exact hp.trans ((congrArg (fun z : Ea => ({z} : Finset Ea)) hpq).trans hq.symm)
  have hvertexEnds (v : Section34VertexIndex 𝒦 𝒦') (hve : v.1 ⊆ e.1) : v = a ∨ v = b := by
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp v.2.2.1
    have hzv : z ∈ v.1 := hz.symm ▸ Finset.mem_singleton_self z
    have hze : z ∈ (e.1 : Set Ea) := hve hzv
    rw [hab] at hze
    exact hze.elim (fun hza => Or.inl (hvertexEq hzv hza))
      (fun hzb => Or.inr (hvertexEq hzv hzb))
  rcases hvertexEnds w hwe with hw | hw <;> rcases hvertexEnds w' hw'e with hw' | hw'
  · exact (hww (hw.trans hw'.symm)).elim
  · exact ⟨e, by rw [hw, hw']; exact he⟩
  · exact ⟨e, by rw [hw, hw']; exact he.trans (inter_comm _ _)⟩
  · exact (hww (hw.trans hw'.symm)).elim

end Leaves

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SplitDiskIntersection.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodOpenRetraction.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_isOpen_homotopic_retraction_of_faces_subset
    {A B : Geometry.SimplicialComplex ℝ E} [Finite A.faces] (hBA : B.faces ⊆ A.faces) :
    ∃ N : Set E, IsOpen N ∧ B.space ⊆ N ∧ ∃ g : C(↥(A.space ∩ N), ↥B.space),
      ContinuousMap.Homotopic
        (⟨inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩ :
          C(↥(A.space ∩ N), ↥A.space))
        ((⟨inclusion (space_mono_of_faces_subset hBA),
          continuous_inclusion (space_mono_of_faces_subset hBA)⟩ :
            C(↥B.space, ↥A.space)).comp g) := by
  have hnhds : ∀ x ∈ B.space, ∃ V : Set E, IsOpen V ∧ x ∈ V ∧
      V ∩ A.space ⊆ derivedNeighborhoodSpace A B := by
    intro x hx
    obtain ⟨V, hV, hVN⟩ :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (derivedNeighborhood_mem_nhdsWithin hBA hx)
    obtain ⟨V', hV'V, hV'o, hxV'⟩ := mem_nhds_iff.mp hV
    exact ⟨V', hV'o, hxV', fun y hy => hVN ⟨hV'V hy.1, hy.2⟩⟩
  choose! V hVo hxV hVN using hnhds
  refine ⟨⋃ x ∈ B.space, V x, isOpen_biUnion fun x hx => hVo x hx,
    fun x hx => mem_iUnion₂.mpr ⟨x, hx, hxV x hx⟩, ?_⟩
  have hsub : A.space ∩ (⋃ x ∈ B.space, V x) ⊆ derivedNeighborhoodSpace A B := by
    rintro y ⟨hyA, hy⟩
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hy
    exact hVN x hx ⟨hyx, hyA⟩
  let R := derivedNeighborhoodStrongDeformationRetract hBA
  let ι : C(↥(A.space ∩ ⋃ x ∈ B.space, V x), derivedNeighborhoodSpace A B) :=
    ⟨fun w => ⟨w.1, hsub w.2⟩, continuous_subtype_val.subtype_mk _⟩
  let g : C(↥(A.space ∩ ⋃ x ∈ B.space, V x), ↥B.space) :=
    ⟨fun w => ⟨((R.retraction (ι w) : derivedNeighborhoodSpace A B) : E), (R.retraction (ι w)).2⟩,
      (continuous_subtype_val.comp (continuous_subtype_val.comp
        (R.retraction.continuous.comp ι.continuous))).subtype_mk _⟩
  refine ⟨g, ⟨{ toFun := fun q => ⟨((R.homotopy (q.1, ι q.2) : derivedNeighborhoodSpace A B) : E),
      derivedNeighborhood_space_subset A B (R.homotopy (q.1, ι q.2)).2⟩
                continuous_toFun := (continuous_subtype_val.comp (R.homotopy.continuous.comp
                  (continuous_fst.prodMk (ι.continuous.comp continuous_snd)))).subtype_mk _
                map_zero_left := fun w => by
                  apply Subtype.ext
                  change ((R.homotopy (0, ι w) : derivedNeighborhoodSpace A B) : E) = w.1
                  rw [R.homotopy.apply_zero]
                  rfl
                map_one_left := fun w => by
                  apply Subtype.ext
                  change ((R.homotopy (1, ι w) : derivedNeighborhoodSpace A B) : E) =
                    ((R.retraction (ι w) : derivedNeighborhoodSpace A B) : E)
                  rw [R.homotopy.apply_one]
                  rfl }⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodOpenRetraction.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34FaceTorusHomology.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem CarriesFirstHomologyOnto.inter_frontier_of_chart {M : Type u} [TopologicalSpace M]
    {S T : Set M} (h : CarriesFirstHomologyOnto (S ∩ interior T) T) (hS : IsClosed S)
    (hT : IsClosed T) (hS1 : Subsingleton (integralSingularHomology 1 S))
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} (hSc : S ⊆ c.source)
    (A B : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite A.faces]
    (hBA : B.faces ⊆ A.faces) (hA : A.space = c '' (S ∩ T))
    (hB : B.space = c '' (S ∩ frontier T)) :
    CarriesFirstHomologyOnto (S ∩ frontier T) T := by
  obtain ⟨N₀, hN₀, hBN₀, g₀, hg₀⟩ := exists_isOpen_homotopic_retraction_of_faces_subset hBA
  have hN : IsOpen (c.source ∩ c ⁻¹' N₀) := c.isOpen_inter_preimage hN₀
  have hSN : S ∩ frontier T ⊆ c.source ∩ c ⁻¹' N₀ := fun x hx =>
    ⟨hSc hx.1, hBN₀ (by rw [hB]; exact ⟨x, hx, rfl⟩)⟩
  have hin : ∀ x : ↥(S ∩ interior T ∩ (c.source ∩ c ⁻¹' N₀)), c x ∈ A.space ∩ N₀ := fun x =>
    ⟨by rw [hA]; exact ⟨x, ⟨x.2.1.1, interior_subset x.2.1.2⟩, rfl⟩, x.2.2.2⟩
  let φ : C(↥(S ∩ interior T ∩ (c.source ∩ c ⁻¹' N₀)), ↥(A.space ∩ N₀)) :=
    ⟨fun x => ⟨c x, hin x⟩, (c.continuousOn.comp_continuous continuous_subtype_val
      fun x => x.2.2.1).subtype_mk _⟩
  have hAc : A.space ⊆ c.target := by
    rw [hA]
    rintro _ ⟨x, hx, rfl⟩
    exact c.map_source (hSc hx.1)
  have hAT : ∀ y : ↥A.space, c.symm y ∈ T := by
    intro y
    have hy : (y : EuclideanSpace ℝ (Fin 3)) ∈ c '' (S ∩ T) := hA ▸ y.2
    obtain ⟨x, hx, hxy⟩ := hy
    rw [← hxy, c.left_inv (hSc hx.1)]
    exact hx.2
  let ψ : C(↥A.space, ↥T) :=
    ⟨fun y => ⟨c.symm y, hAT y⟩, (c.continuousOn_symm.comp_continuous continuous_subtype_val
      fun y => hAc y.2).subtype_mk _⟩
  have hBc : B.space ⊆ c.target := by
    rw [hB]
    rintro _ ⟨x, hx, rfl⟩
    exact c.map_source (hSc hx.1)
  have hBfr : ∀ y : ↥B.space, c.symm y ∈ S ∩ frontier T := by
    intro y
    have hy : (y : EuclideanSpace ℝ (Fin 3)) ∈ c '' (S ∩ frontier T) := hB ▸ y.2
    obtain ⟨x, hx, hxy⟩ := hy
    rw [← hxy, c.left_inv (hSc hx.1)]
    exact hx
  let g : C(↥(S ∩ interior T ∩ (c.source ∩ c ⁻¹' N₀)), ↥(S ∩ frontier T)) :=
    ⟨fun x => ⟨c.symm (g₀ (φ x)), hBfr (g₀ (φ x))⟩,
      (c.continuousOn_symm.comp_continuous
        (continuous_subtype_val.comp (g₀.continuous.comp φ.continuous))
        fun x => hBc (g₀ (φ x)).2).subtype_mk _⟩
  refine h.inter_frontier_of_homotopic hS hT hS1 hN hSN g ?_
  have hcomp := (ContinuousMap.Homotopic.refl ψ).comp (hg₀.comp (ContinuousMap.Homotopic.refl φ))
  convert hcomp using 1
  · refine ContinuousMap.ext fun x => Subtype.ext ?_
    exact (c.left_inv x.2.2.1).symm
  · refine ContinuousMap.ext fun x => Subtype.ext ?_
    rfl

theorem IsPLCellOn.isPathConnected {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {d : ℕ} {S B : Set M} (hS : IsPLCellOn d S B) :
    IsPathConnected S := by
  obtain ⟨P, r, v, hr, hv, rfl, -⟩ := hS
  have h1 : IsPathConnected (Convexity.StdSimplex.coordinateSet ℝ (Fin (d + 1))) :=
    (Convexity.StdSimplex.convex_coordinateSet ℝ _).isPathConnected ⟨_, Convexity.StdSimplex.single_mem_coordinateSet ℝ (0 : Fin (d + 1))⟩
  have h2 := h1.image' hr.isPiecewiseAffineOn.continuousOn
  rw [hr.bijOn.image_eq] at h2
  exact h2.image' hv.continuousOn

section Frames

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U W : Set M₁} {h : M₁ → M₂} {η ψ : M₁ → ℝ} {H : Finset Ea → Set M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U} {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea} {f₁ : M₁ → M₂}

omit [FiniteDimensional ℝ Ea] in
theorem isPathConnected_section34FaceTorus (hh : IsEmbedding (U.domRestrict h))
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hgraph : Section34GraphFrame U W h ψ H 𝒦 𝒦' src cr f₁) (s : Section34SimplexIndex 𝒦 3) :
    IsPathConnected (section34FaceTorus (section34VertexBallImage src f₁) s) := by
  classical
  obtain ⟨-, -, hmap, hcell, -⟩ := id hcut
  obtain ⟨-, -, hf₁, -, -, hcore, -, -, hrim, -⟩ := id hgraph
  have hhU : ContinuousOn h U := continuousOn_iff_continuous_domRestrict.mpr hh.continuous
  have hΦ : ContinuousOn (fun z => h (𝒦.map z)) 𝒦.complex.space :=
    hhU.comp 𝒦.continuousOn fun z hz => 𝒦.bijOn.mapsTo hz
  have hNV : ∀ v : Section34VertexIndex 𝒦 𝒦',
      src (.vertexBall v) ⊆ section34CutNeighborhood src :=
    fun v => subset_iUnion (fun v => src (Section34Label.vertexBall v)) v
  obtain ⟨a, ha⟩ := 𝒦.complex.nonempty_of_mem_faces s.2.1
  have hpiece : ∀ τ : Finset Ea, τ ⊆ s.1 → τ.Nonempty →
      IsPathConnected ((fun z => h (𝒦.map z)) '' convexHull ℝ (τ : Set Ea)) := by
    intro τ hτ hne
    have hτK : τ ∈ 𝒦.complex.faces := 𝒦.complex.down_closed s.2.1 hτ hne
    exact ((convex_convexHull ℝ _).isPathConnected
      ⟨_, subset_convexHull ℝ _ (Finset.mem_coe.mpr hne.choose_spec)⟩).image'
        (hΦ.mono (𝒦.complex.convexHull_subset_space hτK))
  have hrimΦ : ∀ τ : Finset Ea, τ ⊂ s.1 →
      (fun z => h (𝒦.map z)) '' convexHull ℝ (τ : Set Ea) ⊆ h '' simplexRim 𝒦 s.1 := by
    rintro τ hτ _ ⟨z, hz, rfl⟩
    exact ⟨𝒦.map z, mem_iUnion₂.mpr ⟨τ, hτ, z, hz, rfl⟩, rfl⟩
  have hcard : s.1.card = 3 := s.2.2
  have hpair : ∀ v ∈ s.1, v ≠ a → ({v, a} : Finset Ea) ⊂ s.1 := by
    intro v hv hva
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.insert_subset hv
      (Finset.singleton_subset_iff.mpr ha), fun heq => ?_⟩
    have := Finset.card_pair hva
    rw [heq, hcard] at this
    omega
  have hjoinA : ∀ v ∈ s.1, JoinedIn (h '' simplexRim 𝒦 s.1) (h (𝒦.map v)) (h (𝒦.map a)) := by
    intro v hv
    by_cases hva : v = a
    · rw [hva]
      exact JoinedIn.refl ((hrimΦ {a} (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.singleton_subset_iff.mpr ha, fun heq => by
          have := congrArg Finset.card heq
          rw [Finset.card_singleton, hcard] at this
          omega⟩)) ⟨a, subset_convexHull ℝ _ (by simp), rfl⟩)
    · have hP := hpiece {v, a} (hpair v hv hva).1 (Finset.insert_nonempty v {a})
      exact (hP.joinedIn _ ⟨v, subset_convexHull ℝ _ (by simp), rfl⟩ _
        ⟨a, subset_convexHull ℝ _ (by simp), rfl⟩).mono (hrimΦ _ (hpair v hv hva))
  have hrimPC : ∀ y ∈ h '' simplexRim 𝒦 s.1, JoinedIn (h '' simplexRim 𝒦 s.1) y (h (𝒦.map a)) := by
    rintro _ ⟨_, hm, rfl⟩
    obtain ⟨τ, hτ, z, hz, rfl⟩ := mem_iUnion₂.mp hm
    have hτne : τ.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.coe_empty, convexHull_empty] at hz
      exact hz
    obtain ⟨v, hv⟩ := hτne
    have hP := hpiece τ hτ.1 ⟨v, hv⟩
    refine ((hP.joinedIn _ ⟨z, hz, rfl⟩ _ ⟨v, subset_convexHull ℝ _ (Finset.mem_coe.mpr hv),
      rfl⟩).mono (hrimΦ τ hτ)).trans (hjoinA v (hτ.1 hv))
  have hrimT : h '' simplexRim 𝒦 s.1 ⊆ section34FaceTorus (section34VertexBallImage src f₁) s :=
    (hrim s).trans interior_subset
  have haRim : h (𝒦.map a) ∈ h '' simplexRim 𝒦 s.1 := by
    refine hrimΦ {a} (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr ha,
      fun heq => ?_⟩) ⟨a, subset_convexHull ℝ _ (by simp), rfl⟩
    have := congrArg Finset.card heq
    rw [Finset.card_singleton, hcard] at this
    omega
  refine ⟨h (𝒦.map a), hrimT haRim, fun {y} hy => ?_⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hy
  set w := x.1.2 with hw
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp w.2.2.1
  have hpw : p ∈ (w.1 : Set Ea) := by
    rw [hp]
    exact Finset.mem_coe.mpr (Finset.mem_singleton_self p)
  have hinc : Section34Incident w.1 s.1 := by
    rw [← hx]
    exact x.2
  have hps : p ∈ convexHull ℝ (s.1 : Set Ea) := hinc hpw
  have hpK : p ∈ 𝒦.complex.space := 𝒦.complex.convexHull_subset_space s.2.1 hps
  have hzw : h (𝒦.map p) ∈ section34VertexBallImage src f₁ w := by
    apply interior_subset
    apply hcore w
    exact ⟨𝒦'.map p, ⟨p, subset_convexHull ℝ _ hpw, rfl⟩, by rw [hmap]⟩
  have hzRim : h (𝒦.map p) ∈ h '' simplexRim 𝒦 s.1 := by
    have hpΓ : 𝒦.map p ∈ graphSkeletonSpace 𝒦 := by
      apply w.2.2.2
      exact ⟨p, subset_convexHull ℝ _ hpw, by rw [hmap]⟩
    obtain ⟨e, ⟨he, he2⟩, p', hp', hpp'⟩ := mem_iUnion₂.mp hpΓ
    have hpp : p' = p := 𝒦.bijOn.injOn (𝒦.complex.convexHull_subset_space he hp') hpK hpp'
    rw [hpp] at hp'
    obtain ⟨σ, hσ, hpσ⟩ := exists_face_mem_openSimplex 𝒦.complex hpK
    have hσe := face_subset_of_mem_openSimplex_of_mem_convexHull _ hσ he hpσ hp'
    have hσs := face_subset_of_mem_openSimplex_of_mem_convexHull _ hσ s.2.1 hpσ hps
    have hσss : σ ⊂ s.1 := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hσs, fun heq => ?_⟩
      have h1 := Finset.card_le_card hσe
      rw [heq, hcard] at h1
      omega
    exact ⟨𝒦.map p, mem_iUnion₂.mpr ⟨σ, hσss, p, openSimplex_subset_convexHull σ hpσ, rfl⟩, rfl⟩
  have hwPC : IsPathConnected (section34VertexBallImage src f₁ w) :=
    (hcell (.vertexBall w)).isPathConnected.image' (hf₁.continuousOn.mono (hNV w))
  have hwT : section34VertexBallImage src f₁ w ⊆
      section34FaceTorus (section34VertexBallImage src f₁) s :=
    fun z hz => mem_iUnion₂.mpr ⟨x, hx, hz⟩
  exact ((hrimPC _ hzRim).mono hrimT).symm.trans
    ((hwPC.joinedIn _ hzw _ hyx).mono hwT)

omit [FiniteDimensional ℝ Ea] in
theorem carriesFirstHomologyOnto_image_simplexRim (hh : IsEmbedding (U.domRestrict h))
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hgraph : Section34GraphFrame U W h ψ H 𝒦 𝒦' src cr f₁) (s : Section34SimplexIndex 𝒦 3) :
    CarriesFirstHomologyOnto (h '' simplexRim 𝒦 s.1)
      (section34FaceTorus (section34VertexBallImage src f₁) s) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hgen, -⟩ := id hgraph
  obtain ⟨a, ha⟩ := 𝒦.complex.nonempty_of_mem_faces s.2.1
  have hne : (h '' simplexRim 𝒦 s.1).Nonempty := by
    refine ⟨h (𝒦.map a), 𝒦.map a, mem_iUnion₂.mpr ⟨{a}, Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.singleton_subset_iff.mpr ha, fun heq => ?_⟩, a, by simp, rfl⟩, rfl⟩
    have := congrArg Finset.card heq
    rw [Finset.card_singleton, s.2.2] at this
    omega
  exact (hgen s).carriesFirstHomologyOnto hne (isPathConnected_section34FaceTorus hh hcut hgraph s)

open Classical in
theorem exists_section34FaceTorusAuxiliary (hh : IsEmbedding (U.domRestrict h))
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hgraph : Section34GraphFrame U W h ψ H 𝒦 𝒦' src cr f₁) (s : Section34SimplexIndex 𝒦 3) :
    ∃ C' : Set M₂, IsCompact C' ∧ Subsingleton (integralSingularHomology 1 C') ∧
      h '' simplexRim 𝒦 s.1 ⊆ C' ∧
      Disjoint (h '' simplexBody 𝒦 s.1)
        (C' \ interior (section34FaceTorus (section34VertexBallImage src f₁) s)) := by
  obtain ⟨hK, -⟩ := id hcut
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcof⟩ := id hcut
  obtain ⟨-, -, -, -, -, -, -, -, hrim, -⟩ := id hgraph
  have hhU : ContinuousOn h U := continuousOn_iff_continuous_domRestrict.mpr hh.continuous
  have hhinj : InjOn h U := fun a ha b hb hab =>
    congrArg Subtype.val (@hh.injective ⟨a, ha⟩ ⟨b, hb⟩ hab)
  have hΦ : ContinuousOn (fun z => h (𝒦.map z)) 𝒦.complex.space :=
    hhU.comp 𝒦.continuousOn fun z hz => 𝒦.bijOn.mapsTo hz
  have hΦinj : InjOn (fun z => h (𝒦.map z)) 𝒦.complex.space := fun z hz z' hz' hzz =>
    𝒦.bijOn.injOn hz hz' (hhinj (𝒦.bijOn.mapsTo hz) (𝒦.bijOn.mapsTo hz') hzz)
  obtain ⟨t, hst⟩ := hcof s
  have hsub : s.1 ⊆ t.1 := fun v hv => mem_of_mem_convexHull_of_singleton_mem _
    (𝒦.complex.down_closed s.2.1 (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v)) t.2.1 (hst (Finset.mem_coe.mpr hv))
  obtain ⟨d, hdt, hds⟩ : ∃ d ∈ t.1, d ∉ s.1 := by
    by_contra hcon
    have hts : t.1 ⊆ s.1 := fun v hv => by
      by_contra hvs
      exact hcon ⟨v, hv, hvs⟩
    have := Finset.card_le_card hts
    rw [t.2.2, s.2.2] at this
    omega
  have hteq : t.1.erase d = s.1 := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      exact Finset.mem_erase.mpr ⟨fun hvd => hds (hvd ▸ hv), hsub hv⟩
    · rw [Finset.card_erase_of_mem hdt, t.2.2, s.2.2]
  have hfacet : ∀ v ∈ t.1, t.1.erase v ∈ 𝒦.complex.faces := fun v hv =>
    𝒦.complex.down_closed t.2.1 (Finset.erase_subset v t.1)
      (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv, t.2.2]; omega))
  let D : Set Ea := ⋃ v ∈ s.1, convexHull ℝ ((t.1.erase v : Finset Ea) : Set Ea)
  have hSph : IsPLSphere 2 (⋃ v ∈ t.1, convexHull ℝ ((t.1.erase v : Finset Ea) : Set Ea)) :=
    isPLSphere_biUnion_erase t.1 (𝒦.complex.indep t.2.1) (by rw [t.2.2])
  have hsDisk : IsPLBall 2 (convexHull ℝ (s.1 : Set Ea)) :=
    isPLBall_convexHull_of_affineIndependent s.1 (𝒦.complex.indep s.2.1) (by rw [s.2.2])
  have hsSph : convexHull ℝ (s.1 : Set Ea) ⊆
      ⋃ v ∈ t.1, convexHull ℝ ((t.1.erase v : Finset Ea) : Set Ea) := by
    rw [← hteq]
    exact subset_biUnion_of_mem (u := fun v => convexHull ℝ ((t.1.erase v : Finset Ea) : Set Ea))
      (Finset.mem_coe.mpr hdt)
  have hDeq : closure ((⋃ v ∈ t.1, convexHull ℝ ((t.1.erase v : Finset Ea) : Set Ea)) \
      convexHull ℝ (s.1 : Set Ea)) = D := by
    apply Subset.antisymm
    · refine closure_minimal ?_ ?_
      · rintro z ⟨hz, hzs⟩
        obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.mp hz
        have hvs : v ∈ s.1 := by
          by_contra hvs
          have hvd : v = d := by
            by_contra hvd
            exact hvs (hteq ▸ Finset.mem_erase.mpr ⟨hvd, hv⟩)
          rw [hvd, hteq] at hzv
          exact hzs hzv
        exact mem_iUnion₂.mpr ⟨v, hvs, hzv⟩
      · exact s.1.finite_toSet.isClosed_biUnion fun v _ =>
          ((t.1.erase v).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
    · refine iUnion₂_subset fun v hv => ?_
      have hvt := hsub hv
      have hne : (t.1.erase v).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvt, t.2.2]; omega)
      refine (convexHull_subset_closure_openSimplex hne).trans (closure_mono ?_)
      intro z hz
      refine ⟨mem_iUnion₂.mpr ⟨v, hvt, openSimplex_subset_convexHull _ hz⟩, fun hzs => ?_⟩
      rw [← hteq] at hzs
      have hsubset := face_subset_of_mem_openSimplex_of_mem_convexHull _ (hfacet v hvt)
        (hfacet d hdt) hz hzs
      have hdv : d ≠ v := fun hdv => hds (hdv ▸ hv)
      exact Finset.notMem_erase d t.1 (hsubset (Finset.mem_erase.mpr ⟨hdv, hdt⟩))
  have hD : IsPLBall 2 D := by
    rw [← hDeq]
    exact hSph.isPLBall_closure_sdiff hsDisk hsSph
  have hD𝒦 : D ⊆ 𝒦.complex.space :=
    iUnion₂_subset fun v hv => 𝒦.complex.convexHull_subset_space (hfacet v (hsub hv))
  have hrimD : ∀ τ : Finset Ea, τ ⊂ s.1 → convexHull ℝ (τ : Set Ea) ⊆ D := by
    intro τ hτ
    obtain ⟨v, hvs, hvτ⟩ := Finset.exists_of_ssubset hτ
    refine (convexHull_mono (Finset.coe_subset.mpr fun u hu => ?_)).trans
      (subset_biUnion_of_mem (u := fun v => convexHull ℝ ((t.1.erase v : Finset Ea) : Set Ea))
        (Finset.mem_coe.mpr hvs))
    exact Finset.mem_erase.mpr ⟨fun huv => hvτ (huv ▸ hu), hsub (hτ.1 hu)⟩
  have hDs : ∀ z ∈ D, z ∈ convexHull ℝ (s.1 : Set Ea) →
      h (𝒦.map z) ∈ h '' simplexRim 𝒦 s.1 := by
    intro z hz hzs
    obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.mp hz
    have hint := 𝒦.complex.inter_subset_convexHull (hfacet v (hsub hv)) s.2.1 ⟨hzv, hzs⟩
    rw [← Finset.coe_inter] at hint
    have hproper : t.1.erase v ∩ s.1 ⊂ s.1 := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun heq => ?_⟩
      have hv' : v ∈ t.1.erase v ∩ s.1 := by
        rw [heq]
        exact hv
      exact Finset.notMem_erase v t.1 (Finset.mem_inter.mp hv').1
    exact ⟨𝒦.map z, mem_iUnion₂.mpr ⟨_, hproper, z, hint, rfl⟩, rfl⟩
  have hsK : convexHull ℝ (s.1 : Set Ea) ⊆ 𝒦.complex.space :=
    𝒦.complex.convexHull_subset_space s.2.1
  have hbad : IsClosed (convexHull ℝ (s.1 : Set Ea) ∩ (fun z => h (𝒦.map z)) ⁻¹'
      (interior (section34FaceTorus (section34VertexBallImage src f₁) s))ᶜ) :=
    (hΦ.mono hsK).preimage_isClosed_of_isClosed
      (s.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed isOpen_interior.isClosed_compl
  have hDO : D ⊆ (convexHull ℝ (s.1 : Set Ea) ∩ (fun z => h (𝒦.map z)) ⁻¹'
      (interior (section34FaceTorus (section34VertexBallImage src f₁) s))ᶜ)ᶜ := by
    rintro z hz ⟨hzs, hzT⟩
    exact hzT (hrim s (hDs z hz hzs))
  obtain ⟨B', hB', hDB', hB'O, -⟩ :=
    𝒦.exists_isPLBall_nhdsWithin_space_of_isPLBall_two hK hD hD𝒦 hbad.isOpen_compl hDO
  have hB'K : B' ⊆ 𝒦.complex.space := fun z hz => (hB'O hz).1
  refine ⟨(fun z => h (𝒦.map z)) '' B', hB'.isPolyhedron.isCompact.image_of_continuousOn
    (hΦ.mono hB'K), ?_, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := hB'
    have hmaps : ∀ x : Convexity.StdSimplex.coordinateSet ℝ (Fin (3 + 1)),
        h (𝒦.map (r x)) ∈ (fun z => h (𝒦.map z)) '' B' :=
      fun x => ⟨r x, hr.bijOn.mapsTo x.2, rfl⟩
    let f : Convexity.StdSimplex.coordinateSet ℝ (Fin (3 + 1)) → (fun z => h (𝒦.map z)) '' B' :=
      fun x => ⟨h (𝒦.map (r x)), hmaps x⟩
    have hcont : Continuous f :=
      ((hΦ.mono hB'K).comp hr.isPiecewiseAffineOn.continuousOn hr.bijOn.mapsTo).comp_continuous
        continuous_subtype_val (fun x => x.2) |>.subtype_mk _
    have hinj : Function.Injective f := by
      intro x y hxy
      have h1 : h (𝒦.map (r x)) = h (𝒦.map (r y)) := congrArg Subtype.val hxy
      have h2 := hΦinj (hB'K (hr.bijOn.mapsTo x.2)) (hB'K (hr.bijOn.mapsTo y.2)) h1
      exact Subtype.ext (hr.bijOn.injOn x.2 y.2 h2)
    have hsurj : Function.Surjective f := by
      rintro ⟨_, z, hz, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hr.bijOn.surjOn hz
      exact ⟨⟨x, hx⟩, rfl⟩
    have : CompactSpace (Convexity.StdSimplex.coordinateSet ℝ (Fin (3 + 1))) :=
      isCompact_iff_compactSpace.mp (Convexity.StdSimplex.isCompact_coordinateSet ℝ (Fin (3 + 1)))
    let Φ := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hcont
    have : ContractibleSpace (Convexity.StdSimplex.coordinateSet ℝ (Fin (3 + 1))) :=
      (Convexity.StdSimplex.convex_coordinateSet ℝ (Fin (3 + 1))).contractibleSpace
        ⟨_, Convexity.StdSimplex.single_mem_coordinateSet ℝ (0 : Fin (3 + 1))⟩
    have : ContractibleSpace ((fun z => h (𝒦.map z)) '' B') := Φ.symm.contractibleSpace
    exact integralSingularHomology_subsingleton_of_contractible 1 one_ne_zero _
  · rintro _ ⟨_, hm, rfl⟩
    obtain ⟨τ, hτ, z, hz, rfl⟩ := mem_iUnion₂.mp hm
    exact ⟨z, hDB' (hrimD τ hτ hz), rfl⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨⟨z', hz', hzz'⟩, hnT⟩
    have hzeq : z' = z := hΦinj (hB'K hz') (hsK hz) hzz'
    rw [hzeq] at hz'
    exact (hB'O hz').2 ⟨hz, hnT⟩

end Frames

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34FaceTorusHomology.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34TerminalFaceBalls.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {h : M₁ → M₂} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {H : Finset Ea → Set M₂} {f₁ : M₁ → M₂}

omit [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] in
theorem finite_setOf_section34Incident (t : Section34SimplexIndex 𝒦 4) :
    {s : Section34SimplexIndex 𝒦 3 | Section34Incident s.1 t.1}.Finite := by
  have hsub : ∀ s : Section34SimplexIndex 𝒦 3, Section34Incident s.1 t.1 → s.1 ⊆ t.1 :=
    fun s hs v hv => mem_of_mem_convexHull_of_singleton_mem 𝒦.complex
      (𝒦.complex.down_closed s.2.1 (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v)) t.2.1 (hs (Finset.mem_coe.mpr hv))
  exact (t.1.powerset.finite_toSet.preimage Subtype.val_injective.injOn).subset
    fun s hs => Finset.mem_coe.mpr (Finset.mem_powerset.mpr (hsub s hs))

theorem exists_section34FaceBallInvariants_forall_not_rank_lt
    {tgtV : Section34VertexIndex 𝒦 𝒦' → Set M₂} {tgtEBd : Section34EdgeIndex 𝒦 𝒦' → Set M₂}
    {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H tgtV tgtEBd fbl fblBd) :
    ∃ fbl' fblBd' : Section34SimplexIndex 𝒦 3 → Set M₂,
      Section34FaceBallInvariants 𝒦 𝒦' h H tgtV tgtEBd fbl' fblBd' ∧
      ∀ (g gBd : Section34SimplexIndex 𝒦 3 → Set M₂) (s : Section34SimplexIndex 𝒦 3),
        Section34FaceBallInvariants 𝒦 𝒦' h H tgtV tgtEBd g gBd →
        (∀ s', s' ≠ s → g s' = fbl' s' ∧ gBd s' = fblBd' s') →
        ¬ section34FaceBallRank tgtV tgtEBd gBd s <
          section34FaceBallRank tgtV tgtEBd fblBd' s := by
  classical
  let P := {x : (Section34SimplexIndex 𝒦 3 → Set M₂) × (Section34SimplexIndex 𝒦 3 → Set M₂) //
    Section34FaceBallInvariants 𝒦 𝒦' h H tgtV tgtEBd x.1 x.2}
  let rk : P → Section34SimplexIndex 𝒦 3 → ℕ := fun p s =>
    section34FaceBallRank tgtV tgtEBd p.1.2 s
  let r : P → P → Prop := fun p q => ∀ s,
    (q.1.1 s = p.1.1 s ∧ q.1.2 s = p.1.2 s) ∨ rk q s < rk p s
  have hrk : ∀ (p q : P) (s : Section34SimplexIndex 𝒦 3), p.1.2 s = q.1.2 s → rk p s = rk q s :=
    fun p q s hs => section34FaceBallRank_congr hs
  have htrans : ∀ {a b d : P}, r a b → r b d → r a d := by
    intro a b d hab hbd s
    rcases hab s with ⟨h1, h2⟩ | h1 <;> rcases hbd s with ⟨h3, h4⟩ | h3
    · exact Or.inl ⟨h3.trans h1, h4.trans h2⟩
    · exact Or.inr (h3.trans_eq (hrk b a s h2))
    · exact Or.inr ((hrk d b s h4).trans_lt h1)
    · exact Or.inr (h3.trans h1)
  have hbound : ∀ c : Set P, IsChain r c → ∃ ub, ∀ a ∈ c, r a ub := by
    intro c hc
    rcases c.eq_empty_or_nonempty with hce | hce
    · exact ⟨⟨(fbl, fblBd), hinv⟩, fun a ha => by rw [hce] at ha; exact ha.elim⟩
    have hmin : ∀ s, ∃ p ∈ c, ∀ q ∈ c, rk p s ≤ rk q s := by
      intro s
      obtain ⟨n, ⟨p, hp, rfl⟩, hn⟩ :=
        (wellFounded_lt (α := ℕ)).has_min ((fun p => rk p s) '' c) (hce.image _)
      exact ⟨p, hp, fun q hq => not_lt.mp (hn _ ⟨q, hq, rfl⟩)⟩
    choose pm hpm hpmin using hmin
    obtain ⟨ub1, hub1⟩ : ∃ f : Section34SimplexIndex 𝒦 3 → Set M₂,
        ∀ s, f s = (pm s).1.1 s := ⟨_, fun _ => rfl⟩
    obtain ⟨ub2, hub2⟩ : ∃ f : Section34SimplexIndex 𝒦 3 → Set M₂,
        ∀ s, f s = (pm s).1.2 s := ⟨_, fun _ => rfl⟩
    have hprop : ∀ p ∈ c, ∀ q ∈ c, ∀ s, (p.1.1 s = ub1 s ∧ p.1.2 s = ub2 s) → r p q →
        (q.1.1 s = ub1 s ∧ q.1.2 s = ub2 s) := by
      intro p hp q hq s ⟨h1, h2⟩ hpq
      rcases hpq s with ⟨h3, h4⟩ | h3
      · exact ⟨h3.trans h1, h4.trans h2⟩
      · have hps : rk p s = rk (pm s) s := hrk p (pm s) s (h2.trans (hub2 s))
        exact absurd (hpmin s q hq) (not_le.mpr (h3.trans_eq hps))
    have hpmub : ∀ s, (pm s).1.1 s = ub1 s ∧ (pm s).1.2 s = ub2 s :=
      fun s => ⟨(hub1 s).symm, (hub2 s).symm⟩
    have hloc : ∀ F : Finset (Section34SimplexIndex 𝒦 3),
        ∃ q ∈ c, ∀ s ∈ F, q.1.1 s = ub1 s ∧ q.1.2 s = ub2 s := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        obtain ⟨q, hq⟩ := hce
        exact ⟨q, hq, fun s hs => absurd hs (Finset.notMem_empty s)⟩
      | @insert a F _ ih =>
        obtain ⟨q, hq, hqF⟩ := ih
        by_cases hqa : q = pm a
        · refine ⟨q, hq, fun s hs => ?_⟩
          rcases Finset.mem_insert.mp hs with hsa | hs
          · rw [hsa, hqa]
            exact hpmub a
          · exact hqF s hs
        rcases hc hq (hpm a) hqa with hr | hr
        · refine ⟨pm a, hpm a, fun s hs => ?_⟩
          rcases Finset.mem_insert.mp hs with hsa | hs
          · rw [hsa]
            exact hpmub a
          · exact hprop q hq (pm a) (hpm a) s (hqF s hs) hr
        · refine ⟨q, hq, fun s hs => ?_⟩
          rcases Finset.mem_insert.mp hs with hsa | hs
          · rw [hsa]
            exact hprop (pm a) (hpm a) q hq a (hpmub a) hr
          · exact hqF s hs
    have hget : ∀ F : Finset (Section34SimplexIndex 𝒦 3),
        ∃ q : P, ∀ s ∈ F, q.1.1 s = ub1 s ∧ q.1.2 s = ub2 s := fun F => by
      obtain ⟨q, -, hq⟩ := hloc F
      exact ⟨q, hq⟩
    have hinvub : Section34FaceBallInvariants 𝒦 𝒦' h H tgtV tgtEBd ub1 ub2 := by
      obtain ⟨q₀, -⟩ := hget ∅
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hext₀, -⟩ := q₀.2
      refine ⟨fun s => ?_, fun s => ?_, fun s w hsw => ?_, fun s s' hss' => ?_, fun s => ?_,
        fun s e => ?_, fun s => ?_, fun s => ?_, fun s => ?_, ?_, hext₀, ?_⟩
      · obtain ⟨q, hq⟩ := hget {s}
        obtain ⟨h1, h2⟩ := hq s (Finset.mem_singleton_self s)
        rw [← h1, ← h2]
        exact q.2.1 s
      · obtain ⟨q, hq⟩ := hget {s}
        obtain ⟨h1, -⟩ := hq s (Finset.mem_singleton_self s)
        rw [← h1]
        exact q.2.2.1 s
      · obtain ⟨q, hq⟩ := hget {s}
        obtain ⟨h1, -⟩ := hq s (Finset.mem_singleton_self s)
        rw [← h1]
        exact q.2.2.2.1 s w hsw
      · obtain ⟨q, hq⟩ := hget {s, s'}
        obtain ⟨h1, -⟩ := hq s (Finset.mem_insert_self s {s'})
        obtain ⟨h1', -⟩ := hq s' (Finset.mem_insert_of_mem (Finset.mem_singleton_self s'))
        rw [← h1, ← h1']
        exact q.2.2.2.2.1 s s' hss'
      · obtain ⟨q, hq⟩ := hget {s}
        obtain ⟨-, h2⟩ := hq s (Finset.mem_singleton_self s)
        rw [← h2]
        exact q.2.2.2.2.2.1 s
      · obtain ⟨q, hq⟩ := hget {s}
        obtain ⟨-, h2⟩ := hq s (Finset.mem_singleton_self s)
        rw [← h2]
        exact q.2.2.2.2.2.2.1 s e
      · obtain ⟨q, hq⟩ := hget {s}
        obtain ⟨-, h2⟩ := hq s (Finset.mem_singleton_self s)
        rw [← h2]
        exact q.2.2.2.2.2.2.2.1 s
      · obtain ⟨q, hq⟩ := hget {s}
        obtain ⟨-, h2⟩ := hq s (Finset.mem_singleton_self s)
        rw [← h2]
        exact q.2.2.2.2.2.2.2.2.1 s
      · obtain ⟨q, hq⟩ := hget {s}
        obtain ⟨-, h2⟩ := hq s (Finset.mem_singleton_self s)
        have hfin := q.2.2.2.2.2.2.2.2.2.1 s
        simp only [section34TraceComponents] at hfin ⊢
        rwa [← h2]
      · intro t y hy
        rw [section34TetraObstacle, mem_union] at hy
        rcases hy with hy | hy
        · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hy
          exact q₀.2.2.2.2.2.2.2.2.2.2.1 t (Or.inl (mem_iUnion₂.mpr ⟨x, hx, hyx⟩))
        · obtain ⟨s, hs, hys⟩ := mem_iUnion₂.mp hy
          obtain ⟨q, hq⟩ := hget {s}
          obtain ⟨h1, -⟩ := hq s (Finset.mem_singleton_self s)
          rw [← h1] at hys
          exact q.2.2.2.2.2.2.2.2.2.2.1 t (Or.inr (mem_iUnion₂.mpr ⟨s, hs, hys⟩))
      · intro t w hw y hy hyH
        have hfin := finite_setOf_section34Incident (𝒦 := 𝒦) t
        obtain ⟨q, hq⟩ := hget hfin.toFinset
        have hobs : section34TetraObstacle tgtV ub1 t = section34TetraObstacle tgtV q.1.1 t := by
          simp only [section34TetraObstacle]
          congr 1
          exact iUnion₂_congr fun s hs => (hq s (hfin.mem_toFinset.mpr hs)).1.symm
        rw [hobs]
        exact q.2.2.2.2.2.2.2.2.2.2.2.2 t w hw y hy hyH
    refine ⟨⟨(ub1, ub2), hinvub⟩, fun a ha s => ?_⟩
    have hubs : rk ⟨(ub1, ub2), hinvub⟩ s = rk (pm s) s := hrk _ (pm s) s (hub2 s)
    by_cases hap : a = pm s
    · subst hap
      exact Or.inl ⟨hub1 s, hub2 s⟩
    rcases hc ha (hpm s) hap with hr | hr
    · rcases hr s with ⟨h1, h2⟩ | h1
      · exact Or.inl ⟨(hub1 s).trans h1, (hub2 s).trans h2⟩
      · exact Or.inr (hubs.trans_lt h1)
    · rcases hr s with ⟨h1, h2⟩ | h1
      · exact Or.inl ⟨(hub1 s).trans h1.symm, (hub2 s).trans h2.symm⟩
      · exact absurd (hpmin s a ha) (not_le.mpr h1)
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded hbound htrans
  refine ⟨m.1.1, m.1.2, m.2, fun g gBd s hg hoff hlt => ?_⟩
  have hr : r m ⟨(g, gBd), hg⟩ := by
    intro s'
    by_cases hs : s' = s
    · subst hs
      exact Or.inr hlt
    · exact Or.inl (hoff s' hs)
  rcases hm _ hr s with ⟨-, h2⟩ | h1
  · exact absurd (hrk m ⟨(g, gBd), hg⟩ s h2) (ne_of_lt hlt).symm
  · exact lt_asymm hlt h1

theorem exists_section34TerminalFaceBalls
    {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hcomp : ∀ (g gBd : Section34SimplexIndex 𝒦 3 → Set M₂) (s : Section34SimplexIndex 𝒦 3),
      Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
        (section34SplitDiskImage srcBd f₁) g gBd →
      Section34Compression 𝒦 𝒦' (section34VertexBallImage srcBd f₁)
        (section34SplitDiskImage src f₁) g gBd s →
      ∃ g' gBd' : Section34SimplexIndex 𝒦 3 → Set M₂,
        Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
          (section34SplitDiskImage srcBd f₁) g' gBd' ∧
        (∀ s', s' ≠ s → g' s' = g s' ∧ gBd' s' = gBd s') ∧
        section34FaceBallRank (section34VertexBallImage src f₁)
            (section34SplitDiskImage srcBd f₁) gBd' s <
          section34FaceBallRank (section34VertexBallImage src f₁)
            (section34SplitDiskImage srcBd f₁) gBd s)
    (hslide : ∀ (g gBd : Section34SimplexIndex 𝒦 3 → Set M₂) (s : Section34SimplexIndex 𝒦 3),
      Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
        (section34SplitDiskImage srcBd f₁) g gBd →
      Section34BigonSlide 𝒦 𝒦' (section34VertexBallImage src f₁)
        (section34VertexBallImage srcBd f₁) (section34SplitDiskImage src f₁)
        (section34SplitDiskImage srcBd f₁) gBd s →
      ∃ g' gBd' : Section34SimplexIndex 𝒦 3 → Set M₂,
        Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
          (section34SplitDiskImage srcBd f₁) g' gBd' ∧
        (∀ s', s' ≠ s → g' s' = g s' ∧ gBd' s' = gBd s') ∧
        section34FaceBallRank (section34VertexBallImage src f₁)
            (section34SplitDiskImage srcBd f₁) gBd' s <
          section34FaceBallRank (section34VertexBallImage src f₁)
            (section34SplitDiskImage srcBd f₁) gBd s) :
    ∃ fbl' fblBd' : Section34SimplexIndex 𝒦 3 → Set M₂,
      Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
        (section34SplitDiskImage srcBd f₁) fbl' fblBd' ∧
      (∀ s, ¬ Section34Compression 𝒦 𝒦' (section34VertexBallImage srcBd f₁)
        (section34SplitDiskImage src f₁) fbl' fblBd' s) ∧
      ∀ s, ¬ Section34BigonSlide 𝒦 𝒦' (section34VertexBallImage src f₁)
        (section34VertexBallImage srcBd f₁) (section34SplitDiskImage src f₁)
        (section34SplitDiskImage srcBd f₁) fblBd' s := by
  obtain ⟨fbl', fblBd', hinv', hmax⟩ := exists_section34FaceBallInvariants_forall_not_rank_lt hinv
  refine ⟨fbl', fblBd', hinv', fun s hop => ?_, fun s hop => ?_⟩
  · obtain ⟨g', gBd', hg', hoff, hlt⟩ := hcomp fbl' fblBd' s hinv' hop
    exact hmax g' gBd' s hg' hoff hlt
  · obtain ⟨g', gBd', hg', hoff, hlt⟩ := hslide fbl' fblBd' s hinv' hop
    exact hmax g' gBd' s hg' hoff hlt

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34TerminalFaceBalls.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LocallyFiniteSeparatingNeighborhoods.lean ======
section


open Set Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_isOpen_inter_subset_interior_of_locallyFinite {X ι : Type*} [MetricSpace X]
    {A : ι → Set X} (hA : ∀ i, IsClosed (A i)) (hloc : LocallyFinite A) {Z : Set X}
    (hAZ : ∀ i j, i ≠ j → A i ∩ A j ⊆ interior Z) {G : ι → Set X} (hG : ∀ i, IsOpen (G i))
    (hAG : ∀ i, A i ⊆ G i) :
    ∃ W : ι → Set X, (∀ i, IsOpen (W i)) ∧ (∀ i, A i ⊆ W i) ∧ (∀ i, W i ⊆ G i) ∧
      ∀ i j, i ≠ j → W i ∩ W j ⊆ interior Z := by
  classical
  let E : ι → Set X := fun i => A i \ interior Z
  have hEc : ∀ i, IsClosed (E i) := fun i => (hA i).sdiff isOpen_interior
  have hEloc : LocallyFinite E := hloc.subset fun i => sdiff_subset
  let F : ι → Set X := fun i => ⋃ j : {j // j ≠ i}, E j
  have hFc : ∀ i, IsClosed (F i) := fun i =>
    (hEloc.comp_injective Subtype.val_injective).isClosed_iUnion fun j => hEc j
  have hEF : ∀ i j, j ≠ i → E j ⊆ F i := fun i j hji =>
    subset_iUnion (fun j : {j // j ≠ i} => E j) ⟨j, hji⟩
  have hdisj : ∀ i, Disjoint (E i) (F i) := by
    intro i
    rw [Set.disjoint_left]
    intro x hxi hxF
    obtain ⟨⟨j, hji⟩, hxj⟩ := mem_iUnion.mp hxF
    exact hxi.2 (hAZ i j hji.symm ⟨hxi.1, hxj.1⟩)
  let O : ι → Set X := fun i =>
    if (E i).Nonempty then
      (if (F i).Nonempty then {x | infDist x (E i) < infDist x (F i)} else univ)
    else ∅
  have hOo : ∀ i, IsOpen (O i) := by
    intro i
    simp only [O]
    split_ifs
    · exact isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _)
    · exact isOpen_univ
    · exact isOpen_empty
  have hEO : ∀ i, E i ⊆ O i := by
    intro i x hx
    have hne : (E i).Nonempty := ⟨x, hx⟩
    simp only [O, ite_eq_left hne]
    split_ifs with hF
    · change infDist x (E i) < infDist x (F i)
      rw [infDist_zero_of_mem hx]
      apply (infDist_pos_iff_notMem_closure hF).mp
      rw [(hFc i).closure_eq]
      exact Set.disjoint_left.mp (hdisj i) hx
    · exact mem_univ x
  have hOO : ∀ i j, i ≠ j → ∀ x, x ∈ O i → x ∉ O j := by
    intro i j hij x hi hj
    by_cases hEi : (E i).Nonempty
    · by_cases hEj : (E j).Nonempty
      · have hFi : (F i).Nonempty := hEj.mono (hEF i j hij.symm)
        have hFj : (F j).Nonempty := hEi.mono (hEF j i hij)
        simp only [O, ite_eq_left hEi, ite_eq_left hFi] at hi
        simp only [O, ite_eq_left hEj, ite_eq_left hFj] at hj
        have h1 : infDist x (F i) ≤ infDist x (E j) :=
          infDist_le_infDist_of_subset (hEF i j hij.symm) hEj
        have h2 : infDist x (F j) ≤ infDist x (E i) :=
          infDist_le_infDist_of_subset (hEF j i hij) hEi
        have hi' : infDist x (E i) < infDist x (F i) := hi
        have hj' : infDist x (E j) < infDist x (F j) := hj
        linarith
      · simp only [O, ite_eq_right hEj] at hj
        exact hj
    · simp only [O, ite_eq_right hEi] at hi
      exact hi
  refine ⟨fun i => (O i ∪ interior Z) ∩ G i,
    fun i => ((hOo i).union isOpen_interior).inter (hG i), fun i x hx => ⟨?_, hAG i hx⟩,
    fun i => inter_subset_right, ?_⟩
  · by_cases hxZ : x ∈ interior Z
    · exact Or.inr hxZ
    · exact Or.inl (hEO i ⟨hx, hxZ⟩)
  · rintro i j hij x ⟨⟨hi | hi, -⟩, ⟨hj | hj, -⟩⟩
    · exact absurd hj (hOO i j hij x hi)
    · exact hj
    · exact hi
    · exact hi

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LocallyFiniteSeparatingNeighborhoods.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34FaceBallNeighborhoods.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U W : Set M₁} {h : M₁ → M₂} {η ψ : M₁ → ℝ} {H : Finset Ea → Set M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U} {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea} {f₁ : M₁ → M₂}

open Classical in
theorem exists_section34FaceBallNeighborhoods (hU : IsOpen U)
    (hh : IsEmbedding (U.domRestrict h))
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) (hctrl : Section34CarrierControl U 𝒦 h η H)
    (hgraph : Section34GraphFrame U W h ψ H 𝒦 𝒦' src cr f₁)
    (Bad : Section34SimplexIndex 𝒦 3 → Set M₂) (hBadc : ∀ s, IsClosed (Bad s))
    (hBad : ∀ s, Disjoint (h '' simplexBody 𝒦 s.1) (Bad s)) :
    ∃ (Wn : Section34SimplexIndex 𝒦 3 → Set M₂)
      (c : Section34SimplexIndex 𝒦 3 → OpenPartialHomeomorph M₂ (EuclideanSpace ℝ (Fin 3))),
      (∀ s, c s ∈ (plGroupoid 3).maximalAtlas M₂) ∧ (∀ s, IsOpen (Wn s)) ∧
      (∀ s, Wn s ⊆ (c s).source) ∧ (∀ s, h '' simplexBody 𝒦 s.1 ⊆ Wn s) ∧
      (∀ (s : Section34SimplexIndex 𝒦 3) (t : Section34SimplexIndex 𝒦 4),
        Section34Incident s.1 t.1 → Wn s ⊆ interior (H t.1)) ∧
      (∀ (s : Section34SimplexIndex 𝒦 3) (w : Section34VertexIndex 𝒦 𝒦'),
        ¬ Section34Incident w.1 s.1 → Wn s ∩ section34VertexBallImage src f₁ w = ∅) ∧
      (∀ s s', s ≠ s' → Wn s ∩ Wn s' ⊆ interior (⋃ w, section34VertexBallImage src f₁ w)) ∧
      (∀ s : Section34SimplexIndex 𝒦 3,
        Wn s ⊆ h '' (𝒦.map '' ⋃ v ∈ s.1, openStar 𝒦.complex v)) ∧
      (∀ s, Disjoint (Wn s) (Bad s)) ∧
      ∀ s, ∃ C B : Set M₂, IsPLCellOn 3 C B ∧ h '' simplexBody 𝒦 s.1 ⊆ interior C ∧
        C ⊆ Wn s := by
  obtain ⟨hK, -, -, hcell, -⟩ := id hcut
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcof⟩ := id hcut
  obtain ⟨hcarrier, hHU, hHlf, -, hHcell, hchart⟩ := id hctrl
  obtain ⟨-, -, hf₁, hN, -, -, -, hvb, -, -, hcr, -, hcrfin, hsub⟩ := id hgraph
  have hNV : ∀ v : Section34VertexIndex 𝒦 𝒦',
      src (.vertexBall v) ⊆ section34CutNeighborhood src :=
    fun v => subset_iUnion (fun v => src (Section34Label.vertexBall v)) v
  have hhU : ContinuousOn h U := continuousOn_iff_continuous_domRestrict.mpr hh.continuous
  have hhinj : InjOn h U := fun a ha b hb hab =>
    congrArg Subtype.val (@hh.injective ⟨a, ha⟩ ⟨b, hb⟩ hab)
  have hXo : IsOpen (h '' U) :=
    isOpen_image_of_continuousOn_injOn (E := EuclideanSpace ℝ (Fin 3)) hU hhU hhinj
  have hΦcont : ContinuousOn (fun z => h (𝒦.map z)) 𝒦.complex.space :=
    hhU.comp 𝒦.continuousOn fun z hz => 𝒦.bijOn.mapsTo hz
  have hΦinj : InjOn (fun z => h (𝒦.map z)) 𝒦.complex.space := fun z hz z' hz' hzz =>
    𝒦.bijOn.injOn hz hz' (hhinj (𝒦.bijOn.mapsTo hz) (𝒦.bijOn.mapsTo hz') hzz)
  let E' : 𝒦.complex.space → h '' U := fun z =>
    ⟨h (𝒦.map z), 𝒦.map z, 𝒦.bijOn.mapsTo z.2, rfl⟩
  have hE' : IsEmbedding E' := by
    let k : 𝒦.complex.space → U := fun z => ⟨𝒦.map z, 𝒦.bijOn.mapsTo z.2⟩
    have hk : IsEmbedding k := 𝒦.isEmbedding.codRestrict U fun z => 𝒦.bijOn.mapsTo z.2
    exact (IsEmbedding.subtypeVal.of_comp_iff (f := E')).mp (hh.comp hk)
  have hE'surj : Function.Surjective E' := by
    rintro ⟨_, u, hu, rfl⟩
    obtain ⟨z, hz, rfl⟩ := 𝒦.bijOn.surjOn hu
    exact ⟨⟨z, hz⟩, rfl⟩
  have himgOpen : ∀ S : Set 𝒦.complex.space, IsOpen S → IsOpen (E' '' S) := by
    intro S hS
    obtain ⟨O, hO, rfl⟩ := hE'.isInducing.isOpen_iff.mp hS
    rw [hE'surj.image_preimage]
    exact hO
  have hstarOpen : ∀ v, IsOpen ((Subtype.val : 𝒦.complex.space → Ea) ⁻¹'
      openStar 𝒦.complex v) := by
    intro v
    have heq : (Subtype.val : 𝒦.complex.space → Ea) ⁻¹' openStar 𝒦.complex v =
        (Subtype.val ⁻¹' avoidingUnion 𝒦.complex v)ᶜ := by
      ext z
      exact ⟨fun hz => hz.2, fun hz => ⟨z.2, hz⟩⟩
    rw [heq]
    exact (𝒦.isClosed_preimage_avoidingUnion v).isOpen_compl
  choose ts hts using hcof
  choose c hc hcsrc using fun s : Section34SimplexIndex 𝒦 3 => hchart (ts s).1 (ts s).2.1
  have hbodyCS : ∀ s t : Finset Ea, (∃ v ∈ s, v ∈ t) → s ∈ 𝒦.complex.faces →
      simplexBody 𝒦 s ⊆ Section34CarrierSupport 𝒦 t := by
    rintro s t ⟨v, hvs, hvt⟩ hs _ ⟨z, hz, rfl⟩
    simp only [Section34CarrierSupport, mem_iUnion₂]
    exact ⟨v, hvt, s, ⟨hs, hvs⟩, z, hz, rfl⟩
  have hbodyH : ∀ (s : Section34SimplexIndex 𝒦 3) (t : Section34SimplexIndex 𝒦 4),
      Section34Incident s.1 t.1 → h '' simplexBody 𝒦 s.1 ⊆ interior (H t.1) := by
    intro s t hst
    obtain ⟨v, hv⟩ := 𝒦.complex.nonempty_of_mem_faces s.2.1
    have hvt : v ∈ t.1 := mem_of_mem_convexHull_of_singleton_mem _
      (𝒦.complex.down_closed s.2.1 (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v)) t.2.1 (hst (Finset.mem_coe.mpr hv))
    exact (image_mono (hbodyCS s.1 t.1 ⟨v, hv, hvt⟩ s.2.1)).trans (hcarrier t.1 t.2.1)
  have hbodyHs : ∀ s : Section34SimplexIndex 𝒦 3, h '' simplexBody 𝒦 s.1 ⊆ H s.1 := by
    intro s
    obtain ⟨v, hv⟩ := 𝒦.complex.nonempty_of_mem_faces s.2.1
    exact ((image_mono (hbodyCS s.1 s.1 ⟨v, hv, hv⟩ s.2.1)).trans
      (hcarrier s.1 s.2.1)).trans interior_subset
  have hbodyC : ∀ s : Section34SimplexIndex 𝒦 3, IsCompact (h '' simplexBody 𝒦 s.1) := by
    intro s
    have heq : h '' simplexBody 𝒦 s.1 =
        (fun z => h (𝒦.map z)) '' convexHull ℝ (s.1 : Set Ea) := by
      rw [simplexBody, image_image]
    rw [heq]
    exact (s.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).image_of_continuousOn
      (hΦcont.mono (𝒦.complex.convexHull_subset_space s.2.1))
  have hAc : ∀ s : Section34SimplexIndex 𝒦 3,
      IsClosed ((Subtype.val : h '' U → M₂) ⁻¹' (h '' simplexBody 𝒦 s.1)) :=
    fun s => (hbodyC s).isClosed.preimage continuous_subtype_val
  have hAlf : LocallyFinite fun s : Section34SimplexIndex 𝒦 3 =>
      (Subtype.val : h '' U → M₂) ⁻¹' (h '' simplexBody 𝒦 s.1) := by
    intro x
    obtain ⟨V, hV, hfin⟩ := hHlf x.1 x.2
    refine ⟨Subtype.val ⁻¹' V, ?_, ?_⟩
    · rw [mem_nhds_subtype_iff_nhdsWithin, Subtype.image_preimage_coe]
      exact Filter.inter_mem self_mem_nhdsWithin hV
    · refine (Set.Finite.preimage Subtype.val_injective.injOn hfin).subset ?_
      rintro s ⟨y, hyA, hyV⟩
      exact ⟨s.2.1, y.1, hbodyHs s hyA, hyV⟩
  have hZo : IsOpen ((Subtype.val : h '' U → M₂) ⁻¹'
      interior (⋃ w, section34VertexBallImage src f₁ w)) :=
    isOpen_interior.preimage continuous_subtype_val
  have hNeq : f₁ '' section34CutNeighborhood src = ⋃ w, section34VertexBallImage src f₁ w := by
    rw [section34CutNeighborhood, image_iUnion]
    rfl
  have hΓint : h '' graphSkeletonSpace 𝒦 ⊆ interior (⋃ w, section34VertexBallImage src f₁ w) := by
    rw [← hNeq]
    exact subset_interior_iff_mem_nhdsSet.mpr hN
  have hAZ : ∀ s s' : Section34SimplexIndex 𝒦 3, s ≠ s' →
      (Subtype.val : h '' U → M₂) ⁻¹' (h '' simplexBody 𝒦 s.1) ∩
        (Subtype.val : h '' U → M₂) ⁻¹' (h '' simplexBody 𝒦 s'.1) ⊆
      interior ((Subtype.val : h '' U → M₂) ⁻¹'
        interior (⋃ w, section34VertexBallImage src f₁ w)) := by
    intro s s' hss' x ⟨hx, hx'⟩
    rw [hZo.interior_eq]
    obtain ⟨_, ⟨z, hz, rfl⟩, hmz⟩ := hx
    obtain ⟨_, ⟨z', hz', rfl⟩, hmz'⟩ := hx'
    have hzK := 𝒦.complex.convexHull_subset_space s.2.1 hz
    have hz'K := 𝒦.complex.convexHull_subset_space s'.2.1 hz'
    have hzz : z = z' := hΦinj hzK hz'K (hmz.trans hmz'.symm)
    subst hzz
    have hint := 𝒦.complex.inter_subset_convexHull s.2.1 s'.2.1 ⟨hz, hz'⟩
    rw [← Finset.coe_inter] at hint
    have hne : (s.1 ∩ s'.1).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.coe_empty, convexHull_empty] at hint
      exact hint
    have hface : s.1 ∩ s'.1 ∈ 𝒦.complex.faces :=
      𝒦.complex.down_closed s.2.1 Finset.inter_subset_left hne
    have hcard : (s.1 ∩ s'.1).card ≤ 2 := by
      have hlt : s.1 ∩ s'.1 ⊂ s.1 := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq => hss' ?_⟩
        have hsub' : s.1 ⊆ s'.1 := heq ▸ Finset.inter_subset_right
        exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub' (by rw [s.2.2, s'.2.2]))
      have := Finset.card_lt_card hlt
      rw [s.2.2] at this
      omega
    change x.1 ∈ interior _
    rw [← hmz]
    apply hΓint
    exact ⟨𝒦.map z, mem_iUnion₂.mpr ⟨s.1 ∩ s'.1, ⟨hface, hcard⟩, z, hint, rfl⟩, rfl⟩
  have hincfin : ∀ s : Section34SimplexIndex 𝒦 3,
      {t : Section34SimplexIndex 𝒦 4 | Section34Incident s.1 t.1}.Finite := by
    intro s
    refine Set.Finite.of_finite_image (f := fun t : Section34SimplexIndex 𝒦 4 =>
      (⟨t.1, t.2.1⟩ : 𝒦.complex.faces)) ((𝒦.cofaces_finite s.2.1).subset ?_) ?_
    · rintro _ ⟨t, hst, rfl⟩
      change s.1 ⊆ t.1
      intro v hv
      exact mem_of_mem_convexHull_of_singleton_mem _
        (𝒦.complex.down_closed s.2.1 (Finset.singleton_subset_iff.mpr hv)
          (Finset.singleton_nonempty v)) t.2.1 (hst (Finset.mem_coe.mpr hv))
    · intro t _ t' _ htt
      have htt' : (⟨t.1, t.2.1⟩ : 𝒦.complex.faces) = ⟨t'.1, t'.2.1⟩ := htt
      exact Subtype.ext (Subtype.mk.inj htt')
  have hVnear : ∀ s : Section34SimplexIndex 𝒦 3, {w : Section34VertexIndex 𝒦 𝒦' |
      (section34VertexBallImage src f₁ w ∩ H (ts s).1).Nonempty}.Finite := by
    intro s
    have hLF : ∀ x ∈ h '' U, ∃ V ∈ 𝓝 x,
        {l : 𝒦.complex.faces | (H l.1 ∩ V).Nonempty}.Finite := by
      intro x hx
      obtain ⟨V, hV, hfin⟩ := hHlf x hx
      refine ⟨V, (hXo.nhdsWithin_eq hx) ▸ hV, ?_⟩
      refine (Set.Finite.preimage Subtype.val_injective.injOn hfin).subset ?_
      intro l hl
      exact ⟨l.2, hl⟩
    have hSig := finite_inter_nonempty_of_isCompact_of_locallyFinite
      (fun l : 𝒦.complex.faces => H l.1) (h '' U) (H (ts s).1)
      (hHcell (ts s).1 (ts s).2.1).isCompact (hHU (ts s).1 (ts s).2.1) hLF
    refine ((hSig.biUnion fun l _ => hcrfin l.1)).subset ?_
    intro w hw
    obtain ⟨y, hyw, hyH⟩ := hw
    refine mem_iUnion₂.mpr ⟨⟨cr w, hcr w⟩, ⟨y, hsub w (Or.inr hyw), hyH⟩, rfl⟩
  have hObc : ∀ s : Section34SimplexIndex 𝒦 3, IsClosed (⋃ w ∈ {w : Section34VertexIndex 𝒦 𝒦' |
      ¬ Section34Incident w.1 s.1 ∧ (section34VertexBallImage src f₁ w ∩ H (ts s).1).Nonempty},
      section34VertexBallImage src f₁ w) :=
    fun s => ((hVnear s).subset (t := {w : Section34VertexIndex 𝒦 𝒦' |
      ¬ Section34Incident w.1 s.1 ∧ (section34VertexBallImage src f₁ w ∩ H (ts s).1).Nonempty})
        fun w hw => hw.2).isClosed_biUnion fun w _ =>
      ((hcell (.vertexBall w)).isCompact.image_of_continuousOn
        (hf₁.continuousOn.mono (hNV w))).isClosed
  have hOopen : ∀ s : Section34SimplexIndex 𝒦 3,
      IsOpen (E' '' ((Subtype.val : 𝒦.complex.space → Ea) ⁻¹'
        ⋃ v ∈ s.1, openStar 𝒦.complex v)) := by
    intro s
    apply himgOpen
    rw [preimage_iUnion₂]
    exact isOpen_biUnion fun v _ => hstarOpen v
  have hGo : ∀ s : Section34SimplexIndex 𝒦 3, IsOpen ((Subtype.val : h '' U → M₂) ⁻¹'
      ((c s).source ∩ (⋂ t ∈ {t : Section34SimplexIndex 𝒦 4 | Section34Incident s.1 t.1},
        interior (H t.1)) ∩ (⋃ w ∈ {w : Section34VertexIndex 𝒦 𝒦' |
          ¬ Section34Incident w.1 s.1 ∧
            (section34VertexBallImage src f₁ w ∩ H (ts s).1).Nonempty},
          section34VertexBallImage src f₁ w)ᶜ ∩ (Bad s)ᶜ) ∩
      E' '' ((Subtype.val : 𝒦.complex.space → Ea) ⁻¹' ⋃ v ∈ s.1, openStar 𝒦.complex v)) :=
    fun s => ((((c s).open_source.inter ((hincfin s).isOpen_biInter fun t _ =>
      isOpen_interior)).inter (hObc s).isOpen_compl).inter
        (hBadc s).isOpen_compl).preimage continuous_subtype_val |>.inter (hOopen s)
  have hAG : ∀ s : Section34SimplexIndex 𝒦 3,
      (Subtype.val : h '' U → M₂) ⁻¹' (h '' simplexBody 𝒦 s.1) ⊆
      (Subtype.val : h '' U → M₂) ⁻¹'
        ((c s).source ∩ (⋂ t ∈ {t : Section34SimplexIndex 𝒦 4 | Section34Incident s.1 t.1},
          interior (H t.1)) ∩ (⋃ w ∈ {w : Section34VertexIndex 𝒦 𝒦' |
            ¬ Section34Incident w.1 s.1 ∧
              (section34VertexBallImage src f₁ w ∩ H (ts s).1).Nonempty},
            section34VertexBallImage src f₁ w)ᶜ ∩ (Bad s)ᶜ) ∩
      E' '' ((Subtype.val : 𝒦.complex.space → Ea) ⁻¹' ⋃ v ∈ s.1, openStar 𝒦.complex v) := by
    intro s x hx
    have hxH : x.1 ∈ interior (H (ts s).1) := hbodyH s (ts s) (hts s) hx
    refine ⟨⟨⟨⟨hcsrc s (interior_subset hxH), mem_iInter₂.mpr fun t hst => hbodyH s t hst hx⟩,
      ?_⟩, fun hxB => disjoint_left.mp (hBad s) hx hxB⟩, ?_⟩
    · intro hxOb
      obtain ⟨w, ⟨hw, -⟩, hxw⟩ := mem_iUnion₂.mp hxOb
      exact hw (hvb w s ⟨x.1, hxw, hx⟩)
    · obtain ⟨_, ⟨z, hz, rfl⟩, hmz⟩ := hx
      have hzK := 𝒦.complex.convexHull_subset_space s.2.1 hz
      obtain ⟨ρ, hρ, hzρ⟩ := exists_face_mem_openSimplex 𝒦.complex hzK
      have hρs := face_subset_of_mem_openSimplex_of_mem_convexHull _ hρ s.2.1 hzρ hz
      obtain ⟨v, hv⟩ := 𝒦.complex.nonempty_of_mem_faces hρ
      refine ⟨⟨z, hzK⟩, mem_iUnion₂.mpr ⟨v, hρs hv, hzK,
        notMem_avoidingUnion_of_mem_openSimplex _ hρ hzρ hv⟩, Subtype.ext hmz⟩
  obtain ⟨W', hW'o, hAW', hW'G, hW'Z⟩ :=
    exists_isOpen_inter_subset_interior_of_locallyFinite hAc hAlf hAZ hGo hAG
  have hWo : ∀ s, IsOpen (Subtype.val '' W' s) := fun s => hXo.isOpenMap_subtype_val _ (hW'o s)
  have hWsrc : ∀ s, Subtype.val '' W' s ⊆ (c s).source := by
    rintro s _ ⟨x, hx, rfl⟩
    exact (hW'G s hx).1.1.1.1
  have hbodyW : ∀ s, h '' simplexBody 𝒦 s.1 ⊆ Subtype.val '' W' s := by
    intro s y hy
    have hyX : y ∈ h '' U := hHU s.1 s.2.1 (hbodyHs s hy)
    exact ⟨⟨y, hyX⟩, hAW' s hy, rfl⟩
  refine ⟨fun s => Subtype.val '' W' s, c, hc, hWo, hWsrc, hbodyW, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro s t hst _ ⟨x, hx, rfl⟩
    exact mem_iInter₂.mp (hW'G s hx).1.1.1.2 t hst
  · intro s w hw
    apply eq_empty_of_forall_notMem
    rintro _ ⟨⟨x, hx, rfl⟩, hxw⟩
    have hG := hW'G s hx
    have hxH : x.1 ∈ H (ts s).1 := interior_subset (mem_iInter₂.mp hG.1.1.1.2 (ts s) (hts s))
    exact hG.1.1.2 (mem_iUnion₂.mpr ⟨w, ⟨hw, x.1, hxw, hxH⟩, hxw⟩)
  · rintro s s' hss' _ ⟨⟨x, hx, rfl⟩, ⟨x', hx', hxx'⟩⟩
    have hxeq : x' = x := Subtype.ext hxx'
    subst hxeq
    have hZ := hW'Z s s' hss' ⟨hx, hx'⟩
    rw [hZo.interior_eq] at hZ
    exact hZ
  · rintro s _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hzx⟩ := (hW'G s hx).2
    rw [← hzx]
    exact ⟨𝒦.map z, ⟨z, hz, rfl⟩, rfl⟩
  · intro s
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hxB
    exact (hW'G s hx).1.2 hxB
  · intro s
    exact Moise305Tame.exists_isPLCellOn_superset_image_of_isPLBall_two hU 𝒦 hK hhU hhinj
      (isPLBall_convexHull_of_affineIndependent s.1 (𝒦.complex.indep s.2.1) (by rw [s.2.2]))
      (𝒦.complex.convexHull_subset_space s.2.1) (hc s) (hWo s) (hWsrc s) (hbodyW s)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34FaceBallNeighborhoods.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/TetrahedronStarComplement.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem isConnected_closedStar_sdiff_convexHull (K : Geometry.SimplicialComplex ℝ E) {v : E}
    {t : Finset E} (ht : t ∈ K.faces) (hvt : v ∈ t) (hcard : t.card = 4)
    (hlk : IsPLSphere 2 (SimplicialComplex.geometricLink K {v}).space) :
    IsConnected (closedStar K v \ convexHull ℝ (t : Set E)) := by
  classical
  have hv : ({v} : Finset E) ∈ K.faces :=
    K.down_closed ht (Finset.singleton_subset_iff.mpr hvt) (Finset.singleton_nonempty v)
  have hf : AffineIndependent ℝ ((↑) : ↥(t.erase v) → E) :=
    affineIndependent_of_subset (K.indep ht) (Finset.erase_subset v t)
  have hfcard : (t.erase v).card = 2 + 1 := by rw [Finset.card_erase_of_mem hvt, hcard]
  have hfne : (t.erase v).Nonempty := Finset.card_pos.mp (by omega)
  have hLK : (simplexComplex (t.erase v) hf).faces ⊆
      (SimplicialComplex.geometricLink K {v}).faces := by
    rintro ρ ⟨hρne, hρf⟩
    exact (SimplicialComplex.mem_geometricLink_singleton K v ρ).mpr
      ⟨hρne, fun h => Finset.notMem_erase v t (hρf h),
        K.down_closed ht (Finset.insert_subset hvt (hρf.trans (Finset.erase_subset v t)))
          (Finset.insert_nonempty v ρ)⟩
  have hp := isConeBase_geometricLink K (p := v)
  have hcone : (coneComplex (hp.of_faces_subset hLK)).space = convexHull ℝ (t : Set E) := by
    ext x
    rw [mem_coneComplex_space_iff, simplexComplex_space _ hf hfne]
    constructor
    · rintro (hx | ⟨z, hz, s, hs, hs1, hx⟩)
      · rw [hx]
        exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hvt)
      · have h := mem_convexHull_insert_of_combo (p := v) hz hs.le hs1
        rw [Finset.insert_erase hvt] at h
        rw [hx]
        exact h
    · intro hx
      rw [← Finset.insert_erase hvt] at hx
      exact exists_combo_of_mem_convexHull_insert (Finset.notMem_erase v t) hx
  rw [closedStar_eq_coneComplex_space K hv, ← hcone]
  apply hp.isConnected_sdiff_coneComplex hLK
  rw [simplexComplex_space _ hf hfne]
  exact hlk.isConnected_sdiff_of_isPLBall_two
    (isPLBall_convexHull_of_affineIndependent _ hf hfcard)
    ((SimplicialComplex.geometricLink K {v}).convexHull_subset_space (hLK ⟨hfne, subset_rfl⟩))

section LocallyFinite

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  {U : Set X}

open Classical in
theorem LocallyFinitePLPieceIn.exists_insert_mem_faces_ne (𝒦 : LocallyFinitePLPieceIn E 3 X U)
    (hK : IsCombinatorialManifold 3 𝒦.complex) {s : Finset E} (hs : s ∈ 𝒦.complex.faces)
    (hs3 : s.card = 3) {d : E} (hds : d ∉ s) (hins : insert d s ∈ 𝒦.complex.faces) :
    ∃ z, z ∉ s ∧ z ≠ d ∧ insert z s ∈ 𝒦.complex.faces := by
  classical
  have hsph := 𝒦.isPLSphere_geometricLink (n := 2) hK hs (k := 2) (by omega) le_rfl
  rw [Nat.sub_self] at hsph
  have : Finite (SimplicialComplex.geometricLink 𝒦.complex s).faces :=
    (𝒦.geometricLink_faces_finite hs).to_subtype
  have hmem : ∀ z, ({z} : Finset E) ∈ (SimplicialComplex.geometricLink 𝒦.complex s).faces ↔
      z ∉ s ∧ insert z s ∈ 𝒦.complex.faces := by
    intro z
    change ({z} : Finset E).Nonempty ∧ Disjoint s {z} ∧ s ∪ {z} ∈ 𝒦.complex.faces ↔ _
    rw [Finset.disjoint_singleton_right, Finset.union_comm, ← Finset.insert_eq]
    exact ⟨fun h => h.2, fun h => ⟨Finset.singleton_nonempty z, h⟩⟩
  have hd : d ∈ (SimplicialComplex.geometricLink 𝒦.complex s).space :=
    (SimplicialComplex.geometricLink 𝒦.complex s).convexHull_subset_space ((hmem d).mpr ⟨hds, hins⟩)
      (by simp)
  obtain ⟨x, y, hxy, hxyS⟩ := isPLSphere_zero_iff.mp hsph
  obtain ⟨z, hzS, hzd⟩ : ∃ z ∈ (SimplicialComplex.geometricLink 𝒦.complex s).space, z ≠ d := by
    rw [hxyS] at hd ⊢
    rcases hd with hdx | hdy
    · exact ⟨y, Or.inr rfl, fun h => hxy (hdx.symm.trans h.symm)⟩
    · exact ⟨x, Or.inl rfl, fun h => hxy (h.trans (mem_singleton_iff.mp hdy))⟩
  obtain ⟨ρ, hρ, hzρ⟩ := (SimplicialComplex.geometricLink 𝒦.complex s).mem_space_iff.mp hzS
  have hρcard : ρ.card ≤ 0 + 1 := card_le_of_isPLSphere (m := 0) _ hsph hρ
  have hρpos := Finset.card_pos.mpr
    ((SimplicialComplex.geometricLink 𝒦.complex s).nonempty_of_mem_faces hρ)
  obtain ⟨z', rfl⟩ := Finset.card_eq_one.mp (show ρ.card = 1 by omega)
  rw [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hzρ
  subst hzρ
  exact ⟨z, ((hmem z).mp hρ).1, hzd, ((hmem z).mp hρ).2⟩

theorem LocallyFinitePLPieceIn.isPreconnected_iUnion_closedStar_sdiff_convexHull
    (𝒦 : LocallyFinitePLPieceIn E 3 X U) (hK : IsCombinatorialManifold 3 𝒦.complex)
    {t : Finset E} (ht : t ∈ 𝒦.complex.faces) (hcard : t.card = 4) :
    IsPreconnected (⋃ v ∈ t, closedStar 𝒦.complex v \ convexHull ℝ (t : Set E)) := by
  classical
  have hW : ∀ v ∈ t, IsConnected (closedStar 𝒦.complex v \ convexHull ℝ (t : Set E)) :=
    fun v hv => isConnected_closedStar_sdiff_convexHull _ ht hv hcard
      (hK v (𝒦.complex.down_closed ht (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v)))
  have hmeet : ∀ a ∈ t, ∀ b ∈ t, ((closedStar 𝒦.complex a \ convexHull ℝ (t : Set E)) ∩
      (closedStar 𝒦.complex b \ convexHull ℝ (t : Set E))).Nonempty := by
    intro a ha b hb
    obtain ⟨d, hdt, hda, hdb⟩ : ∃ d ∈ t, d ≠ a ∧ d ≠ b := by
      by_contra hcon
      have hsub : t ⊆ {a, b} := by
        intro d hd
        by_cases hda : d = a
        · rw [hda]
          exact Finset.mem_insert_self a {b}
        · by_cases hdb : d = b
          · rw [hdb]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          · exact absurd ⟨d, hd, hda, hdb⟩ hcon
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_insert_le a ({b} : Finset E)
      rw [Finset.card_singleton] at h2
      omega
    have hs : t.erase d ∈ 𝒦.complex.faces :=
      𝒦.complex.down_closed ht (Finset.erase_subset d t)
        (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hdt]; omega))
    have hs3 : (t.erase d).card = 3 := by rw [Finset.card_erase_of_mem hdt, hcard]
    have hins : insert d (t.erase d) ∈ 𝒦.complex.faces := by
      rw [Finset.insert_erase hdt]
      exact ht
    obtain ⟨z, hzs, hzd, hzins⟩ :=
      𝒦.exists_insert_mem_faces_ne hK hs hs3 (Finset.notMem_erase d t) hins
    have hzt : z ∉ convexHull ℝ (t : Set E) := by
      intro hz
      have hzv : ({z} : Finset E) ∈ 𝒦.complex.faces :=
        𝒦.complex.down_closed hzins (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self z _))
          (Finset.singleton_nonempty z)
      have hzt' := mem_of_mem_convexHull_of_singleton_mem _ hzv ht hz
      exact hzs (Finset.mem_erase.mpr ⟨hzd, hzt'⟩)
    have hzhull : z ∈ convexHull ℝ ((insert z (t.erase d) : Finset E) : Set E) :=
      subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self z _))
    have hmemStar : ∀ c ∈ t, c ≠ d → z ∈ closedStar 𝒦.complex c := by
      intro c hc hcd
      have hc' : c ∈ insert z (t.erase d) :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hcd, hc⟩)
      exact mem_iUnion₂.mpr ⟨insert z (t.erase d),
        ⟨hzins, subset_convexHull ℝ _ (Finset.mem_coe.mpr hc')⟩, hzhull⟩
    exact ⟨z, ⟨hmemStar a ha hda.symm, hzt⟩, hmemStar b hb hdb.symm, hzt⟩
  obtain ⟨a₀, ha₀⟩ : t.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x₀, hx₀⟩ := (hW a₀ ha₀).nonempty
  have heq : (⋃ v ∈ t, closedStar 𝒦.complex v \ convexHull ℝ (t : Set E)) =
      ⋃₀ ((fun v => (closedStar 𝒦.complex v \ convexHull ℝ (t : Set E)) ∪
        (closedStar 𝒦.complex a₀ \ convexHull ℝ (t : Set E))) '' (t : Set E)) := by
    rw [sUnion_image]
    apply Subset.antisymm
    · exact iUnion₂_mono fun v _ => subset_union_left
    · refine iUnion₂_subset fun v hv => union_subset ?_ ?_
      · exact subset_biUnion_of_mem (u := fun v => closedStar 𝒦.complex v \
          convexHull ℝ (t : Set E)) hv
      · exact subset_biUnion_of_mem (u := fun v => closedStar 𝒦.complex v \
          convexHull ℝ (t : Set E)) (Finset.mem_coe.mpr ha₀)
  rw [heq]
  refine isPreconnected_sUnion x₀ _ ?_ ?_
  · rintro _ ⟨v, -, rfl⟩
    exact Or.inr hx₀
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨y, hyv, hya⟩ := hmeet v hv a₀ ha₀
    exact IsPreconnected.union y hyv hya (hW v hv).isPreconnected (hW a₀ ha₀).isPreconnected

theorem LocallyFinitePLPieceIn.exists_isClopen_of_isClopen_sdiff_convexHull
    (𝒦 : LocallyFinitePLPieceIn E 3 X U) (hK : IsCombinatorialManifold 3 𝒦.complex)
    {t : Finset E} (ht : t ∈ 𝒦.complex.faces) (hcard : t.card = 4) {R : Set E}
    (hR : Disjoint R (convexHull ℝ (t : Set E)))
    (hRo : IsOpen ((Subtype.val : 𝒦.complex.space → E) ⁻¹' R))
    (hRc : IsOpen ((Subtype.val : 𝒦.complex.space → E) ⁻¹' (R ∪ convexHull ℝ (t : Set E))ᶜ)) :
    ∃ C : Set E, R ⊆ C ∧ C ⊆ R ∪ convexHull ℝ (t : Set E) ∧
      IsClopen ((Subtype.val : 𝒦.complex.space → E) ⁻¹' C) := by
  classical
  obtain ⟨W, hWdef⟩ : ∃ W : Set E,
      W = ⋃ v ∈ t, closedStar 𝒦.complex v \ convexHull ℝ (t : Set E) := ⟨_, rfl⟩
  have hWc : IsPreconnected W := by
    rw [hWdef]
    exact 𝒦.isPreconnected_iUnion_closedStar_sdiff_convexHull hK ht hcard
  have hWK : W ⊆ 𝒦.complex.space := by
    rw [hWdef]
    refine iUnion₂_subset fun v _ => sdiff_subset.trans ?_
    exact iUnion₂_subset fun τ hτ => 𝒦.complex.convexHull_subset_space hτ.1
  have hWt : Disjoint W (convexHull ℝ (t : Set E)) := by
    rw [hWdef, Set.disjoint_left]
    intro z hz hzt
    obtain ⟨v, -, -, hzt'⟩ := mem_iUnion₂.mp hz
    exact hzt' hzt
  have hW' : IsPreconnected ((Subtype.val : 𝒦.complex.space → E) ⁻¹' W) := by
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.mpr hWK]
    exact hWc
  have hcover : (Subtype.val ⁻¹' W : Set 𝒦.complex.space) ⊆
      Subtype.val ⁻¹' R ∪ Subtype.val ⁻¹' (R ∪ convexHull ℝ (t : Set E))ᶜ := by
    intro z hz
    by_cases hzR : (z : E) ∈ R
    · exact Or.inl hzR
    · refine Or.inr ?_
      rintro (h | h)
      · exact hzR h
      · exact disjoint_left.mp hWt hz h
  have hdisj : Disjoint (Subtype.val ⁻¹' R : Set 𝒦.complex.space)
      (Subtype.val ⁻¹' (R ∪ convexHull ℝ (t : Set E))ᶜ) :=
    disjoint_left.mpr fun z h1 h2 => h2 (Or.inl h1)
  have hstarOpen : ∀ v, IsOpen ((Subtype.val : 𝒦.complex.space → E) ⁻¹' openStar 𝒦.complex v) := by
    intro v
    have h := (𝒦.isClosed_preimage_avoidingUnion v).isOpen_compl
    have heq : (Subtype.val : 𝒦.complex.space → E) ⁻¹' openStar 𝒦.complex v =
        (Subtype.val ⁻¹' avoidingUnion 𝒦.complex v)ᶜ := by
      ext z
      exact ⟨fun hz => hz.2, fun hz => ⟨z.2, hz⟩⟩
    rw [heq]
    exact h
  have hstarHull : ∀ z : 𝒦.complex.space, (z : E) ∈ convexHull ℝ (t : Set E) →
      ∃ v ∈ t, (z : E) ∈ openStar 𝒦.complex v := by
    intro z hzt
    obtain ⟨ρ, hρ, hzρ⟩ := exists_face_mem_openSimplex 𝒦.complex z.2
    have hρt := face_subset_of_mem_openSimplex_of_mem_convexHull _ hρ ht hzρ hzt
    obtain ⟨v, hv⟩ := 𝒦.complex.nonempty_of_mem_faces hρ
    exact ⟨v, hρt hv, z.2, notMem_avoidingUnion_of_mem_openSimplex _ hρ hzρ hv⟩
  have hstarSub : ∀ v ∈ t, openStar 𝒦.complex v ⊆ W ∪ convexHull ℝ (t : Set E) := by
    intro v hv z hz
    by_cases hzt : z ∈ convexHull ℝ (t : Set E)
    · exact Or.inr hzt
    · have hv1 : ({v} : Finset E) ∈ 𝒦.complex.faces :=
        𝒦.complex.down_closed ht (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
      refine Or.inl ?_
      rw [hWdef]
      exact mem_iUnion₂.mpr ⟨v, hv, openStar_subset_closedStar _ hv1 hz, hzt⟩
  rcases hW'.subset_or_subset hRo hRc hdisj hcover with hWR | hWRc
  · refine ⟨R ∪ convexHull ℝ (t : Set E), subset_union_left, subset_rfl, ?_, ?_⟩
    · rw [← isOpen_compl_iff]
      exact hRc
    · rw [isOpen_iff_forall_mem_open]
      intro z hz
      rcases hz with hzR | hzt
      · exact ⟨Subtype.val ⁻¹' R, fun y hy => Or.inl hy, hRo, hzR⟩
      · obtain ⟨v, hv, hzv⟩ := hstarHull z hzt
        refine ⟨Subtype.val ⁻¹' openStar 𝒦.complex v, fun y hy => ?_, hstarOpen v, hzv⟩
        rcases hstarSub v hv hy with hyW | hyt
        · exact Or.inl (hWR hyW)
        · exact Or.inr hyt
  · refine ⟨R, subset_rfl, subset_union_left, ?_, hRo⟩
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro z hz
    by_cases hzt : (z : E) ∈ convexHull ℝ (t : Set E)
    · obtain ⟨v, hv, hzv⟩ := hstarHull z hzt
      refine ⟨Subtype.val ⁻¹' openStar 𝒦.complex v, fun y hy hyR => ?_, hstarOpen v, hzv⟩
      rcases hstarSub v hv hy with hyW | hyt
      · exact hWRc hyW (Or.inl hyR)
      · exact disjoint_left.mp hR hyR hyt
    · refine ⟨Subtype.val ⁻¹' (R ∪ convexHull ℝ (t : Set E))ᶜ, fun y hy hyR => hy (Or.inl hyR),
        hRc, ?_⟩
      rintro (h | h)
      · exact hz h
      · exact hzt h

omit [FiniteDimensional ℝ E] in
theorem LocallyFinitePLPieceIn.isOpen_preimage_of_carrier_class
    (𝒦 : LocallyFinitePLPieceIn E 3 X U) {t : Finset E} (ht : t ∈ 𝒦.complex.faces)
    {G R : Set E}
    (hG : ∀ τ ∈ 𝒦.complex.faces, ∀ u ∈ τ, ∀ u' ∈ τ, u ∉ t → u' ∉ t → u ∈ G → u' ∈ G)
    (hR : ∀ z, z ∈ R ↔ z ∈ 𝒦.complex.space ∧
      ∃ τ ∈ 𝒦.complex.faces, z ∈ openSimplex τ ∧ ∃ u ∈ τ, u ∉ t ∧ u ∈ G) :
    Disjoint R (convexHull ℝ (t : Set E)) ∧
      IsOpen ((Subtype.val : 𝒦.complex.space → E) ⁻¹' R) ∧
      IsOpen ((Subtype.val : 𝒦.complex.space → E) ⁻¹' (R ∪ convexHull ℝ (t : Set E))ᶜ) := by
  have hstarOpen : ∀ v, IsOpen ((Subtype.val : 𝒦.complex.space → E) ⁻¹' openStar 𝒦.complex v) := by
    intro v
    have heq : (Subtype.val : 𝒦.complex.space → E) ⁻¹' openStar 𝒦.complex v =
        (Subtype.val ⁻¹' avoidingUnion 𝒦.complex v)ᶜ := by
      ext z
      exact ⟨fun hz => hz.2, fun hz => ⟨z.2, hz⟩⟩
    rw [heq]
    exact (𝒦.isClosed_preimage_avoidingUnion v).isOpen_compl
  have hnbhd : ∀ τ : Finset E,
      IsOpen (⋂ v ∈ τ, (Subtype.val : 𝒦.complex.space → E) ⁻¹' openStar 𝒦.complex v) :=
    fun τ => isOpen_biInter_finset fun v _ => hstarOpen v
  have hmem : ∀ (z : 𝒦.complex.space) (τ : Finset E), τ ∈ 𝒦.complex.faces →
      (z : E) ∈ openSimplex τ →
      z ∈ ⋂ v ∈ τ, (Subtype.val : 𝒦.complex.space → E) ⁻¹' openStar 𝒦.complex v :=
    fun z τ hτ hz => mem_iInter₂.mpr fun v hv =>
      ⟨z.2, notMem_avoidingUnion_of_mem_openSimplex _ hτ hz hv⟩
  have hsup : ∀ (z : 𝒦.complex.space) (τ τ' : Finset E), τ' ∈ 𝒦.complex.faces →
      z ∈ (⋂ v ∈ τ, (Subtype.val : 𝒦.complex.space → E) ⁻¹' openStar 𝒦.complex v) →
      (z : E) ∈ openSimplex τ' → τ ⊆ τ' := by
    intro z τ τ' hτ' hz hzτ' v hv
    by_contra hvτ'
    exact (mem_iInter₂.mp hz v hv).2
      (mem_iUnion₂.mpr ⟨τ', ⟨hτ', hvτ'⟩, openSimplex_subset_convexHull τ' hzτ'⟩)
  have hdisj : Disjoint R (convexHull ℝ (t : Set E)) := by
    rw [Set.disjoint_left]
    intro z hz hzt
    obtain ⟨-, τ, hτ, hzτ, u, huτ, hut, -⟩ := (hR z).mp hz
    exact hut (face_subset_of_mem_openSimplex_of_mem_convexHull _ hτ ht hzτ hzt huτ)
  refine ⟨hdisj, ?_, ?_⟩
  · rw [isOpen_iff_forall_mem_open]
    intro z hz
    obtain ⟨-, τ, hτ, hzτ, u, huτ, hut, huG⟩ := (hR z).mp hz
    refine ⟨⋂ v ∈ τ, (Subtype.val : 𝒦.complex.space → E) ⁻¹' openStar 𝒦.complex v,
      fun z' hz' => ?_, hnbhd τ, hmem z τ hτ hzτ⟩
    obtain ⟨τ', hτ', hz'τ'⟩ := exists_face_mem_openSimplex 𝒦.complex z'.2
    exact (hR z').mpr ⟨z'.2, τ', hτ', hz'τ', u, hsup z' τ τ' hτ' hz' hz'τ' huτ, hut, huG⟩
  · rw [isOpen_iff_forall_mem_open]
    intro z hz
    have hzR : (z : E) ∉ R := fun h => hz (Or.inl h)
    have hzt : (z : E) ∉ convexHull ℝ (t : Set E) := fun h => hz (Or.inr h)
    obtain ⟨τ, hτ, hzτ⟩ := exists_face_mem_openSimplex 𝒦.complex z.2
    obtain ⟨u, huτ, hut⟩ : ∃ u ∈ τ, u ∉ t := by
      by_contra hcon
      apply hzt
      refine convexHull_mono (Finset.coe_subset.mpr fun u hu => ?_)
        (openSimplex_subset_convexHull τ hzτ)
      by_contra h
      exact hcon ⟨u, hu, h⟩
    have huG : u ∉ G := fun h => hzR ((hR z).mpr ⟨z.2, τ, hτ, hzτ, u, huτ, hut, h⟩)
    refine ⟨⋂ v ∈ τ, (Subtype.val : 𝒦.complex.space → E) ⁻¹' openStar 𝒦.complex v,
      fun z' hz' => ?_, hnbhd τ, hmem z τ hτ hzτ⟩
    obtain ⟨τ', hτ', hz'τ'⟩ := exists_face_mem_openSimplex 𝒦.complex z'.2
    have hττ' := hsup z' τ τ' hτ' hz' hz'τ'
    rintro (h | h)
    · obtain ⟨-, τ'', hτ'', hz'τ'', u'', hu''τ'', hu''t, hu''G⟩ := (hR z').mp h
      have h1 := face_subset_of_mem_openSimplex_of_mem_convexHull _ hτ'' hτ' hz'τ''
        (openSimplex_subset_convexHull τ' hz'τ')
      exact huG (hG τ' hτ' u'' (h1 hu''τ'') u (hττ' huτ) hu''t hut hu''G)
    · exact hut (face_subset_of_mem_openSimplex_of_mem_convexHull _ hτ' ht hz'τ' h (hττ' huτ))

end LocallyFinite

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/TetrahedronStarComplement.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SubdivisionSegmentStep.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {Ea : Type*} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {U : Set M}

open Classical in
theorem LocallyFinitePLPieceIn.exists_pair_mem_faces_lt_of_mem_segment
    (𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U) (hsub : IsSubdivision 𝒦'.complex 𝒦.complex)
    {a x : Ea} (hax : ({a, x} : Finset Ea) ∈ 𝒦.complex.faces) (g : Ea →L[ℝ] ℝ)
    (hg : g (x - a) = 1) {q : Ea} (hq : ({q} : Finset Ea) ∈ 𝒦'.complex.faces)
    (hqs : q ∈ segment ℝ a x) (hqx : q ≠ x) :
    ∃ q', ({q, q'} : Finset Ea) ∈ 𝒦'.complex.faces ∧ q' ≠ q ∧ q' ∈ segment ℝ a x ∧
      g (q - a) < g (q' - a) := by
  have hind : AffineIndependent ℝ ((↑) : ({a, x} : Finset Ea) → Ea) := 𝒦.complex.indep hax
  have hne : ({a, x} : Finset Ea).Nonempty := ⟨a, Finset.mem_insert_self a {x}⟩
  have hLK : (simplexComplex ({a, x} : Finset Ea) hind).faces ⊆ 𝒦.complex.faces :=
    fun ρ hρ => 𝒦.complex.down_closed hax hρ.2 hρ.1
  have hLspace : (simplexComplex ({a, x} : Finset Ea) hind).space = segment ℝ a x := by
    rw [simplexComplex_space _ hind hne, Finset.coe_insert, Finset.coe_singleton,
      convexHull_pair]
  have hJ := hsub.restrict (simplexComplex ({a, x} : Finset Ea) hind) hLK
  have hJspace : (restrict 𝒦'.complex (simplexComplex ({a, x} : Finset Ea) hind).space).space =
      segment ℝ a x := hJ.space_eq.trans hLspace
  have hsegK : segment ℝ a x ⊆ 𝒦'.complex.space := by
    rw [hsub.space_eq, ← hLspace]
    exact space_mono_of_faces_subset hLK
  have hsegC : IsCompact (segment ℝ a x) := by
    rw [← hLspace, simplexComplex_space _ hind hne]
    exact ({a, x} : Finset Ea).finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hJfin : (restrict 𝒦'.complex
      (simplexComplex ({a, x} : Finset Ea) hind).space).faces.Finite := by
    refine (𝒦'.finite_faces_inter_of_isCompact hsegC hsegK).subset ?_
    intro ρ hρ
    obtain ⟨z, hz⟩ := 𝒦'.complex.nonempty_of_mem_faces hρ.1
    exact ⟨hρ.1, z, subset_convexHull ℝ _ (Finset.mem_coe.mpr hz),
      hLspace ▸ hρ.2 (subset_convexHull ℝ _ (Finset.mem_coe.mpr hz))⟩
  have : Finite (restrict 𝒦'.complex
      (simplexComplex ({a, x} : Finset Ea) hind).space).faces := hJfin.to_subtype
  have hdim : ∀ s ∈ (restrict 𝒦'.complex
      (simplexComplex ({a, x} : Finset Ea) hind).space).faces, s.card ≤ 2 :=
    fun s hs => hJ.card_le (fun ρ hρ => (Finset.card_le_card hρ.2).trans Finset.card_le_two) hs
  have hqJ : ({q} : Finset Ea) ∈ (restrict 𝒦'.complex
      (simplexComplex ({a, x} : Finset Ea) hind).space).faces := by
    refine ⟨hq, ?_⟩
    rw [Finset.coe_singleton, convexHull_singleton, singleton_subset_iff, hLspace]
    exact hqs
  have hray : ∀ s ∈ Ioc (0 : ℝ) 1, q + s • (x - q) ∈ (restrict 𝒦'.complex
      (simplexComplex ({a, x} : Finset Ea) hind).space).space := by
    intro s hs
    rw [hJspace]
    exact (convex_segment a x).add_smul_sub_mem hqs (right_mem_segment ℝ a x) ⟨hs.1.le, hs.2⟩
  obtain ⟨q', s, hq'q, hpair, hs0, -, hm⟩ :=
    exists_pair_mem_faces_of_forall_add_smul_mem_space hdim hqJ (sub_ne_zero.mpr hqx.symm)
      one_pos hray
  have hq'seg : q' ∈ segment ℝ a x := by
    rw [← hLspace]
    exact hpair.2 (subset_convexHull ℝ _ (by simp))
  refine ⟨q', hpair.1, hq'q, hq'seg, ?_⟩
  rw [segment_eq_image'] at hqs
  obtain ⟨l, ⟨hl0, hl1⟩, hql⟩ := hqs
  beta_reduce at hql
  have hgq : g (q - a) = l := by
    rw [← hql, add_sub_cancel_left, map_smul, hg, smul_eq_mul, mul_one]
  have hl1' : l < 1 := by
    rcases hl1.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hqx
      rw [← hql, h, one_smul, add_sub_cancel]
  rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair, segment_eq_image'] at hm
  obtain ⟨μ, ⟨hμ0, -⟩, hμ⟩ := hm
  beta_reduce at hμ
  have hμ' : μ • (q' - q) = s • (x - q) := add_left_cancel hμ
  have hgμ := congrArg g hμ'
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hgμ
  have e1 : g (q' - q) = g (q' - a) - g (q - a) := by
    rw [← map_sub]
    congr 1
    abel
  have e2 : g (x - q) = 1 - g (q - a) := by
    rw [← hg, ← map_sub]
    congr 1
    abel
  rw [e1, e2, hgq] at hgμ
  rw [hgq]
  by_contra hle
  rw [not_lt] at hle
  have h1 : μ * (g (q' - a) - l) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ0 (by linarith)
  have h2 : 0 < s * (1 - l) := mul_pos hs0 (by linarith)
  linarith

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SubdivisionSegmentStep.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ExteriorComponent.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem exists_mem_frontier_connectedComponentIn_of_joinedIn {X : Type*} [TopologicalSpace X]
    {A O : Set X} (hA : IsClosed A) {y z : X} (hy : y ∈ A) (hz : z ∉ interior A)
    (hyz : JoinedIn O y z) : (connectedComponentIn (A ∩ O) y ∩ frontier A).Nonempty := by
  obtain ⟨γ, hγ⟩ := hyz
  have hTc : IsCompact (Icc (0 : ℝ) 1 ∩ {s | γ.extend s ∉ interior A}) :=
    isCompact_Icc.inter_right (isOpen_interior.preimage γ.continuous_extend).isClosed_compl
  have hT1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 ∩ {s | γ.extend s ∉ interior A} := by
    refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
    change γ.extend 1 ∉ interior A
    rw [Path.extend_one]
    exact hz
  obtain ⟨τ, hτT, hτmin⟩ := hTc.exists_isLeast ⟨1, hT1⟩
  have hτ01 := hτT.1
  have hbefore : ∀ s, 0 ≤ s → s < τ → γ.extend s ∈ interior A := by
    intro s hs0 hsτ
    by_contra h
    exact absurd (hτmin ⟨⟨hs0, hsτ.le.trans hτ01.2⟩, h⟩) (not_le.mpr hsτ)
  have hA' : ∀ s ∈ Icc 0 τ, γ.extend s ∈ A := by
    rintro s ⟨hs0, hsτ⟩
    rcases hsτ.lt_or_eq with hlt | heq
    · exact interior_subset (hbefore s hs0 hlt)
    · rcases hs0.lt_or_eq with hpos | h0
      · have hcl : s ∈ closure (Ico 0 s) := by
          rw [closure_Ico hpos.ne]
          exact ⟨hs0, le_rfl⟩
        exact closure_minimal (s := Ico 0 s) (t := γ.extend ⁻¹' A)
          (fun r hr => show γ.extend r ∈ A from
          interior_subset (hbefore r hr.1 (hr.2.trans_le heq.le)))
          (hA.preimage γ.continuous_extend) hcl
      · rw [← h0, Path.extend_zero]
        exact hy
  have hfront : γ.extend τ ∈ frontier A := by
    rw [hA.frontier_eq]
    exact ⟨hA' τ ⟨hτ01.1, le_rfl⟩, hτT.2⟩
  refine ⟨γ.extend τ, ?_, hfront⟩
  have hconn : IsPreconnected (γ.extend '' Icc 0 τ) :=
    isPreconnected_Icc.image _ γ.continuous_extend.continuousOn
  have hsub : γ.extend '' Icc 0 τ ⊆ A ∩ O := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨hA' s hs, ?_⟩
    rw [Path.extend_apply γ ⟨hs.1, hs.2.trans hτ01.2⟩]
    exact hγ _
  have hy' : y ∈ γ.extend '' Icc 0 τ := ⟨0, ⟨le_rfl, hτ01.1⟩, Path.extend_zero γ⟩
  exact hconn.subset_connectedComponentIn hy' hsub ⟨τ, ⟨hτ01.1, le_rfl⟩, rfl⟩

theorem IsPLCellOn.isConnected_of_sdiff_subset {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {S B A : Set M}
    (hS : IsPLCellOn (n + 1) S B) (hSA : S \ B ⊆ A) (hAS : A ⊆ S) : IsConnected A := by
  obtain ⟨P, r, v, hr, hv, rfl, rfl⟩ := hS
  have hrP : r '' stdSimplexBoundary (n + 1) ⊆ P := by
    rintro _ ⟨z, hz, rfl⟩
    exact hr.bijOn.mapsTo hz.1
  have hconn : IsConnected (v '' (P \ r '' stdSimplexBoundary (n + 1))) :=
    (hr.isConnected_sdiff_image_stdSimplexBoundary (n := n)).image v
      (hv.continuousOn.mono sdiff_subset)
  have hcl := hr.closure_sdiff_image_stdSimplexBoundary (n := n)
  refine hconn.subset_closure ?_ (hAS.trans ?_)
  · rw [hv.injOn.image_sdiff_subset hrP]
    exact hSA
  · calc v '' P = v '' closure (P \ r '' stdSimplexBoundary (n + 1)) := by rw [hcl]
      _ ⊆ closure (v '' (P \ r '' stdSimplexBoundary (n + 1))) :=
        ContinuousOn.image_closure (by rw [hcl]; exact hv.continuousOn)

section Frames

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U W : Set M₁} {h : M₁ → M₂} {η ψ : M₁ → ℝ} {H : Finset Ea → Set M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U} {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea} {f₁ : M₁ → M₂}

omit [FiniteDimensional ℝ Ea] in
theorem src_vertexBall_inter_subset_srcBd (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    {w w' : Section34VertexIndex 𝒦 𝒦'} (hww : w ≠ w') :
    src (.vertexBall w) ∩ src (.vertexBall w') ⊆ srcBd (.vertexBall w) := by
  intro q hq
  obtain ⟨e, he⟩ := exists_splitDisk_src_eq_inter_vertexBall hcut hww ⟨q, hq⟩
  obtain ⟨-, -, -, -, hbd, -⟩ := hcut
  rw [hbd]
  refine mem_iUnion₂.mpr ⟨.splitDisk e, ⟨?_, ?_⟩, he ▸ hq⟩
  · change src (.splitDisk e) ⊆ src (.vertexBall w)
    rw [he]
    exact inter_subset_left
  · simp

omit [FiniteDimensional ℝ Ea] in
theorem interior_image_vertexBall_inter_image_vertexBall
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hgraph : Section34GraphFrame U W h ψ H 𝒦 𝒦' src cr f₁)
    {w w' : Section34VertexIndex 𝒦 𝒦'} (hww : w ≠ w') :
    interior (f₁ '' src (.vertexBall w)) ∩ f₁ '' src (.vertexBall w') = ∅ := by
  obtain ⟨-, -, -, hcell, -⟩ := id hcut
  obtain ⟨-, -, hf₁, -⟩ := hgraph
  have hNV : ∀ v : Section34VertexIndex 𝒦 𝒦',
      src (.vertexBall v) ⊆ section34CutNeighborhood src :=
    fun v => subset_iUnion (fun v => src (Section34Label.vertexBall v)) v
  have hcellw : IsPLCellOn 3 (src (.vertexBall w)) (srcBd (.vertexBall w)) :=
    hcell (.vertexBall w)
  have hint := (hcellw.image_boundary_interior (hf₁.mono_of_isPLCellOn hcellw (hNV w))).2
  rw [← hint]
  apply eq_empty_of_forall_notMem
  rintro _ ⟨⟨q, ⟨hqV, hqB⟩, rfl⟩, q', hq', hqq'⟩
  have hqq : q' = q := hf₁.injOn (hNV w' hq') (hNV w hqV) hqq'
  exact hqB (src_vertexBall_inter_subset_srcBd hcut hww ⟨hqV, hqq ▸ hq'⟩)

omit [FiniteDimensional ℝ Ea] in
theorem exists_mem_src_vertexBall_inter_of_subset_edge
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) (e : Section34EdgeIndex 𝒦 𝒦')
    {u u' : Section34VertexIndex 𝒦 𝒦'} (hu : u.1 ⊆ e.1) (hu' : u'.1 ⊆ e.1) (huu : u ≠ u') :
    ∃ r ∈ src (.vertexBall u) ∩ src (.vertexBall u'),
      ∀ w'' : Section34VertexIndex 𝒦 𝒦', r ∈ src (.vertexBall w'') → w'' = u ∨ w'' = u' := by
  classical
  obtain ⟨-, -, -, hcell, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hve, hends, -, -⟩ :=
    id hcut
  have hkey : ∀ w'' : Section34VertexIndex 𝒦 𝒦', w''.1 ⊆ e.1 → w'' = u ∨ w'' = u' := by
    intro w'' hw''
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp u.2.2.1
    obtain ⟨q', hq'⟩ := Finset.card_eq_one.mp u'.2.2.1
    obtain ⟨q'', hq''⟩ := Finset.card_eq_one.mp w''.2.2.1
    have hqq : q ≠ q' := by
      intro hqq
      apply huu
      apply Subtype.ext
      rw [hq, hq', hqq]
    have hqe : q ∈ e.1 := hu (by rw [hq]; exact Finset.mem_singleton_self q)
    have hq'e : q' ∈ e.1 := hu' (by rw [hq']; exact Finset.mem_singleton_self q')
    have he2 : e.1 = {q, q'} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        rcases Finset.mem_insert.mp hz with hz | hz
        · rw [hz]
          exact hqe
        · rw [Finset.mem_singleton.mp hz]
          exact hq'e
      · rw [e.2.2.1, Finset.card_pair hqq]
    have hq''e : q'' ∈ e.1 := hw'' (by rw [hq'']; exact Finset.mem_singleton_self q'')
    rw [he2] at hq''e
    rcases Finset.mem_insert.mp hq''e with hz | hz
    · left
      apply Subtype.ext
      rw [hq'', hq, hz]
    · right
      apply Subtype.ext
      rw [hq'', hq', Finset.mem_singleton.mp hz]
  obtain ⟨w₁, w₂, hw₁₂, -, hsplit⟩ := hends e
  obtain ⟨r, hr⟩ := (hcell (.splitDisk e)).nonempty
  have hr' : r ∈ src (.vertexBall w₁) ∩ src (.vertexBall w₂) := hsplit ▸ hr
  have hsub : ∀ w'' : Section34VertexIndex 𝒦 𝒦', r ∈ src (.vertexBall w'') → w''.1 ⊆ e.1 :=
    fun w'' hw'' => hve w'' e ⟨r, hw'', hr⟩
  refine ⟨r, ?_, fun w'' hw'' => hkey w'' (hsub w'' hw'')⟩
  rcases hkey w₁ (hsub w₁ hr'.1) with h1 | h1 <;> rcases hkey w₂ (hsub w₂ hr'.2) with h2 | h2
  · exact absurd (h1.trans h2.symm) hw₁₂
  · rw [h1, h2] at hr'
    exact hr'
  · rw [h1, h2] at hr'
    exact ⟨hr'.2, hr'.1⟩
  · exact absurd (h1.trans h2.symm) hw₁₂

omit [FiniteDimensional ℝ Ea] in
open Classical in
theorem image_mem_connectedComponentIn_of_mem_segment
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hgraph : Section34GraphFrame U W h ψ H 𝒦 𝒦' src cr f₁)
    {t : Section34SimplexIndex 𝒦 4} {F : Set M₂}
    (hF : ∀ u : Section34VertexIndex 𝒦 𝒦', ¬ Section34Incident u.1 t.1 →
      f₁ '' (src (.vertexBall u) \ ⋃ (w' : Section34VertexIndex 𝒦 𝒦')
        (_ : Section34Incident w'.1 t.1), src (.vertexBall w')) ⊆ F)
    {a x : Ea} (hax : ({a, x} : Finset Ea) ∈ 𝒦.complex.faces) (hat : a ∈ t.1) (hxt : x ∉ t.1)
    {q : Ea} (hq : ({q} : Finset Ea) ∈ 𝒦'.complex.faces) (hqs : q ∈ segment ℝ a x)
    (hqa : q ≠ a) :
    h (𝒦.map q) ∈ connectedComponentIn F (h (𝒦.map x)) := by
  obtain ⟨-, hsubdiv, hmap, hcell, -⟩ := id hcut
  obtain ⟨-, -, hf₁, -, -, hcore, -⟩ := id hgraph
  obtain ⟨X, hX⟩ : ∃ X : Set M₁, X = ⋃ (w' : Section34VertexIndex 𝒦 𝒦')
      (_ : Section34Incident w'.1 t.1), src (.vertexBall w') := ⟨_, rfl⟩
  rw [← hX] at hF
  have hxa : x - a ≠ 0 := sub_ne_zero.mpr fun hxa => hxt (hxa ▸ hat)
  obtain ⟨g, hg⟩ := SeparatingDual.exists_eq_one (R := ℝ) hxa
  have hsegHull : segment ℝ a x = convexHull ℝ ((({a, x} : Finset Ea)) : Set Ea) := by
    rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair]
  have hΓ : ∀ τ : Finset Ea, convexHull ℝ (τ : Set Ea) ⊆ segment ℝ a x →
      simplexBody 𝒦' τ ⊆ graphSkeletonSpace 𝒦 := by
    intro τ hτ
    rintro _ ⟨r, hr, rfl⟩
    rw [hmap]
    exact mem_iUnion₂.mpr ⟨{a, x}, ⟨hax, Finset.card_le_two⟩, r, hsegHull ▸ hτ hr, rfl⟩
  have hsingle : ∀ r, r ∈ segment ℝ a x →
      convexHull ℝ (({r} : Finset Ea) : Set Ea) ⊆ segment ℝ a x := by
    intro r hr
    rw [Finset.coe_singleton, convexHull_singleton, singleton_subset_iff]
    exact hr
  have hnotinc : ∀ r, r ∈ segment ℝ a x → r ≠ a →
      ¬ (({r} : Finset Ea) : Set Ea) ⊆ convexHull ℝ (t.1 : Set Ea) := by
    intro r hrs hra hinc
    have hrt : r ∈ convexHull ℝ (t.1 : Set Ea) := hinc (by simp)
    have hr2 : r ∈ convexHull ℝ ((({a, x} : Finset Ea)) : Set Ea) := hsegHull ▸ hrs
    have hint := 𝒦.complex.inter_subset_convexHull hax t.2.1 ⟨hr2, hrt⟩
    have hcap : ({a, x} : Finset Ea) ∩ t.1 = {a} := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hv | hv, hvt⟩
        · exact hv
        · exact absurd (hv ▸ hvt) hxt
      · rintro rfl
        exact ⟨Or.inl rfl, hat⟩
    rw [← Finset.coe_inter, hcap, Finset.coe_singleton, convexHull_singleton] at hint
    exact hra hint
  let vidx : ∀ r, ({r} : Finset Ea) ∈ 𝒦'.complex.faces → r ∈ segment ℝ a x →
      Section34VertexIndex 𝒦 𝒦' :=
    fun r hr hrs => ⟨{r}, hr, Finset.card_singleton r, hΓ {r} (hsingle r hrs)⟩
  have hbody : ∀ r (hr : ({r} : Finset Ea) ∈ 𝒦'.complex.faces) (hrs : r ∈ segment ℝ a x),
      h (𝒦.map r) ∈ h '' simplexBody 𝒦' (vidx r hr hrs).1 :=
    fun r hr hrs => ⟨𝒦.map r, ⟨r, subset_convexHull ℝ _
      (Finset.mem_coe.mpr (Finset.mem_singleton_self r)), by rw [hmap]⟩, rfl⟩
  have hNV : ∀ v : Section34VertexIndex 𝒦 𝒦',
      src (.vertexBall v) ⊆ section34CutNeighborhood src :=
    fun v => subset_iUnion (fun v => src (Section34Label.vertexBall v)) v
  have hCX : ∀ u : Section34VertexIndex 𝒦 𝒦', ¬ Section34Incident u.1 t.1 →
      src (.vertexBall u) \ srcBd (.vertexBall u) ⊆ src (.vertexBall u) \ X := by
    rintro u hu q ⟨hqV, hqB⟩
    refine ⟨hqV, fun hqX => ?_⟩
    rw [hX] at hqX
    obtain ⟨w', hw', hqw'⟩ := mem_iUnion₂.mp hqX
    have hne : u ≠ w' := fun huw => hu (by rw [huw]; exact hw')
    exact hqB (src_vertexBall_inter_subset_srcBd hcut hne ⟨hqV, hqw'⟩)
  have hCconn : ∀ u : Section34VertexIndex 𝒦 𝒦', ¬ Section34Incident u.1 t.1 →
      IsConnected (src (.vertexBall u) \ X) := by
    intro u hu
    have hcellu : IsPLCellOn (2 + 1) (src (.vertexBall u)) (srcBd (.vertexBall u)) :=
      hcell (.vertexBall u)
    exact hcellu.isConnected_of_sdiff_subset (hCX u hu) sdiff_subset
  have hcore' : ∀ u : Section34VertexIndex 𝒦 𝒦', ¬ Section34Incident u.1 t.1 →
      h '' simplexBody 𝒦' u.1 ⊆ f₁ '' (src (.vertexBall u) \ X) := by
    intro u hu z hz
    have hzint := hcore u hz
    have hcellu : IsPLCellOn 3 (src (.vertexBall u)) (srcBd (.vertexBall u)) :=
      hcell (.vertexBall u)
    rw [← (hcellu.image_boundary_interior (hf₁.mono_of_isPLCellOn hcellu (hNV u))).2] at hzint
    exact image_mono (hCX u hu) hzint
  have hstep : ∀ (u u' : Section34VertexIndex 𝒦 𝒦') (e : Section34EdgeIndex 𝒦 𝒦'),
      u.1 ⊆ e.1 → u'.1 ⊆ e.1 → u ≠ u' → ¬ Section34Incident u.1 t.1 →
      ¬ Section34Incident u'.1 t.1 → ∀ z ∈ h '' simplexBody 𝒦' u.1,
      ∀ z' ∈ h '' simplexBody 𝒦' u'.1, z ∈ connectedComponentIn F z' := by
    intro u u' e hu hu' huu hnu hnu' z hz z' hz'
    obtain ⟨r, ⟨hru, hru'⟩, hronly⟩ :=
      exists_mem_src_vertexBall_inter_of_subset_edge hcut e hu hu' huu
    have hrX : r ∉ X := by
      intro hrX
      rw [hX] at hrX
      obtain ⟨w', hw', hrw'⟩ := mem_iUnion₂.mp hrX
      rcases hronly w' hrw' with rfl | rfl
      · exact hnu hw'
      · exact hnu' hw'
    have hcont : ∀ v : Section34VertexIndex 𝒦 𝒦', ContinuousOn f₁ (src (.vertexBall v) \ X) :=
      fun v => hf₁.continuousOn.mono (sdiff_subset.trans (hNV v))
    have hm1 : f₁ r ∈ f₁ '' (src (.vertexBall u) \ X) := ⟨r, ⟨hru, hrX⟩, rfl⟩
    have hm2 : f₁ r ∈ f₁ '' (src (.vertexBall u') \ X) := ⟨r, ⟨hru', hrX⟩, rfl⟩
    have hS := IsPreconnected.union (f₁ r) hm1 hm2
      ((hCconn u hnu).image f₁ (hcont u)).isPreconnected
      ((hCconn u' hnu').image f₁ (hcont u')).isPreconnected
    exact hS.subset_connectedComponentIn (Or.inr (hcore' u' hnu' hz'))
      (union_subset (hF u hnu) (hF u' hnu')) (Or.inl (hcore' u hnu hz))
  have hsegK : segment ℝ a x ⊆ 𝒦'.complex.space := by
    rw [hsubdiv.space_eq, hsegHull]
    exact 𝒦.complex.convexHull_subset_space hax
  have hsegC : IsCompact (segment ℝ a x) := by
    rw [hsegHull]
    exact ({a, x} : Finset Ea).finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hVs : {r : Ea | ({r} : Finset Ea) ∈ 𝒦'.complex.faces ∧ r ∈ segment ℝ a x}.Finite := by
    refine (Set.Finite.preimage Finset.singleton_injective.injOn
      (𝒦'.finite_faces_inter_of_isCompact hsegC hsegK)).subset ?_
    rintro r ⟨hr, hrs⟩
    exact ⟨hr, r, by simp, hrs⟩
  have hgseg : ∀ r ∈ segment ℝ a x, ∃ l ∈ Icc (0 : ℝ) 1, r = a + l • (x - a) ∧ g (r - a) = l := by
    intro r hr
    rw [segment_eq_image'] at hr
    obtain ⟨l, hl, hrl⟩ := hr
    beta_reduce at hrl
    refine ⟨l, hl, hrl.symm, ?_⟩
    rw [← hrl, add_sub_cancel_left, map_smul, hg, smul_eq_mul, mul_one]
  have hgpos : ∀ r ∈ segment ℝ a x, r ≠ a → 0 < g (r - a) := by
    intro r hr hra
    obtain ⟨l, hl, hrl, hgl⟩ := hgseg r hr
    rw [hgl]
    rcases hl.1.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      apply hra
      rw [hrl, ← heq, zero_smul, add_zero]
  have hx1 : ({x} : Finset Ea) ∈ 𝒦'.complex.faces :=
    hsubdiv.singleton_mem (𝒦.complex.down_closed hax
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self x)))
      (Finset.singleton_nonempty x))
  have hxs : x ∈ segment ℝ a x := right_mem_segment ℝ a x
  have hxa' : x ≠ a := fun hxa' => hxt (hxa' ▸ hat)
  have hxF : h (𝒦.map x) ∈ F :=
    hF (vidx x hx1 hxs) (hnotinc x hxs hxa')
      (hcore' (vidx x hx1 hxs) (hnotinc x hxs hxa') (hbody x hx1 hxs))
  have hmain : ∀ n : ℕ, ∀ r (hr : ({r} : Finset Ea) ∈ 𝒦'.complex.faces)
      (hrs : r ∈ segment ℝ a x), r ≠ a →
      {r' | (({r'} : Finset Ea) ∈ 𝒦'.complex.faces ∧ r' ∈ segment ℝ a x) ∧
        g (r - a) < g (r' - a)}.ncard ≤ n →
      h (𝒦.map r) ∈ connectedComponentIn F (h (𝒦.map x)) := by
    intro n
    induction n with
    | zero =>
      intro r hr hrs hra hcount
      by_cases hrx : r = x
      · rw [hrx]
        exact mem_connectedComponentIn hxF
      · exfalso
        obtain ⟨r', hpair, -, hr's, hlt⟩ :=
          𝒦.exists_pair_mem_faces_lt_of_mem_segment 𝒦' hsubdiv hax g hg hr hrs hrx
        have hr'1 : ({r'} : Finset Ea) ∈ 𝒦'.complex.faces :=
          𝒦'.complex.down_closed hpair (by simp) (Finset.singleton_nonempty r')
        have hfin : {r' | (({r'} : Finset Ea) ∈ 𝒦'.complex.faces ∧ r' ∈ segment ℝ a x) ∧
            g (r - a) < g (r' - a)}.Finite := hVs.subset fun r' hr' => hr'.1
        have hpos := (Set.ncard_pos hfin).mpr ⟨r', ⟨hr'1, hr's⟩, hlt⟩
        omega
    | succ n ih =>
      intro r hr hrs hra hcount
      by_cases hrx : r = x
      · rw [hrx]
        exact mem_connectedComponentIn hxF
      · obtain ⟨r', hpair, hr'r, hr's, hlt⟩ :=
          𝒦.exists_pair_mem_faces_lt_of_mem_segment 𝒦' hsubdiv hax g hg hr hrs hrx
        have hr'1 : ({r'} : Finset Ea) ∈ 𝒦'.complex.faces :=
          𝒦'.complex.down_closed hpair (by simp) (Finset.singleton_nonempty r')
        have hr'a : r' ≠ a := by
          intro hr'a
          have h0 : g (r' - a) = 0 := by rw [hr'a, sub_self, map_zero]
          have := hgpos r hrs hra
          linarith
        have hcount' : {r'' | (({r''} : Finset Ea) ∈ 𝒦'.complex.faces ∧
            r'' ∈ segment ℝ a x) ∧ g (r' - a) < g (r'' - a)}.ncard ≤ n := by
          have hssub : {r'' | (({r''} : Finset Ea) ∈ 𝒦'.complex.faces ∧
              r'' ∈ segment ℝ a x) ∧ g (r' - a) < g (r'' - a)} ⊂
              {r'' | (({r''} : Finset Ea) ∈ 𝒦'.complex.faces ∧ r'' ∈ segment ℝ a x) ∧
                g (r - a) < g (r'' - a)} := by
            refine ⟨fun r'' hr'' => ⟨hr''.1, hlt.trans hr''.2⟩, fun hsup => ?_⟩
            exact lt_irrefl _ (hsup ⟨⟨hr'1, hr's⟩, hlt⟩).2
          have := Set.ncard_lt_ncard hssub (hVs.subset fun r'' hr'' => hr''.1)
          omega
        have hIH := ih r' hr'1 hr's hr'a hcount'
        rw [connectedComponentIn_eq hIH]
        have hpairseg : convexHull ℝ (({r, r'} : Finset Ea) : Set Ea) ⊆ segment ℝ a x := by
          refine convexHull_min ?_ (convex_segment a x)
          rw [Finset.coe_insert, Finset.coe_singleton]
          exact insert_subset hrs (singleton_subset_iff.mpr hr's)
        let e : Section34EdgeIndex 𝒦 𝒦' :=
          ⟨{r, r'}, hpair, Finset.card_pair hr'r.symm, hΓ {r, r'} hpairseg⟩
        have hne : vidx r hr hrs ≠ vidx r' hr'1 hr's := by
          intro heq
          have := congrArg Subtype.val heq
          exact hr'r (Finset.singleton_injective this).symm
        exact hstep (vidx r hr hrs) (vidx r' hr'1 hr's) e
          (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self r {r'}))
          (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem
            (Finset.mem_singleton_self r')))
          hne (hnotinc r hrs hra) (hnotinc r' hr's hr'a) _ (hbody r hr hrs) _
          (hbody r' hr'1 hr's)
  exact hmain _ q hq hqs hqa le_rfl

open Classical in
theorem section34Exterior_component (hh : IsEmbedding (U.domRestrict h))
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) (hctrl : Section34CarrierControl U 𝒦 h η H)
    (hgraph : Section34GraphFrame U W h ψ H 𝒦 𝒦' src cr f₁)
    {fbl : Section34SimplexIndex 𝒦 3 → Set M₂} (hfblc : ∀ s, IsClosed (fbl s))
    (hfblV : ∀ (s : Section34SimplexIndex 𝒦 3) (w : Section34VertexIndex 𝒦 𝒦'),
      ¬ Section34Incident w.1 s.1 → fbl s ∩ section34VertexBallImage src f₁ w = ∅)
    (hfblS : ∀ s : Section34SimplexIndex 𝒦 3,
      fbl s ⊆ h '' (𝒦.map '' ⋃ v ∈ s.1, openStar 𝒦.complex v))
    (t : Section34SimplexIndex 𝒦 4) (w : Section34VertexIndex 𝒦 𝒦')
    (hwt : ¬ Section34Incident w.1 t.1) {y : M₂} (hy : y ∈ h '' simplexBody 𝒦' w.1)
    (hyH : y ∈ H t.1) :
    y ∉ section34TetraObstacle (section34VertexBallImage src f₁) fbl t ∧
      (connectedComponentIn (H t.1 \ section34TetraObstacle (section34VertexBallImage src f₁)
        fbl t) y ∩ frontier (H t.1)).Nonempty := by
  obtain ⟨hK, hsubdiv, hmap, hcell, -⟩ := id hcut
  obtain ⟨hcarrier, hHU, -, -, hHcell, -⟩ := id hctrl
  obtain ⟨-, -, hf₁, -, -, hcore, -⟩ := id hgraph
  obtain ⟨Ob, hOb⟩ : ∃ Ob, Ob = section34TetraObstacle (section34VertexBallImage src f₁) fbl t :=
    ⟨_, rfl⟩
  rw [← hOb]
  have hNV : ∀ v : Section34VertexIndex 𝒦 𝒦',
      src (.vertexBall v) ⊆ section34CutNeighborhood src :=
    fun v => subset_iUnion (fun v => src (Section34Label.vertexBall v)) v
  have hinc_trans : ∀ (w' : Section34VertexIndex 𝒦 𝒦') (s : Section34SimplexIndex 𝒦 3),
      Section34Incident w'.1 s.1 → Section34Incident s.1 t.1 → Section34Incident w'.1 t.1 :=
    fun w' s h1 h2 => h1.trans (convexHull_min h2 (convex_convexHull ℝ _))
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp w.2.2.1
  have hpw : p ∈ (w.1 : Set Ea) := by
    rw [hp]
    exact Finset.mem_coe.mpr (Finset.mem_singleton_self p)
  have hyp : y = h (𝒦.map p) := by
    obtain ⟨_, ⟨p', hp', rfl⟩, rfl⟩ := hy
    rw [hp, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hp'
    rw [hp', hmap]
  have hyint : y ∈ interior (f₁ '' src (.vertexBall w)) := hcore w hy
  have hyOb : y ∉ Ob := by
    rw [hOb]
    rintro (hyV | hyF)
    · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hyV
      have hne : w ≠ x.1.2 := by
        intro hwx
        apply hwt
        rw [hwx, ← hx]
        exact x.2
      exact (eq_empty_iff_forall_notMem.mp
        (interior_image_vertexBall_inter_image_vertexBall hcut hgraph hne)) y ⟨hyint, hyx⟩
    · obtain ⟨s, hs, hys⟩ := mem_iUnion₂.mp hyF
      have hns : ¬ Section34Incident w.1 s.1 := fun hws => hwt (hinc_trans w s hws hs)
      exact (eq_empty_iff_forall_notMem.mp (hfblV s w hns)) y ⟨hys, interior_subset hyint⟩
  refine ⟨hyOb, ?_⟩
  have hVfin : {w' : Section34VertexIndex 𝒦 𝒦' | Section34Incident w'.1 t.1}.Finite := by
    have htK : convexHull ℝ (t.1 : Set Ea) ⊆ 𝒦'.complex.space := by
      rw [hsubdiv.space_eq]
      exact 𝒦.complex.convexHull_subset_space t.2.1
    have hfin := 𝒦'.finite_faces_inter_of_isCompact
      (t.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)) htK
    refine Set.Finite.of_finite_image (f := fun w' : Section34VertexIndex 𝒦 𝒦' => w'.1)
      (hfin.subset ?_) Subtype.val_injective.injOn
    rintro _ ⟨w', hw', rfl⟩
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp w'.2.2.1
    have hqw : q ∈ (w'.1 : Set Ea) := by
      rw [hq]
      exact Finset.mem_coe.mpr (Finset.mem_singleton_self q)
    exact ⟨w'.2.1, q, subset_convexHull ℝ _ hqw,
      (show Section34Incident w'.1 t.1 from hw') hqw⟩
  have hPfin : {x : Section34PatchIndex 𝒦 𝒦' | x.1.1 = t}.Finite := by
    refine Set.Finite.of_finite_image (f := fun x : Section34PatchIndex 𝒦 𝒦' => x.1.2)
      (hVfin.subset ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      change Section34Incident x.1.2.1 t.1
      have hx' : x.1.1 = t := hx
      rw [← hx']
      exact x.2
    · intro x hx x' hx' hxx
      have h1 : x.1.1 = t := hx
      have h2 : x'.1.1 = t := hx'
      exact Subtype.ext (Prod.ext (h1.trans h2.symm) hxx)
  have hObc : IsClosed Ob := by
    rw [hOb]
    refine IsClosed.union ?_ ?_
    · exact hPfin.isClosed_biUnion fun x _ =>
        ((hcell (.vertexBall x.1.2)).isCompact.image_of_continuousOn
          (hf₁.continuousOn.mono (hNV _))).isClosed
    · exact (finite_setOf_section34Incident t).isClosed_biUnion fun s _ => hfblc s
  have : LocallyPathConnectedSpace M₂ :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M₂
  have hZo : IsOpen (connectedComponentIn Obᶜ y) := hObc.isOpen_compl.connectedComponentIn
  have hHc : IsClosed (H t.1) := (hHcell t.1 t.2.1).isCompact.isClosed
  by_cases hZH : connectedComponentIn Obᶜ y ⊆ interior (H t.1)
  · exfalso
    have hhU : ContinuousOn h U := continuousOn_iff_continuous_domRestrict.mpr hh.continuous
    have hΦcont : ContinuousOn (fun z => h (𝒦.map z)) 𝒦.complex.space :=
      hhU.comp 𝒦.continuousOn fun z hz => 𝒦.bijOn.mapsTo hz
    have hΦinj : InjOn (fun z => h (𝒦.map z)) 𝒦.complex.space := by
      intro z hz z' hz' hzz
      have hinj := @hh.injective ⟨𝒦.map z, 𝒦.bijOn.mapsTo hz⟩ ⟨𝒦.map z', 𝒦.bijOn.mapsTo hz'⟩ hzz
      exact 𝒦.bijOn.injOn hz hz' (congrArg Subtype.val hinj)
    have hObOt : Ob ⊆ (fun z => h (𝒦.map z)) '' (⋃ v ∈ t.1, openStar 𝒦.complex v) := by
      rw [hOb]
      refine union_subset (iUnion₂_subset fun x hx => ?_) (iUnion₂_subset fun s hs => ?_)
      · have hinc : Section34Incident x.1.2.1 t.1 := by
          rw [← hx]
          exact x.2
        obtain ⟨q, hq⟩ := Finset.card_eq_one.mp x.1.2.2.2.1
        have hqw : q ∈ (x.1.2.1 : Set Ea) := by
          rw [hq]
          exact Finset.mem_coe.mpr (Finset.mem_singleton_self q)
        have hqt : q ∈ convexHull ℝ (t.1 : Set Ea) := hinc hqw
        obtain ⟨σ, hσ, hqσ⟩ :=
          exists_face_mem_openSimplex 𝒦.complex (𝒦.complex.convexHull_subset_space t.2.1 hqt)
        have hσt := face_subset_of_mem_openSimplex_of_mem_convexHull _ hσ t.2.1 hqσ hqt
        obtain ⟨a, haσ⟩ := 𝒦.complex.nonempty_of_mem_faces hσ
        have ha : ({a} : Finset Ea) ∈ 𝒦.complex.faces :=
          𝒦.complex.down_closed hσ (Finset.singleton_subset_iff.mpr haσ)
            (Finset.singleton_nonempty a)
        have hwa : (x.1.2.1 : Set Ea) ⊆ openStar 𝒦.complex a := by
          rw [hq, Finset.coe_singleton, singleton_subset_iff]
          exact ⟨𝒦.complex.convexHull_subset_space t.2.1 hqt,
            notMem_avoidingUnion_of_mem_openSimplex _ hσ hqσ haσ⟩
        have hsub := image_vertexBall_subset_image_openStar hh hcut hctrl hgraph x.1.2 ha hwa
        intro z hz
        obtain ⟨_, ⟨z', hz', rfl⟩, rfl⟩ := hsub hz
        exact ⟨z', mem_iUnion₂.mpr ⟨a, hσt haσ, hz'⟩, rfl⟩
      · intro z hz
        obtain ⟨_, ⟨z', hz', rfl⟩, rfl⟩ := hfblS s hz
        obtain ⟨v, hv, hz'v⟩ := mem_iUnion₂.mp hz'
        have hvt : v ∈ t.1 := mem_of_mem_convexHull_of_singleton_mem _
          (𝒦.complex.down_closed s.2.1 (Finset.singleton_subset_iff.mpr hv)
            (Finset.singleton_nonempty v)) t.2.1 (hs (Finset.mem_coe.mpr hv))
        exact ⟨z', mem_iUnion₂.mpr ⟨v, hvt, hz'v⟩, rfl⟩
    have hK0 : ∀ z ∈ 𝒦.complex.space, z ∉ (⋃ v ∈ t.1, openStar 𝒦.complex v) →
        h (𝒦.map z) ∉ Ob := by
      intro z hz hzO hzOb
      obtain ⟨z', hz', hzz'⟩ := hObOt hzOb
      have hz'K : z' ∈ 𝒦.complex.space := by
        obtain ⟨v, -, hz'v⟩ := mem_iUnion₂.mp hz'
        exact hz'v.1
      have hzz := hΦinj hz'K hz hzz'
      rw [hzz] at hz'
      exact hzO hz'
    have hface0 : ∀ τ ∈ 𝒦.complex.faces, (∀ u ∈ τ, u ∉ t.1) →
        (fun z => h (𝒦.map z)) '' convexHull ℝ (τ : Set Ea) ⊆ Obᶜ := by
      rintro τ hτ hτt _ ⟨z, hz, rfl⟩
      refine hK0 z (𝒦.complex.convexHull_subset_space hτ hz) fun hzO => ?_
      obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.mp hzO
      obtain ⟨ρ, hρ, hzρ⟩ := exists_face_mem_openSimplex 𝒦.complex hzv.1
      have hρτ := face_subset_of_mem_openSimplex_of_mem_convexHull _ hρ hτ hzρ hz
      have hvρ : v ∈ ρ := by
        by_contra hvρ
        exact hzv.2 (mem_iUnion₂.mpr ⟨ρ, ⟨hρ, hvρ⟩, openSimplex_subset_convexHull ρ hzρ⟩)
      exact hτt v (hρτ hvρ) hv
    have hfaceZ : ∀ τ ∈ 𝒦.complex.faces, (∀ u ∈ τ, u ∉ t.1) →
        ∀ z ∈ convexHull ℝ (τ : Set Ea), h (𝒦.map z) ∈ connectedComponentIn Obᶜ y →
        (fun z => h (𝒦.map z)) '' convexHull ℝ (τ : Set Ea) ⊆ connectedComponentIn Obᶜ y := by
      intro τ hτ hτt z hz hzZ
      have hconn : IsPreconnected ((fun z => h (𝒦.map z)) '' convexHull ℝ (τ : Set Ea)) :=
        (convex_convexHull ℝ _).isPreconnected.image _
          (hΦcont.mono (𝒦.complex.convexHull_subset_space hτ))
      rw [connectedComponentIn_eq hzZ]
      exact hconn.subset_connectedComponentIn ⟨z, hz, rfl⟩ (hface0 τ hτ hτt)
    have hG : ∀ τ ∈ 𝒦.complex.faces, ∀ u ∈ τ, ∀ u' ∈ τ, u ∉ t.1 → u' ∉ t.1 →
        u ∈ {u | h (𝒦.map u) ∈ connectedComponentIn Obᶜ y} →
        u' ∈ {u | h (𝒦.map u) ∈ connectedComponentIn Obᶜ y} := by
      intro τ hτ u hu u' hu' hut hu't huG
      have hτ₀ : τ.filter (· ∉ t.1) ∈ 𝒦.complex.faces :=
        𝒦.complex.down_closed hτ (Finset.filter_subset _ _)
          ⟨u, Finset.mem_filter.mpr ⟨hu, hut⟩⟩
      have hsubZ := hfaceZ _ hτ₀ (fun v hv => (Finset.mem_filter.mp hv).2) u
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hu, hut⟩))) huG
      exact hsubZ ⟨u', subset_convexHull ℝ _
        (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hu', hu't⟩)), rfl⟩
    obtain ⟨R, hR⟩ : ∃ R : Set Ea, ∀ z, z ∈ R ↔ z ∈ 𝒦.complex.space ∧
        ∃ τ ∈ 𝒦.complex.faces, z ∈ openSimplex τ ∧ ∃ u ∈ τ, u ∉ t.1 ∧
          u ∈ {u | h (𝒦.map u) ∈ connectedComponentIn Obᶜ y} :=
      ⟨{z | z ∈ 𝒦.complex.space ∧ ∃ τ ∈ 𝒦.complex.faces, z ∈ openSimplex τ ∧ ∃ u ∈ τ,
        u ∉ t.1 ∧ u ∈ {u | h (𝒦.map u) ∈ connectedComponentIn Obᶜ y}}, fun z => Iff.rfl⟩
    obtain ⟨hRt, hRo, hRc⟩ := 𝒦.isOpen_preimage_of_carrier_class t.2.1 hG hR
    obtain ⟨C, hRC, hCR, hCcl⟩ :=
      𝒦.exists_isClopen_of_isClopen_sdiff_convexHull hK t.2.1 t.2.2 hRt hRo hRc
    have hCint : ∀ z ∈ C, z ∈ 𝒦.complex.space → h (𝒦.map z) ∈ interior (H t.1) := by
      intro z hzC hzK
      rcases hCR hzC with hzR | hzt
      · obtain ⟨-, τ, hτ, hzτ, u, huτ, hut, huG⟩ := (hR z).mp hzR
        by_cases hτt : ∃ v ∈ τ, v ∈ t.1
        · obtain ⟨v, hvτ, hvt⟩ := hτt
          apply hcarrier t.1 t.2.1
          refine image_mono (image_openStar_subset_section34CarrierSupport hvt)
            ⟨𝒦.map z, ⟨z, ?_, rfl⟩, rfl⟩
          exact ⟨hzK, notMem_avoidingUnion_of_mem_openSimplex _ hτ hzτ hvτ⟩
        · have hτt' : ∀ v ∈ τ, v ∉ t.1 := fun v hv hvt => hτt ⟨v, hv, hvt⟩
          exact hZH (hfaceZ τ hτ hτt' u (subset_convexHull ℝ _ (Finset.mem_coe.mpr huτ)) huG
            ⟨z, openSimplex_subset_convexHull τ hzτ, rfl⟩)
      · obtain ⟨ρ, hρ, hzρ⟩ := exists_face_mem_openSimplex 𝒦.complex hzK
        have hρt := face_subset_of_mem_openSimplex_of_mem_convexHull _ hρ t.2.1 hzρ hzt
        obtain ⟨v, hv⟩ := 𝒦.complex.nonempty_of_mem_faces hρ
        apply hcarrier t.1 t.2.1
        refine image_mono (image_openStar_subset_section34CarrierSupport (hρt hv))
          ⟨𝒦.map z, ⟨z, ?_, rfl⟩, rfl⟩
        exact ⟨hzK, notMem_avoidingUnion_of_mem_openSimplex _ hρ hzρ hv⟩
    have hpK : p ∈ 𝒦.complex.space := by
      rw [← hsubdiv.space_eq]
      exact 𝒦'.complex.convexHull_subset_space w.2.1 (subset_convexHull ℝ _ hpw)
    have hpt : p ∉ convexHull ℝ (t.1 : Set Ea) := fun hpt => hwt fun z hz => by
      rw [hp, Finset.coe_singleton, mem_singleton_iff] at hz
      rw [hz]
      exact hpt
    obtain ⟨σ, hσ, hpσ⟩ := exists_face_mem_openSimplex 𝒦.complex hpK
    have hyZ : h (𝒦.map p) ∈ connectedComponentIn Obᶜ y := by
      rw [← hyp]
      exact mem_connectedComponentIn hyOb
    have hpR : p ∈ R := by
      refine (hR p).mpr ⟨hpK, σ, hσ, hpσ, ?_⟩
      by_cases hσt : ∃ v ∈ σ, v ∈ t.1
      · obtain ⟨a, haσ, hat⟩ := hσt
        obtain ⟨x, hxσ, hxt⟩ : ∃ x ∈ σ, x ∉ t.1 := by
          by_contra hcon
          apply hpt
          refine convexHull_mono (Finset.coe_subset.mpr fun v hv => ?_)
            (openSimplex_subset_convexHull σ hpσ)
          by_contra hvt
          exact hcon ⟨v, hv, hvt⟩
        have hσcard : σ.card ≤ 2 := by
          have hpΓ : 𝒦.map p ∈ graphSkeletonSpace 𝒦 := by
            apply w.2.2.2
            exact ⟨p, subset_convexHull ℝ _ hpw, by rw [hmap]⟩
          obtain ⟨e, ⟨he, he2⟩, p', hp', hpp'⟩ := mem_iUnion₂.mp hpΓ
          have hp'K : p' ∈ 𝒦.complex.space := 𝒦.complex.convexHull_subset_space he hp'
          have hpp : p' = p := 𝒦.bijOn.injOn hp'K hpK hpp'
          rw [hpp] at hp'
          exact (Finset.card_le_card
            (face_subset_of_mem_openSimplex_of_mem_convexHull _ hσ he hpσ hp')).trans he2
        have hxa : x ≠ a := fun hxa => hxt (hxa ▸ hat)
        have hσeq : σ = {a, x} := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro v hv
            rcases Finset.mem_insert.mp hv with hv | hv
            · rw [hv]
              exact haσ
            · rw [Finset.mem_singleton.mp hv]
              exact hxσ
          · rw [Finset.card_pair hxa.symm]
            exact hσcard
        have haxK : ({a, x} : Finset Ea) ∈ 𝒦.complex.faces := hσeq ▸ hσ
        have hps : p ∈ segment ℝ a x := by
          have hpσ' := openSimplex_subset_convexHull σ hpσ
          rwa [hσeq, Finset.coe_insert, Finset.coe_singleton, convexHull_pair] at hpσ'
        have hpa : p ≠ a := fun hpa =>
          hpt (hpa ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hat))
        have hp1 : ({p} : Finset Ea) ∈ 𝒦'.complex.faces := by
          rw [← hp]
          exact w.2.1
        have hF : ∀ u : Section34VertexIndex 𝒦 𝒦', ¬ Section34Incident u.1 t.1 →
            f₁ '' (src (.vertexBall u) \ ⋃ (w' : Section34VertexIndex 𝒦 𝒦')
              (_ : Section34Incident w'.1 t.1), src (.vertexBall w')) ⊆ Obᶜ := by
          rintro u hu _ ⟨q, ⟨hqV, hqX⟩, rfl⟩ hqOb
          rw [hOb] at hqOb
          rcases hqOb with hqV' | hqF
          · obtain ⟨x', hx', q', hq', hqq'⟩ := mem_iUnion₂.mp hqV'
            have hqq : q' = q := hf₁.injOn (hNV _ hq') (hNV u hqV) hqq'
            apply hqX
            refine mem_iUnion₂.mpr ⟨x'.1.2, ?_, hqq ▸ hq'⟩
            rw [← hx']
            exact x'.2
          · obtain ⟨s, hs, hqs⟩ := mem_iUnion₂.mp hqF
            have hns : ¬ Section34Incident u.1 s.1 := fun hus => hu (hinc_trans u s hus hs)
            exact (eq_empty_iff_forall_notMem.mp (hfblV s u hns)) _ ⟨hqs, q, hqV, rfl⟩
        have hchain :=
          image_mem_connectedComponentIn_of_mem_segment hcut hgraph hF haxK hat hxt hp1 hps hpa
        refine ⟨x, hxσ, hxt, ?_⟩
        change h (𝒦.map x) ∈ connectedComponentIn Obᶜ y
        have hxF : h (𝒦.map x) ∈ Obᶜ := connectedComponentIn_nonempty_iff.mp ⟨_, hchain⟩
        rw [hyp, ← connectedComponentIn_eq hchain]
        exact mem_connectedComponentIn hxF
      · have hσt' : ∀ v ∈ σ, v ∉ t.1 := fun v hv hvt => hσt ⟨v, hv, hvt⟩
        obtain ⟨u, hu⟩ := 𝒦.complex.nonempty_of_mem_faces hσ
        refine ⟨u, hu, hσt' u hu, ?_⟩
        change h (𝒦.map u) ∈ connectedComponentIn Obᶜ y
        exact hfaceZ σ hσ hσt' p (openSimplex_subset_convexHull σ hpσ) hyZ
          ⟨u, subset_convexHull ℝ _ (Finset.mem_coe.mpr hu), rfl⟩
    let k : 𝒦.complex.space → U := fun z => ⟨𝒦.map z, 𝒦.bijOn.mapsTo z.2⟩
    have hk : IsEmbedding k := 𝒦.isEmbedding.codRestrict U fun z => 𝒦.bijOn.mapsTo z.2
    let E : 𝒦.complex.space → M₂ := U.domRestrict h ∘ k
    have hE : IsEmbedding E := hh.comp hk
    have hrange : H t.1 ⊆ range E := by
      intro z hz
      obtain ⟨u₀, hu₀U, rfl⟩ := hHU t.1 t.2.1 hz
      obtain ⟨z', hz'K, hz'u⟩ := 𝒦.bijOn.surjOn hu₀U
      exact ⟨⟨z', hz'K⟩, congrArg h hz'u⟩
    have hHpre : IsPreconnected (E ⁻¹' H t.1) := by
      rw [← hE.isInducing.isPreconnected_image, image_preimage_eq_of_subset hrange]
      exact (hHcell t.1 t.2.1).isConnected.isPreconnected
    have hpH : E ⟨p, hpK⟩ ∈ H t.1 := by
      change h (𝒦.map p) ∈ H t.1
      rw [← hyp]
      exact hyH
    have hEC : E ⁻¹' H t.1 ⊆ (Subtype.val : 𝒦.complex.space → Ea) ⁻¹' C :=
      hHpre.subset_isClopen hCcl ⟨⟨p, hpK⟩, hpH, hRC hpR⟩
    have hHint : H t.1 ⊆ interior (H t.1) := by
      intro z hz
      obtain ⟨⟨z', hz'K⟩, rfl⟩ := hrange hz
      exact hCint z' (hEC hz) hz'K
    obtain ⟨P, r, v, hr, hv, hS, hB⟩ := hHcell t.1 t.2.1
    have hx0 : (Pi.single (0 : Fin (3 + 1)) (1 : ℝ)) ∈ stdSimplexBoundary 3 :=
      ⟨Convexity.StdSimplex.single_mem_coordinateSet ℝ _, 1, by simp⟩
    have hb : v (r (Pi.single 0 1)) ∈ frontier (H t.1) := by
      rw [hB]
      exact ⟨_, ⟨_, hx0, rfl⟩, rfl⟩
    exact hb.2 (hHint (hHc.frontier_subset hb))
  · obtain ⟨z, hzZ, hzH⟩ := not_subset.mp hZH
    have hZpath : IsPathConnected (connectedComponentIn Obᶜ y) :=
      hZo.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr hyOb)
    have hjoin : JoinedIn Obᶜ y z :=
      (hZpath.joinedIn y (mem_connectedComponentIn hyOb) z hzZ).mono
        (connectedComponentIn_subset _ _)
    rw [sdiff_eq]
    exact exists_mem_frontier_connectedComponentIn_of_joinedIn hHc hyH hzH hjoin

theorem section34Exterior_of_subset (hh : IsEmbedding (U.domRestrict h))
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) (hctrl : Section34CarrierControl U 𝒦 h η H)
    (hgraph : Section34GraphFrame U W h ψ H 𝒦 𝒦' src cr f₁)
    {fbl : Section34SimplexIndex 𝒦 3 → Set M₂} (hfblc : ∀ s, IsClosed (fbl s))
    (hfblH : ∀ (s : Section34SimplexIndex 𝒦 3) (t : Section34SimplexIndex 𝒦 4),
      Section34Incident s.1 t.1 → fbl s ⊆ interior (H t.1))
    (hfblV : ∀ (s : Section34SimplexIndex 𝒦 3) (w : Section34VertexIndex 𝒦 𝒦'),
      ¬ Section34Incident w.1 s.1 → fbl s ∩ section34VertexBallImage src f₁ w = ∅)
    (hfblS : ∀ s : Section34SimplexIndex 𝒦 3,
      fbl s ⊆ h '' (𝒦.map '' ⋃ v ∈ s.1, openStar 𝒦.complex v)) :
    Section34Exterior 𝒦 𝒦' h H (section34VertexBallImage src f₁) fbl :=
  ⟨fun t => section34TetraObstacle_subset_interior hh hcut hctrl hgraph t fun s hs => hfblH s t hs,
    (id hgraph).2.2.2.2.2.1,
    fun t w hwt _ hy hyH =>
      section34Exterior_component hh hcut hctrl hgraph hfblc hfblV hfblS t w hwt hy hyH⟩

end Frames

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ExteriorComponent.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34FaceBalls.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem eq_or_eq_of_card_eq_one_of_subset_union {α : Type*} {u w w' : Finset α}
    (hu : u.card = 1) (hw : w.card = 1) (hw' : w'.card = 1)
    (h : (u : Set α) ⊆ (w : Set α) ∪ (w' : Set α)) : u = w ∨ u = w' := by
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hu
  obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hw
  obtain ⟨q', rfl⟩ := Finset.card_eq_one.mp hw'
  have hp := h (Finset.mem_coe.mpr (Finset.mem_singleton_self p))
  simp only [Finset.coe_singleton, mem_union, mem_singleton_iff] at hp
  rcases hp with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

section FaceBall

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U W : Set M₁} {h : M₁ → M₂} {η ψ : M₁ → ℝ} {H : Finset Ea → Set M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U} {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea} {f₁ : M₁ → M₂}

theorem exists_section34FaceBall_of_neighborhood (hh : IsEmbedding (U.domRestrict h))
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) (hctrl : Section34CarrierControl U 𝒦 h η H)
    (hgraph : Section34GraphFrame U W h ψ H 𝒦 𝒦' src cr f₁) (s : Section34SimplexIndex 𝒦 3)
    {t : Section34SimplexIndex 𝒦 4} (hst : Section34Incident s.1 t.1) {Wn : Set M₂}
    (hWo : IsOpen Wn) (hWt : Wn ⊆ interior (H t.1))
    (hWV : ∀ w : Section34VertexIndex 𝒦 𝒦', ¬ Section34Incident w.1 s.1 →
      Wn ∩ section34VertexBallImage src f₁ w = ∅)
    {C Cb : Set M₂} (hC : IsPLCellOn 3 C Cb) (hbodyC : h '' simplexBody 𝒦 s.1 ⊆ interior C)
    (hCW : C ⊆ Wn) {C' : Set M₂} (hC'c : IsCompact C')
    (hC'1 : Subsingleton (integralSingularHomology 1 C')) (hRC' : h '' simplexRim 𝒦 s.1 ⊆ C')
    (hWC' : Disjoint Wn
      (C' \ interior (section34FaceTorus (section34VertexBallImage src f₁) s))) :
    ∃ F Fb : Set M₂, IsPLCellOn 3 F Fb ∧ h '' simplexRim 𝒦 s.1 ⊆ interior F ∧ F ⊆ Wn ∧
      (∀ y ∈ Fb ∩ frontier (⋃ w, section34VertexBallImage src f₁ w),
        ∃ c ∈ (plGroupoid 3).maximalAtlas M₂, y ∈ c.source ∧
          HasPLCrossingAt (c '' (Fb ∩ c.source))
            (c '' (frontier (⋃ w, section34VertexBallImage src f₁ w) ∩ c.source)) (c y)) ∧
      (∀ e : Section34EdgeIndex 𝒦 𝒦', ∀ y ∈ Fb ∩ section34SplitDiskImage srcBd f₁ e,
        ∃ c ∈ (plGroupoid 3).maximalAtlas M₂, y ∈ c.source ∧
          HasPLCurveCrossingOnAt
            (c '' (frontier (⋃ w, section34VertexBallImage src f₁ w) ∩ c.source))
            (c '' (Fb ∩ frontier (⋃ w, section34VertexBallImage src f₁ w) ∩ c.source))
            (c '' (section34SplitDiskImage srcBd f₁ e ∩ c.source)) (c y)) ∧
      CarriesFirstHomologyOnto
        (Fb ∩ frontier (section34FaceTorus (section34VertexBallImage src f₁) s))
        (section34FaceTorus (section34VertexBallImage src f₁) s) ∧
      (Fb ∩ ⋃ e : Section34EdgeIndex 𝒦 𝒦', section34SplitDiskImage srcBd f₁ e).Finite ∧
      ((fun y => connectedComponentIn
          (Fb ∩ frontier (⋃ w, section34VertexBallImage src f₁ w)) y) ''
        (Fb ∩ frontier (⋃ w, section34VertexBallImage src f₁ w))).Finite := by
  classical
  obtain ⟨-, hsubdiv, -, hcell, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hvertexEdge,
    hends, -, -⟩ := id hcut
  obtain ⟨-, -, hf₁, -, -, -, -, -, -, -, -, -, -, -⟩ := id hgraph
  obtain ⟨-, -, -, -, -, hchart⟩ := id hctrl
  obtain ⟨c, hc, hHc⟩ := hchart t.1 t.2.1
  have hWc : Wn ⊆ c.source := hWt.trans (interior_subset.trans hHc)
  have hNV : ∀ v : Section34VertexIndex 𝒦 𝒦',
      src (.vertexBall v) ⊆ section34CutNeighborhood src :=
    fun v => subset_iUnion (fun v => src (Section34Label.vertexBall v)) v
  have hinc : ∀ w : Section34VertexIndex 𝒦 𝒦', Section34Incident w.1 s.1 →
      Section34Incident w.1 t.1 :=
    fun w hw => Subset.trans hw (convexHull_min hst (convex_convexHull ℝ _))
  have hVc : ∀ w : Section34VertexIndex 𝒦 𝒦', Section34Incident w.1 s.1 →
      section34VertexBallImage src f₁ w ⊆ c.source := fun w hw =>
    (image_vertexBall_subset_interior_of_incident hh hcut hctrl hgraph w t.2.1
      (hinc w hw)).trans (interior_subset.trans hHc)
  have hsK : convexHull ℝ (s.1 : Set Ea) ⊆ 𝒦'.complex.space := by
    rw [hsubdiv.space_eq]
    exact 𝒦.complex.convexHull_subset_space s.2.1
  have hfinFaces := 𝒦'.finite_faces_inter_of_isCompact
    (s.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)) hsK
  obtain ⟨I, hI⟩ : ∃ I : Set (Section34VertexIndex 𝒦 𝒦'),
      I = {w | Section34Incident w.1 s.1} := ⟨_, rfl⟩
  have hIm : ∀ w, w ∈ I ↔ Section34Incident w.1 s.1 := fun w => by rw [hI]; exact Iff.rfl
  obtain ⟨E', hE'⟩ : ∃ E' : Set (Section34EdgeIndex 𝒦 𝒦'),
      E' = {e | Section34Incident e.1 s.1} := ⟨_, rfl⟩
  have hEm : ∀ e, e ∈ E' ↔ Section34Incident e.1 s.1 := fun e => by rw [hE']; exact Iff.rfl
  have hIfin : I.Finite := by
    refine Set.Finite.of_finite_image (f := fun w : Section34VertexIndex 𝒦 𝒦' => w.1)
      (hfinFaces.subset ?_) Subtype.val_injective.injOn
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨q, hq⟩ := 𝒦'.complex.nonempty_of_mem_faces w.2.1
    exact ⟨w.2.1, q, subset_convexHull ℝ _ (Finset.mem_coe.mpr hq),
      (hIm w).mp hw (Finset.mem_coe.mpr hq)⟩
  have hEfin : E'.Finite := by
    refine Set.Finite.of_finite_image (f := fun e : Section34EdgeIndex 𝒦 𝒦' => e.1)
      (hfinFaces.subset ?_) Subtype.val_injective.injOn
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨q, hq⟩ := 𝒦'.complex.nonempty_of_mem_faces e.2.1
    exact ⟨e.2.1, q, subset_convexHull ℝ _ (Finset.mem_coe.mpr hq),
      (hEm e).mp he (Finset.mem_coe.mpr hq)⟩
  have : Finite I := hIfin.to_subtype
  have : Finite E' := hEfin.to_subtype
  have hTs : section34FaceTorus (section34VertexBallImage src f₁) s =
      ⋃ i : I, section34VertexBallImage src f₁ i.1 := by
    apply Subset.antisymm
    · intro y hy
      obtain ⟨a, ha, hya⟩ := mem_iUnion₂.mp hy
      have hia : Section34Incident a.1.2.1 s.1 := by
        rw [← ha]
        exact a.2
      exact mem_iUnion.mpr ⟨⟨a.1.2, (hIm _).mpr hia⟩, hya⟩
    · intro y hy
      obtain ⟨i, hyi⟩ := mem_iUnion.mp hy
      exact mem_iUnion₂.mpr ⟨⟨(s, i.1), (hIm _).mp i.2⟩, rfl, hyi⟩
  have hVcell : ∀ w : Section34VertexIndex 𝒦 𝒦',
      IsPLCellOn 3 (section34VertexBallImage src f₁ w) (f₁ '' srcBd (.vertexBall w)) := fun w =>
    (hcell (.vertexBall w)).image (hf₁.mono_of_isPLCellOn (hcell (.vertexBall w)) (hNV w))
  have hDN : ∀ e : Section34EdgeIndex 𝒦 𝒦',
      src (.splitDisk e) ⊆ section34CutNeighborhood src := by
    intro e
    obtain ⟨w, _, -, -, he⟩ := hends e
    rw [he]
    exact inter_subset_left.trans (hNV w)
  have hDcell : ∀ e : Section34EdgeIndex 𝒦 𝒦',
      IsPLCellOn 2 (f₁ '' src (.splitDisk e)) (f₁ '' srcBd (.splitDisk e)) := fun e =>
    (hcell (.splitDisk e)).image (hf₁.mono_of_isPLCellOn (hcell (.splitDisk e)) (hDN e))
  have hBall : ∀ w : Section34VertexIndex 𝒦 𝒦', Section34Incident w.1 s.1 →
      IsPLBall 3 (c '' section34VertexBallImage src f₁ w) ∧
        c '' (f₁ '' srcBd (.vertexBall w)) = frontier (c '' section34VertexBallImage src f₁ w) :=
    fun w hw => (hVcell w).isPLBall_image_chart hc (hVc w hw)
  have hinter2 : ∀ w w' : Section34VertexIndex 𝒦 𝒦', Section34Incident w.1 s.1 →
      Section34Incident w'.1 s.1 →
      c '' section34VertexBallImage src f₁ w ∩ c '' section34VertexBallImage src f₁ w' =
        c '' (f₁ '' (src (.vertexBall w) ∩ src (.vertexBall w'))) := by
    intro w w' hw hw'
    have h2 := (c.injOn.mono (union_subset (hVc w hw) (hVc w' hw'))).image_inter
      (subset_union_left (s := section34VertexBallImage src f₁ w)) subset_union_right
    rw [hf₁.injOn.image_inter (hNV w) (hNV w')]
    exact h2.symm
  have hDfr : ∀ w w' : Section34VertexIndex 𝒦 𝒦', Section34Incident w.1 s.1 →
      Section34Incident w'.1 s.1 → w ≠ w' →
      c '' section34VertexBallImage src f₁ w ∩ c '' section34VertexBallImage src f₁ w' ⊆
        frontier (c '' section34VertexBallImage src f₁ w) := by
    intro w w' hw hw' hww
    rw [hinter2 w w' hw hw', ← (hBall w hw).2]
    exact image_mono (image_mono (src_vertexBall_inter_subset_srcBd hcut hww))
  obtain ⟨B, hBdef⟩ : ∃ B : I → Set (EuclideanSpace ℝ (Fin 3)),
      ∀ i, B i = c '' section34VertexBallImage src f₁ i.1 := ⟨_, fun _ => rfl⟩
  have hBb : ∀ i, IsPLBall 3 (B i) := fun i => by
    rw [hBdef]
    exact (hBall i.1 ((hIm _).mp i.2)).1
  have hD : ∀ i j : I, i ≠ j → (B i ∩ B j).Nonempty →
      IsPLBall 2 (B i ∩ B j) ∧ B i ∩ B j ⊆ frontier (B i) := by
    intro i j hij hne
    have hi := (hIm _).mp i.2
    have hj := (hIm _).mp j.2
    have hij' : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
    simp only [hBdef] at hne ⊢
    refine ⟨?_, hDfr i.1 j.1 hi hj hij'⟩
    rw [hinter2 i.1 j.1 hi hj] at hne ⊢
    obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩⟩ := hne
    obtain ⟨e, he⟩ := exists_splitDisk_src_eq_inter_vertexBall hcut hij' ⟨x, hx⟩
    rw [← he]
    have hDc : f₁ '' src (.splitDisk e) ⊆ c.source := by
      rw [he]
      exact (image_mono inter_subset_left).trans (hVc i.1 hi)
    obtain ⟨q, hq, -⟩ := (hDcell e).exists_isPLHomeomorphOn_image_chart hc hDc
    exact ⟨q, hq⟩
  have h3 : ∀ i j k : I, i ≠ j → k ≠ i → k ≠ j → Disjoint (B i ∩ B j) (B k) := by
    intro i j k hij hki hkj
    have hi := (hIm _).mp i.2
    have hj := (hIm _).mp j.2
    have hk := (hIm _).mp k.2
    simp only [hBdef]
    rw [hinter2 i.1 j.1 hi hj]
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨_, ⟨x, ⟨hxi, hxj⟩, rfl⟩, rfl⟩ ⟨_, ⟨x', hx'k, rfl⟩, hceq⟩
    have hx' : x' = x := hf₁.injOn (hNV k.1 hx'k) (hNV i.1 hxi)
      (c.injOn (hVc k.1 hk (mem_image_of_mem f₁ hx'k)) (hVc i.1 hi (mem_image_of_mem f₁ hxi))
        hceq)
    rw [hx'] at hx'k
    obtain ⟨e, he⟩ := exists_splitDisk_src_eq_inter_vertexBall hcut
      (fun h => hij (Subtype.ext h)) ⟨x, hxi, hxj⟩
    obtain ⟨w, w', -, hew, -⟩ := hends e
    have hxD : x ∈ src (.splitDisk e) := by
      rw [he]
      exact ⟨hxi, hxj⟩
    have hsub : ∀ u : Section34VertexIndex 𝒦 𝒦', x ∈ src (.vertexBall u) → u = w ∨ u = w' := by
      intro u hu
      have hue : ((u.1 : Finset Ea) : Set Ea) ⊆ (w.1 : Set Ea) ∪ (w'.1 : Set Ea) := by
        rw [← hew]
        exact Finset.coe_subset.mpr (hvertexEdge u e ⟨x, hu, hxD⟩)
      rcases eq_or_eq_of_card_eq_one_of_subset_union u.2.2.1 w.2.2.1 w'.2.2.1 hue with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    rcases hsub i.1 hxi with hi' | hi' <;> rcases hsub j.1 hxj with hj' | hj' <;>
      rcases hsub k.1 hx'k with hk' | hk'
    all_goals first
      | exact hij (Subtype.ext (hi'.trans hj'.symm))
      | exact hki (Subtype.ext (hk'.trans hi'.symm))
      | exact hkj (Subtype.ext (hk'.trans hj'.symm))
  have hTsc : section34FaceTorus (section34VertexBallImage src f₁) s ⊆ c.source := by
    rw [hTs]
    exact iUnion_subset fun i => hVc i.1 ((hIm _).mp i.2)
  have hTscomp : IsCompact (section34FaceTorus (section34VertexBallImage src f₁) s) := by
    rw [hTs]
    exact isCompact_iUnion fun i => (hVcell i.1).isCompact
  have hcTs : c '' section34FaceTorus (section34VertexBallImage src f₁) s = ⋃ i, B i := by
    rw [hTs, image_iUnion]
    exact iUnion_congr fun i => (hBdef i).symm
  have hSurf : c '' frontier (section34FaceTorus (section34VertexBallImage src f₁) s) =
      frontier (⋃ i, B i) := by
    rw [c.image_frontier_of_isCompact hTscomp hTsc, hcTs]
  have hfrTsc : frontier (section34FaceTorus (section34VertexBallImage src f₁) s) ⊆ c.source :=
    hTscomp.isClosed.frontier_subset.trans hTsc
  have hTcclosed : IsClosed (⋃ i, B i) :=
    isClosed_iUnion_of_finite fun i => (hBb i).isPolyhedron.isClosed
  have hSc : IsCompact (frontier (⋃ i, B i)) :=
    (isCompact_iUnion fun i => (hBb i).isPolyhedron.isCompact).of_isClosed_subset
      isClosed_frontier hTcclosed.frontier_subset
  have hloc3 := fun x (hx : x ∈ frontier (⋃ i, B i)) =>
    exists_isOpen_inter_frontier_iUnion_eq_isPLSphere hBb hD h3 hx
  have hSplanar : ∀ x ∈ frontier (⋃ i, B i), ∃ W' : Set (EuclideanSpace ℝ (Fin 3)),
      IsOpen W' ∧ x ∈ W' ∧ ∃ U' : Set (EuclideanSpace ℝ (Fin 2)),
        IsOpen U' ∧ Nonempty (↥(W' ∩ frontier (⋃ i, B i)) ≃ₜ U') := by
    intro x hx
    obtain ⟨O, hO, hxO, T, hT, hOT⟩ := hloc3 x hx
    have hxT : x ∈ O ∩ T := by
      rw [← hOT]
      exact ⟨hxO, hx⟩
    exact exists_isOpen_inter_homeomorph_of_inter_eq hO hOT hxO
      (hT.exists_isOpen_inter_homeomorph_of_two hxT.2)
  have hSloc : IsLocallyPolyhedral (frontier (⋃ i, B i)) :=
    IsLocallyPolyhedral.of_forall_isOpen_inter_eq fun x hx => by
      obtain ⟨O, hO, hxO, T, hT, hOT⟩ := hloc3 x hx
      exact ⟨O, hO, hxO, T, hT.isPolyhedron, hOT⟩
  have hEends : ∀ e : Section34EdgeIndex 𝒦 𝒦', Section34Incident e.1 s.1 →
      ∃ w w' : Section34VertexIndex 𝒦 𝒦', w ≠ w' ∧ Section34Incident w.1 s.1 ∧
        Section34Incident w'.1 s.1 ∧
        src (.splitDisk e) = src (.vertexBall w) ∩ src (.vertexBall w') := by
    intro e he
    obtain ⟨w, w', hww, hew, hDw⟩ := hends e
    have he' : (w.1 : Set Ea) ∪ (w'.1 : Set Ea) ⊆ convexHull ℝ (s.1 : Set Ea) := by
      rw [← hew]
      exact he
    exact ⟨w, w', hww, subset_union_left.trans he', subset_union_right.trans he', hDw⟩
  have hEc : ∀ e : Section34EdgeIndex 𝒦 𝒦', Section34Incident e.1 s.1 →
      f₁ '' src (.splitDisk e) ⊆ c.source := by
    intro e he
    obtain ⟨w, w', -, hw, -, hDw⟩ := hEends e he
    rw [hDw]
    exact (image_mono inter_subset_left).trans (hVc w hw)
  have hBdpoly : IsPolyhedron (stdSimplexBoundary 2) := by
    let _ : Finite (simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)).faces :=
      (simplexBoundary_faces_finite _ _).to_subtype
    rw [← simplexBoundary_stdVertices_space 1]
    exact isPolyhedron_space _
  obtain ⟨J, hJdef⟩ : ∃ J : E' → Set (EuclideanSpace ℝ (Fin 3)),
      ∀ a, J a = c '' section34SplitDiskImage srcBd f₁ a.1 := ⟨_, fun _ => rfl⟩
  have hJ : ∀ a : E', IsPLSphere 1 (J a) ∧ J a ⊆ frontier (⋃ i, B i) := by
    intro a
    have ha := (hEm _).mp a.2
    obtain ⟨w, w', hww, hw, hw', hDw⟩ := hEends a.1 ha
    obtain ⟨q, hq, hqB⟩ := (hDcell a.1).exists_isPLHomeomorphOn_image_chart hc (hEc a.1 ha)
    have hJa : J a = q '' stdSimplexBoundary 2 := by
      rw [hJdef]
      exact hqB
    rw [hJa]
    refine ⟨⟨q, hq.restrict hBdpoly fun x hx => hx.1⟩, ?_⟩
    have hq' : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
        (B ⟨w, (hIm _).mpr hw⟩ ∩ B ⟨w', (hIm _).mpr hw'⟩) := by
      rw [hBdef, hBdef, hinter2 w w' hw hw', ← hDw]
      exact hq
    have hDi : B ⟨w, (hIm _).mpr hw⟩ ∩ B ⟨w', (hIm _).mpr hw'⟩ ⊆
        frontier (B ⟨w, (hIm _).mpr hw⟩) := by
      rw [hBdef, hBdef]
      exact hDfr w w' hw hw' hww
    exact image_stdSimplexBoundary_subset_frontier_iUnion hBb h3
      (fun h => hww (congrArg Subtype.val h)) hq' hDi
  have hDdisj : ∀ e e' : Section34EdgeIndex 𝒦 𝒦', e ≠ e' →
      src (.splitDisk e) ∩ src (.splitDisk e') = ∅ := by
    intro e e' hee
    by_contra hne
    obtain ⟨x, hxe, hxe'⟩ := nonempty_iff_ne_empty.mpr hne
    have hsub : ∀ a b : Section34EdgeIndex 𝒦 𝒦', x ∈ src (.splitDisk a) →
        x ∈ src (.splitDisk b) → b.1 ⊆ a.1 := by
      intro a b ha hb
      obtain ⟨u, u', -, hbu, hDu⟩ := hends b
      have hb' : x ∈ src (.vertexBall u) ∩ src (.vertexBall u') := by
        rw [← hDu]
        exact hb
      rw [← Finset.coe_subset, hbu]
      exact union_subset (Finset.coe_subset.mpr (hvertexEdge u a ⟨x, hb'.1, ha⟩))
        (Finset.coe_subset.mpr (hvertexEdge u' a ⟨x, hb'.2, ha⟩))
    exact hee (Subtype.ext (Finset.Subset.antisymm (hsub e' e hxe' hxe) (hsub e e' hxe hxe')))
  have hJdisj : Pairwise fun a b : E' => Disjoint (J a) (J b) := by
    intro a b hab
    rw [hJdef, hJdef]
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨_, ⟨x', hx', rfl⟩, hceq⟩
    have hxa := (hcell (.splitDisk a.1)).boundary_subset hx
    have hxb := (hcell (.splitDisk b.1)).boundary_subset hx'
    have hx'x : x' = x := hf₁.injOn (hDN b.1 hxb) (hDN a.1 hxa)
      (c.injOn (hEc b.1 ((hEm _).mp b.2) (mem_image_of_mem f₁ hxb))
        (hEc a.1 ((hEm _).mp a.2) (mem_image_of_mem f₁ hxa)) hceq)
    rw [hx'x] at hxb
    exact absurd ((hDdisj a.1 b.1 fun h => hab (Subtype.ext h)).subset ⟨hxa, hxb⟩)
      (notMem_empty x)
  obtain ⟨G, hGfin, hGcard, hGsp⟩ :=
    exists_simplicialComplex_iUnion_isPLSphere_one (fun a => (hJ a).1) hJdisj
  have : Finite G.faces := hGfin.to_subtype
  have hGS : G.space ⊆ frontier (⋃ i, B i) := by
    rw [hGsp]
    exact iUnion_subset fun a => (hJ a).2
  have hJc : ∀ a : E', IsClosed (J a) := fun a => (hJ a).1.isPolyhedron.isClosed
  have hJloc : ∀ (a : E'), ∀ x ∈ J a, ∀ᶠ z in 𝓝 x,
      z ∈ G.space ↔ z ∈ c '' (section34SplitDiskImage srcBd f₁ a.1 ∩ c.source) := by
    intro a x hx
    have hO : IsOpen (⋃ b ∈ {b : E' | b ≠ a}, J b)ᶜ :=
      ((Set.toFinite _).isClosed_biUnion fun b _ => hJc b).isOpen_compl
    have hxO : x ∈ (⋃ b ∈ {b : E' | b ≠ a}, J b)ᶜ := by
      intro hx'
      obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hx'
      exact Set.disjoint_left.mp (hJdisj hb) hxb hx
    have hsrc : section34SplitDiskImage srcBd f₁ a.1 ∩ c.source =
        section34SplitDiskImage srcBd f₁ a.1 :=
      inter_eq_left.mpr ((image_mono (hcell (.splitDisk a.1)).boundary_subset).trans
        (hEc a.1 ((hEm _).mp a.2)))
    filter_upwards [hO.mem_nhds hxO] with z hz
    rw [hsrc, ← hJdef, hGsp]
    constructor
    · intro hzG
      obtain ⟨b, hzb⟩ := mem_iUnion.mp hzG
      by_cases hba : b = a
      · rw [hba] at hzb
        exact hzb
      · exact absurd (mem_biUnion (show b ∈ {b : E' | b ≠ a} from hba) hzb) hz
    · exact fun hza => mem_iUnion.mpr ⟨a, hza⟩
  obtain ⟨L, Cc, hLfin, hL, hCL, hCcard, hCB, hagree⟩ :=
    exists_isCombinatorialManifoldWithBoundary_two_curve_eventually_mem_iff hSplanar hSloc G
      hGcard hGS hSc Subset.rfl
  have : Finite L.faces := hLfin.to_subtype
  have hCc : C ⊆ c.source := hCW.trans hWc
  have hbodyW : h '' simplexBody 𝒦 s.1 ⊆ Wn := hbodyC.trans (interior_subset.trans hCW)
  have hhU : ContinuousOn h U := continuousOn_iff_continuous_domRestrict.mpr hh.continuous
  have hbodyU : simplexBody 𝒦 s.1 ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact 𝒦.bijOn.mapsTo (𝒦.complex.convexHull_subset_space s.2.1 hx)
  have hbodyc : IsCompact (simplexBody 𝒦 s.1) :=
    (s.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).image_of_continuousOn
      (𝒦.continuousOn.mono (𝒦.complex.convexHull_subset_space s.2.1))
  have hAc : IsCompact (c '' (h '' simplexBody 𝒦 s.1)) :=
    (hbodyc.image_of_continuousOn (hhU.mono hbodyU)).image_of_continuousOn
      (c.continuousOn.mono (hbodyW.trans hWc))
  have hAP : c '' (h '' simplexBody 𝒦 s.1) ⊆ interior (c '' C) :=
    (image_mono hbodyC).trans (interior_maximal (image_mono interior_subset)
      (c.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hCc)))
  have hUo : IsOpen (c '' Wn) := c.isOpen_image_of_subset_source hWo hWc
  obtain ⟨P', hP', hAP', hP'U, hcross, hcurve, hfinC, M, N, hMfin, hNM, hMsp, hNsp, hMN⟩ :=
    exists_isPLBall_transverse_of_isPLBall (hC.isPLBall_image_chart hc hCc).1 hAc hAP hUo
      (image_mono hCW) L Cc hL hCL hCcard (by convert hCB)
  have : Finite M.faces := hMfin.to_subtype
  have hWt' : c '' Wn ⊆ c.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact c.map_source (hWc hy)
  have hP't : P' ⊆ c.target := hP'U.trans hWt'
  have hP'c : IsClosed P' := hP'.isPolyhedron.isClosed
  have hfrt : frontier P' ⊆ c.target := hP'c.frontier_subset.trans hP't
  obtain ⟨r, hr⟩ := id hP'
  have hfr : r '' stdSimplexBoundary 3 = frontier P' :=
    IsPLHomeomorphOn.image_stdSimplexBoundary (n := 2) hr
  have hFcell : IsPLCellOn 3 (c.symm '' P') (c.symm '' frontier P') :=
    ⟨P', r, c.symm, hr, isPLHomeomorphInto_symm_of_mem_maximalAtlas hc hP'.isPolyhedron hP't,
      rfl, by rw [hfr]⟩
  have hFW : c.symm '' P' ⊆ Wn := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hP'U hx
    rw [c.left_inv (hWc hy)]
    exact hy
  have hFbW : c.symm '' frontier P' ⊆ Wn := (image_mono hP'c.frontier_subset).trans hFW
  have hFbsrc : c.symm '' frontier P' ⊆ c.source := hFbW.trans hWc
  have hcFb : c '' (c.symm '' frontier P') = frontier P' := c.image_symm_image_of_subset_target hfrt
  have hFbfr : ∀ y ∈ c.symm '' frontier P', c y ∈ frontier P' := fun y hy => by
    rw [← hcFb]
    exact mem_image_of_mem c hy
  have hrimbody : simplexRim 𝒦 s.1 ⊆ simplexBody 𝒦 s.1 := by
    intro x hx
    obtain ⟨τ, hτ, hxτ⟩ := mem_iUnion₂.mp hx
    exact image_mono (convexHull_mono (Finset.coe_subset.mpr hτ.1)) hxτ
  have hbodyF : h '' simplexBody 𝒦 s.1 ⊆ interior (c.symm '' P') := by
    intro y hy
    refine interior_maximal (image_mono interior_subset)
      (c.isOpen_image_symm_of_subset_target isOpen_interior (interior_subset.trans hP't)) ?_
    exact ⟨c y, hAP' (mem_image_of_mem c hy), c.left_inv (hWc (hbodyW hy))⟩
  have hrimF : h '' simplexRim 𝒦 s.1 ⊆ interior (c.symm '' P') :=
    (image_mono hrimbody).trans hbodyF
  have hUW : (⋃ w, section34VertexBallImage src f₁ w) ∩ Wn =
      section34FaceTorus (section34VertexBallImage src f₁) s ∩ Wn := by
    apply Subset.antisymm
    · rintro y ⟨hy, hyW⟩
      obtain ⟨w, hyw⟩ := mem_iUnion.mp hy
      by_cases hw : Section34Incident w.1 s.1
      · rw [hTs]
        exact ⟨mem_iUnion.mpr ⟨⟨w, (hIm w).mpr hw⟩, hyw⟩, hyW⟩
      · have hmem : y ∈ Wn ∩ section34VertexBallImage src f₁ w := ⟨hyW, hyw⟩
        rw [hWV w hw] at hmem
        exact absurd hmem (notMem_empty y)
    · rintro y ⟨hy, hyW⟩
      rw [hTs] at hy
      obtain ⟨i, hyi⟩ := mem_iUnion.mp hy
      exact ⟨mem_iUnion.mpr ⟨i.1, hyi⟩, hyW⟩
  have hR0 : frontier (⋃ w, section34VertexBallImage src f₁ w) ∩ Wn =
      frontier (section34FaceTorus (section34VertexBallImage src f₁) s) ∩ Wn := by
    rw [← frontier_inter_open_inter hWo, hUW, frontier_inter_open_inter hWo]
  have hR1 : ∀ x ∈ c '' Wn, ∀ᶠ z in 𝓝 x,
      z ∈ c '' (frontier (⋃ w, section34VertexBallImage src f₁ w) ∩ c.source) ↔
        z ∈ frontier (⋃ i, B i) := by
    have hsets : Wn ∩ (frontier (⋃ w, section34VertexBallImage src f₁ w) ∩ c.source) =
        Wn ∩ frontier (section34FaceTorus (section34VertexBallImage src f₁) s) := by
      rw [inter_comm Wn (frontier _), ← hR0]
      ext y
      exact ⟨fun ⟨hyW, hyX, _⟩ => ⟨hyX, hyW⟩, fun ⟨hyX, hyW⟩ => ⟨hyW, hyX, hWc hyW⟩⟩
    have heq : c '' Wn ∩ c '' (frontier (⋃ w, section34VertexBallImage src f₁ w) ∩ c.source) =
        c '' Wn ∩ frontier (⋃ i, B i) := by
      rw [← c.injOn.image_inter hWc inter_subset_right, hsets,
        c.injOn.image_inter hWc hfrTsc, hSurf]
    intro x hx
    filter_upwards [hUo.mem_nhds hx] with z hz
    have hz' := Set.ext_iff.mp heq z
    exact ⟨fun hzA => (hz'.mp ⟨hz, hzA⟩).2, fun hzB => (hz'.mpr ⟨hz, hzB⟩).2⟩
  have hFbX : ∀ y ∈ c.symm '' frontier P', y ∈ frontier (⋃ w, section34VertexBallImage src f₁ w) →
      c y ∈ frontier (⋃ i, B i) := by
    intro y hyFb hyX
    have hy : y ∈ frontier (section34FaceTorus (section34VertexBallImage src f₁) s) ∩ Wn := by
      rw [← hR0]
      exact ⟨hyX, hFbW hyFb⟩
    rw [← hSurf]
    exact mem_image_of_mem c hy.1
  have hEinc : ∀ (e : Section34EdgeIndex 𝒦 𝒦') (y : M₂), y ∈ Wn →
      y ∈ section34SplitDiskImage srcBd f₁ e → Section34Incident e.1 s.1 := by
    intro e y hyW hye
    obtain ⟨w, w', -, hew, hDw⟩ := hends e
    obtain ⟨x, hx, rfl⟩ := hye
    have hxD := (hcell (.splitDisk e)).boundary_subset hx
    rw [hDw] at hxD
    have hinc1 : ∀ u : Section34VertexIndex 𝒦 𝒦', x ∈ src (.vertexBall u) →
        Section34Incident u.1 s.1 := by
      intro u hu
      by_contra hn
      have hmem : f₁ x ∈ Wn ∩ section34VertexBallImage src f₁ u := ⟨hyW, mem_image_of_mem f₁ hu⟩
      rw [hWV u hn] at hmem
      exact hmem
    change (e.1 : Set Ea) ⊆ convexHull ℝ (s.1 : Set Ea)
    rw [hew]
    exact union_subset (hinc1 w hxD.1) (hinc1 w' hxD.2)
  have hEdgeC : ∀ (e : Section34EdgeIndex 𝒦 𝒦') (y : M₂), y ∈ c.symm '' frontier P' →
      y ∈ section34SplitDiskImage srcBd f₁ e → ∃ a : E', a.1 = e ∧ c y ∈ J a ∧
        c y ∈ frontier (⋃ i, B i) ∧ c y ∈ Cc.space := by
    intro e y hyFb hye
    have he := hEinc e y (hFbW hyFb) hye
    have hxJ : c y ∈ J ⟨e, (hEm _).mpr he⟩ := by
      rw [hJdef]
      exact mem_image_of_mem c hye
    have hxG : c y ∈ G.space := by
      rw [hGsp]
      exact mem_iUnion.mpr ⟨_, hxJ⟩
    exact ⟨⟨e, (hEm _).mpr he⟩, rfl, hxJ, hGS hxG,
      ((hagree (c y) (hGS hxG)).self_of_nhds).2.mpr hxG⟩
  have hV1 : IsOpen {z | ∀ᶠ y in 𝓝 z, (y ∈ L.space ↔ y ∈ frontier (⋃ i, B i))} :=
    isOpen_setOfPred_eventually_nhds
  have hK1 : ∀ σ ∈ M.faces, (openSimplex σ ∩ frontier (⋃ i, B i)).Nonempty →
      convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 3))) ⊆ frontier (⋃ i, B i) := by
    rintro σ hσ ⟨z, hzσ, hzS⟩
    have hzL : z ∈ L.space := ((hagree z hzS).self_of_nhds).1.mpr hzS
    by_cases hσN : σ ∈ N.faces
    · have hσL : convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 3))) ⊆ L.space :=
        (N.convexHull_subset_space hσN).trans (by rw [hNsp]; exact inter_subset_right)
      have hcover : convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 3))) ⊆
          {z | ∀ᶠ y in 𝓝 z, (y ∈ L.space ↔ y ∈ frontier (⋃ i, B i))} ∪
            (frontier (⋃ i, B i))ᶜ := by
        intro y _
        by_cases hyS : y ∈ frontier (⋃ i, B i)
        · exact Or.inl ((hagree y hyS).mono fun _ h => h.1)
        · exact Or.inr hyS
      have hdis : convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 3))) ∩
          ({z | ∀ᶠ y in 𝓝 z, (y ∈ L.space ↔ y ∈ frontier (⋃ i, B i))} ∩
            (frontier (⋃ i, B i))ᶜ) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun y hy => hy.2.2 ?_
        exact (Filter.Eventually.self_of_nhds hy.2.1).mp (hσL hy.1)
      rcases isPreconnected_iff_subset_of_disjoint.mp
        (convex_convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 3)))).isPreconnected _ _ hV1
        isClosed_frontier.isOpen_compl hcover hdis with hsub | hsub
      · exact fun y hy => (Filter.Eventually.self_of_nhds (hsub hy)).mp (hσL hy)
      · exact absurd hzS (hsub (openSimplex_subset_convexHull σ hzσ))
    · exact absurd hzL (Set.disjoint_left.mp (hMN σ hσ hσN) hzσ)
  have hK2 : ∀ σ ∈ M.faces, (openSimplex σ ∩ ⋃ i, B i).Nonempty →
      convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 3))) ⊆ ⋃ i, B i := by
    intro σ hσ hne
    by_cases hS : (openSimplex σ ∩ frontier (⋃ i, B i)).Nonempty
    · exact (hK1 σ hσ hS).trans hTcclosed.frontier_subset
    · have hdis : Disjoint (openSimplex σ) (frontier (⋃ i, B i)) :=
        Set.disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hS)
      have hsub := IsPreconnected.subset_of_disjoint_frontier
        (convex_openSimplex σ).isPreconnected hne hdis
      exact (convexHull_subset_closure_openSimplex (M.nonempty_of_mem_faces hσ)).trans
        (closure_minimal hsub hTcclosed)
  have : Finite (restrict M (⋃ i, B i)).faces := (restrict_faces_finite M _).to_subtype
  have : Finite (restrict M (frontier (⋃ i, B i))).faces :=
    (restrict_faces_finite M _).to_subtype
  have hB0 : (restrict M (frontier (⋃ i, B i))).space = frontier P' ∩ frontier (⋃ i, B i) := by
    rw [restrict_space_eq_inter_of_openSimplex M hK1, hMsp]
  have hBsp : (restrict M (frontier (⋃ i, B i))).space =
      c '' (c.symm '' frontier P' ∩
        frontier (section34FaceTorus (section34VertexBallImage src f₁) s)) := by
    rw [hB0, c.injOn.image_inter hFbsrc hfrTsc, hcFb, hSurf]
  have hAsp : (restrict M (⋃ i, B i)).space =
      c '' (c.symm '' frontier P' ∩ section34FaceTorus (section34VertexBallImage src f₁) s) := by
    rw [restrict_space_eq_inter_of_openSimplex M hK2, hMsp, c.injOn.image_inter hFbsrc hTsc,
      hcFb, hcTs]
  have hBA : (restrict M (frontier (⋃ i, B i))).faces ⊆ (restrict M (⋃ i, B i)).faces :=
    fun σ hσ => ⟨hσ.1, hσ.2.trans hTcclosed.frontier_subset⟩
  refine ⟨c.symm '' P', c.symm '' frontier P', hFcell, hrimF, hFW, ?_, ?_, ?_, ?_, ?_⟩
  · rintro y ⟨hyFb, hyX⟩
    have hxS := hFbX y hyFb hyX
    have hxL : c y ∈ L.space := ((hagree (c y) hxS).self_of_nhds).1.mpr hxS
    refine ⟨c, hc, hFbsrc hyFb, (hcross (c y) ⟨hFbfr y hyFb, hxL⟩).congr ?_ ?_⟩
    · rw [inter_eq_left.mpr hFbsrc, hcFb]
      exact Filter.Eventually.of_forall fun _ => Iff.rfl
    · filter_upwards [hagree (c y) hxS, hR1 (c y) (mem_image_of_mem c (hFbW hyFb))]
        with z hz1 hz2
      exact hz1.1.trans hz2.symm
  · rintro e y ⟨hyFb, hye⟩
    obtain ⟨a, rfl, hxJ, hxS, hxC⟩ := hEdgeC e y hyFb hye
    have hFbXsrc : c '' (c.symm '' frontier P' ∩ frontier (⋃ w, section34VertexBallImage src f₁ w)
        ∩ c.source) =
        frontier P' ∩ c '' (frontier (⋃ w, section34VertexBallImage src f₁ w) ∩ c.source) := by
      rw [inter_assoc, c.injOn.image_inter hFbsrc inter_subset_right, hcFb]
    refine ⟨c, hc, hFbsrc hyFb, (hcurve (c y) ⟨hFbfr y hyFb, hxC⟩).congr ?_ ?_ ?_⟩
    · filter_upwards [hagree (c y) hxS, hR1 (c y) (mem_image_of_mem c (hFbW hyFb))]
        with z hz1 hz2
      exact hz1.1.trans hz2.symm
    · filter_upwards [hagree (c y) hxS, hR1 (c y) (mem_image_of_mem c (hFbW hyFb))]
        with z hz1 hz2
      rw [hFbXsrc, mem_inter_iff, mem_inter_iff]
      exact and_congr Iff.rfl (hz1.1.trans hz2.symm)
    · filter_upwards [hagree (c y) hxS, hJloc a (c y) hxJ] with z hz1 hz2
      exact hz1.2.trans hz2
  · have hFC' : c.symm '' P' ∩ C' ⊆
        interior (section34FaceTorus (section34VertexBallImage src f₁) s) := by
      rintro y ⟨hyF, hyC'⟩
      by_contra hyi
      exact Set.disjoint_left.mp hWC' (hFW hyF) ⟨hyC', hyi⟩
    have hstep1 := hFcell.carriesFirstHomologyOnto_inter_interior hC'c hC'1 hRC' hrimF hFC'
      (carriesFirstHomologyOnto_image_simplexRim hh hcut hgraph s)
    have hFbc : IsCompact (c.symm '' frontier P') :=
      (hP'.isPolyhedron.isCompact.of_isClosed_subset isClosed_frontier
        hP'c.frontier_subset).image_of_continuousOn (c.continuousOn_symm.mono hfrt)
    exact hstep1.inter_frontier_of_chart hFbc.isClosed hTscomp.isClosed
      hFcell.subsingleton_integralSingularHomology_one_boundary hFbsrc
      (restrict M (⋃ i, B i)) (restrict M (frontier (⋃ i, B i))) hBA hAsp hBsp
  · refine (hfinC.image c.symm).subset ?_
    rintro y ⟨hyFb, hyE⟩
    obtain ⟨e, hye⟩ := mem_iUnion.mp hyE
    obtain ⟨-, -, -, -, hxC⟩ := hEdgeC e y hyFb hye
    exact ⟨c y, ⟨hFbfr y hyFb, hxC⟩, c.left_inv (hFbsrc hyFb)⟩
  · have hBspU : (restrict M (frontier (⋃ i, B i))).space =
        ⋃ σ : (restrict M (frontier (⋃ i, B i))).faces,
          convexHull ℝ (σ.1 : Set (EuclideanSpace ℝ (Fin 3))) := by
      ext x
      rw [Geometry.SimplicialComplex.mem_space_iff, mem_iUnion]
      exact ⟨fun ⟨σ, hσ, hx⟩ => ⟨⟨σ, hσ⟩, hx⟩, fun ⟨σ, hx⟩ => ⟨σ.1, σ.2, hx⟩⟩
    have htrace : c.symm '' frontier P' ∩ frontier (⋃ w, section34VertexBallImage src f₁ w) =
        ⋃ σ : (restrict M (frontier (⋃ i, B i))).faces,
          c.symm '' convexHull ℝ (σ.1 : Set (EuclideanSpace ℝ (Fin 3))) := by
      have h1 : c.symm '' frontier P' ∩ frontier (⋃ w, section34VertexBallImage src f₁ w) =
          c.symm '' frontier P' ∩
            frontier (section34FaceTorus (section34VertexBallImage src f₁) s) := by
        ext y
        constructor
        · rintro ⟨hyFb, hyX⟩
          have hy : y ∈ frontier (section34FaceTorus (section34VertexBallImage src f₁) s) ∩ Wn :=
            by rw [← hR0]; exact ⟨hyX, hFbW hyFb⟩
          exact ⟨hyFb, hy.1⟩
        · rintro ⟨hyFb, hyT⟩
          have hy : y ∈ frontier (⋃ w, section34VertexBallImage src f₁ w) ∩ Wn := by
            rw [hR0]
            exact ⟨hyT, hFbW hyFb⟩
          exact ⟨hyFb, hy.1⟩
      rw [h1, ← image_iUnion, ← hBspU, hBsp]
      exact (c.symm_image_image_of_subset_source (inter_subset_left.trans hFbsrc)).symm
    refine finite_image_connectedComponentIn_of_eq_iUnion (fun σ => ?_) htrace
    have hσt : convexHull ℝ (σ.1 : Set (EuclideanSpace ℝ (Fin 3))) ⊆ c.target := by
      refine ((restrict M _).convexHull_subset_space σ.2).trans ?_
      rw [hB0]
      exact inter_subset_left.trans hfrt
    exact (convex_convexHull ℝ _).isPreconnected.image c.symm (c.continuousOn_symm.mono hσt)

end FaceBall

section Assembly

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {h : M₁ → M₂} {η : M₁ → ℝ} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {H : Finset Ea → Set M₂}
  {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea} {f₁ : M₁ → M₂}

theorem exists_section34FaceBalls (hU : IsOpen U)
    (hh : Topology.IsEmbedding (U.domRestrict h))
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hctrl : Section34CarrierControl U 𝒦 h η H)
    (hgraph : Section34GraphFrame U U h η H 𝒦 𝒦' src cr f₁) :
    ∃ fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂,
      Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
        (section34SplitDiskImage srcBd f₁) fbl fblBd := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcof⟩ :=
    id hcut
  choose C' hC'c hC'1 hRC' hC'dis using exists_section34FaceTorusAuxiliary hh hcut hgraph
  obtain ⟨Wn, -, -, hWo, -, -, hWH, hWV, hWW, hWS, hWbad, hcell⟩ :=
    exists_section34FaceBallNeighborhoods hU hh hcut hctrl hgraph
      (fun s => C' s \ interior (section34FaceTorus (section34VertexBallImage src f₁) s))
      (fun s => (hC'c s).isClosed.sdiff isOpen_interior) hC'dis
  choose C Cb hC hbodyC hCW using hcell
  choose fbl fblBd hcellF hrimF hFW h5 h6 h7 h8 h9 using fun s =>
    (hcof s).elim fun t hst => exists_section34FaceBall_of_neighborhood hh hcut hctrl hgraph s
      hst (hWo s) (hWH s t hst) (hWV s) (hC s) (hbodyC s) (hCW s) (hC'c s) (hC'1 s) (hRC' s)
      (hWbad s)
  have hV : ∀ (s : Section34SimplexIndex 𝒦 3) (w : Section34VertexIndex 𝒦 𝒦'),
      ¬ Section34Incident w.1 s.1 → fbl s ∩ section34VertexBallImage src f₁ w = ∅ :=
    fun s w hw => subset_eq_empty (inter_subset_inter_left _ (hFW s)) (hWV s w hw)
  refine ⟨fbl, fblBd, hcellF, hrimF, hV, fun s s' hss' =>
    (inter_subset_inter (hFW s) (hFW s')).trans (hWW s s' hss'), h5, h6, h7, h8, h9, ?_⟩
  exact section34Exterior_of_subset hh hcut hctrl hgraph (fun s => (hcellF s).isCompact.isClosed)
    (fun s t hst => (hFW s).trans (hWH s t hst)) hV (fun s => (hFW s).trans (hWS s))

end Assembly

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34FaceBalls.lean ======
