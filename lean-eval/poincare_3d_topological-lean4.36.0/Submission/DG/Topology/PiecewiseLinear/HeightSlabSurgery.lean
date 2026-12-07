-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/HeightStarDecomposition.lean, DifferentialGeometry/Topology/PiecewiseLinear/HeightFreeSlab.lean, DifferentialGeometry/Topology/PiecewiseLinear/HeightSlabSurgery.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.ClosedStarFiber
import Submission.DG.Topology.PiecewiseLinear.HeightSectionDecomposition
import Submission.DG.Topology.PiecewiseLinear.RelativeFreeDiskCell
import Submission.DG.Topology.PiecewiseLinear.FreeCellSlab
import Submission.DG.Topology.PiecewiseLinear.SimplexSection
import Submission.DG.Topology.SlabBoundary
import Submission.DG.Topology.PiecewiseLinear.HeightSlab
import Submission.DG.Topology.PiecewiseLinear.SphereCellPush
import Submission.DG.Topology.ConvexFrontier

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/HeightStarDecomposition.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem biUnion_heightSectionCells_subset_closedStar_eq
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hdim : Module.finrank ℝ E = 3) (hK : closure (interior K.space) = K.space)
    (ℓ : E →ₗ[ℝ] ℝ) (hinj : InjOn ℓ K.vertices) {p : E} (hp : {p} ∈ K.faces)
    (hD : IsPLBall 2 (K.space ∩ {x | ℓ x = ℓ p})) :
    (⋃ C ∈ (heightSectionCells 2 K ℓ (ℓ p)).filter (fun C => C ⊆ closedStar K p), C) =
      closedStar K p ∩ {x | ℓ x = ℓ p} := by
  classical
  let cells := (heightSectionCells 2 K ℓ (ℓ p)).filter (fun C => C ⊆ closedStar K p)
  have hclosed : IsClosed (⋃ C ∈ cells, C) := cells.finite_toSet.isClosed_biUnion
    (fun _ hC => (isPLBall_of_mem_heightSectionCells (Finset.mem_filter.mp
        hC).1).isPolyhedron.isClosed)
  have hverts : K.vertices.Finite :=
    (Set.toFinite K.faces).preimage Finset.singleton_injective.injOn
  have hsub : (closedStar K p ∩ {x | ℓ x = ℓ p}) \ K.vertices ⊆ ⋃ C ∈ cells, C := by
    rintro x ⟨⟨hx, hxr⟩, hxnot⟩
    obtain ⟨s, ⟨hs, hps⟩, hxs⟩ := mem_iUnion₂.mp hx
    obtain ⟨t, ht, hst, hcard⟩ :=
      exists_face_superset_card_eq_finrank_succ K isOpen_interior hK.symm hs
    have hpt : p ∈ t := hst (mem_of_mem_convexHull_of_singleton_mem K hp hs hps)
    have hxt := convexHull_mono (Finset.coe_subset.mpr hst) hxs
    have htverts : (t : Set E) ⊆ K.vertices := fun v hv =>
      K.down_closed ht (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    rcases convexHull_inter_fiber_eq_singleton_or_exists_lt_and_gt t (K.indep ht)
      ℓ (hinj.mono htverts) ⟨x, hxt, hxr⟩ with ⟨v, hv, heq⟩ | ⟨hbelow, habove⟩
    · have hxv : x = v := heq.subset ⟨hxt, hxr⟩
      exact (hxnot (hxv.symm ▸ htverts hv)).elim
    · refine mem_iUnion₂.mpr ⟨convexHull ℝ (t : Set E) ∩ {x | ℓ x = ℓ p}, ?_, hxt, hxr⟩
      refine Finset.mem_filter.mpr ⟨mem_heightSectionCells_iff.mpr
        ⟨t, ht, by simpa only [hdim] using hcard, hbelow, habove, rfl⟩, ?_⟩
      intro y hy
      exact mem_iUnion₂.mpr ⟨t, ⟨ht, subset_convexHull ℝ _ hpt⟩, hy.1⟩
  apply Subset.antisymm
  · refine iUnion₂_subset fun C hC => ?_
    obtain ⟨hC, hCstar⟩ := Finset.mem_filter.mp hC
    exact fun x hx => ⟨hCstar hx, (subset_fiber_of_mem_heightSectionCells hC hx).2⟩
  · have h := closure_mono hsub
    have hstar : IsPLBall 2 (closedStar K p ∩ {x | ℓ x = ℓ p}) :=
      isPLBall_closedStar_inter_fiber K hp ℓ hD
    rwa [hstar.closure_sdiff_of_finite hverts, hclosed.closure_eq] at h

theorem exists_free_heightSectionCell_outside_closedStar
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hdim : Module.finrank ℝ E = 3) (hK : closure (interior K.space) = K.space)
    (ℓ : E →ₗ[ℝ] ℝ) (hinj : InjOn ℓ K.vertices) {p : E} (hp : {p} ∈ K.faces)
    (hD : IsPLBall 2 (K.space ∩ {x | ℓ x = ℓ p}))
    (hne : closedStar K p ∩ {x | ℓ x = ℓ p} ≠ K.space ∩ {x | ℓ x = ℓ p}) :
    ∃ (L : Geometry.SimplicialComplex ℝ E) (C : Set E), L.faces.Finite ∧
      L.space = K.space ∩ {x | ℓ x = ℓ p} ∧
      IsPLDiskDecomposition L (heightSectionCells 2 K ℓ (ℓ p)) ∧
      C ∈ heightSectionCells 2 K ℓ (ℓ p) ∧ ¬C ⊆ closedStar K p ∧ IsFreeDiskCell L C := by
  classical
  obtain ⟨L, hLfin, hLspace, hdec⟩ :=
    exists_isPLDiskDecomposition_heightSectionCells K hdim hK ℓ hinj (ℓ p) hD
  have hcover := biUnion_heightSectionCells_subset_closedStar_eq K hdim hK ℓ hinj hp hD
  obtain ⟨C, hC, hnot, hfree⟩ := hdec.exists_free_disk_cell_not_subset
    (Finset.filter_subset (fun C => C ⊆ closedStar K p) _)
    (isPLBall_closedStar_inter_fiber K hp ℓ hD) hcover.symm
    (fun heq => hne (heq.trans hLspace))
  refine ⟨L, C, hLfin, hLspace, hdec, hC, ?_, hfree⟩
  intro hCstar
  exact hnot (fun x hx => ⟨hCstar hx, (subset_fiber_of_mem_heightSectionCells hC hx).2⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/HeightStarDecomposition.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/HeightFreeSlab.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_convex_slab_cell_of_ne_closedStar
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hdim : Module.finrank ℝ E = 3)
    (hreg : closure (interior K.space) = K.space)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    {p : E} (hp : {p} ∈ K.faces) {a b : ℝ} (hab : a < b) (hpheight : ℓ p ∈ Icc a b)
    (hgap : ∀ v ∈ K.vertices, v ≠ p → ℓ v < a ∨ b < ℓ v)
    {g : (Fin 3 → ℝ) → E}
    (hg : IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (K.space ∩ {x | ℓ x = ℓ p}))
    (hgBd : g '' stdSimplexBoundary 2 = frontier K.space ∩ {x | ℓ x = ℓ p})
    (hne : closedStar K p ∩ {x | ℓ x = ℓ p} ≠ K.space ∩ {x | ℓ x = ℓ p}) :
    ∃ T ∈ K.faces, T.card = 4 ∧ p ∉ T ∧
      let C := convexHull ℝ (T : Set E) ∩ ℓ ⁻¹' Icc a b
      Convex ℝ C ∧ IsPLBall 3 C ∧
        IsPLBall 2 (frontier (K.space ∩ ℓ ⁻¹' Icc a b) ∩ C) ∧
        frontier (K.space ∩ ℓ ⁻¹' Icc a b) ∩ C ⊆ frontier C := by
  classical
  obtain ⟨L, D, hLfin, hLspace, hdec, hD, hnot, hfree⟩ :=
    exists_free_heightSectionCell_outside_closedStar K hdim hreg ℓ.toLinearMap hinj hp ⟨g, hg⟩ hne
  let _ : Finite L.faces := hLfin.to_subtype
  obtain ⟨T, hT, hcard, hbelow, habove, hD_eq⟩ := mem_heightSectionCells_iff.mp hD
  have hpnot : p ∉ T := by
    intro hpT
    apply hnot
    rw [hD_eq]
    intro x hx
    exact mem_iUnion₂.mpr ⟨T, ⟨hT, subset_convexHull ℝ _ hpT⟩, hx.1⟩
  have hvertices : ∀ v ∈ T, ℓ v < a ∨ b < ℓ v := by
    intro v hv
    exact hgap v (K.down_closed hT (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty
        v))
      (fun hvp => hpnot (hvp ▸ hv))
  have hlow : ∃ v ∈ T, ℓ v ≤ a := by
    obtain ⟨v, hv, hvp⟩ := hbelow
    rcases hvertices v hv with hva | hbv
    · exact ⟨v, hv, hva.le⟩
    · exact (hbv.not_ge (hvp.le.trans hpheight.2)).elim
  have hhigh : ∃ v ∈ T, b ≤ ℓ v := by
    obtain ⟨v, hv, hpv⟩ := habove
    rcases hvertices v hv with hva | hbv
    · exact (hva.not_ge (hpheight.1.trans hpv.le)).elim
    · exact ⟨v, hv, hbv.le⟩
  let C := convexHull ℝ (T : Set E) ∩ ℓ ⁻¹' Icc a b
  have hCpoly : IsHPolytope C :=
    (isHPolytope_convexHull_of_affineIndependent T (K.indep hT)).inter_preimage
      isHPolytope_Icc ℓ.toLinearMap.toAffineMap
  have hC : IsPLBall 3 C := by
    have h := isPLBall_convexHull_inter_slab T (K.indep hT) (by simpa [hdim, C] using hcard)
      ℓ.toLinearMap.toAffineMap hab hlow hhigh
    convert h using 1
    · exact hdim.symm
    · ext x
      rfl
  have hKfront : frontier K.space = (boundaryComplex 3 K).space :=
    frontier_space_eq_boundaryComplex_space_of_finrank hdim K hK
  have hgL : IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) L.space := hLspace.symm ▸ hg
  have hLboundary : (boundaryComplex 2 L).space =
      (boundaryComplex 3 K).space ∩ {x | ℓ x = ℓ p} := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex L hgL,
      simplexBoundary_stdVertices_space, hgBd, hKfront]
  have hpatch := isPLBall_slab_patch_of_isFreeDiskCell K (boundaryComplex 3 K)
    (boundaryComplex_faces_subset 3 K) hT ℓ.toLinearMap hab hpheight hvertices hdec (by
      rw [hLboundary]
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq]
      tauto)
    (hD_eq ▸ hD) (hD_eq ▸ hfree)
  have hslabBoundary := Topology.frontier_inter_preimage_Icc_of_ne_zero
    (isPolyhedron_space K).isClosed ℓ hℓ hab.le
  have hpatch' : IsPLBall 2 (frontier (K.space ∩ ℓ ⁻¹' Icc a b) ∩ C) := by
    rw [hslabBoundary, hKfront, inter_comm]
    exact hpatch
  refine ⟨T, hT, hcard, hpnot, hCpoly.convex, hC, hpatch', ?_⟩
  rintro x ⟨hx, hxC⟩
  refine ⟨subset_closure hxC, ?_⟩
  intro hint
  exact hx.2 (interior_mono (inter_subset_inter_left _ (K.convexHull_subset_space hT)) hint)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/HeightFreeSlab.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/HeightSlabSurgery.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem isPLSphere_frontier_slab_of_heightIndex_eq_zero
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hS : IsPLSphere 2 (frontier K.space)) (hdim : Module.finrank ℝ E = 3)
    (hreg : closure (interior K.space) = K.space) (hconn : IsPreconnected (interior K.space))
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    (hzero : heightIndex (frontier K.space) ℓ = 0) {a b : ℝ} (hab : a < b)
    (hbelow : ∃ x ∈ frontier K.space, ℓ x < a) (habove : ∃ y ∈ frontier K.space, b < ℓ y) :
    IsPLSphere 2 (frontier (K.space ∩ ℓ ⁻¹' Icc a b)) := by
  classical
  let B := boundaryComplex 3 K
  let _ : Finite B.faces := (boundaryComplex_faces_finite 3 K).to_subtype
  have hfront : frontier K.space = B.space := frontier_space_eq_boundaryComplex_space_of_finrank
      hdim K hK
  have hB : IsPLSphere 2 B.space := hfront ▸ hS
  have hBinj : InjOn ℓ B.vertices := hinj.mono (fun _ hv => boundaryComplex_faces_subset 3 K hv)
  have hbelowB : ∃ x ∈ B.space, ℓ x < a := hfront ▸ hbelow
  have haboveB : ∃ x ∈ B.space, b < ℓ x := hfront ▸ habove
  have hfiber (r : ℝ) (hr : r ∈ Icc a b) :
      ∃ g : (Fin 3 → ℝ) → E, IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
        (K.space ∩ {x | ℓ x = r}) ∧ g '' stdSimplexBoundary 2 = B.space ∩ {x | ℓ x = r} := by
    exact exists_isPLHomeomorphOn_filling_fiber_of_heightIndex_eq_zero B K hB hdim hfront hreg hconn
      ℓ hℓ hBinj (hfront ▸ hzero) r
      (hbelowB.imp fun _ hx => ⟨hx.1, hx.2.trans_le hr.1⟩)
      (haboveB.imp fun _ hx => ⟨hx.1, hr.2.trans_lt hx.2⟩)
  obtain ⟨g₀, hg₀, hg₀Bd⟩ := hfiber a ⟨le_rfl, hab.le⟩
  obtain ⟨g₁, hg₁, hg₁Bd⟩ := hfiber b ⟨hab.le, le_rfl⟩
  have h := isPLSphere_slab_of_heightIndex_eq_zero B hB hdim ℓ hℓ hBinj (hfront ▸ hzero)
    hab hbelowB haboveB hg₀ hg₁ inter_subset_right inter_subset_right hg₀Bd hg₁Bd
  rw [Topology.frontier_inter_preimage_Icc_of_ne_zero (isPolyhedron_space K).isClosed ℓ hℓ hab.le,
      hfront]
  convert h using 1
  ext x
  simp only [mem_union, mem_inter_iff, mem_preimage, mem_Icc, mem_insert_iff, mem_singleton_iff,
      mem_ofPred_eq]
  tauto

theorem exists_isPLHomeomorphOn_delete_slab_cell (I : SchoenfliesInput)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hS : IsPLSphere 2 (frontier K.space))
    (hreg : closure (interior K.space) = K.space) (hconn : IsPreconnected (interior K.space))
    (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    (hzero : heightIndex (frontier K.space) ℓ = 0)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : {p} ∈ K.faces)
    {a b : ℝ} (hab : a < b) (hpheight : ℓ p ∈ Icc a b)
    (hgap : ∀ v ∈ K.vertices, v ≠ p → ℓ v < a ∨ b < ℓ v)
    (hbelow : ∃ x ∈ frontier K.space, ℓ x < a) (habove : ∃ y ∈ frontier K.space, b < ℓ y)
    (hne : closedStar K p ∩ {x | ℓ x = ℓ p} ≠ K.space ∩ {x | ℓ x = ℓ p})
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W) (hWconv : Convex ℝ W)
    (hSW : frontier (K.space ∩ ℓ ⁻¹' Icc a b) ⊆ W) :
    ∃ T ∈ K.faces, T.card = 4 ∧ p ∉ T ∧
      let C := convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 3))) ∩ ℓ ⁻¹' Icc a b
      let S := frontier (K.space ∩ ℓ ⁻¹' Icc a b)
      ∃ H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
        IsPLHomeomorphOn H univ univ ∧ EqOn H id Wᶜ ∧ EqOn H id (closure (S \ C)) ∧
        H '' S = closure (S \ C) ∪ closure (frontier C \ S) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  obtain ⟨_, _, _, _, g, hg, hgBd⟩ := exists_isPLDiskDecomposition_fiber_of_heightIndex_eq_zero
    K hK hS hdim hreg hconn ℓ hℓ hinj hzero (ℓ p)
    (hbelow.imp fun _ hx => ⟨hx.1, hx.2.trans_le hpheight.1⟩)
    (habove.imp fun _ hx => ⟨hx.1, hpheight.2.trans_lt hx.2⟩)
  obtain ⟨T, hT, hcard, hpnot, hconv, hC, hpatch, hpatchBd⟩ :=
    exists_convex_slab_cell_of_ne_closedStar K hK hdim hreg ℓ hℓ hinj hp hab hpheight hgap hg hgBd
        hne
  have hSlab := isPLSphere_frontier_slab_of_heightIndex_eq_zero K hK hS hdim hreg hconn
    ℓ hℓ hinj hzero hab hbelow habove
  have hKW : K.space ∩ ℓ ⁻¹' Icc a b ⊆ W :=
    Topology.subset_of_isCompact_of_frontier_subset_open_convex
      ((isPolyhedron_space K).isCompact.inter_right (isClosed_Icc.preimage ℓ.continuous))
      hW hWconv (hSlab.nonempty.mono hSW) hSW
  obtain ⟨H, hH, hfix, hfixS, himage⟩ := exists_isPLHomeomorphOn_sphere_surgery_of_convex I
    hSlab hC hconv hpatch hpatchBd hW
    ((inter_subset_inter_left _ (K.convexHull_subset_space hT)).trans hKW)
  exact ⟨T, hT, hcard, hpnot, H, hH, hfix, hfixS, himage⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/HeightSlabSurgery.lean ======
