-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/DiskCellDeletion.lean, DifferentialGeometry/Topology/PiecewiseLinear/RegionCellPush.lean, DifferentialGeometry/Topology/PiecewiseLinear/FaceInterior.lean, DifferentialGeometry/Topology/PiecewiseLinear/FaceProjection.lean, DifferentialGeometry/Topology/PiecewiseLinear/FiberBoundary.lean, DifferentialGeometry/Topology/PiecewiseLinear/SubcomplexSlab.lean, DifferentialGeometry/Topology/PiecewiseLinear/SlabCellDeletion.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.RelativeFreeDiskCell
import Submission.DG.Topology.PiecewiseLinear.BoundaryMonotonicity
import Submission.DG.Topology.PiecewiseLinear.BallDensity
import Submission.DG.Topology.PiecewiseLinear.SurfaceRegion
import Submission.DG.Topology.PiecewiseLinear.ManifoldComplement
import Submission.DG.Topology.PiecewiseLinear.BoundaryComplement
import Submission.DG.Topology.PiecewiseLinear.SphereCellPush
import Submission.DG.Topology.ConvexFrontier
import Submission.DG.Topology.PiecewiseLinear.HeightCellDeletion
import Submission.DG.Topology.PiecewiseLinear.HeightFiber
import Submission.DG.Topology.PiecewiseLinear.FiberInterior
import Submission.DG.Topology.PiecewiseLinear.FreeCellSlab
import Submission.DG.Topology.SlabBoundary
import Submission.DG.Topology.PiecewiseLinear.SlabFiberInterior

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DiskCellDeletion.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsPLDiskDecomposition.isFreeDiskCell_iff_isPLBall_inter_boundaryComplex
    {K : Geometry.SimplicialComplex ℝ E} {cells : Finset (Set E)}
    (h : IsPLDiskDecomposition K cells) {C : Set E} (hC : C ∈ cells) :
    IsFreeDiskCell K C ↔ IsPLBall 1 (C ∩ (boundaryComplex 2 K).space) := by
  let _ : Finite K.faces := h.finite_faces.to_subtype
  let _ : Finite (restrict K C).faces := (restrict_faces_finite K C).to_subtype
  have hA : IsPLBall 2 (restrict K C).space := (h.cell_space C hC).symm ▸ h.cell_isPLBall C hC
  have hsub := inter_boundaryComplex_space_subset K (restrict K C)
    h.isPLBall.isCombinatorialManifoldWithBoundary hA.isCombinatorialManifoldWithBoundary
    (restrict_faces_subset K C)
  rw [h.cell_space C hC] at hsub
  have heq : (boundaryComplex 2 (restrict K C)).space ∩ (boundaryComplex 2 K).space =
      C ∩ (boundaryComplex 2 K).space := by
    apply Subset.antisymm
    · exact inter_subset_inter_left _ ((boundaryComplex_space_subset 2 (restrict K C)).trans_eq
        (h.cell_space C hC))
    · exact fun _ hx => ⟨hsub hx, hx.2⟩
  exact congrArg (IsPLBall 1) heq |>.to_iff

theorem IsPLDiskDecomposition.closure_sdiff_cell_eq_biUnion_erase
    {K : Geometry.SimplicialComplex ℝ E} {cells : Finset (Set E)}
    (h : IsPLDiskDecomposition K cells) {C : Set E} (hC : C ∈ cells) :
    closure (K.space \ C) = ⋃ A ∈ cells.erase C, A := by
  classical
  have hclosed : IsClosed (⋃ A ∈ cells.erase C, A) := (cells.erase C).finite_toSet.isClosed_biUnion
    (fun A hA => (h.cell_isPLBall A (Finset.mem_of_mem_erase hA)).isPolyhedron.isClosed)
  apply Subset.antisymm
  · apply closure_minimal _ hclosed
    rintro x ⟨hxK, hxC⟩
    rw [h.space_eq] at hxK
    obtain ⟨A, hA, hxA⟩ := mem_iUnion₂.mp hxK
    exact mem_iUnion₂.mpr ⟨A, Finset.mem_erase.mpr ⟨fun hAC => hxC (hAC ▸ hxA), hA⟩, hxA⟩
  · refine iUnion₂_subset fun A hA => ?_
    have hAmem : A ∈ cells := Finset.mem_of_mem_erase hA
    have hne : A ≠ C := (Finset.mem_erase.mp hA).1
    have hdense : closure (A \ C) = A := by
      by_cases hmeet : (A ∩ C).Nonempty
      · have hdiff : A \ (A ∩ C) = A \ C := by
          ext x
          simp only [mem_sdiff, mem_inter_iff]
          tauto
        rcases h.inter_isPLBall A hAmem C hC hne hmeet with hI | hI
        · simpa only [hdiff] using (h.cell_isPLBall A hAmem).closure_sdiff_eq_of_isPLBall
            hI inter_subset_left (by decide)
        · simpa only [hdiff] using (h.cell_isPLBall A hAmem).closure_sdiff_eq_of_isPLBall
            hI inter_subset_left (by decide)
      · have hdiff : A \ C = A := by
          ext x
          exact ⟨fun hx => hx.1, fun hx => ⟨hx, fun hxC => hmeet ⟨x, hx, hxC⟩⟩⟩
        rw [hdiff, (h.cell_isPLBall A hAmem).isPolyhedron.isClosed.closure_eq]
    exact hdense.symm.subset.trans (closure_mono (sdiff_subset_sdiff_left (h.cell_subset hAmem)))

open Classical in
theorem IsPLDiskDecomposition.erase_of_isFreeDiskCell
    {K : Geometry.SimplicialComplex ℝ E} {cells : Finset (Set E)}
    (h : IsPLDiskDecomposition K cells) {C : Set E} (hC : C ∈ cells) (hfree : IsFreeDiskCell K C) :
    IsPLDiskDecomposition (restrict K (closure (K.space \ C))) (cells.erase C) := by
  let _ : Finite K.faces := h.finite_faces.to_subtype
  have hball := isPLBall_closure_sdiff_of_inter_boundaryComplex K h.isPLBall (h.cell_isPLBall C hC)
    (h.cell_subset hC) ((h.isFreeDiskCell_iff_isPLBall_inter_boundaryComplex hC).mp hfree)
  exact h.restrict_cells (Finset.erase_subset C cells) (h.closure_sdiff_cell_eq_biUnion_erase hC)
      hball

omit [FiniteDimensional ℝ E] in
open Classical in
def IsFreeDiskCellDeletion (D : Set E)
    (P Q : Geometry.SimplicialComplex ℝ E × Finset (Set E)) : Prop :=
  IsPLDiskDecomposition P.1 P.2 ∧ ∃ C ∈ P.2, ¬C ⊆ D ∧ IsFreeDiskCell P.1 C ∧
    Q.1 = restrict P.1 (closure (P.1.space \ C)) ∧ Q.2 = P.2.erase C

theorem IsPLDiskDecomposition.exists_free_disk_cell_deletion_sequence
    {K : Geometry.SimplicialComplex ℝ E} {cells subcells : Finset (Set E)}
    (h : IsPLDiskDecomposition K cells) (hsub : subcells ⊆ cells)
    {D : Set E} (hD : IsPLBall 2 D) (hcover : D = ⋃ C ∈ subcells, C) :
    ∃ (L : Geometry.SimplicialComplex ℝ E) (cs : Finset (Set E)),
      IsPLDiskDecomposition L cs ∧ L.space = D ∧ subcells ⊆ cs ∧ cs ⊆ cells ∧
        Relation.ReflTransGen (IsFreeDiskCellDeletion D) (K, cells) (L, cs) := by
  classical
  induction cells using Finset.strongInductionOn generalizing K with
  | _ cells ih =>
    by_cases heq : D = K.space
    · exact ⟨K, cells, h, heq.symm, hsub, Subset.rfl, Relation.ReflTransGen.refl⟩
    obtain ⟨C, hC, hnot, hfree⟩ := h.exists_free_disk_cell_not_subset hsub hD hcover heq
    have hCnot : C ∉ subcells := by
      intro hCs
      apply hnot
      rw [hcover]
      exact subset_iUnion_of_subset C (subset_iUnion_of_subset hCs Subset.rfl)
    have hsub' : subcells ⊆ cells.erase C := by
      intro A hA
      exact Finset.mem_erase.mpr ⟨fun hAC => hCnot (hAC ▸ hA), hsub hA⟩
    let R := restrict K (closure (K.space \ C))
    have hR : IsPLDiskDecomposition R (cells.erase C) := h.erase_of_isFreeDiskCell hC hfree
    obtain ⟨L, cs, hL, hLD, hsubcs, hcs, hsequence⟩ :=
      ih (cells.erase C) (Finset.erase_ssubset hC) hR hsub'
    refine ⟨L, cs, hL, hLD, hsubcs, hcs.trans (Finset.erase_subset C cells), ?_⟩
    have hstep : IsFreeDiskCellDeletion D (K, cells) (R, cells.erase C) :=
      ⟨h, C, hC, hnot, hfree, rfl, rfl⟩
    exact (Relation.ReflTransGen.single hstep).trans hsequence

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DiskCellDeletion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/RegionCellPush.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem frontier_closure_sdiff_eq_of_isPLSphere_frontier
    {P C : Set (EuclideanSpace ℝ (Fin 3))} (hP : IsPolyhedron P)
    (hreg : closure (interior P) = P) (hS : IsPLSphere 2 (frontier P))
    (hC : IsPLBall 3 C) (hCP : C ⊆ P) (hpatch : IsPLBall 2 (frontier P ∩ C)) :
    frontier (closure (P \ C)) = closure (frontier P \ C) ∪ closure (frontier C \ frontier P) := by
  classical
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  obtain ⟨K, hKfin, hKspace⟩ := hP.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsCombinatorialManifoldWithBoundary 3 K :=
    isCombinatorialManifoldWithBoundary_of_isPLSphere_frontier K (by simp)
    (by rwa [hKspace]) (by rwa [hKspace])
  have hKfront : frontier K.space = (boundaryComplex 3 K).space :=
    frontier_space_eq_boundaryComplex_space_of_finrank (by simp) K hK
  have hCK : C ⊆ K.space := hCP.trans hKspace.symm.subset
  have hpatchK : IsPLBall 2 (C ∩ (boundaryComplex 3 K).space) := by
    rw [← hKfront, hKspace, inter_comm]
    exact hpatch
  obtain ⟨R, hRfin, hR, hRspace⟩ := hK.exists_isCombinatorialManifoldWithBoundary_closure_sdiff hC
      hCK hpatchK
  let _ : Finite R.faces := hRfin.to_subtype
  obtain ⟨A, hAfin, hAspace⟩ := hC.isPolyhedron.exists_simplicialComplex
  let _ : Finite A.faces := hAfin.to_subtype
  have hA : IsPLBall 3 A.space := hAspace.symm ▸ hC
  have hAfront : frontier A.space = (boundaryComplex 3 A).space :=
    frontier_space_eq_boundaryComplex_space_of_finrank (by simp) A
        hA.isCombinatorialManifoldWithBoundary
  have hRfront : frontier R.space = (boundaryComplex 3 R).space :=
    frontier_space_eq_boundaryComplex_space_of_finrank (by simp) R hR
  have hformula := boundaryComplex_space_of_closure_sdiff K A R hK
    hA.isCombinatorialManifoldWithBoundary (hAspace.subset.trans hCK) hR (by rwa [hAspace])
  rw [← hRfront, ← hKfront, ← hAfront, hRspace, hKspace, hAspace] at hformula
  exact hformula

theorem exists_isPLHomeomorphOn_frontier_closure_sdiff_of_convex (I : SchoenfliesInput)
    {P C W : Set (EuclideanSpace ℝ (Fin 3))} (hP : IsPolyhedron P)
    (hreg : closure (interior P) = P) (hS : IsPLSphere 2 (frontier P))
    (hC : IsPLBall 3 C) (hconv : Convex ℝ C) (hCP : C ⊆ P)
    (hpatch : IsPLBall 2 (frontier P ∩ C))
    (hW : IsOpen W) (hWconv : Convex ℝ W) (hSW : frontier P ⊆ W) :
    ∃ H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn H univ univ ∧ EqOn H id Wᶜ ∧ EqOn H id (closure (frontier P \ C)) ∧
      H '' frontier P = frontier (closure (P \ C)) := by
  have hPW : P ⊆ W := Topology.subset_of_isCompact_of_frontier_subset_open_convex
    hP.isCompact hW hWconv (hS.nonempty.mono hSW) hSW
  have hpatchBd : frontier P ∩ C ⊆ frontier C := by
    rintro x ⟨hxP, hxC⟩
    exact ⟨subset_closure hxC, fun hint => hxP.2 (interior_mono hCP hint)⟩
  obtain ⟨H, hH, hfix, hfixS, himage⟩ := exists_isPLHomeomorphOn_sphere_surgery_of_convex
    I hS hC hconv hpatch hpatchBd hW (hCP.trans hPW)
  rw [← frontier_closure_sdiff_eq_of_isPLSphere_frontier hP hreg hS hC hCP hpatch] at himage
  exact ⟨H, hH, hfix, hfixS, himage⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/RegionCellPush.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/FaceInterior.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem IsHPolytope.eventually_mem_iff_add_of_openSimplex
    {P : Set E} (hP : IsHPolytope P) {s : Finset E} {x y : E}
    (hx : x ∈ openSimplex s) (hy : y ∈ openSimplex s) (hsP : convexHull ℝ (s : Set E) ⊆ P) :
    ∀ᶠ z in 𝓝 x, z ∈ P ↔ z + (y - x) ∈ P := by
  obtain ⟨_, ι, hι, l, c, hP_eq⟩ := hP
  let _ : Finite ι := hι
  have hbound {z : E} (hz : z ∈ convexHull ℝ (s : Set E)) : ∀ i, l i z ≤ c i := by
    have h := hsP hz
    rwa [hP_eq] at h
  have hsbound (i : ι) (w : E) (hw : w ∈ s) : l i w ≤ c i := hbound (subset_convexHull ℝ _ hw) i
  have hineq : ∀ i : ι, ∀ᶠ z in 𝓝 x, l i z ≤ c i ↔ l i (z + (y - x)) ≤ c i := by
    intro i
    have hxiff := affineMap_eq_iff_of_mem_openSimplex_of_le (l i).toAffineMap hx (hsbound i)
    have hyiff := affineMap_eq_iff_of_mem_openSimplex_of_le (l i).toAffineMap hy (hsbound i)
    change (l i x = c i ↔ ∀ w ∈ s, l i w = c i) at hxiff
    change (l i y = c i ↔ ∀ w ∈ s, l i w = c i) at hyiff
    by_cases hactive : l i x = c i
    · have hactive' : l i y = c i := hyiff.mpr (hxiff.mp hactive)
      exact Filter.Eventually.of_forall fun z => by rw [map_add, map_sub, hactive, hactive',
          sub_self, add_zero]
    · have hxlt : l i x < c i := lt_of_le_of_ne (hbound (openSimplex_subset_convexHull s hx) i)
        hactive
      have hylt : l i y < c i := lt_of_le_of_ne (hbound (openSimplex_subset_convexHull s hy) i)
        (fun h => hactive (hxiff.mpr (hyiff.mp h)))
      have hnear : ∀ᶠ z in 𝓝 x, l i z < c i :=
        (isOpen_lt (l i).continuous_of_finiteDimensional continuous_const).mem_nhds hxlt
      have hnear' : ∀ᶠ z in 𝓝 x, l i (z + (y - x)) < c i :=
        (isOpen_lt ((l i).continuous_of_finiteDimensional.comp (continuous_id.add continuous_const))
          continuous_const).mem_nhds (by
            change l i (x + (y - x)) < c i
            simpa only [show x + (y - x) = y by abel] using hylt)
      filter_upwards [hnear, hnear'] with z hz hz'
      exact iff_of_true hz.le hz'.le
  filter_upwards [Filter.eventually_all.mpr hineq] with z hz
  rw [hP_eq]
  exact forall_congr' hz

theorem eventually_mem_space_iff_add_of_mem_openSimplex
    (K A : Geometry.SimplicialComplex ℝ E) [Finite A.faces] (hAK : A.faces ⊆ K.faces)
    {s : Finset E} (hs : s ∈ K.faces) {x y : E} (hx : x ∈ openSimplex s) (hy : y ∈ openSimplex s) :
    ∀ᶠ z in 𝓝 x, z ∈ A.space ↔ z + (y - x) ∈ A.space := by
  have hface : ∀ t : A.faces, ∀ᶠ z in 𝓝 x,
      z ∈ convexHull ℝ (t.val : Set E) ↔ z + (y - x) ∈ convexHull ℝ (t.val : Set E) := by
    intro t
    have hT := isHPolytope_convexHull_of_affineIndependent t.val (A.indep t.property)
    by_cases hxt : x ∈ convexHull ℝ (t.val : Set E)
    · have hst := face_subset_of_mem_openSimplex_of_mem_convexHull K hs (hAK t.property) hx hxt
      exact hT.eventually_mem_iff_add_of_openSimplex hx hy (convexHull_mono (Finset.coe_subset.mpr
          hst))
    · have hyt : y ∉ convexHull ℝ (t.val : Set E) := by
        intro hyt
        have hst := face_subset_of_mem_openSimplex_of_mem_convexHull K hs (hAK t.property) hy hyt
        exact hxt (convexHull_mono (Finset.coe_subset.mpr hst) (openSimplex_subset_convexHull s hx))
      have hnear : ∀ᶠ z in 𝓝 x, z ∉ convexHull ℝ (t.val : Set E) :=
          hT.isClosed.isOpen_compl.mem_nhds hxt
      have hnear' : ∀ᶠ z in 𝓝 x, z + (y - x) ∉ convexHull ℝ (t.val : Set E) :=
        (hT.isClosed.isOpen_compl.preimage (continuous_id.add continuous_const)).mem_nhds
          (by
            change x + (y - x) ∉ convexHull ℝ (t.val : Set E)
            simpa only [show x + (y - x) = y by abel] using hyt)
      filter_upwards [hnear, hnear'] with z hz hz'
      exact iff_of_false hz hz'
  filter_upwards [Filter.eventually_all.mpr hface] with z hz
  constructor
  · intro hzA
    obtain ⟨t, ht, hzt⟩ := A.mem_space_iff.mp hzA
    exact A.convexHull_subset_space ht ((hz ⟨t, ht⟩).mp hzt)
  · intro hzA
    obtain ⟨t, ht, hzt⟩ := A.mem_space_iff.mp hzA
    exact A.convexHull_subset_space ht ((hz ⟨t, ht⟩).mpr hzt)

theorem mem_interior_space_iff_of_mem_openSimplex
    (K A : Geometry.SimplicialComplex ℝ E) [Finite A.faces] (hAK : A.faces ⊆ K.faces)
    {s : Finset E} (hs : s ∈ K.faces) {x y : E} (hx : x ∈ openSimplex s) (hy : y ∈ openSimplex s) :
    x ∈ interior A.space ↔ y ∈ interior A.space := by
  have hstep {p q : E} (hp : p ∈ openSimplex s) (hq : q ∈ openSimplex s)
      (hpint : p ∈ interior A.space) : q ∈ interior A.space := by
    have ht : Filter.Tendsto (fun z => z + (p - q)) (𝓝 q) (𝓝 p) := by
      simpa only [ContinuousAt, show q + (p - q) = p by abel] using
        (show ContinuousAt (fun z : E => z + (p - q)) q from continuousAt_id.add continuousAt_const)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [eventually_mem_space_iff_add_of_mem_openSimplex K A hAK hs hq hp,
      ht (mem_interior_iff_mem_nhds.mp hpint)] with z hz hz'
    exact hz.mpr hz'
  exact ⟨hstep hx hy, hstep hy hx⟩

theorem mem_frontier_space_iff_of_mem_openSimplex
    (K A : Geometry.SimplicialComplex ℝ E) [Finite A.faces] (hAK : A.faces ⊆ K.faces)
    {s : Finset E} (hs : s ∈ K.faces) {x y : E} (hx : x ∈ openSimplex s) (hy : y ∈ openSimplex s) :
    x ∈ frontier A.space ↔ y ∈ frontier A.space := by
  have hmem : x ∈ A.space ↔ y ∈ A.space := by
    have h := mem_of_mem_nhds (eventually_mem_space_iff_add_of_mem_openSimplex K A hAK hs hx hy)
    change (x ∈ A.space ↔ x + (y - x) ∈ A.space) at h
    simpa only [show x + (y - x) = y by abel] using h
  simp only [(isPolyhedron_space A).isClosed.frontier_eq, mem_sdiff]
  exact and_congr hmem (mem_interior_space_iff_of_mem_openSimplex K A hAK hs hx hy).not

theorem restrict_space_frontier_of_faces_subset
    (K A : Geometry.SimplicialComplex ℝ E) [Finite A.faces] (hAK : A.faces ⊆ K.faces) :
    (restrict K (frontier A.space)).space = frontier A.space := by
  apply Subset.antisymm (restrict_space_subset K _) _
  intro x hx
  have hxA := (isPolyhedron_space A).isClosed.frontier_subset hx
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openSimplex K (space_mono_of_faces_subset hAK hxA)
  have hface : convexHull ℝ (s : Set E) ⊆ frontier A.space :=
    (convexHull_subset_closure_openSimplex (K.nonempty_of_mem_faces hs)).trans
      (closure_minimal (fun y hy => (mem_frontier_space_iff_of_mem_openSimplex K A hAK hs hxs hy).mp
          hx) isClosed_frontier)
  exact (restrict K _).convexHull_subset_space ⟨hs, hface⟩ (openSimplex_subset_convexHull s hxs)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/FaceInterior.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/FaceProjection.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem IsHPolytope.eventually_mem_iff_sub_smul_of_openSimplex
    {P : Set E} (hP : IsHPolytope P) {s : Finset E} {x : E} (hx : x ∈ openSimplex s)
    (hsP : convexHull ℝ (s : Set E) ⊆ P) {u v : E} (hu : u ∈ s) (hv : v ∈ s)
    {f : E → ℝ} (hf : ContinuousAt f x) (hfx : f x = 0) :
    ∀ᶠ y in 𝓝 x, y ∈ P ↔ y - f y • (v - u) ∈ P := by
  obtain ⟨_, ι, hι, l, c, hP_eq⟩ := hP
  let _ : Finite ι := hι
  have hxP : ∀ i, l i x ≤ c i := by
    have h := hsP (openSimplex_subset_convexHull s hx)
    rwa [hP_eq] at h
  have hsbound (i : ι) (w : E) (hw : w ∈ s) : l i w ≤ c i :=
    (hP_eq ▸ hsP (subset_convexHull ℝ _ hw)) i
  have hproj : ContinuousAt (fun y => y - f y • (v - u)) x := continuousAt_id.sub (hf.smul
      continuousAt_const)
  have hprojx : x - f x • (v - u) = x := by rw [hfx, zero_smul, sub_zero]
  have hineq : ∀ i : ι, ∀ᶠ y in 𝓝 x, l i y ≤ c i ↔ l i (y - f y • (v - u)) ≤ c i := by
    intro i
    by_cases hactive : l i x = c i
    · have hvertices := (affineMap_eq_iff_of_mem_openSimplex_of_le (l i).toAffineMap hx (hsbound
        i)).mp hactive
      change ∀ w ∈ s, l i w = c i at hvertices
      have hdir : l i (v - u) = 0 := by rw [map_sub, hvertices v hv, hvertices u hu, sub_self]
      exact Filter.Eventually.of_forall fun y => by rw [map_sub, map_smul, hdir, smul_zero,
          sub_zero]
    · have hstrict : l i x < c i := lt_of_le_of_ne (hxP i) hactive
      have hnear : ∀ᶠ y in 𝓝 x, l i y < c i :=
        (isOpen_lt (l i).continuous_of_finiteDimensional continuous_const).mem_nhds hstrict
      have hnear' : ∀ᶠ y in 𝓝 x, l i (y - f y • (v - u)) < c i :=
        (by simpa only [ContinuousAt, hprojx] using hproj : Filter.Tendsto (fun y => y - f y • (v -
            u)) (𝓝 x) (𝓝 x)).eventually hnear
      filter_upwards [hnear, hnear'] with y hy hy'
      exact iff_of_true hy.le hy'.le
  filter_upwards [Filter.eventually_all.mpr hineq] with y hy
  rw [hP_eq]
  exact forall_congr' hy

theorem eventually_mem_space_iff_sub_smul_of_mem_openSimplex
    (K L : Geometry.SimplicialComplex ℝ E) [Finite L.faces] (hLK : L.faces ⊆ K.faces)
    {s : Finset E} (hs : s ∈ K.faces) {x : E} (hx : x ∈ openSimplex s)
    {u v : E} (hu : u ∈ s) (hv : v ∈ s)
    {f : E → ℝ} (hf : ContinuousAt f x) (hfx : f x = 0) :
    ∀ᶠ y in 𝓝 x, y ∈ L.space ↔ y - f y • (v - u) ∈ L.space := by
  have hproj : ContinuousAt (fun y => y - f y • (v - u)) x := continuousAt_id.sub (hf.smul
      continuousAt_const)
  have hprojx : x - f x • (v - u) = x := by rw [hfx, zero_smul, sub_zero]
  have hface : ∀ t : L.faces, ∀ᶠ y in 𝓝 x,
      y ∈ convexHull ℝ (t.val : Set E) ↔ y - f y • (v - u) ∈ convexHull ℝ (t.val : Set E) := by
    intro t
    have hT := isHPolytope_convexHull_of_affineIndependent t.val (L.indep t.property)
    by_cases hxt : x ∈ convexHull ℝ (t.val : Set E)
    · have hst := face_subset_of_mem_openSimplex_of_mem_convexHull K hs (hLK t.property) hx hxt
      exact hT.eventually_mem_iff_sub_smul_of_openSimplex hx (convexHull_mono (Finset.coe_subset.mpr
          hst)) hu hv hf hfx
    · have hnear : ∀ᶠ y in 𝓝 x, y ∉ convexHull ℝ (t.val : Set E) :=
        hT.isClosed.isOpen_compl.mem_nhds hxt
      have hnear' : ∀ᶠ y in 𝓝 x, y - f y • (v - u) ∉ convexHull ℝ (t.val : Set E) :=
        (by simpa only [ContinuousAt, hprojx] using hproj : Filter.Tendsto (fun y => y - f y • (v -
            u)) (𝓝 x) (𝓝 x)).eventually hnear
      filter_upwards [hnear, hnear'] with y hy hy'
      exact iff_of_false hy hy'
  filter_upwards [Filter.eventually_all.mpr hface] with y hy
  constructor
  · intro hyL
    obtain ⟨t, ht, hyt⟩ := L.mem_space_iff.mp hyL
    exact L.convexHull_subset_space ht ((hy ⟨t, ht⟩).mp hyt)
  · intro hyL
    obtain ⟨t, ht, hyt⟩ := L.mem_space_iff.mp hyL
    exact L.convexHull_subset_space ht ((hy ⟨t, ht⟩).mpr hyt)

theorem mem_interior_space_iff_mem_nhdsWithin_fiber
    (K L : Geometry.SimplicialComplex ℝ E) [Finite L.faces] (hLK : L.faces ⊆ K.faces)
    {s : Finset E} (hs : s ∈ K.faces) {x : E} (hx : x ∈ openSimplex s)
    {u v : E} (hu : u ∈ s) (hv : v ∈ s) (ℓ : E →ₗ[ℝ] ℝ) (hℓuv : ℓ v ≠ ℓ u) :
    x ∈ interior L.space ↔ (L.space ∩ {y | ℓ y = ℓ x}) ∈ 𝓝[{y | ℓ y = ℓ x}] x := by
  let f : E → ℝ := fun y => (ℓ y - ℓ x) / (ℓ v - ℓ u)
  have hf : ContinuousAt f x := (ℓ.continuous_of_finiteDimensional.continuousAt.sub
      continuousAt_const).div_const _
  have hfx : f x = 0 := by simp only [f, sub_self, zero_div]
  have hprojection := eventually_mem_space_iff_sub_smul_of_mem_openSimplex K L hLK hs hx hu hv hf
      hfx
  have hheight (y : E) : ℓ (y - f y • (v - u)) = ℓ x := by
    rw [map_sub, map_smul, map_sub, smul_eq_mul]
    change ℓ y - ((ℓ y - ℓ x) / (ℓ v - ℓ u)) * (ℓ v - ℓ u) = ℓ x
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hℓuv), sub_sub_cancel]
  have hprojx : x - f x • (v - u) = x := by rw [hfx, zero_smul, sub_zero]
  have hprojcont : ContinuousAt (fun y => y - f y • (v - u)) x :=
    continuousAt_id.sub (hf.smul continuousAt_const)
  have hcont : Filter.Tendsto (fun y => y - f y • (v - u)) (𝓝 x) (𝓝 x) := by
    simpa only [ContinuousAt, hprojx] using hprojcont
  have hwithin : Filter.Tendsto (fun y => y - f y • (v - u)) (𝓝 x) (𝓝[{y | ℓ y = ℓ x}] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcont, Filter.Eventually.of_forall hheight⟩
  constructor
  · intro hint
    exact Filter.inter_mem (nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp hint))
        self_mem_nhdsWithin
  · intro hsection
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hprojection, hwithin hsection] with y hy hy'
    exact hy.mpr hy'.1

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/FaceProjection.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/FiberBoundary.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLHomeomorphOn.mem_nhdsWithin_fiber_iff_notMem_image_boundary {n : ℕ}
    (hdimE : Module.finrank ℝ E = n + 2) (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    {D : Set E} {g : (Fin (n + 2) → ℝ) → E} (hg : IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) D)
    {r : ℝ} (hDr : D ⊆ {x | ℓ x = r}) {q : E} (hq : q ∈ D) :
    D ∈ 𝓝[{x | ℓ x = r}] q ↔ q ∉ g '' stdSimplexBoundary (n + 1) := by
  refine ⟨?_, hg.mem_nhdsWithin_fiber_of_notMem_image_boundary hdimE ℓ hℓ hDr hq⟩
  intro hDnhds hqB
  have hD : IsPLBall (n + 1) D := ⟨g, hg⟩
  obtain ⟨e, π, hleft, hfixed, hheight⟩ := exists_affine_coordinates_of_linear_fiber
    (show Module.finrank ℝ E = (n + 1) + 1 by omega) ℓ hℓ r
  have hπinj : InjOn π D := by
    intro x hx y hy heq
    have h := congrArg e heq
    rwa [(hfixed x).mpr (hDr hx), (hfixed y).mpr (hDr hy)] at h
  have hπ : IsPLHomeomorphOn π D (π '' D) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hD.isPolyhedron
      ((isPiecewiseAffineOn_of_affine π.toAffineMap isOpen_univ).mono_of_isPolyhedron
          hD.isPolyhedron (subset_univ D))
      ⟨fun x hx => mem_image_of_mem π hx, hπinj, fun _ hy => hy⟩
  have hecont : Filter.Tendsto e (𝓝 (π q)) (𝓝 q) := by
    simpa only [ContinuousAt, (hfixed q).mpr (hDr hq)] using
      (show ContinuousAt e (π q) from e.continuous_of_finiteDimensional.continuousAt)
  have hewithin : Filter.Tendsto e (𝓝 (π q)) (𝓝[{x | ℓ x = r}] q) :=
    tendsto_nhdsWithin_iff.mpr ⟨hecont, Filter.Eventually.of_forall hheight⟩
  have hπqint : π q ∈ interior (π '' D) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hewithin hDnhds] with y hy
    exact ⟨e y, hy, hleft y⟩
  have hπqBd : π q ∈ frontier (π '' D) := by
    rw [← (hg.trans hπ).image_stdSimplexBoundary]
    obtain ⟨z, hz, rfl⟩ := hqB
    exact ⟨z, hz, rfl⟩
  exact hπqBd.2 hπqint

open Classical in
theorem mem_frontier_space_iff_mem_boundaryComplex_fiber {n : ℕ}
    (K A L : Geometry.SimplicialComplex ℝ E) [Finite A.faces] [Finite L.faces]
    (hAK : A.faces ⊆ K.faces) (hdim : Module.finrank ℝ E = n + 2)
    (hL : IsPLBall (n + 1) L.space) {s : Finset E} (hs : s ∈ K.faces)
    {x : E} (hx : x ∈ openSimplex s) (hxA : x ∈ A.space)
    {u v : E} (hu : u ∈ s) (hv : v ∈ s) (ℓ : E →ₗ[ℝ] ℝ) (hℓuv : ℓ v ≠ ℓ u)
    (hLspace : L.space = A.space ∩ {y | ℓ y = ℓ x}) :
    x ∈ frontier A.space ↔ x ∈ (boundaryComplex (n + 1) L).space := by
  have hℓ : ℓ ≠ 0 := by
    intro h
    apply hℓuv
    simp only [h, LinearMap.zero_apply]
  obtain ⟨g, hg⟩ := hL
  have hBd : (boundaryComplex (n + 1) L).space = g '' stdSimplexBoundary (n + 1) := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex L hg,
        simplexBoundary_stdVertices_space]
  have hxL : x ∈ L.space := hLspace.symm ▸ ⟨hxA, rfl⟩
  have hLH : L.space ⊆ {y | ℓ y = ℓ x} := by rw [hLspace]; exact inter_subset_right
  have hrelative := hg.mem_nhdsWithin_fiber_iff_notMem_image_boundary hdim ℓ hℓ hLH hxL
  have hinterior := mem_interior_space_iff_mem_nhdsWithin_fiber K A hAK hs hx hu hv ℓ hℓuv
  rw [← hLspace] at hinterior
  have hiff := hinterior.trans hrelative
  constructor
  · intro hfront
    by_contra hnot
    exact hfront.2 (hiff.mpr (by rwa [← hBd]))
  · intro hboundary
    exact ⟨subset_closure hxA, fun hint => hiff.mp hint (hBd ▸ hboundary)⟩

open Classical in
theorem mem_frontier_space_iff_mem_boundaryComplex_fiber_of_injOn {n : ℕ}
    (K A L : Geometry.SimplicialComplex ℝ E) [Finite A.faces] [Finite L.faces]
    (hAK : A.faces ⊆ K.faces) (hdim : Module.finrank ℝ E = n + 2)
    (hL : IsPLBall (n + 1) L.space) (ℓ : E →ₗ[ℝ] ℝ) (hinj : InjOn ℓ K.vertices)
    {r : ℝ} (hLspace : L.space = A.space ∩ {y | ℓ y = r})
    {x : E} (hxA : x ∈ A.space) (hxr : ℓ x = r) (hxnot : x ∉ K.vertices) :
    x ∈ frontier A.space ↔ x ∈ (boundaryComplex (n + 1) L).space := by
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openSimplex K (space_mono_of_faces_subset hAK hxA)
  have hcard : 1 < s.card := by
    by_contra hsmall
    have hpos := Finset.card_pos.mpr (K.nonempty_of_mem_faces hs)
    have hone : s.card = 1 := by omega
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hone
    have hxu : x = u := eq_of_mem_openSimplex_singleton hxs
    exact hxnot (hxu.symm ▸ hs)
  obtain ⟨u, v, hu, hv, huv⟩ := Finset.one_lt_card_iff.mp hcard
  have hvert (w : E) (hw : w ∈ s) : w ∈ K.vertices :=
    K.down_closed hs (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w)
  have hheight : ℓ v ≠ ℓ u := fun heq => huv (hinj (hvert v hv) (hvert u hu) heq).symm
  exact mem_frontier_space_iff_mem_boundaryComplex_fiber K A L hAK hdim hL hs hxs hxA hu hv ℓ
      hheight
    (by simpa only [hxr] using hLspace)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/FiberBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SubcomplexSlab.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem isPLBall_frontier_slab_inter_cell_of_isFreeDiskCell
    (K A : Geometry.SimplicialComplex ℝ E) [Finite A.faces]
    (hAK : A.faces ⊆ K.faces) (hdim : Module.finrank ℝ E = 3)
    {T : Finset E} (hT : T ∈ A.faces) (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hinj : InjOn ℓ K.vertices) {a b r : ℝ} (hab : a < b) (hr : r ∈ Icc a b)
    (hvertices : ∀ v ∈ T, ℓ v < a ∨ b < ℓ v)
    {L : Geometry.SimplicialComplex ℝ E} {cells : Finset (Set E)}
    (hL : IsPLDiskDecomposition L cells) (hLspace : L.space = A.space ∩ {x | ℓ x = r})
    (hC : convexHull ℝ (T : Set E) ∩ {x | ℓ x = r} ∈ cells)
    (hfree : IsFreeDiskCell L (convexHull ℝ (T : Set E) ∩ {x | ℓ x = r})) :
    IsPLBall 2 (frontier (A.space ∩ ℓ ⁻¹' Icc a b) ∩
      (convexHull ℝ (T : Set E) ∩ ℓ ⁻¹' Icc a b)) := by
  classical
  let _ : Finite L.faces := hL.finite_faces.to_subtype
  let B := restrict K (frontier A.space)
  have hB : B.space = frontier A.space := restrict_space_frontier_of_faces_subset K A hAK
  have htrace : (convexHull ℝ (T : Set E) ∩ {x | ℓ x = r}) ∩ (boundaryComplex 2 L).space =
      (convexHull ℝ (T : Set E) ∩ {x | ℓ x = r}) ∩ B.space := by
    ext x
    by_cases hx : x ∈ convexHull ℝ (T : Set E) ∩ {x | ℓ x = r}
    · have hxnot : x ∉ K.vertices := by
        intro hxv
        have hxT := mem_of_mem_convexHull_of_singleton_mem K hxv (hAK hT) hx.1
        rcases hvertices x hxT with hxa | hbx
        · exact hxa.not_ge (hx.2.symm ▸ hr.1)
        · exact hbx.not_ge (hx.2.symm ▸ hr.2)
      have hiff := mem_frontier_space_iff_mem_boundaryComplex_fiber_of_injOn K A L hAK
        hdim hL.isPLBall ℓ.toLinearMap hinj hLspace (A.convexHull_subset_space hT hx.1) hx.2 hxnot
      simp only [mem_inter_iff, hx, true_and, hB]
      exact hiff.symm
    · simp only [mem_inter_iff, hx, false_and]
  have hpatch := isPLBall_slab_patch_of_isFreeDiskCell K B (restrict_faces_subset K _)
    (hAK hT) ℓ.toLinearMap hab hr hvertices hL htrace hC hfree
  rw [Topology.frontier_inter_preimage_Icc_of_ne_zero (isPolyhedron_space A).isClosed ℓ hℓ hab.le]
  convert hpatch using 1
  ext x
  have hmem (hx : x ∈ convexHull ℝ (T : Set E)) : x ∈ A.space ∧ x ∈ K.space :=
    ⟨A.convexHull_subset_space hT hx, K.convexHull_subset_space (hAK hT) hx⟩
  simp only [hB, mem_inter_iff, mem_union, mem_preimage, mem_Icc, mem_insert_iff,
    mem_singleton_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hside | hends, hx, habx⟩
    · exact ⟨⟨hx, habx⟩, Or.inl hside⟩
    · exact ⟨⟨hx, habx⟩, Or.inr ⟨(hmem hx).2, hends.2⟩⟩
  · rintro ⟨⟨hx, habx⟩, hside | hends⟩
    · exact ⟨Or.inl hside, hx, habx⟩
    · exact ⟨Or.inr ⟨(hmem hx).1, hends.2⟩, hx, habx⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SubcomplexSlab.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SlabCellDeletion.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem exists_isPLHomeomorphOn_slab_of_free_disk_cell_deletion (I : SchoenfliesInput)
    (K A : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite A.faces]
    (hAK : A.faces ⊆ K.faces) (hreg : closure (interior A.space) = A.space)
    (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    {p : EuclideanSpace ℝ (Fin 3)} {a b : ℝ} (hab : a < b) (hpheight : ℓ p ∈ Icc a b)
    (hgap : ∀ v ∈ K.vertices, v ≠ p → ℓ v < a ∨ b < ℓ v)
    {P Q : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)) × Finset (Set (EuclideanSpace ℝ
        (Fin 3)))}
    (hstep : IsFreeDiskCellDeletion (closedStar K p ∩ {x | ℓ x = ℓ p}) P Q)
    (hPspace : P.1.space = A.space ∩ {x | ℓ x = ℓ p})
    (hcells : P.2 ⊆ heightSectionCells 2 A ℓ.toLinearMap (ℓ p))
    (hS : IsPLSphere 2 (frontier (A.space ∩ ℓ ⁻¹' Icc a b)))
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W) (hWconv : Convex ℝ W)
    (hSW : frontier (A.space ∩ ℓ ⁻¹' Icc a b) ⊆ W) :
    ∃ B : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)), ∃ hBfin : B.faces.Finite,
      B.faces ⊆ A.faces ∧ closure (interior B.space) = B.space ∧
      (∀ s ∈ A.faces, p ∈ s → s ∈ B.faces) ∧
      Q.1.space = B.space ∩ {x | ℓ x = ℓ p} ∧ IsPLDiskDecomposition Q.1 Q.2 ∧
      Q.2 ⊆ @heightSectionCells _ _ _ 2 B hBfin.to_subtype ℓ.toLinearMap (ℓ p) ∧
      ∃ H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
        IsPLHomeomorphOn H univ univ ∧ EqOn H id Wᶜ ∧
        H '' frontier (A.space ∩ ℓ ⁻¹' Icc a b) = frontier (B.space ∩ ℓ ⁻¹' Icc a b) := by
  classical
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  obtain ⟨hdec, C, hC, hnot, hfree, hQcomplex, hQcells⟩ := hstep
  let _ : Finite P.1.faces := hdec.finite_faces.to_subtype
  obtain ⟨T, hT, hTcard, -, -, hCeq⟩ := mem_heightSectionCells_iff.mp (hcells hC)
  have hpnot : p ∉ T := by
    intro hpT
    apply hnot
    rw [hCeq]
    rintro x ⟨hxT, hxp⟩
    exact ⟨mem_iUnion₂.mpr ⟨T, ⟨hAK hT, subset_convexHull ℝ _ hpT⟩, hxT⟩, hxp⟩
  have hvertices : ∀ v ∈ T, ℓ v < a ∨ b < ℓ v := fun v hv =>
    hgap v (K.down_closed (hAK hT) (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty
        v))
      (fun h => hpnot (h ▸ hv))
  have havoidT : ∀ v ∈ T, ℓ v ≠ a ∧ ℓ v ≠ b := by
    intro v hv
    rcases hvertices v hv with hlow | hhigh
    · exact ⟨hlow.ne, (hlow.trans hab).ne⟩
    · exact ⟨(hab.trans hhigh).ne', hhigh.ne'⟩
  let B := subcomplexGeneratedBy A {s | ¬s ⊆ T}
  have hBfin : B.faces.Finite := subcomplexGeneratedBy_faces_finite A _
  let _ : Finite B.faces := hBfin.to_subtype
  have hBA : B.faces ⊆ A.faces := subcomplexGeneratedBy_faces_subset A _
  have hBspace : B.space = closure (A.space \ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 3)))) :=
    (closure_space_sdiff_convexHull_eq_subcomplexGeneratedBy A A Subset.rfl hT).symm
  have hBreg : closure (interior B.space) = B.space := by
    rw [hBspace]
    exact Topology.closure_interior_closure_sdiff hreg (T.finite_toSet.isCompact_convexHull
        ℝ).isClosed
  have hkeep : ∀ s ∈ A.faces, p ∈ s → s ∈ B.faces := by
    intro s hs hps
    exact ⟨s, ⟨hs, fun hst => hpnot (hst hps)⟩, Finset.Subset.rfl, A.nonempty_of_mem_faces hs⟩
  have hnew := hdec.erase_of_isFreeDiskCell hC hfree
  have hQdec : IsPLDiskDecomposition Q.1 Q.2 := by rwa [hQcomplex, hQcells]
  have hQspace : Q.1.space = closure (P.1.space \ C) := by
    rw [hQcomplex]
    exact hnew.space_eq.trans (hdec.closure_sdiff_cell_eq_biUnion_erase hC).symm
  have hfiber : Q.1.space = B.space ∩ {x | ℓ x = ℓ p} := by
    rw [hQspace, hPspace, hCeq]
    exact (fiber_subcomplexGeneratedBy_eq_closure_sdiff A (by simp) hreg hT hTcard ℓ.toLinearMap
      (hinj.mono (fun _ hv => hAK hv)) (fun v hv => by
        rcases hvertices v hv with hlow | hhigh
        · exact (hlow.trans_le hpheight.1).ne
        · exact (hpheight.2.trans_lt hhigh).ne')).symm
  have hQheight : Q.2 ⊆ heightSectionCells 2 B ℓ.toLinearMap (ℓ p) := by
    intro D hD
    rw [hQcells] at hD
    have hDmem := Finset.mem_erase.mp hD
    apply heightSectionCells_erase_subset_subcomplexGeneratedBy A hTcard ℓ.toLinearMap (ℓ p)
    rw [← hCeq]
    exact Finset.mem_erase.mpr ⟨hDmem.1, hcells hDmem.2⟩
  let Z := convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 3))) ∩ ℓ ⁻¹' Icc a b
  have hZpoly : IsHPolytope Z :=
    (isHPolytope_convexHull_of_affineIndependent T (A.indep hT)).inter_preimage isHPolytope_Icc
        ℓ.toLinearMap.toAffineMap
  have hZne : Z.Nonempty := by
    obtain ⟨x, hx⟩ := (hdec.cell_isPLBall C hC).nonempty
    rw [hCeq] at hx
    exact ⟨x, hx.1, by change a ≤ ℓ x ∧ ℓ x ≤ b; have hxp : ℓ x = ℓ p := hx.2; rw [hxp]; exact
        hpheight⟩
  have hZ : IsPLBall 3 Z := by
    have h := hZpoly.isPLBall (interior_convexHull_inter_slab_nonempty T (A.indep hT)
      (by simpa using hTcard) ℓ.toLinearMap.toAffineMap hab
      havoidT hZne)
    simpa using h
  have hpatch := isPLBall_frontier_slab_inter_cell_of_isFreeDiskCell K A hAK (by simp) hT ℓ hℓ hinj
      hab
    hpheight hvertices hdec hPspace (hCeq ▸ hC) (hCeq ▸ hfree)
  have hslabpoly : IsPolyhedron (A.space ∩ ℓ ⁻¹' Icc a b) :=
    (isPolyhedron_space A).inter_preimage isHPolytope_Icc.isPolyhedron ℓ.toLinearMap.toAffineMap
  have hD : IsPLBall 2 (A.space ∩ {x | ℓ.toLinearMap x = ℓ.toLinearMap p}) := hPspace ▸
      hdec.isPLBall
  have hslabreg := closure_interior_space_inter_slab_of_isPLBall_fiber A hreg ℓ.toLinearMap
    (hinj.mono (fun _ hv => hAK hv)) hab hpheight (fun v hv => hgap v (hAK hv)) hD
  obtain ⟨H, hH, hfix, -, himage⟩ := exists_isPLHomeomorphOn_frontier_closure_sdiff_of_convex I
    hslabpoly hslabreg hS hZ hZpoly.convex (inter_subset_inter_left _ (A.convexHull_subset_space
        hT))
    hpatch hW hWconv hSW
  have hBD : IsPLBall 2 (B.space ∩ {x | ℓ.toLinearMap x = ℓ.toLinearMap p}) := hfiber ▸
      hQdec.isPLBall
  have hBslabreg := closure_interior_space_inter_slab_of_isPLBall_fiber B hBreg ℓ.toLinearMap
    (hinj.mono (fun _ hv => hAK (hBA hv))) hab hpheight
    (fun v hv => hgap v (hAK (hBA hv))) hBD
  have hTball : IsPLBall 3 (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 3)))) :=
    isPLBall_convexHull_of_affineIndependent T (A.indep hT) hTcard
  have hslabeq : closure ((A.space ∩ ℓ ⁻¹' Icc a b) \ Z) = B.space ∩ ℓ ⁻¹' Icc a b := by
    rw [hBspace] at hBslabreg ⊢
    exact Topology.closure_inter_sdiff_eq_inter_closure_sdiff (isPolyhedron_space A).isClosed
      (isClosed_Icc.preimage ℓ.continuous) hTball.closure_interior hBslabreg
  rw [hslabeq] at himage
  exact ⟨B, hBfin, hBA, hBreg, hkeep, hfiber, hQdec, hQheight, H, hH, hfix, himage⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SlabCellDeletion.lean ======
