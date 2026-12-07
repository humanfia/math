-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/SphereNeighborhood.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/SphereCase.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Connected.ClosedCover
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.BoundaryGeneration
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.LemmaThree
import Submission.DG.Topology.PiecewiseLinear.ManifoldInteriorConnected
import Submission.DG.Topology.PiecewiseLinear.ManifoldNeighborhood
import Submission.DG.Topology.PiecewiseLinear.ManifoldRelativeTopology
import Submission.DG.Topology.PiecewiseLinear.BoundaryInwardPush
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.EmbeddedDisk
import Submission.DG.Topology.PiecewiseLinear.Orientation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/SphereNeighborhood.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_isPLBall_inter_eq_of_isPLSphere_subset_boundaryComplex
    {B J : Set E} (hB : IsPLSphere 2 B)
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hconn : IsPreconnected K.space)
    (hKB : K.space ⊆ B) (hJ : IsPLSphere 1 J)
    (hJboundary : J ⊆ (boundaryComplex 2 K).space) :
    ∃ (D : Set E) (q : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
      D ⊆ B ∧ q '' stdSimplexBoundary 2 = J ∧ D ∩ K.space = J := by
  have hJK : J ⊆ K.space := hJboundary.trans (boundaryComplex_space_subset 2 K)
  obtain ⟨D₀, D₁, q₀, q₁, hq₀, hq₁, hJ₀, hJ₁, hcover, hinter⟩ :=
    exists_isPLBall_pair_of_isPLSphere_two hB hJ (hJK.trans hKB)
  have hD₀ : IsPLBall 2 D₀ := ⟨q₀, hq₀⟩
  have hD₁ : IsPLBall 2 D₁ := ⟨q₁, hq₁⟩
  have hsplit : K.space \ (boundaryComplex 2 K).space ⊆ D₀ ∨
      K.space \ (boundaryComplex 2 K).space ⊆ D₁ := by
    by_cases hleft : K.space \ (boundaryComplex 2 K).space ⊆ D₀
    · exact Or.inl hleft
    by_cases hright : K.space \ (boundaryComplex 2 K).space ⊆ D₁
    · exact Or.inr hright
    obtain ⟨x, hx, hxD⟩ := Set.not_subset.mp hleft
    obtain ⟨y, hy, hyD⟩ := Set.not_subset.mp hright
    have hcover' : K.space \ (boundaryComplex 2 K).space ⊆ D₀ ∪ D₁ :=
      sdiff_subset.trans (hKB.trans hcover.symm.subset)
    obtain ⟨z, hz, hzD₀, hzD₁⟩ := isPreconnected_closed_iff.mp
      (hK.isPreconnected_sdiff_boundaryComplex_space hconn) D₀ D₁
      hD₀.isPolyhedron.isClosed hD₁.isPolyhedron.isClosed hcover'
      ⟨y, hy, (hcover' hy).resolve_right hyD⟩
      ⟨x, hx, (hcover' hx).resolve_left hxD⟩
    exact (hz.2 (hJboundary (hinter.subset ⟨hzD₀, hzD₁⟩))).elim
  have hclose := hK.space_subset_closure_sdiff_boundaryComplex_space
  rcases hsplit with hleft | hright
  · have hsub : K.space ⊆ D₀ := hclose.trans (closure_minimal hleft hD₀.isPolyhedron.isClosed)
    refine ⟨D₁, q₁, hq₁, subset_union_right.trans hcover.subset, hJ₁, ?_⟩
    apply Subset.antisymm
    · rintro x ⟨hxD, hxK⟩
      exact hinter.subset ⟨hsub hxK, hxD⟩
    · intro x hx
      exact ⟨(hinter.symm.subset hx).2, hJK hx⟩
  · have hsub : K.space ⊆ D₁ := hclose.trans (closure_minimal hright hD₁.isPolyhedron.isClosed)
    refine ⟨D₀, q₀, hq₀, subset_union_left.trans hcover.subset, hJ₀, ?_⟩
    apply Subset.antisymm
    · rintro x ⟨hxD, hxK⟩
      exact hinter.subset ⟨hxD, hsub hxK⟩
    · intro x hx
      exact ⟨(hinter.symm.subset hx).1, hJK hx⟩

open Classical in
theorem disjoint_isPLBall_of_inter_eq_boundary
    {B M D D' : Set E} (hB : IsPLSphere 2 B)
    {q q' : (Fin 3 → ℝ) → E}
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hq' : IsPLHomeomorphOn q' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D')
    (hDB : D ⊆ B) (hD'B : D' ⊆ B)
    (hDM : D ∩ M = q '' stdSimplexBoundary 2)
    (hD'M : D' ∩ M = q' '' stdSimplexBoundary 2)
    (hdis : Disjoint (q '' stdSimplexBoundary 2) (q' '' stdSimplexBoundary 2)) :
    Disjoint D D' := by
  have hD : IsPLBall 2 D := ⟨q, hq⟩
  have hD' : IsPLBall 2 D' := ⟨q', hq'⟩
  let R := closure (B \ D)
  have hR := hB.isPLBall_closure_sdiff hD hDB
  have hinter : D ∩ R = q '' stdSimplexBoundary 2 :=
    hB.inter_closure_sdiff_eq_image_stdSimplexBoundary hq hDB
  have hcover : B ⊆ D ∪ R := by
    intro x hx
    by_cases hxD : x ∈ D
    · exact Or.inl hxD
    · exact Or.inr (subset_closure ⟨hx, hxD⟩)
  have havoid : Disjoint D' (q '' stdSimplexBoundary 2) := by
    apply disjoint_left.mpr
    intro x hxD' hxJ
    have hxM := (hDM.symm.subset hxJ).2
    exact disjoint_left.mp hdis hxJ (hD'M.subset ⟨hxD', hxM⟩)
  obtain ⟨z, hz⟩ := (isConnected_stdSimplexBoundary 0).nonempty
  have hzJ' : q' z ∈ q' '' stdSimplexBoundary 2 := ⟨z, hz, rfl⟩
  have hzM := hD'M.symm.subset hzJ'
  have hznot : q' z ∉ D := fun hzD =>
    disjoint_left.mp hdis (hDM.subset ⟨hzD, hzM.2⟩) hzJ'
  have hsub : D' ⊆ R := by
    intro x hxD'
    by_contra hxR
    obtain ⟨w, hwD', hwD, hwR⟩ := isPreconnected_closed_iff.mp
      hD'.isConnected.isPreconnected D R hD.isPolyhedron.isClosed hR.isPolyhedron.isClosed
      (hD'B.trans hcover) ⟨x, hxD', (hcover (hD'B hxD')).resolve_right hxR⟩
      ⟨q' z, hzM.1, (hcover (hD'B hzM.1)).resolve_left hznot⟩
    exact disjoint_left.mp havoid hwD' (hinter.subset ⟨hwD, hwR⟩)
  apply disjoint_left.mpr
  intro x hxD hxD'
  exact disjoint_left.mp havoid hxD' (hinter.subset ⟨hxD, hsub hxD'⟩)

open Classical in
theorem isPolyhedron_sphereWithDiskInteriorsRemoved
    {k : ℕ} {B : Set E} {D : Fin k → Set E}
    (q : Fin k → (Fin 3 → ℝ) → E) (hB : IsPLSphere 2 B)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDB : ∀ i, D i ⊆ B) : IsPolyhedron (sphereWithDiskInteriorsRemoved B D) := by
  have hpoly (s : Finset (Fin k)) : IsPolyhedron (B ∩ ⋂ i ∈ s, closure (B \ D i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using hB.isPolyhedron
    | @insert i s hi ih =>
        have hD : IsPLBall 2 (D i) := ⟨q i, hq i⟩
        convert ih.inter (hB.isPLBall_closure_sdiff hD (hDB i)).isPolyhedron using 1
        ext x
        simp only [mem_inter_iff, mem_iInter, Finset.mem_insert, forall_eq_or_imp]
        tauto
  simpa only [Finset.mem_univ, iInter_true, sphereWithDiskInteriorsRemoved] using
    hpoly Finset.univ

open Classical in
theorem isPreconnected_sphereWithDiskInteriorsRemoved
    {k : ℕ} {B : Set E} {D : Fin k → Set E}
    (q : Fin k → (Fin 3 → ℝ) → E) (hB : IsPLSphere 2 B)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDB : ∀ i, D i ⊆ B) (hdisj : Pairwise (Function.onFun Disjoint D)) :
    IsPreconnected (sphereWithDiskInteriorsRemoved B D) := by
  have hdesc : ∀ l : List (Fin k), l.Nodup →
      IsPreconnected (diskAttachmentStage B D l) →
      IsPreconnected (sphereWithDiskInteriorsRemoved B D) := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons i l ih =>
        intro hnodup hconn
        have hi := (List.nodup_cons.mp hnodup).1
        have hD : IsPLBall 2 (D i) := ⟨q i, hq i⟩
        have hinter : IsPreconnected (diskAttachmentStage B D l ∩ D i) := by
          rw [inter_comm, disk_inter_diskAttachmentStage q hB hq hDB hdisj hi]
          exact (isConnected_stdSimplexBoundary 0).isPreconnected.image (q i)
            ((hq i).isPiecewiseAffineOn.continuousOn.mono fun _ hx => hx.1)
        apply ih (List.nodup_cons.mp hnodup).2
        exact isPreconnected_left_of_isClosed_union
          (isClosed_diskAttachmentStage hB q hq l) hD.isPolyhedron.isClosed hconn hinter
  apply hdesc (List.finRange k) (List.nodup_finRange k)
  rw [diskAttachmentStage_finRange_eq_sphere hDB]
  exact hB.isConnected.isPreconnected

open Classical in
theorem inter_closure_sdiff_sphereWithDiskInteriorsRemoved
    {k : ℕ} {B : Set E} {D : Fin k → Set E}
    (q : Fin k → (Fin 3 → ℝ) → E) (hB : IsPLSphere 2 B)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDB : ∀ i, D i ⊆ B) (hdisj : Pairwise (Function.onFun Disjoint D)) :
    sphereWithDiskInteriorsRemoved B D ∩ closure (B \ sphereWithDiskInteriorsRemoved B D) =
      ⋃ i, q i '' stdSimplexBoundary 2 := by
  let C := sphereWithDiskInteriorsRemoved B D
  have hout : B \ C ⊆ ⋃ i, D i := by
    rintro x ⟨hxB, hxC⟩
    by_contra hnot
    apply hxC
    refine ⟨hxB, mem_iInter.mpr fun i => subset_closure ⟨hxB, ?_⟩⟩
    exact fun hxi => hnot (mem_iUnion.mpr ⟨i, hxi⟩)
  have hclosed : IsClosed (⋃ i, D i) :=
    isClosed_iUnion_of_finite fun i =>
      (show IsPLBall 2 (D i) from ⟨q i, hq i⟩).isPolyhedron.isClosed
  have hclosure : closure (B \ C) ⊆ ⋃ i, D i := closure_minimal hout hclosed
  have hdisk (i : Fin k) : D i ⊆ closure (B \ C) := by
    have hcore : D i \ q i '' stdSimplexBoundary 2 ⊆ B \ C := by
      rintro x ⟨hxD, hxJ⟩
      exact ⟨hDB i hxD, fun hxC => hxJ
        ((disk_inter_sphereWithDiskInteriorsRemoved q hB hq hDB hdisj i).subset ⟨hxD, hxC⟩)⟩
    have h := closure_mono hcore
    rwa [(hq i).closure_sdiff_image_stdSimplexBoundary] at h
  apply Subset.antisymm
  · rintro x ⟨hxC, hxcl⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hclosure hxcl)
    exact mem_iUnion.mpr ⟨i,
      (disk_inter_sphereWithDiskInteriorsRemoved q hB hq hDB hdisj i).subset ⟨hxi, hxC⟩⟩
  · intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    have h := (disk_inter_sphereWithDiskInteriorsRemoved q hB hq hDB hdisj i).symm.subset hxi
    exact ⟨h.2, hdisk i h.1⟩

open Classical in
theorem exists_isCombinatorialManifoldWithBoundary_sphereWithDiskInteriorsRemoved
    {k : ℕ} {B : Set E} {D : Fin k → Set E}
    (q : Fin k → (Fin 3 → ℝ) → E) (hB : IsPLSphere 2 B)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDB : ∀ i, D i ⊆ B) (hdisj : Pairwise (Function.onFun Disjoint D)) :
    ∃ R : Geometry.SimplicialComplex ℝ E, R.faces.Finite ∧
      R.space = sphereWithDiskInteriorsRemoved B D ∧
      IsCombinatorialManifoldWithBoundary 2 R ∧
      (boundaryComplex 2 R).space = ⋃ i, q i '' stdSimplexBoundary 2 := by
  let C := sphereWithDiskInteriorsRemoved B D
  have hCB : C ⊆ B := inter_subset_left
  obtain ⟨K, hKfin, hKB⟩ := hB.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsCombinatorialManifold 2 K :=
    (show IsPLSphere 2 K.space from hKB.symm ▸ hB).isCombinatorialManifold
  have hlocal (p : E) (hp : p ∈ C) :
      ∃ W : Set E, IsPLBall 2 W ∧ W ⊆ C ∧ W ∈ 𝓝[C] p := by
    by_cases hmem : ∃ i, p ∈ D i
    · obtain ⟨i, hpi⟩ := hmem
      let Rᵢ := closure (B \ D i)
      have hRi : IsPLBall 2 Rᵢ := hB.isPLBall_closure_sdiff ⟨q i, hq i⟩ (hDB i)
      obtain ⟨L, hLfin, hLR⟩ := hRi.isPolyhedron.exists_simplicialComplex
      let _ : Finite L.faces := hLfin.to_subtype
      have hLball : IsPLBall 2 L.space := hLR.symm ▸ hRi
      let O := (⋃ j : {j : Fin k // j ≠ i}, D j.val)ᶜ
      have hO : IsOpen O :=
        (isClosed_iUnion_of_finite fun j : {j : Fin k // j ≠ i} =>
          (show IsPLBall 2 (D j.val) from ⟨q j.val, hq j.val⟩).isPolyhedron.isClosed).isOpen_compl
      have hpO : p ∈ O := by
        intro hpU
        obtain ⟨j, hpj⟩ := mem_iUnion.mp hpU
        exact disjoint_left.mp (hdisj j.property) hpj hpi
      have hCL : C ⊆ L.space := by
        rw [hLR]
        exact fun x hx => mem_iInter.mp hx.2 i
      obtain ⟨W, hWball, hWsub, hWnhds⟩ :=
        hLball.isCombinatorialManifoldWithBoundary.exists_isPLBall_subset_of_mem_nhdsWithin
          (hCL hp) (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hpO))
      refine ⟨W, hWball, ?_, (nhdsWithin_mono p hCL) hWnhds⟩
      intro x hxW
      have hxRi : x ∈ Rᵢ := hLR ▸ (hWsub hxW).1
      have hxB : x ∈ B := closure_minimal sdiff_subset hB.isPolyhedron.isClosed hxRi
      refine ⟨hxB, mem_iInter.mpr fun j => ?_⟩
      by_cases hji : j = i
      · simpa only [hji] using hxRi
      · exact subset_closure ⟨hxB, fun hxj => (hWsub hxW).2
          (mem_iUnion.mpr ⟨⟨j, hji⟩, hxj⟩)⟩
    · let O := (⋃ i, D i)ᶜ
      have hO : IsOpen O :=
        (isClosed_iUnion_of_finite fun i =>
          (show IsPLBall 2 (D i) from ⟨q i, hq i⟩).isPolyhedron.isClosed).isOpen_compl
      have hpO : p ∈ O := fun hpU => hmem (mem_iUnion.mp hpU)
      obtain ⟨W, hWball, hWsub, hWnhds⟩ :=
        hK.exists_isPLBall_subset_of_mem_nhds (hKB.symm ▸ hCB hp) (hO.mem_nhds hpO)
      have hCK : C ⊆ K.space := hCB.trans_eq hKB.symm
      refine ⟨W, hWball, ?_, (nhdsWithin_mono p hCK) hWnhds⟩
      intro x hxW
      have hxB : x ∈ B := hKB ▸ (hWsub hxW).1
      exact ⟨hxB, mem_iInter.mpr fun i => subset_closure
        ⟨hxB, fun hxi => (hWsub hxW).2 (mem_iUnion.mpr ⟨i, hxi⟩)⟩⟩
  obtain ⟨R, hRfin, hRC⟩ :=
    (isPolyhedron_sphereWithDiskInteriorsRemoved q hB hq hDB).exists_simplicialComplex
  let _ : Finite R.faces := hRfin.to_subtype
  have hR : IsCombinatorialManifoldWithBoundary 2 R := by
    apply isCombinatorialManifoldWithBoundary_of_isPLBall_neighborhoods
    simpa only [hRC] using hlocal
  refine ⟨R, hRfin, hRC, hR, ?_⟩
  have hempty : (boundaryComplex 2 K).space = ∅ := by
    change (⋃ s ∈ (boundaryComplex 2 K).faces, convexHull ℝ (s : Set E)) = ∅
    rw [hK.boundaryComplex_faces_eq_empty K]
    simp
  have htrace := inter_closure_sdiff_eq_boundaryComplex_of_disjoint_boundary K R
    hK.isCombinatorialManifoldWithBoundary hR
    (hRC.subset.trans (hCB.trans_eq hKB.symm)) (by rw [hempty]; exact disjoint_empty _)
  rw [hRC, hKB] at htrace
  exact htrace.symm.trans (inter_closure_sdiff_sphereWithDiskInteriorsRemoved q hB hq hDB hdisj)

open Classical in
theorem sphereWithDiskInteriorsRemoved_eq_of_boundaryComplex
    {k : ℕ} {B : Set E} {D : Fin k → Set E}
    (q : Fin k → (Fin 3 → ℝ) → E) (hB : IsPLSphere 2 B)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDB : ∀ i, D i ⊆ B) (hdisj : Pairwise (Function.onFun Disjoint D))
    (M : Geometry.SimplicialComplex ℝ E) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 2 M) (hconn : IsConnected M.space)
    (hMB : M.space ⊆ B)
    (hboundary : (⋃ i, q i '' stdSimplexBoundary 2) = (boundaryComplex 2 M).space)
    (hDM : ∀ i, D i ∩ M.space = q i '' stdSimplexBoundary 2) :
    sphereWithDiskInteriorsRemoved B D = M.space := by
  let C := sphereWithDiskInteriorsRemoved B D
  have hMC : M.space ⊆ C := by
    intro x hxM
    refine ⟨hMB hxM, mem_iInter.mpr fun i => ?_⟩
    rw [hB.closure_sdiff_eq_sdiff_image_stdSimplexBoundary (hq i) (hDB i)]
    exact ⟨hMB hxM, fun hx => hx.2 ((hDM i).subset ⟨hx.1, hxM⟩)⟩
  obtain ⟨R, hRfin, hRC, hR, hRboundary⟩ :=
    exists_isCombinatorialManifoldWithBoundary_sphereWithDiskInteriorsRemoved q hB hq hDB hdisj
  let _ : Finite R.faces := hRfin.to_subtype
  have hMR : M.space ⊆ R.space := hMC.trans_eq hRC.symm
  have hbd : (boundaryComplex 2 R).space = (boundaryComplex 2 M).space :=
    hRboundary.trans hboundary
  have hRconn : IsPreconnected R.space := by
    rw [hRC]
    exact isPreconnected_sphereWithDiskInteriorsRemoved q hB hq hDB hdisj
  have hinter := inter_closure_sdiff_subset_boundaryComplex R M hR hM hMR
  have hsub : R.space \ (boundaryComplex 2 R).space ⊆ M.space := by
    obtain ⟨x, hxM, hxnot⟩ := (hM.isConnected_sdiff_boundaryComplex_space hconn).nonempty
    intro y hy
    by_contra hyM
    have hcover : R.space \ (boundaryComplex 2 R).space ⊆
        M.space ∪ closure (R.space \ M.space) := by
      intro z hz
      by_cases hzM : z ∈ M.space
      · exact Or.inl hzM
      · exact Or.inr (subset_closure ⟨hz.1, hzM⟩)
    obtain ⟨z, hz, hzM, hzcl⟩ := isPreconnected_closed_iff.mp
      (hR.isPreconnected_sdiff_boundaryComplex_space hRconn) M.space
      (closure (R.space \ M.space)) (isPolyhedron_space M).isClosed isClosed_closure hcover
      ⟨x, ⟨hMR hxM, by simpa only [hbd] using hxnot⟩, hxM⟩
      ⟨y, hy, subset_closure ⟨hy.1, hyM⟩⟩
    exact hz.2 (hbd.symm ▸ hinter ⟨hzM, hzcl⟩)
  have hRM : R.space ⊆ M.space :=
    hR.space_subset_closure_sdiff_boundaryComplex_space.trans
      (closure_minimal hsub (isPolyhedron_space M).isClosed)
  exact Subset.antisymm (hRC.symm.subset.trans hRM) hMC

namespace NormalSystem

open Classical in
theorem boundaryNeighborhood_space_subset_boundaryComponent (S : NormalSystem E) :
    S.boundaryNeighborhood.space ⊆ S.boundaryComponent := by
  let _ : PathConnectedSpace S.boundaryNeighborhoodSpace :=
    S.boundaryNeighborhoodPathConnectedSpace
  have hconn : IsPreconnected S.boundaryNeighborhood.space := by
    simpa only [Subtype.range_coe, boundaryNeighborhoodSpace,
      normalSystemBoundaryNeighborhoodSpace, boundaryNeighborhood] using
      (isPreconnected_range (continuous_subtype_val :
        Continuous ((↑) : S.boundaryNeighborhoodSpace → E)))
  exact hconn.subset_connectedComponentIn (S.boundaryLoop 0).property
    (derivedNeighborhood_space_subset S.boundaryComplex S.loopComplex)

open Classical in
theorem exists_boundaryNeighborhoodBoundary_decomposition_of_boundaryComponent
    (S : NormalSystem E) (hB : IsPLSphere 2 S.boundaryComponent) :
    ∃ C : Set (Set E), C.Finite ∧ (∀ J ∈ C, IsPLSphere 1 J) ∧
      C.PairwiseDisjoint id ∧
        (PiecewiseLinear.boundaryComplex 2 S.boundaryNeighborhood).space = ⋃₀ C := by
  let G := PiecewiseLinear.boundaryComplex 2 S.boundaryNeighborhood
  let _ : Finite G.faces := S.boundaryNeighborhoodBoundary_faces_finite.to_subtype
  exact exists_finite_isPLSphere_decomposition_of_isPLSphere_two hB G
    S.boundaryNeighborhoodBoundary_isCombinatorialManifold
    ((boundaryComplex_space_subset 2 S.boundaryNeighborhood).trans
      S.boundaryNeighborhood_space_subset_boundaryComponent)

open Classical in
theorem exists_boundaryNeighborhoodBoundary_disk_sides
    (S : NormalSystem E) (hB : IsPLSphere 2 S.boundaryComponent) :
    ∃ C : Set (Set E), C.Finite ∧ (∀ J ∈ C, IsPLSphere 1 J) ∧
      C.PairwiseDisjoint id ∧
        (PiecewiseLinear.boundaryComplex 2 S.boundaryNeighborhood).space = ⋃₀ C ∧
          ∀ J ∈ C, ∃ (D : Set E) (q : (Fin 3 → ℝ) → E),
            IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
            D ⊆ S.boundaryComponent ∧ q '' stdSimplexBoundary 2 = J ∧
            D ∩ S.boundaryNeighborhood.space = J := by
  let _ : Finite S.boundaryNeighborhood.faces := S.boundaryNeighborhood_faces_finite.to_subtype
  let _ : PathConnectedSpace S.boundaryNeighborhoodSpace :=
    S.boundaryNeighborhoodPathConnectedSpace
  have hconn : IsPreconnected S.boundaryNeighborhood.space := by
    simpa only [Subtype.range_coe, boundaryNeighborhoodSpace,
      normalSystemBoundaryNeighborhoodSpace, boundaryNeighborhood] using
      (isPreconnected_range (continuous_subtype_val :
        Continuous ((↑) : S.boundaryNeighborhoodSpace → E)))
  obtain ⟨C, hCfinite, hCsphere, hCdisjoint, hCcover⟩ :=
    S.exists_boundaryNeighborhoodBoundary_decomposition_of_boundaryComponent hB
  refine ⟨C, hCfinite, hCsphere, hCdisjoint, hCcover, ?_⟩
  intro J hJC
  exact exists_isPLBall_inter_eq_of_isPLSphere_subset_boundaryComplex hB S.boundaryNeighborhood
    S.boundaryNeighborhood_isCombinatorialManifoldWithBoundary hconn
    S.boundaryNeighborhood_space_subset_boundaryComponent (hCsphere J hJC)
    ((subset_sUnion_of_mem hJC).trans_eq hCcover.symm)

open Classical in
theorem exists_pairwiseDisjoint_boundaryNeighborhood_disks
    (S : NormalSystem E) (hB : IsPLSphere 2 S.boundaryComponent) :
    ∃ (k : ℕ) (D : Fin k → Set E) (q : Fin k → (Fin 3 → ℝ) → E),
      (∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i)) ∧
      (∀ i, D i ⊆ S.boundaryComponent) ∧ Pairwise (Function.onFun Disjoint D) ∧
      (⋃ i, q i '' stdSimplexBoundary 2) =
        (PiecewiseLinear.boundaryComplex 2 S.boundaryNeighborhood).space ∧
      ∀ i, D i ∩ S.boundaryNeighborhood.space = q i '' stdSimplexBoundary 2 := by
  obtain ⟨C, hCfinite, -, hCdisjoint, hCcover, hdisks⟩ :=
    S.exists_boundaryNeighborhoodBoundary_disk_sides hB
  let _ : Fintype C := hCfinite.fintype
  choose D q hq hDB hqJ hDM using fun J : C => hdisks J J.property
  let e : Fin (Fintype.card C) ≃ C := (Fintype.equivFin C).symm
  refine ⟨Fintype.card C, D ∘ e, q ∘ e, fun i => hq (e i), fun i => hDB (e i), ?_, ?_, ?_⟩
  · intro i j hij
    apply disjoint_isPLBall_of_inter_eq_boundary hB (hq (e i)) (hq (e j))
      (hDB (e i)) (hDB (e j))
      ((hDM (e i)).trans (hqJ (e i)).symm) ((hDM (e j)).trans (hqJ (e j)).symm)
    rw [hqJ, hqJ]
    exact hCdisjoint (e i).property (e j).property
      (fun h => hij (e.injective (Subtype.ext h)))
  · rw [hCcover]
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_sUnion.mpr ⟨e i, (e i).property, (hqJ (e i)).subset hi⟩
    · rintro ⟨J, hJC, hxJ⟩
      obtain ⟨i, hi⟩ := e.surjective ⟨J, hJC⟩
      apply mem_iUnion.mpr
      refine ⟨i, ?_⟩
      change x ∈ q (e i) '' stdSimplexBoundary 2
      rw [hqJ, hi]
      exact hxJ
  · intro i
    exact (hDM (e i)).trans (hqJ (e i)).symm

end NormalSystem

open Classical in
theorem NormalSystem.exists_sphereWithDiskInteriorsRemoved_eq_boundaryNeighborhood
    (S : NormalSystem E) (hB : IsPLSphere 2 S.boundaryComponent) :
    ∃ (k : ℕ) (D : Fin k → Set E) (q : Fin k → (Fin 3 → ℝ) → E),
      (∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i)) ∧
      (∀ i, D i ⊆ S.boundaryComponent) ∧ Pairwise (Function.onFun Disjoint D) ∧
      sphereWithDiskInteriorsRemoved S.boundaryComponent D = S.boundaryNeighborhood.space ∧
      (⋃ i, q i '' stdSimplexBoundary 2) =
        (PiecewiseLinear.boundaryComplex 2 S.boundaryNeighborhood).space ∧
      ∀ i, D i ∩ S.boundaryNeighborhood.space = q i '' stdSimplexBoundary 2 := by
  let _ : Finite S.boundaryNeighborhood.faces := S.boundaryNeighborhood_faces_finite.to_subtype
  obtain ⟨k, D, q, hq, hDB, hdisj, hboundary, hDM⟩ :=
    S.exists_pairwiseDisjoint_boundaryNeighborhood_disks hB
  let _ : PathConnectedSpace S.boundaryNeighborhoodSpace :=
    S.boundaryNeighborhoodPathConnectedSpace
  have hconn : IsConnected S.boundaryNeighborhood.space := by
    simpa only [Subtype.range_coe, NormalSystem.boundaryNeighborhoodSpace,
      normalSystemBoundaryNeighborhoodSpace, NormalSystem.boundaryNeighborhood] using
      (isConnected_range (continuous_subtype_val :
        Continuous ((↑) : S.boundaryNeighborhoodSpace → E)))
  exact ⟨k, D, q, hq, hDB, hdisj,
    sphereWithDiskInteriorsRemoved_eq_of_boundaryComplex q hB hq hDB hdisj
      S.boundaryNeighborhood S.boundaryNeighborhood_isCombinatorialManifoldWithBoundary
      hconn S.boundaryNeighborhood_space_subset_boundaryComponent hboundary hDM,
    hboundary, hDM⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/SphereNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/SphereCase.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u v

open Classical in
theorem exists_nonsingular_two_cell_of_sphere_boundary_map
    {X : Type u} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M BdM B : Set E} (ι : X → E)
    (hB : IsPLSphere 2 B) (hBBdM : B ⊆ BdM) {k : ℕ}
    (D : Fin k → Set E) (q : Fin k → (Fin 3 → ℝ) → E)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDB : ∀ i, D i ⊆ B)
    (hdisj : Pairwise (Function.onFun Disjoint D))
    [PathConnectedSpace (sphereWithDiskInteriorsRemoved B D)]
    (P₀ : sphereWithDiskInteriorsRemoved B D)
    (N : Subgroup (FundamentalGroup (sphereWithDiskInteriorsRemoved B D) P₀))
    [N.Normal]
    (L : freeLoop (sphereWithDiskInteriorsRemoved B D))
    (hL : ¬loopClassMeets L P₀ N)
    (hpush : ∀ (Δ : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ →
        Δ ⊆ BdM →
        ∃ D₁ : SingularTwoCell X,
          D₁.IsNonsingular ∧
          ι '' (D₁ '' D₁.domain) ⊆ M ∧
          Set.range (fun x => ι (D₁.boundary x)) = r '' stdSimplexBoundary 2 ∧
          ι '' (D₁ '' D₁.domain) ∩ BdM = r '' stdSimplexBoundary 2) :
    ∃ (D₁ : SingularTwoCell X)
        (L₁ : freeLoop (sphereWithDiskInteriorsRemoved B D)),
      D₁.IsNonsingular ∧
      ι '' (D₁ '' D₁.domain) ⊆ M ∧
      Set.range (fun x => ι (D₁.boundary x)) =
        Set.range (fun θ => (L₁ θ : E)) ∧
      ι '' (D₁ '' D₁.domain) ∩ BdM =
        Set.range (fun θ => (L₁ θ : E)) ∧
      ¬loopClassMeets L₁ P₀ N := by
  have hNne : N ≠ ⊤ := by
    intro hN
    apply hL
    apply (loopClassMeets_iff_carrier_subset L P₀ N).2
    intro g hg
    rw [hN]
    exact Subgroup.mem_top g
  have hi : ∃ i, ¬loopClassMeets (sphereBoundaryLoop q hB hq hDB hdisj i) P₀ N := by
    by_contra hi
    have hall : ∀ i,
        loopClassMeets (sphereBoundaryLoop q hB hq hDB hdisj i) P₀ N := by
      intro i
      by_contra hmeet
      exact hi ⟨i, hmeet⟩
    exact hNne (eq_top_of_boundaryLoops_mem_normal hB D q hq hDB hdisj P₀ N hall)
  obtain ⟨i, hi⟩ := hi
  obtain ⟨D₁, hD₁, hD₁M, hD₁boundary, hD₁intersection⟩ :=
    hpush (D i) (q i) (hq i) ((hDB i).trans hBBdM)
  let L₁ := sphereBoundaryLoop q hB hq hDB hdisj i
  have hL₁range : Set.range (fun θ => (L₁ θ : E)) =
      q i '' stdSimplexBoundary 2 :=
    sphereBoundaryLoop_range q hB hq hDB hdisj i
  refine ⟨D₁, L₁, hD₁, hD₁M, ?_, ?_, hi⟩
  · exact hD₁boundary.trans hL₁range.symm
  · exact hD₁intersection.trans hL₁range.symm

open Classical in
theorem exists_nonsingular_two_cell_of_sphere_boundary_double
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    {B : Set E} (hB : IsPLSphere 2 B)
    (hBBdM : B ⊆ (boundaryComplex 3 K).space) {k : ℕ}
    (D : Fin k → Set E) (q : Fin k → (Fin 3 → ℝ) → E)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDB : ∀ i, D i ⊆ B)
    (hdisj : Pairwise (Function.onFun Disjoint D))
    [PathConnectedSpace (sphereWithDiskInteriorsRemoved B D)]
    (P₀ : sphereWithDiskInteriorsRemoved B D)
    (N : Subgroup (FundamentalGroup (sphereWithDiskInteriorsRemoved B D) P₀))
    [N.Normal]
    (L : freeLoop (sphereWithDiskInteriorsRemoved B D))
    (hL : ¬loopClassMeets L P₀ N) :
    let _ := combinatorialChartedSpace (double 3 K)
      (isCombinatorialManifold_double_succ_succ K (n := 1) hK)
    (∀ (Δ : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ →
        Δ ⊆ (boundaryComplex 3 K).space →
        ∃ D₁ : SingularTwoCell (double 3 K).space,
          D₁.IsNonsingular ∧
          (fun z : (double 3 K).space => glueSnd E E z) '' (D₁ '' D₁.domain) ⊆ K.space ∧
          Set.range (fun x => glueSnd E E (D₁.boundary x)) =
            r '' stdSimplexBoundary 2 ∧
          (fun z : (double 3 K).space => glueSnd E E z) '' (D₁ '' D₁.domain) ∩
              (boundaryComplex 3 K).space = r '' stdSimplexBoundary 2) →
      ∃ (D₁ : SingularTwoCell (double 3 K).space)
          (L₁ : freeLoop (sphereWithDiskInteriorsRemoved B D)),
        D₁.IsNonsingular ∧
        (fun z : (double 3 K).space => glueSnd E E z) '' (D₁ '' D₁.domain) ⊆ K.space ∧
        Set.range (fun x => glueSnd E E (D₁.boundary x)) =
          Set.range (fun θ => (L₁ θ : E)) ∧
        (fun z : (double 3 K).space => glueSnd E E z) '' (D₁ '' D₁.domain) ∩
            (boundaryComplex 3 K).space = Set.range (fun θ => (L₁ θ : E)) ∧
        ¬loopClassMeets L₁ P₀ N := by
  dsimp only
  intro hpush
  let _ := combinatorialChartedSpace (double 3 K)
    (isCombinatorialManifold_double_succ_succ K (n := 1) hK)
  exact exists_nonsingular_two_cell_of_sphere_boundary_map
    (M := K.space) (BdM := (boundaryComplex 3 K).space)
    (X := (double 3 K).space)
    (fun z : (double 3 K).space => glueSnd E E z)
    hB hBBdM D q hq hDB hdisj P₀ N L hL hpush

open Classical in
theorem exists_nonsingular_two_cell_of_sphere_boundary
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E)
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) K.space]
    {B : Set E} (hB : IsPLSphere 2 B)
    (hBBdM : B ⊆ (boundaryComplex 3 K).space) {k : ℕ}
    (D : Fin k → Set E) (q : Fin k → (Fin 3 → ℝ) → E)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDB : ∀ i, D i ⊆ B)
    (hdisj : Pairwise (Function.onFun Disjoint D))
    [PathConnectedSpace (sphereWithDiskInteriorsRemoved B D)]
    (P₀ : sphereWithDiskInteriorsRemoved B D)
    (N : Subgroup (FundamentalGroup (sphereWithDiskInteriorsRemoved B D) P₀))
    [N.Normal]
    (L : freeLoop (sphereWithDiskInteriorsRemoved B D))
    (hL : ¬loopClassMeets L P₀ N)
    (hpush : ∀ (Δ : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ →
        Δ ⊆ (boundaryComplex 3 K).space →
        ∃ D₁ : SingularTwoCell K.space,
          D₁.IsNonsingular ∧
          Subtype.val '' (D₁ '' D₁.domain) ⊆ K.space ∧
          Set.range (fun x => (D₁.boundary x : E)) = r '' stdSimplexBoundary 2 ∧
          Subtype.val '' (D₁ '' D₁.domain) ∩ (boundaryComplex 3 K).space =
            r '' stdSimplexBoundary 2) :
    ∃ (D₁ : SingularTwoCell K.space)
        (L₁ : freeLoop (sphereWithDiskInteriorsRemoved B D)),
      D₁.IsNonsingular ∧
      Subtype.val '' (D₁ '' D₁.domain) ⊆ K.space ∧
      Set.range (fun x => (D₁.boundary x : E)) =
        Set.range (fun θ => (L₁ θ : E)) ∧
      Subtype.val '' (D₁ '' D₁.domain) ∩ (boundaryComplex 3 K).space =
        Set.range (fun θ => (L₁ θ : E)) ∧
      ¬loopClassMeets L₁ P₀ N :=
  exists_nonsingular_two_cell_of_sphere_boundary_map
    (M := K.space) (BdM := (boundaryComplex 3 K).space)
    (ι := (Subtype.val : K.space → E)) hB hBBdM D q hq hDB hdisj P₀ N L hL hpush

open Classical in
theorem exists_isPLHomeomorphOn_boundaryLoop_of_sphere_disks
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    {B V : Set E} (hB : IsPLSphere 2 B)
    (hBBdM : B ⊆ (boundaryComplex 3 K).space) {k : ℕ}
    (D : Fin k → Set E) (q : Fin k → (Fin 3 → ℝ) → E)
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDB : ∀ i, D i ⊆ B) (hdisj : Pairwise (Function.onFun Disjoint D))
    (hV : V = sphereWithDiskInteriorsRemoved B D) [PathConnectedSpace V]
    (P₀ : V) (N : Subgroup (FundamentalGroup V P₀)) [N.Normal] (hN : N ≠ ⊤) :
    ∃ (g : (Fin 3 → ℝ) → E) (γ : freeLoop V),
      IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (g '' Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) ∧
      MapsTo g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) K.space ∧
      Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ∩ g ⁻¹' (boundaryComplex 3 K).space = stdSimplexBoundary 2 ∧
      g '' Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ∩ (boundaryComplex 3 K).space = g '' stdSimplexBoundary 2 ∧
      range (fun θ => (γ θ : E)) = g '' stdSimplexBoundary 2 ∧ ¬loopClassMeets γ P₀ N := by
  subst V
  have hi : ∃ i, ¬loopClassMeets (sphereBoundaryLoop q hB hq hDB hdisj i) P₀ N := by
    by_contra hnot
    apply hN
    apply eq_top_of_boundaryLoops_mem_normal hB D q hq hDB hdisj P₀ N
    intro i
    by_contra hi
    exact hnot ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hi
  have hboundary : IsPolyhedron (stdSimplexBoundary 2) := by
    have h := (isPLSphere_simplexBoundary_std 1).isPolyhedron
    rwa [simplexBoundary_stdVertices_space] at h
  have hmap : MapsTo (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) K.space :=
    (hq i).bijOn.mapsTo.mono_right
      ((hDB i).trans (hBBdM.trans (boundaryComplex_space_subset 3 K)))
  have hbdmap : MapsTo (q i) (stdSimplexBoundary 2) (boundaryComplex 3 K).space :=
    fun _ hx => hBBdM (hDB i ((hq i).bijOn.mapsTo hx.1))
  obtain ⟨g, hg, hgmap, hfix, hpre, htrace⟩ :=
    hK.exists_isPLHomeomorphOn_eqOn_preimage_boundary K (isPLBall_stdSimplex 2).isPolyhedron
      hboundary (fun _ hx => hx.1) (hq i).isPiecewiseAffineOn (hq i).bijOn.injOn hmap hbdmap
  refine ⟨g, sphereBoundaryLoop q hB hq hDB hdisj i, hg, hgmap, hpre,
    htrace.trans hfix.image_eq.symm, ?_, hi⟩
  exact (sphereBoundaryLoop_range q hB hq hDB hdisj i).trans hfix.image_eq.symm

namespace NormalSystem

open Classical in
theorem exists_isPLHomeomorphOn_boundaryLoop_of_isPLSphere_boundaryComponent
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : NormalSystem E) (hB : IsPLSphere 2 S.boundaryComponent) :
    ∃ (g : (Fin 3 → ℝ) → E) (γ : freeLoop S.boundaryNeighborhoodSpace)
      (r : Path S.basepoint (γ 0)),
      IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (g '' Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) ∧
      MapsTo g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) S.manifoldComplex.space ∧
      Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ∩ g ⁻¹' S.boundaryComplex.space = stdSimplexBoundary 2 ∧
      g '' Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ∩ S.boundaryComplex.space = g '' stdSimplexBoundary 2 ∧
      range (fun θ => (γ θ : E)) = g '' stdSimplexBoundary 2 ∧
      ¬conjugacyClassMeets (normalSystemLoopConjugacyClass S.basepoint γ r) S.normalSubgroup := by
  let _ : Finite S.manifoldComplex.faces := S.manifoldComplex_faces_finite.to_subtype
  let _ : PathConnectedSpace S.boundaryNeighborhoodSpace :=
    S.boundaryNeighborhoodPathConnectedSpace
  let _ : S.normalSubgroup.Normal := S.normal
  obtain ⟨k, D, q, hq, hDB, hdisj, heq, -, -⟩ :=
    S.exists_sphereWithDiskInteriorsRemoved_eq_boundaryNeighborhood hB
  have hN : S.normalSubgroup ≠ ⊤ := by
    intro heqN
    apply S.loopClass_avoids_normal
    apply (conjugacyClassMeets_iff_carrier_subset _ S.normalSubgroup).mpr
    rw [heqN]
    exact subset_univ _
  have hBBdM : S.boundaryComponent ⊆ S.boundaryComplex.space :=
    connectedComponentIn_subset _ _
  obtain ⟨g, γ, hg, hgmap, hpre, htrace, hrange, havoid⟩ :=
    exists_isPLHomeomorphOn_boundaryLoop_of_sphere_disks
      (V := S.boundaryNeighborhoodSpace) S.manifoldComplex S.isManifold
      hB hBBdM D q hq hDB hdisj heq.symm S.basepoint S.normalSubgroup hN
  let r : Path S.basepoint (γ 0) := PathConnectedSpace.somePath _ _
  refine ⟨g, γ, r, hg, hgmap, hpre, htrace, hrange, ?_⟩
  have hclass := FreeLoop.conjugacyClass_eq_mk_loopRepresentativeAlong r ⟨γ, rfl⟩
  change ¬conjugacyClassMeets (FreeLoop.conjugacyClass γ S.basepoint) S.normalSubgroup at havoid
  rwa [hclass] at havoid

open Classical in
theorem nonempty_embeddedDisk_of_isPLSphere_boundaryComponent
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : NormalSystem E) (hB : IsPLSphere 2 S.boundaryComponent) : Nonempty (EmbeddedDisk S) := by
  obtain ⟨g, γ, r, hg, hgmap, -, htrace, hrange, havoid⟩ :=
    S.exists_isPLHomeomorphOn_boundaryLoop_of_isPLSphere_boundaryComponent hB
  obtain ⟨T, hT, hcard, -, -, -⟩ := exists_affineIndependent_openSimplex_subset
    (n := 1) (by simp) (0 : EuclideanSpace ℝ (Fin 2)) Filter.univ_mem
  let P := convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))
  have hP : IsPLBall 2 P := isPLBall_convexHull_of_affineIndependent T hT hcard
  obtain ⟨p, hp⟩ := hP
  let f := g ∘ Function.invFunOn p (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
  have hf : IsPLHomeomorphOn f P (g '' Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) := hp.symm.trans hg
  have hfront : p '' stdSimplexBoundary 2 = frontier P :=
    hp.image_stdSimplexBoundary_eq_frontier
  have hboundary : f '' frontier P = g '' stdSimplexBoundary 2 := by
    rw [← hfront, image_image]
    apply EqOn.image_eq
    intro x hx
    exact congrArg g (hp.bijOn.invOn_invFunOn.1 hx.1)
  have hPL : IsPLHomeomorphOn f P (f '' P) := hf.image_eq.symm ▸ hf
  have hinter : f '' P ∩ S.boundaryComplex.space = f '' frontier P := by
    rw [hf.image_eq, hboundary]
    exact htrace
  have hfrontP : frontier P ⊆ P :=
    (show IsPLBall 2 P from ⟨p, hp⟩).isPolyhedron.isClosed.frontier_subset
  have hpre : P ∩ f ⁻¹' S.boundaryComplex.space = frontier P := by
    apply Subset.antisymm
    · rintro x ⟨hxP, hfx⟩
      obtain ⟨y, hy, hfy⟩ := hinter.subset ⟨mem_image_of_mem f hxP, hfx⟩
      exact (hf.bijOn.injOn (hfrontP hy) hxP hfy) ▸ hy
    · intro x hx
      exact ⟨hfrontP hx, (hinter.symm.subset (mem_image_of_mem f hx)).2⟩
  exact ⟨
    { domain := P
      isPLBall_domain := ⟨p, hp⟩
      map := f
      isPLHomeomorphOn := hPL
      mapsTo := hgmap.comp hp.symm.bijOn.mapsTo
      boundaryLoop := γ
      boundary_range := hrange.trans hboundary.symm
      boundary_preimage := hpre
      connector := r
      loopClass_avoids_normal := havoid }⟩

open Classical in
theorem exists_isPLHomeomorphOn_boundaryLoop_of_comap_of_isPLSphere
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (S : NormalSystem E) (hB : IsPLSphere 2 S.boundaryComponent)
    (hSK : S.manifoldComplex.space ⊆ K.space)
    (hBK : S.boundaryNeighborhood.space ⊆ (PiecewiseLinear.boundaryComplex 3 K).space)
    {V : Set E} (β : C(S.boundaryNeighborhoodSpace, V))
    (hβ : ∀ x, (β x : E) = (x : E)) {y : V} (hb : β S.basepoint = y)
    (N : Subgroup (FundamentalGroup V y)) [N.Normal]
    (hN : S.normalSubgroup = N.comap (FundamentalGroup.mapOfEq β hb)) :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → E)
      (γ : freeLoop V) (r : Path y (γ 0)),
      IsPLBall 2 P ∧ IsPLHomeomorphOn f P (f '' P) ∧ MapsTo f P K.space ∧
      P ∩ f ⁻¹' (PiecewiseLinear.boundaryComplex 3 K).space = frontier P ∧
      f '' P ∩ (PiecewiseLinear.boundaryComplex 3 K).space = f '' frontier P ∧
      range (fun θ => (γ θ : E)) = f '' frontier P ∧
      ¬conjugacyClassMeets (normalSystemLoopConjugacyClass y γ r) N := by
  let A := Classical.choice (S.nonempty_embeddedDisk_of_isPLSphere_boundaryComponent hB)
  obtain ⟨γ, r, hrange, havoid⟩ := A.exists_boundaryLoop_of_comap β hβ hb N hN
  have hpre := A.preimage_boundaryComplex_eq K hK hSK hBK
  refine ⟨A.domain, A.map, γ, r, A.isPLBall_domain, A.isPLHomeomorphOn,
    A.mapsTo.mono_right hSK, hpre, ?_, hrange, havoid⟩
  rw [← image_inter_preimage, hpre]

end NormalSystem

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/SphereCase.lean ======
