-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/BoundaryDiskPersistence.lean, DifferentialGeometry/Topology/PiecewiseLinear/CollarBoundary.lean, DifferentialGeometry/Topology/PiecewiseLinear/DiskCollar.lean, DifferentialGeometry/Topology/PiecewiseLinear/BoundaryDiskNeighborhood.lean, DifferentialGeometry/Topology/PiecewiseLinear/CollarExtension.lean, DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCollar.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.BoundaryComplement
import Submission.DG.Topology.PiecewiseLinear.BallDensity
import Submission.DG.Topology.PiecewiseLinear.PrismBoundary
import Submission.DG.Topology.PiecewiseLinear.BoundaryDiskPush
import Submission.DG.Topology.PiecewiseLinear.SphericalDiskExtension
import Submission.DG.Topology.PiecewiseLinear.Exhaustion
import Submission.DG.Topology.PiecewiseLinear.CollarGluing
import Submission.DG.Topology.PiecewiseLinear.ManifoldComplement
import Submission.DG.Topology.PiecewiseLinear.ManifoldSubcomplexBoundary
import Submission.DG.Topology.PiecewiseLinear.DualCellDecomposition

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BoundaryDiskPersistence.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem subset_boundaryComplex_complement_of_inter_subset_iUnion {ι : Type*} {n : ℕ}
    (K A R : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces] [Finite R.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 2) K)
    (hA : IsCombinatorialManifoldWithBoundary (n + 2) A) (hAK : A.space ⊆ K.space)
    (hR : IsCombinatorialManifoldWithBoundary (n + 2) R)
    (hRspace : R.space = closure (K.space \ A.space))
    {D : Set E} (hD : IsPLBall (n + 1) D) (hDK : D ⊆ (boundaryComplex (n + 2) K).space)
    (d : Finset ι) (C : ι → Set E) (m : ι → ℕ)
    (hC : ∀ i ∈ d, IsPLBall (m i) (C i)) (hCD : ∀ i ∈ d, C i ⊆ D)
    (hm : ∀ i ∈ d, m i < n + 1) (hcover : D ∩ A.space ⊆ ⋃ i ∈ d, C i) :
    D ⊆ (boundaryComplex (n + 2) R).space := by
  have hdense := hD.closure_sdiff_eq_of_inter_subset_iUnion d C m hC hCD hm hcover
  have hsub := closure_mono (sdiff_subset_sdiff_left (t := A.space) hDK)
  rw [hdense] at hsub
  rw [boundaryComplex_space_of_closure_sdiff K A R hK hA hAK hR hRspace]
  exact hsub.trans subset_union_left

open Classical in
theorem subset_boundaryComplex_complement_of_boundary_inter_subset_iUnion {ι : Type*} {n : ℕ}
    (K A R : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces] [Finite R.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 2) K)
    (hA : IsCombinatorialManifoldWithBoundary (n + 2) A) (hAK : A.space ⊆ K.space)
    (hR : IsCombinatorialManifoldWithBoundary (n + 2) R)
    (hRspace : R.space = closure (K.space \ A.space))
    {D : Set E} (hD : IsPLBall (n + 1) D) (hDA : D ⊆ (boundaryComplex (n + 2) A).space)
    (d : Finset ι) (C : ι → Set E) (m : ι → ℕ)
    (hC : ∀ i ∈ d, IsPLBall (m i) (C i)) (hCD : ∀ i ∈ d, C i ⊆ D)
    (hm : ∀ i ∈ d, m i < n + 1)
    (hcover : D ∩ (boundaryComplex (n + 2) K).space ⊆ ⋃ i ∈ d, C i) :
    D ⊆ (boundaryComplex (n + 2) R).space := by
  have hdense := hD.closure_sdiff_eq_of_inter_subset_iUnion d C m hC hCD hm hcover
  have hsub := closure_mono
    (sdiff_subset_sdiff_left (t := (boundaryComplex (n + 2) K).space) hDA)
  rw [hdense] at hsub
  rw [boundaryComplex_space_of_closure_sdiff K A R hK hA hAK hR hRspace]
  exact hsub.trans subset_union_right

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BoundaryDiskPersistence.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CollarBoundary.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem image_prism_side_subset_boundaryComplex
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsPLBall 2 K.space) {a b : ℝ} (hab : a < b) {g : E × ℝ → E}
    (hg : IsPLHomeomorphOn g (K.space ×ˢ Icc a b) L.space)
    {A : Set E} (hAK : A ⊆ (boundaryComplex 2 K).space) :
    g '' (A ×ˢ Icc a b) ⊆ (boundaryComplex 3 L).space := by
  let _ : DecidableEq (E × ℝ) := Classical.decEq _
  have hprod := isPLBall_three_prod hK (isPLBall_Icc hab)
  obtain ⟨T, hTfin, hTspace⟩ := hprod.isPolyhedron.exists_simplicialComplex
  let _ : Finite T.faces := hTfin.to_subtype
  have hT : IsPLBall 3 T.space := hTspace.symm ▸ hprod
  have hmap : IsPLHomeomorphOn g T.space L.space := hTspace.symm ▸ hg
  rw [boundaryComplex_space_of_isPLHomeomorphOn T L hT.isCombinatorialManifoldWithBoundary hmap,
    boundaryComplex_space_prism K hK hab T hTspace]
  exact image_mono ((prod_mono hAK Subset.rfl).trans subset_union_right)

open Classical in
theorem image_strip_subset_boundaryComplex_complement
    (K C R : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite C.faces] [Finite R.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hC : IsCombinatorialManifoldWithBoundary 3 C) (hCK : C.space ⊆ K.space)
    (hR : IsCombinatorialManifoldWithBoundary 3 R)
    (hRspace : R.space = closure (K.space \ C.space))
    {P Q A W : Set E} (hP : IsPolyhedron P) (hA : IsPLBall 1 A)
    (hAP : A ⊆ P) (hQP : Q ⊆ P) (hfinite : (A ∩ Q).Finite)
    {a b : ℝ} (hab : a < b) {f : E × ℝ → E}
    (hf : IsPLHomeomorphOn f (P ×ˢ Icc a b) W)
    (hside : f '' (A ×ˢ Icc a b) ⊆ (boundaryComplex 3 K).space)
    (hCW : C.space ∩ W ⊆ f '' (Q ×ˢ Icc a b)) :
    f '' (A ×ˢ Icc a b) ⊆ (boundaryComplex 3 R).space := by
  have hcl := hf.closure_image_prod_Ioc_sdiff hab hP hA hAP hfinite
  have hsub : f '' ((A \ Q) ×ˢ Ioc a b) ⊆ (boundaryComplex 3 K).space \ C.space := by
    rintro x ⟨z, ⟨⟨hzA, hzQ⟩, hzI⟩, rfl⟩
    have hzP : z ∈ P ×ˢ Icc a b := ⟨hAP hzA, Ioc_subset_Icc_self hzI⟩
    refine ⟨hside ⟨z, ⟨hzA, Ioc_subset_Icc_self hzI⟩, rfl⟩, ?_⟩
    intro hxC
    obtain ⟨y, hy, hyz⟩ := hCW ⟨hxC, hf.bijOn.mapsTo hzP⟩
    have heq : y = z := hf.bijOn.injOn ⟨hQP hy.1, hy.2⟩ hzP hyz
    exact hzQ (by simpa only [heq] using hy.1)
  have h := closure_mono hsub
  rw [hcl] at h
  rw [boundaryComplex_space_of_closure_sdiff K C R hK hC hCK hR hRspace]
  exact h.trans subset_union_left

open Classical in
theorem image_prism_side_subset_boundaryComplex_complement
    (D K C R : Geometry.SimplicialComplex ℝ E)
    [Finite D.faces] [Finite K.faces] [Finite C.faces] [Finite R.faces]
    (hD : IsPLBall 2 D.space) (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hCK : C.space ⊆ K.space) (hR : IsCombinatorialManifoldWithBoundary 3 R)
    (hRspace : R.space = closure (K.space \ C.space))
    {A Q : Set E} (hA : IsPLBall 1 A) (hAD : A ⊆ (boundaryComplex 2 D).space)
    (hQD : Q ⊆ D.space) (hfinite : (A ∩ Q).Finite)
    {a b : ℝ} (hab : a < b) {g : E × ℝ → E}
    (hg : IsPLHomeomorphOn g (D.space ×ˢ Icc a b) C.space)
    (htrace : C.space ∩ (boundaryComplex 3 K).space ⊆
      g '' (D.space ×ˢ {a} ∪ Q ×ˢ Icc a b)) :
    g '' (A ×ˢ Icc a b) ⊆ (boundaryComplex 3 R).space := by
  have hC := (isPLBall_three_prod hD (isPLBall_Icc hab)).of_isPLHomeomorphOn hg
  have hAD' := hAD.trans (boundaryComplex_space_subset 2 D)
  have hside := image_prism_side_subset_boundaryComplex D C hD hab hg hAD
  have hcl := hg.closure_image_prod_Ioc_sdiff hab (isPolyhedron_space D) hA hAD' hfinite
  have hsub : g '' ((A \ Q) ×ˢ Ioc a b) ⊆
      (boundaryComplex 3 C).space \ (boundaryComplex 3 K).space := by
    rintro x ⟨z, ⟨⟨hzA, hzQ⟩, hzI⟩, rfl⟩
    have hzD : z ∈ D.space ×ˢ Icc a b := ⟨hAD' hzA, Ioc_subset_Icc_self hzI⟩
    refine ⟨hside ⟨z, ⟨hzA, Ioc_subset_Icc_self hzI⟩, rfl⟩, ?_⟩
    intro hxK
    obtain ⟨y, hy, hyz⟩ := htrace ⟨hg.bijOn.mapsTo hzD, hxK⟩
    rcases hy with hy | hy
    · have hyD : y ∈ D.space ×ˢ Icc a b :=
        ⟨hy.1, hy.2.symm ▸ ⟨le_rfl, hab.le⟩⟩
      have heq : y = z := hg.bijOn.injOn hyD hzD hyz
      exact hzI.1.ne' ((congrArg Prod.snd heq).symm.trans hy.2)
    · have heq : y = z := hg.bijOn.injOn ⟨hQD hy.1, hy.2⟩ hzD hyz
      exact hzQ (by simpa only [heq] using hy.1)
  have h := closure_mono hsub
  rw [hcl] at h
  rw [boundaryComplex_space_of_closure_sdiff K C R hK hC.isCombinatorialManifoldWithBoundary
    hCK hR hRspace]
  exact h.trans subset_union_right

open Classical in
theorem collar_disk_subset_boundaryComplex_complement {ι : Type*}
    (D K C R : Geometry.SimplicialComplex ℝ E)
    [Finite D.faces] [Finite K.faces] [Finite C.faces] [Finite R.faces]
    (hD : IsPLBall 2 D.space) (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hCK : C.space ⊆ K.space) (hR : IsCombinatorialManifoldWithBoundary 3 R)
    (hRspace : R.space = closure (K.space \ C.space))
    {B P J W : Set E} (hP : IsPolyhedron P) (hJ : IsPLBall 2 J) (hJB : J ⊆ B)
    (hJD : IsPLBall 1 (J ∩ D.space) ∨ Disjoint J D.space)
    (hJDb : J ∩ D.space ⊆ (boundaryComplex 2 D).space)
    (hfinite : (J ∩ D.space ∩ P).Finite)
    (d : Finset ι) (A : ι → Set E) (hA : ∀ i ∈ d, IsPLBall 1 (A i))
    (hcover : (⋃ i ∈ d, A i) = J ∩ P)
    {a b : ℝ} (hab : a < b) {ρ σ : E × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ (P ×ˢ Icc a b) W)
    (hσ : IsPLHomeomorphOn σ (D.space ×ˢ Icc a b) C.space)
    (hσρ : EqOn σ ρ (P ×ˢ Icc a b))
    (hattach : J ∪ ρ '' ((J ∩ P) ×ˢ Icc a b) ⊆ (boundaryComplex 3 K).space)
    (htrace : C.space ∩ (boundaryComplex 3 K).space =
      σ '' (D.space ×ˢ {a} ∪ (D.space ∩ P) ×ˢ Icc a b))
    (hCB : C.space ∩ B = D.space)
    (hWC : W ∩ C.space = ρ '' ((D.space ∩ P) ×ˢ Icc a b)) :
    J ∪ σ '' ((J ∩ (P ∪ D.space)) ×ˢ Icc a b) ⊆ (boundaryComplex 3 R).space := by
  have hC := (isPLBall_three_prod hD (isPLBall_Icc hab)).of_isPLHomeomorphOn hσ
  have hJC : J ∩ C.space ⊆ J ∩ D.space := by
    rintro x ⟨hxJ, hxC⟩
    exact ⟨hxJ, hCB.subset ⟨hxC, hJB hxJ⟩⟩
  have hclJ : closure (J \ C.space) = J := by
    apply Subset.antisymm (closure_minimal sdiff_subset hJ.isPolyhedron.isClosed)
    rcases hJD with hJD | hJD
    · have hsub : J \ (J ∩ D.space) ⊆ J \ C.space := by
        rintro x ⟨hxJ, hxD⟩
        exact ⟨hxJ, fun hxC => hxD (hJC ⟨hxJ, hxC⟩)⟩
      have h := closure_mono hsub
      rwa [hJ.closure_sdiff_eq_of_isPLBall hJD inter_subset_left (by norm_num)] at h
    · intro x hxJ
      exact subset_closure ⟨hxJ, fun hxC =>
        disjoint_left.mp hJD hxJ (hJC ⟨hxJ, hxC⟩).2⟩
  have hbase : J ⊆ (boundaryComplex 3 R).space := by
    rw [boundaryComplex_space_of_closure_sdiff K C R hK hC.isCombinatorialManifoldWithBoundary
      hCK hR hRspace]
    have h := closure_mono (sdiff_subset_sdiff_left (t := C.space)
      (fun x hx => hattach (Or.inl hx)))
    rw [hclJ] at h
    exact h.trans subset_union_left
  have hAJP : ∀ i ∈ d, A i ⊆ J ∩ P := by
    intro i hi
    rw [← hcover]
    intro x hx
    exact mem_iUnion_of_mem i (mem_iUnion_of_mem hi hx)
  have hold : ρ '' ((J ∩ P) ×ˢ Icc a b) ⊆ (boundaryComplex 3 R).space := by
    rintro x ⟨z, hz, rfl⟩
    obtain ⟨i, hzi⟩ := mem_iUnion.mp (hcover.symm ▸ hz.1)
    obtain ⟨hi, hzi⟩ := mem_iUnion.mp hzi
    have hfi : (A i ∩ (D.space ∩ P)).Finite := hfinite.subset (by
      rintro y ⟨hyA, hyD, hyP⟩
      exact ⟨⟨(hAJP i hi hyA).1, hyD⟩, hyP⟩)
    have hside : ρ '' (A i ×ˢ Icc a b) ⊆ (boundaryComplex 3 K).space := by
      intro y hy
      exact hattach (Or.inr (image_mono (prod_mono (hAJP i hi) Subset.rfl) hy))
    have hCW : C.space ∩ W ⊆ ρ '' ((D.space ∩ P) ×ˢ Icc a b) := by
      rintro y ⟨hyC, hyW⟩
      exact hWC.subset ⟨hyW, hyC⟩
    exact image_strip_subset_boundaryComplex_complement K C R hK
      hC.isCombinatorialManifoldWithBoundary hCK hR hRspace hP (hA i hi)
      ((hAJP i hi).trans inter_subset_right) inter_subset_right hfi hab hρ hside hCW
      ⟨z, ⟨hzi, hz.2⟩, rfl⟩
  have hnew : σ '' ((J ∩ D.space) ×ˢ Icc a b) ⊆ (boundaryComplex 3 R).space := by
    rcases hJD with hJD | hJD
    · have hfi : ((J ∩ D.space) ∩ (D.space ∩ P)).Finite := hfinite.subset (by
        rintro x ⟨hxJD, -, hxP⟩
        exact ⟨hxJD, hxP⟩)
      exact image_prism_side_subset_boundaryComplex_complement D K C R hD hK hCK
        hR hRspace hJD hJDb inter_subset_left hfi hab hσ htrace.subset
    · rintro x ⟨z, hz, -⟩
      exact (disjoint_left.mp hJD hz.1.1 hz.1.2).elim
  rintro x (hxJ | ⟨z, hz, rfl⟩)
  · exact hbase hxJ
  · rcases hz.1.2 with hzP | hzD
    · rw [hσρ ⟨hzP, hz.2⟩]
      exact hold ⟨z, ⟨⟨hz.1.1, hzP⟩, hz.2⟩, rfl⟩
    · exact hnew ⟨z, ⟨⟨hz.1.1, hzD⟩, hz.2⟩, rfl⟩
end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CollarBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DiskCollar.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_collar_of_boundary_disk
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {D : Set E}
    (hD : IsPLBall 2 D) (hDK : D ⊆ (boundaryComplex 3 K).space) :
    ∃ (C : Set E) (ρ : E × ℝ → E),
      IsPLHomeomorphOn ρ (D ×ˢ Icc 0 1) C ∧ C ⊆ K.space ∧
      C ∩ (boundaryComplex 3 K).space = D ∧ (∀ x ∈ D, ρ (x, 0) = x) ∧
      MapsTo ρ (D ×ˢ Ioc 0 1) (K.space \ (boundaryComplex 3 K).space) := by
  classical
  let _ : DecidableEq (E × ℝ) := Classical.decEq _
  obtain ⟨L, hLfin, hL, hLK, hmeet, hDL⟩ := hK.exists_isPLBall_inter_boundaryComplex_eq hD hDK
  let _ : Finite L.faces := hLfin.to_subtype
  have hP : IsPLBall 3 (D ×ˢ Icc (0 : ℝ) 1) :=
    isPLBall_three_prod hD (isPLBall_Icc (by norm_num))
  obtain ⟨A, hAfin, hAP⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite A.faces := hAfin.to_subtype
  have hA : IsPLBall 3 A.space := hAP.symm ▸ hP
  have hbase : IsPLBall 2 (D ×ˢ {(0 : ℝ)}) :=
    hD.of_isPLHomeomorphOn (hD.isPolyhedron.isPLHomeomorphOn_prod_const 0)
  have hbaseA : D ×ˢ {(0 : ℝ)} ⊆ (boundaryComplex 3 A).space :=
    prod_left_endpoint_subset_boundaryComplex hD (by norm_num) A hAP
  obtain ⟨ρ, hρ, hfix⟩ := exists_isPLHomeomorphOn_eqOn_disk_of_boundaryComplex A L hA hL
    hbase hbaseA (hD.isPolyhedron.isPLHomeomorphOn_fst_prod_const 0) hDL
  rw [hAP] at hρ
  refine ⟨L.space, ρ, hρ, hLK, hmeet, fun x hx => hfix ⟨hx, rfl⟩, ?_⟩
  rintro z ⟨hzD, hzt, hzt1⟩
  have hzDom : z ∈ D ×ˢ Icc (0 : ℝ) 1 := ⟨hzD, hzt.le, hzt1⟩
  have hzL := hρ.bijOn.mapsTo hzDom
  refine ⟨hLK hzL, ?_⟩
  intro hzB
  have hzD' : ρ z ∈ D := hmeet ▸ ⟨hzL, hzB⟩
  have hyDom : (ρ z, (0 : ℝ)) ∈ D ×ˢ Icc (0 : ℝ) 1 := ⟨hzD', le_rfl, zero_le_one⟩
  have heq := hρ.bijOn.injOn hzDom hyDom (hfix (show (ρ z, (0 : ℝ)) ∈ D ×ˢ {0}
    from ⟨hzD', rfl⟩)).symm
  exact (ne_of_gt hzt) (congrArg Prod.snd heq)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DiskCollar.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BoundaryDiskNeighborhood.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
private theorem exists_boundary_manifold_neighborhood
    {n : ℕ} {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K) {D U : Set E}
    (hD : IsCompact D) (hDK : D ⊆ (boundaryComplex (n + 1) K).space)
    (hU : U ∈ 𝓝ˢ[K.space] D) :
    ∃ L : Geometry.SimplicialComplex ℝ E, L.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary (n + 1) L ∧ L.space ⊆ K.space ∧
      L.space ⊆ U ∧ D ⊆ (boundaryComplex (n + 1) L).space := by
  classical
  obtain ⟨O, hO, hDO, hOU⟩ := mem_nhdsSetWithin.mp hU
  have hDK' := hDK.trans (boundaryComplex_space_subset (n + 1) K)
  obtain ⟨K', L, hK', hfin, hL, hman, hLO, hnhds⟩ :=
    hK.exists_isSubdivision_neighborhood hD hDK' hO hDO
  have hLfin := hfin.subset hL
  let _ : Finite L.faces := hLfin.to_subtype
  have hLK : L.space ⊆ K.space := hK'.space_eq ▸ space_mono_of_faces_subset hL
  refine ⟨L, hLfin, hman, hLK, fun x hx => hOU ⟨hLO hx, hLK hx⟩, ?_⟩
  intro x hx
  exact inter_boundaryComplex_space_subset_of_subset K L hK hman hLK
    ⟨mem_of_mem_nhdsWithin (hDK' hx) (hnhds x hx), hDK hx⟩

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_isPLBall_inter_boundaryComplex_eq_subset
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {D U : Set E}
    (hD : IsPLBall 2 D) (hDK : D ⊆ (boundaryComplex 3 K).space)
    (hU : U ∈ 𝓝ˢ[K.space] D) :
    ∃ A : Geometry.SimplicialComplex ℝ E, A.faces.Finite ∧ IsPLBall 3 A.space ∧
      A.space ⊆ K.space ∧ A.space ⊆ U ∧ A.space ∩ (boundaryComplex 3 K).space = D ∧
      D ⊆ (boundaryComplex 3 A).space := by
  classical
  obtain ⟨L, hLfin, hL, hLK, hLU, hDL⟩ :=
    exists_boundary_manifold_neighborhood hK hD.isPolyhedron.isCompact hDK hU
  let _ : Finite L.faces := hLfin.to_subtype
  obtain ⟨A, hAfin, hA, hAL, hmeet, hDA⟩ := hL.exists_isPLBall_inter_boundaryComplex_eq hD hDL
  refine ⟨A, hAfin, hA, hAL.trans hLK, hAL.trans hLU, ?_, hDA⟩
  apply Subset.antisymm
  · rintro x ⟨hxA, hxK⟩
    exact hmeet ▸ ⟨hxA, inter_boundaryComplex_space_subset_of_subset K L hK hL hLK
      ⟨hAL hxA, hxK⟩⟩
  · intro x hx
    exact ⟨(hmeet.symm ▸ hx).1, hDK hx⟩

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_isPLBall_containing_boundary_disk_subset
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {D U : Set E}
    (hD : IsPLBall 2 D) (hDK : D ⊆ (boundaryComplex 3 K).space)
    (hU : U ∈ 𝓝ˢ[K.space] D) :
    ∃ C : Set E, IsPLBall 3 C ∧ C ⊆ K.space ∧ C ⊆ U ∧ D ⊆ C := by
  obtain ⟨A, _, hA, hAK, hAU, hmeet, _⟩ :=
    hK.exists_isPLBall_inter_boundaryComplex_eq_subset hD hDK hU
  exact ⟨A.space, hA, hAK, hAU, hmeet.symm.subset.trans inter_subset_left⟩

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_collar_of_boundary_disk_subset
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {D U : Set E}
    (hD : IsPLBall 2 D) (hDK : D ⊆ (boundaryComplex 3 K).space)
    (hU : U ∈ 𝓝ˢ[K.space] D) :
    ∃ (C : Set E) (ρ : E × ℝ → E),
      IsPLHomeomorphOn ρ (D ×ˢ Icc 0 1) C ∧ C ⊆ K.space ∧ C ⊆ U ∧
      C ∩ (boundaryComplex 3 K).space = D ∧ (∀ x ∈ D, ρ (x, 0) = x) ∧
      MapsTo ρ (D ×ˢ Ioc 0 1) (K.space \ (boundaryComplex 3 K).space) := by
  classical
  obtain ⟨L, hLfin, hL, hLK, hLU, hDL⟩ :=
    exists_boundary_manifold_neighborhood hK hD.isPolyhedron.isCompact hDK hU
  let _ : Finite L.faces := hLfin.to_subtype
  obtain ⟨C, ρ, hρ, hCL, hmeet, hfix, hpos⟩ := hL.exists_collar_of_boundary_disk hD hDL
  have hbd := inter_boundaryComplex_space_subset_of_subset K L hK hL hLK
  refine ⟨C, ρ, hρ, hCL.trans hLK, hCL.trans hLU, ?_, hfix, ?_⟩
  · apply Subset.antisymm
    · rintro x ⟨hxC, hxK⟩
      exact hmeet ▸ ⟨hxC, hbd ⟨hCL hxC, hxK⟩⟩
    · intro x hx
      exact ⟨(hmeet.symm ▸ hx).1, hDK hx⟩
  · intro z hz
    have h := hpos hz
    exact ⟨hLK h.1, fun hb => h.2 (hbd ⟨h.1, hb⟩)⟩

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_isPLHomeomorphOn_push_boundary_disk_subset
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {D U : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hDK : D ⊆ (boundaryComplex 3 K).space) (hU : U ∈ 𝓝ˢ[K.space] D) :
    ∃ (Q : Set E) (q : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q ∧ Q ⊆ K.space ∧ Q ⊆ U ∧
      q '' stdSimplexBoundary 2 = r '' stdSimplexBoundary 2 ∧
      Q ∩ (boundaryComplex 3 K).space = r '' stdSimplexBoundary 2 := by
  classical
  have hD : IsPLBall 2 D := ⟨r, hr⟩
  obtain ⟨L, hLfin, hL, hLK, hLU, hDL⟩ :=
    exists_boundary_manifold_neighborhood hK hD.isPolyhedron.isCompact hDK hU
  let _ : Finite L.faces := hLfin.to_subtype
  obtain ⟨Q, q, hq, hQL, hqb, hmeet⟩ := hL.exists_isPLHomeomorphOn_push_boundary_disk hr hDL
  refine ⟨Q, q, hq, hQL.trans hLK, hQL.trans hLU, hqb, ?_⟩
  apply Subset.antisymm
  · rintro x ⟨hxQ, hxK⟩
    exact hmeet ▸ ⟨hxQ, inter_boundaryComplex_space_subset_of_subset K L hK hL hLK
      ⟨hQL hxQ, hxK⟩⟩
  · intro x hx
    refine ⟨(hmeet.symm ▸ hx).1, hDK ?_⟩
    obtain ⟨z, hz, rfl⟩ := hx
    exact hr.bijOn.mapsTo hz.1

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BoundaryDiskNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CollarExtension.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
private theorem exists_collar_extension_of_isPLBall_bottom_union_sides
    (K R : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite R.faces]
    (hK : IsPLBall 2 K.space) (hR : IsCombinatorialManifoldWithBoundary 3 R)
    {B P W U : Set E} (hP : IsPolyhedron P) (hKB : K.space ⊆ B)
    {a b : ℝ} (hab : a < b) {ρ : E × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ (P ×ˢ Icc a b) W)
    (hbottom : ∀ x ∈ P, ρ (x, a) = x) (hWB : W ∩ B = P)
    (hmeet : K.space ∩ P ⊆ (boundaryComplex 2 K).space)
    (hpatch : IsPLBall 2 (K.space ×ˢ {a} ∪ (K.space ∩ P) ×ˢ Icc a b))
    (hattach : K.space ∪ ρ '' ((K.space ∩ P) ×ˢ Icc a b) ⊆ (boundaryComplex 3 R).space)
    (hWR : W ∩ R.space ⊆ (boundaryComplex 3 R).space)
    (hBR : B ∩ R.space ⊆ (boundaryComplex 3 R).space)
    (hU : U ∈ 𝓝ˢ[R.space] (K.space ∪ ρ '' ((K.space ∩ P) ×ˢ Icc a b))) :
    ∃ (C : Set E) (σ : E × ℝ → E) (R' : Geometry.SimplicialComplex ℝ E),
      IsPLBall 3 C ∧ C ⊆ R.space ∧ C ⊆ U ∧
      IsPLHomeomorphOn σ ((P ∪ K.space) ×ˢ Icc a b) (W ∪ C) ∧
      EqOn σ ρ (P ×ˢ Icc a b) ∧ (∀ x ∈ P ∪ K.space, σ (x, a) = x) ∧
      (W ∪ C) ∩ B = P ∪ K.space ∧
      MapsTo σ ((P ∪ K.space) ×ˢ Ioc a b) ((W ∪ C) \ B) ∧
      R'.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 R' ∧
      R'.space = closure (R.space \ C) ∧
      (W ∪ C) ∩ R'.space ⊆ (boundaryComplex 3 R').space ∧
      B ∩ R'.space ⊆ (boundaryComplex 3 R').space ∧
      IsPLHomeomorphOn σ (K.space ×ˢ Icc a b) C ∧
      C ∩ (boundaryComplex 3 R).space =
        σ '' (K.space ×ˢ {a} ∪ (K.space ∩ P) ×ˢ Icc a b) ∧
      C ∩ B = K.space ∧ W ∩ C = ρ '' ((K.space ∩ P) ×ˢ Icc a b) := by
  obtain ⟨g, hg, -, -⟩ := exists_isPLHomeomorphOn_bottom_union_collar_sides
    hP hK.isPolyhedron hKB hab hρ hbottom hWB
  have hmodified := hpatch.of_isPLHomeomorphOn hg
  obtain ⟨L, hLfin, hL, hLR, hLU, hLmeet, hattachL⟩ :=
    hR.exists_isPLBall_inter_boundaryComplex_eq_subset hmodified hattach hU
  let _ : Finite L.faces := hLfin.to_subtype
  obtain ⟨G, hG, hGb, hGs⟩ := exists_isPLHomeomorphOn_prism_eqOn_collar_sides_of_isPLBall
    K hK hP hKB hab hρ hbottom hWB hmeet hpatch L hL hattachL
  have hsideW : ρ '' ((K.space ∩ P) ×ˢ Icc a b) ⊆ W :=
    (image_mono (prod_mono inter_subset_right Subset.rfl)).trans hρ.image_eq.subset
  have hWL : W ∩ L.space = ρ '' ((K.space ∩ P) ×ˢ Icc a b) := by
    apply Subset.antisymm
    · rintro x ⟨hxW, hxL⟩
      have hx := hLmeet.subset ⟨hxL, hWR ⟨hxW, hLR hxL⟩⟩
      rcases hx with hxK | hxside
      · have hxP : x ∈ P := hWB ▸ ⟨hxW, hKB hxK⟩
        exact ⟨(x, a), ⟨⟨hxK, hxP⟩, le_rfl, hab.le⟩, hbottom x hxP⟩
      · exact hxside
    · intro x hx
      exact ⟨hsideW hx, (hLmeet.symm.subset (Or.inr hx)).1⟩
  have hLB : L.space ∩ B = K.space := by
    apply Subset.antisymm
    · rintro x ⟨hxL, hxB⟩
      have hx := hLmeet.subset ⟨hxL, hBR ⟨hxB, hLR hxL⟩⟩
      rcases hx with hxK | hxside
      · exact hxK
      · obtain ⟨z, hz, hzx⟩ := hxside
        have hxP : x ∈ P := hWB ▸ ⟨hsideW ⟨z, hz, hzx⟩, hxB⟩
        have hzEq : z = (x, a) := hρ.bijOn.injOn ⟨hz.1.2, hz.2⟩
          ⟨hxP, le_rfl, hab.le⟩ (hzx.trans (hbottom x hxP).symm)
        simpa only [hzEq] using hz.1.1
    · intro x hx
      exact ⟨(hLmeet.symm.subset (Or.inl hx)).1, hKB hx⟩
  have hprodinter : (P ×ˢ Icc a b) ∩ (K.space ×ˢ Icc a b) =
      (K.space ∩ P) ×ˢ Icc a b := by
    rw [← inter_prod, inter_comm P K.space]
  have hagree : EqOn ρ G ((P ×ˢ Icc a b) ∩ (K.space ×ˢ Icc a b)) := by
    rw [hprodinter]
    exact hGs.symm
  have hsurj : SurjOn ρ ((P ×ˢ Icc a b) ∩ (K.space ×ˢ Icc a b)) (W ∩ L.space) := by
    rw [hprodinter, hWL]
    rintro y ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  have hI := (isPLBall_Icc hab).isPolyhedron
  obtain ⟨σ, hσ, hσρ, hσG⟩ := exists_isPLHomeomorphOn_union
    (hP.prod hI) (hK.isPolyhedron.prod hI) hρ hG hagree hsurj
  rw [← union_prod] at hσ
  have hbase : ∀ x ∈ P ∪ K.space, σ (x, a) = x := by
    intro x hx
    rcases hx with hx | hx
    · exact (hσρ ⟨hx, le_rfl, hab.le⟩).trans (hbottom x hx)
    · exact (hσG ⟨hx, le_rfl, hab.le⟩).trans (hGb ⟨hx, rfl⟩)
  have htrace : (W ∪ L.space) ∩ B = P ∪ K.space := by
    rw [union_inter_distrib_right, hWB, hLB]
  have hpositive : MapsTo σ ((P ∪ K.space) ×ˢ Ioc a b) ((W ∪ L.space) \ B) := by
    intro z hz
    have hzW := hσ.bijOn.mapsTo ⟨hz.1, hz.2.1.le, hz.2.2⟩
    refine ⟨hzW, ?_⟩
    intro hzB
    have hxbase : σ z ∈ P ∪ K.space := htrace ▸ ⟨hzW, hzB⟩
    have heq : z = (σ z, a) := hσ.bijOn.injOn ⟨hz.1, hz.2.1.le, hz.2.2⟩
      ⟨hxbase, le_rfl, hab.le⟩ (hbase (σ z) hxbase).symm
    exact hz.2.1.ne' (congrArg Prod.snd heq)
  have hLdisk : IsPLBall 2 (L.space ∩ (boundaryComplex 3 R).space) :=
    hLmeet.symm ▸ hmodified
  obtain ⟨R', hR'fin, hR', hR'space⟩ :=
    hR.exists_isCombinatorialManifoldWithBoundary_closure_sdiff hL hLR hLdisk
  let _ : Finite R'.faces := hR'fin.to_subtype
  have hR'sub : R'.space ⊆ R.space := by
    rw [hR'space]
    exact closure_minimal sdiff_subset (isPolyhedron_space R).isClosed
  have hboundary := inter_boundaryComplex_space_subset_of_subset R R' hR hR' hR'sub
  have hLR' := inter_space_complement_subset_boundaryComplex R L R' hR
    hL.isCombinatorialManifoldWithBoundary hLR hR' hR'space
  have hWR' : (W ∪ L.space) ∩ R'.space ⊆ (boundaryComplex 3 R').space := by
    rintro x ⟨hxW | hxL, hxR'⟩
    · exact hboundary ⟨hxR', hWR ⟨hxW, hR'sub hxR'⟩⟩
    · exact hLR' ⟨hxL, hxR'⟩
  have hBR' : B ∩ R'.space ⊆ (boundaryComplex 3 R').space := by
    rintro x ⟨hxB, hxR'⟩
    exact hboundary ⟨hxR', hBR ⟨hxB, hR'sub hxR'⟩⟩
  have hbottomImage : σ '' (K.space ×ˢ {a}) = K.space := by
    apply Subset.antisymm
    · rintro x ⟨z, hz, rfl⟩
      have heq : z = (z.1, a) := Prod.ext rfl hz.2
      rw [heq, hbase z.1 (Or.inr hz.1)]
      exact hz.1
    · intro x hx
      exact ⟨(x, a), ⟨hx, rfl⟩, hbase x (Or.inr hx)⟩
  have hsideImage : σ '' ((K.space ∩ P) ×ˢ Icc a b) =
      ρ '' ((K.space ∩ P) ×ˢ Icc a b) :=
    (hσρ.mono (prod_mono inter_subset_right Subset.rfl)).image_eq
  have hattachImage : L.space ∩ (boundaryComplex 3 R).space =
      σ '' (K.space ×ˢ {a} ∪ (K.space ∩ P) ×ˢ Icc a b) := by
    rw [image_union, hbottomImage, hsideImage]
    exact hLmeet
  exact ⟨L.space, σ, R', hL, hLR, hLU, hσ, hσρ, hbase, htrace, hpositive,
    hR'fin, hR', hR'space, hWR', hBR', hG.congr hσG, hattachImage, hLB, hWL⟩

open Classical in
theorem exists_collar_extension_of_boundary_arcs {ι : Type*}
    (K R : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite R.faces]
    (hK : IsPLBall 2 K.space) (hR : IsCombinatorialManifoldWithBoundary 3 R)
    {B P W U : Set E} (hP : IsPolyhedron P) (hKB : K.space ⊆ B)
    {a b : ℝ} (hab : a < b) {ρ : E × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ (P ×ˢ Icc a b) W)
    (hbottom : ∀ x ∈ P, ρ (x, a) = x) (hWB : W ∩ B = P)
    (d : Finset ι) (A : ι → Set E) (hA : ∀ i ∈ d, IsPLBall 1 (A i))
    (hAB : ∀ i ∈ d, A i ⊆ (boundaryComplex 2 K).space)
    (hcover : (⋃ i ∈ d, A i) = K.space ∩ P)
    (hattach : K.space ∪ ρ '' ((K.space ∩ P) ×ˢ Icc a b) ⊆ (boundaryComplex 3 R).space)
    (hWR : W ∩ R.space ⊆ (boundaryComplex 3 R).space)
    (hBR : B ∩ R.space ⊆ (boundaryComplex 3 R).space)
    (hU : U ∈ 𝓝ˢ[R.space] (K.space ∪ ρ '' ((K.space ∩ P) ×ˢ Icc a b))) :
    ∃ (C : Set E) (σ : E × ℝ → E) (R' : Geometry.SimplicialComplex ℝ E),
      IsPLBall 3 C ∧ C ⊆ R.space ∧ C ⊆ U ∧
      IsPLHomeomorphOn σ ((P ∪ K.space) ×ˢ Icc a b) (W ∪ C) ∧
      EqOn σ ρ (P ×ˢ Icc a b) ∧ (∀ x ∈ P ∪ K.space, σ (x, a) = x) ∧
      (W ∪ C) ∩ B = P ∪ K.space ∧
      MapsTo σ ((P ∪ K.space) ×ˢ Ioc a b) ((W ∪ C) \ B) ∧
      R'.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 R' ∧
      R'.space = closure (R.space \ C) ∧
      (W ∪ C) ∩ R'.space ⊆ (boundaryComplex 3 R').space ∧
      B ∩ R'.space ⊆ (boundaryComplex 3 R').space ∧
      IsPLHomeomorphOn σ (K.space ×ˢ Icc a b) C ∧
      C ∩ (boundaryComplex 3 R).space =
        σ '' (K.space ×ˢ {a} ∪ (K.space ∩ P) ×ˢ Icc a b) ∧
      C ∩ B = K.space ∧ W ∩ C = ρ '' ((K.space ∩ P) ×ˢ Icc a b) := by
  have hmeet : K.space ∩ P ⊆ (boundaryComplex 2 K).space := by
    rw [← hcover]
    exact iUnion₂_subset hAB
  have hpatch := isPLBall_prism_bottom_union_strips K hK hab d A hA hAB
  rw [hcover] at hpatch
  exact exists_collar_extension_of_isPLBall_bottom_union_sides K R hK hR hP hKB hab
    hρ hbottom hWB hmeet hpatch hattach hWR hBR hU

open Classical in
theorem exists_collar_extension_of_boundary
    (K R : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite R.faces]
    (hK : IsPLBall 2 K.space) (hR : IsCombinatorialManifoldWithBoundary 3 R)
    {B P W U : Set E} (hP : IsPolyhedron P) (hKB : K.space ⊆ B)
    {a b : ℝ} (hab : a < b) {ρ : E × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ (P ×ˢ Icc a b) W)
    (hbottom : ∀ x ∈ P, ρ (x, a) = x) (hWB : W ∩ B = P)
    (hmeet : K.space ∩ P = (boundaryComplex 2 K).space)
    (hattach : K.space ∪ ρ '' ((K.space ∩ P) ×ˢ Icc a b) ⊆ (boundaryComplex 3 R).space)
    (hWR : W ∩ R.space ⊆ (boundaryComplex 3 R).space)
    (hBR : B ∩ R.space ⊆ (boundaryComplex 3 R).space)
    (hU : U ∈ 𝓝ˢ[R.space] (K.space ∪ ρ '' ((K.space ∩ P) ×ˢ Icc a b))) :
    ∃ (C : Set E) (σ : E × ℝ → E) (R' : Geometry.SimplicialComplex ℝ E),
      IsPLBall 3 C ∧ C ⊆ R.space ∧ C ⊆ U ∧
      IsPLHomeomorphOn σ ((P ∪ K.space) ×ˢ Icc a b) (W ∪ C) ∧
      EqOn σ ρ (P ×ˢ Icc a b) ∧ (∀ x ∈ P ∪ K.space, σ (x, a) = x) ∧
      (W ∪ C) ∩ B = P ∪ K.space ∧
      MapsTo σ ((P ∪ K.space) ×ˢ Ioc a b) ((W ∪ C) \ B) ∧
      R'.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 R' ∧
      R'.space = closure (R.space \ C) ∧
      (W ∪ C) ∩ R'.space ⊆ (boundaryComplex 3 R').space ∧
      B ∩ R'.space ⊆ (boundaryComplex 3 R').space ∧
      IsPLHomeomorphOn σ (K.space ×ˢ Icc a b) C ∧
      C ∩ (boundaryComplex 3 R).space =
        σ '' (K.space ×ˢ {a} ∪ (K.space ∩ P) ×ˢ Icc a b) ∧
      C ∩ B = K.space ∧ W ∩ C = ρ '' ((K.space ∩ P) ×ˢ Icc a b) := by
  have hpatch : IsPLBall 2 (K.space ×ˢ {a} ∪ (K.space ∩ P) ×ˢ Icc a b) := by
    rw [hmeet]
    exact isPLBall_prism_bottom_union_side K hK hab
  exact exists_collar_extension_of_isPLBall_bottom_union_sides K R hK hR hP hKB hab
    hρ hbottom hWB hmeet.subset hpatch hattach hWR hBR hU

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CollarExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCollar.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_isPLHomeomorphOn_surface_prod_Icc
    (K H : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite H.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hH : IsCombinatorialManifoldWithBoundary 2 H)
    (hHK : H.space ⊆ (boundaryComplex 3 K).space) {a b : ℝ} (hab : a < b) :
    ∃ (W : Set E) (ρ : E × ℝ → E) (R : Geometry.SimplicialComplex ℝ E),
      IsPolyhedron W ∧ W ⊆ K.space ∧ IsPLHomeomorphOn ρ (H.space ×ˢ Icc a b) W ∧
      (∀ x ∈ H.space, ρ (x, a) = x) ∧ W ∩ (boundaryComplex 3 K).space = H.space ∧
      MapsTo ρ (H.space ×ˢ Ioc a b) (K.space \ (boundaryComplex 3 K).space) ∧
      R.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 R ∧
      R.space = closure (K.space \ W) ∧
      W ∩ R.space ⊆ (boundaryComplex 3 R).space ∧
      (boundaryComplex 3 K).space ∩ R.space ⊆ (boundaryComplex 3 R).space := by
  let V := {v : E // ({v} : Finset E) ∈ H.faces}
  let _ : Finite V :=
    (Set.Finite.preimage Finset.singleton_injective.injOn (Set.toFinite H.faces)).to_subtype
  let _ : Fintype V := Fintype.ofFinite V
  let D : V → Geometry.SimplicialComplex ℝ E := fun v => dualCell H {v.1} v.2
  let _ (v : V) : Finite (D v).faces := (dualCell_faces_finite H v.2).to_subtype
  let P : Finset V → Set E := fun d => ⋃ v ∈ d, (D v).space
  have hD : ∀ v : V, IsPLBall 2 (D v).space := fun v =>
    hH.isPLBall_dualCell H v.2 (k := 0) (Finset.card_singleton v.1) (by norm_num)
  have hDB : ∀ v : V, (D v).space ⊆ (boundaryComplex 3 K).space := by
    intro v x hx
    apply hHK
    rw [← iUnion_dualCell_singleton_space H]
    exact mem_iUnion.mpr ⟨v, hx⟩
  have hPempty : P ∅ = ∅ := by simp [P]
  have hPinsert : ∀ (v : V) (d : Finset V), P (insert v d) = P d ∪ (D v).space := by
    intro v d
    simp [P, union_comm]
  have hP : ∀ d : Finset V, IsPolyhedron (P d) := by
    intro d
    induction d using Finset.induction_on with
    | empty => rw [hPempty]; exact IsPolyhedron.empty
    | @insert v d hv ih => rw [hPinsert]; exact ih.union (hD v).isPolyhedron
  have hind : ∀ d : Finset V,
      ∃ (W : Set E) (ρ : E × ℝ → E) (R : Geometry.SimplicialComplex ℝ E),
        IsPolyhedron W ∧ W ⊆ K.space ∧ IsPLHomeomorphOn ρ (P d ×ˢ Icc a b) W ∧
        (∀ x ∈ P d, ρ (x, a) = x) ∧ W ∩ (boundaryComplex 3 K).space = P d ∧
        R.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 R ∧
        R.space = closure (K.space \ W) ∧
        W ∩ R.space ⊆ (boundaryComplex 3 R).space ∧
        (boundaryComplex 3 K).space ∩ R.space ⊆ (boundaryComplex 3 R).space ∧
        ∀ v ∉ d, (D v).space ∪ ρ '' (((D v).space ∩ P d) ×ˢ Icc a b) ⊆
          (boundaryComplex 3 R).space := by
    intro d
    induction d using Finset.induction_on with
    | empty =>
      refine ⟨∅, fun _ => 0, K, IsPolyhedron.empty, empty_subset _, ?_, ?_, ?_,
        Set.toFinite K.faces, hK, ?_, ?_, ?_, ?_⟩
      · rw [hPempty, empty_prod]
        exact ⟨by simp [BijOn, MapsTo, InjOn, SurjOn], fun _ hx => hx.elim, fun _ hx => hx.elim⟩
      · simp only [hPempty, mem_empty_iff_false, false_implies, implies_true]
      · simp [hPempty]
      · simp only [sdiff_empty, (isPolyhedron_space K).isClosed.closure_eq]
      · simp only [empty_inter, empty_subset]
      · exact inter_subset_left
      · intro v _
        simpa only [hPempty, inter_empty, empty_prod, image_empty, union_empty] using hDB v
    | @insert v d hv ih =>
      obtain ⟨W, ρ, R, hW, hWK, hρ, hbottom, hWB, hRfin, hR, hRspace,
        hWR, hBR, hfuture⟩ := ih
      let _ : Finite R.faces := hRfin.to_subtype
      obtain ⟨e, -, hE, hcover⟩ :=
        hH.exists_boundary_arcs_cover_inter_dualCell_iUnion H d hv
      obtain ⟨C, σ, R', hC, hCR, -, hσ, hσρ, hbase, htrace, -, hR'fin, hR', hR'space,
        hWR', hBR', hσC, hCtrace, hCB, hWC⟩ :=
        exists_collar_extension_of_boundary_arcs (D v) R (hD v) hR (hP d) (hDB v) hab
          hρ hbottom hWB e (fun w => (D v).space ∩ (D w).space)
          (fun w hw => (hE w hw).1) (fun w hw => (hE w hw).2) hcover
          (hfuture v hv) hWR hBR (U := univ) Filter.univ_mem
      let _ : Finite R'.faces := hR'fin.to_subtype
      have hRK : R.space ⊆ K.space := by
        rw [hRspace]
        exact closure_minimal sdiff_subset (isPolyhedron_space K).isClosed
      have hR'global : R'.space = closure (K.space \ (W ∪ C)) := by
        rw [hR'space, hRspace]
        have heq : closure (closure (K.space \ W) \ C) = closure ((K.space \ W) \ C) := by
          apply Subset.antisymm
          · apply closure_minimal _ isClosed_closure
            have h := closure_sdiff (s := K.space \ W) (t := C)
            rwa [hC.isPolyhedron.isClosed.closure_eq] at h
          · exact closure_mono (sdiff_subset_sdiff_left subset_closure)
        rw [heq, sdiff_sdiff]
      refine ⟨W ∪ C, σ, R', hW.union hC.isPolyhedron, union_subset hWK (hCR.trans hRK),
        ?_, ?_, ?_, hR'fin, hR', hR'global, hWR', hBR', ?_⟩
      · rwa [hPinsert]
      · rwa [hPinsert]
      · rwa [hPinsert]
      · intro u hu
        have hud : u ∉ d := fun hud => hu (Finset.mem_insert_of_mem hud)
        have huv : u ≠ v := fun heq => hu (heq ▸ Finset.mem_insert_self v d)
        have huv' : u.1 ≠ v.1 := fun heq => huv (Subtype.ext heq)
        have hJD : IsPLBall 1 ((D u).space ∩ (D v).space) ∨
            Disjoint (D u).space (D v).space := by
          by_cases hface : ({u.1, v.1} : Finset E) ∈ H.faces
          · exact Or.inl (hH.isPLBall_inter_dualCell_singleton H u.2 v.2 huv' hface)
          · exact Or.inr (disjoint_dualCell_space H u.2 v.2 (by
              simpa only [Finset.singleton_union] using hface))
        have hJDb : (D u).space ∩ (D v).space ⊆ (boundaryComplex 2 (D v)).space := by
          rcases hJD with hball | hdis
          · have hface := union_mem_faces_of_nonempty_dualCell_inter H u.2 v.2 hball.nonempty
            rw [inter_comm]
            exact hH.inter_dualCell_singleton_subset_boundaryComplex H v.2 u.2 huv'.symm
              (by simpa only [Finset.singleton_union, Finset.pair_comm] using hface)
          · rw [hdis.inter_eq]
            exact empty_subset _
        obtain ⟨e', -, hE', hcover'⟩ :=
          hH.exists_boundary_arcs_cover_inter_dualCell_iUnion H d hud
        obtain ⟨G, hGfin, hGspace⟩ := hC.isPolyhedron.exists_simplicialComplex
        let _ : Finite G.faces := hGfin.to_subtype
        have hpersist := collar_disk_subset_boundaryComplex_complement (D v) R G R'
          (hD v) hR (hGspace.symm ▸ hCR) hR' (hGspace.symm ▸ hR'space)
          (hP d) (hD u) (hDB u) hJD hJDb
          (hH.finite_inter_dualCell_singleton_iUnion H d huv hud hv)
          e' (fun w => (D u).space ∩ (D w).space) (fun w hw => (hE' w hw).1) hcover'
          hab hρ (hGspace.symm ▸ hσC) hσρ (hfuture u hud)
          (hGspace.symm ▸ hCtrace) (hGspace.symm ▸ hCB) (hGspace.symm ▸ hWC)
        rwa [hPinsert]
  have hPall : P Finset.univ = H.space := by
    simp only [P, Finset.mem_univ, iUnion_true]
    exact iUnion_dualCell_singleton_space H
  obtain ⟨W, ρ, R, hW, hWK, hρ, hbottom, hWB, hRfin, hR, hRspace, hWR, hBR, -⟩ :=
    hind Finset.univ
  rw [hPall] at hρ hbottom hWB
  refine ⟨W, ρ, R, hW, hWK, hρ, hbottom, hWB, ?_, hRfin, hR, hRspace, hWR, hBR⟩
  intro z hz
  have hzW := hρ.bijOn.mapsTo ⟨hz.1, hz.2.1.le, hz.2.2⟩
  refine ⟨hWK hzW, ?_⟩
  intro hzB
  have hxbase : ρ z ∈ H.space := hWB ▸ ⟨hzW, hzB⟩
  have heq : z = (ρ z, a) := hρ.bijOn.injOn ⟨hz.1, hz.2.1.le, hz.2.2⟩
    ⟨hxbase, le_rfl, hab.le⟩ (hbottom (ρ z) hxbase).symm
  exact hz.2.1.ne' (congrArg Prod.snd heq)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCollar.lean ======
