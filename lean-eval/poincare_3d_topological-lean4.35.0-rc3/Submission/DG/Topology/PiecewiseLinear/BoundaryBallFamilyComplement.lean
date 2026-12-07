-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/BoundaryBallReplacement.lean, DifferentialGeometry/Topology/PiecewiseLinear/BoundaryBallComplement.lean, DifferentialGeometry/Topology/PiecewiseLinear/BoundaryBallFamilyComplement.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.ManifoldComplement
import Submission.DG.Topology.PiecewiseLinear.ManifoldSubcomplexBoundary
import Submission.DG.Topology.PiecewiseLinear.BallReplacement
import Submission.DG.Topology.PiecewiseLinear.ExistsIsPLBallSupersetOfExteriorCompression
import Submission.DG.Topology.PiecewiseLinear.ManifoldInteriorDensity
import Submission.DG.Topology.PiecewiseLinear.BallDensity
import Submission.DG.Topology.PiecewiseLinear.SurfaceSplitDerivedCellBase

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BoundaryBallReplacement.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_isPLHomeomorphOn_boundary_complement
    (K A R : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces] [Finite R.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hA : IsPLBall 3 A.space)
    (hAK : A.space ⊆ K.space) (hD : IsPLBall 2 (A.space ∩ (boundaryComplex 3 K).space))
    (hR : IsCombinatorialManifoldWithBoundary 3 R) (hRspace : R.space = closure (K.space \ A.space))
        :
    ∃ H : E → E, IsPLHomeomorphOn H (boundaryComplex 3 K).space (boundaryComplex 3 R).space ∧
      EqOn H id (closure ((boundaryComplex 3 K).space \ A.space)) := by
  classical
  let B := boundaryComplex 3 K
  let S := (boundaryComplex 3 A).space
  let D := A.space ∩ B.space
  let P := closure (B.space \ A.space)
  let Q := closure (S \ D)
  let _ : Finite B.faces := (boundaryComplex_faces_finite 3 K).to_subtype
  have hB : IsCombinatorialManifold 2 B := isCombinatorialManifold_boundaryComplex K hK
  have hS : IsPLSphere 2 S := isPLSphere_boundaryComplex_space_of_isPLBall A hA
  have hDS : D ⊆ S := inter_boundaryComplex_space_subset_of_subset K A hK
    hA.isCombinatorialManifoldWithBoundary hAK
  have hDB : D ⊆ B.space := inter_subset_right
  have hdiff : B.space \ A.space = B.space \ D := by
    ext x
    simp only [D, mem_sdiff, mem_inter_iff]
    tauto
  obtain ⟨r, hr⟩ := hD
  have hPQ : P ∩ D = r '' stdSimplexBoundary 2 := by
    change closure (B.space \ A.space) ∩ D = _
    rw [hdiff, inter_comm]
    exact hB.inter_closure_sdiff_eq_image_stdSimplexBoundary B hr hDB
  have hQD : Q ∩ D = r '' stdSimplexBoundary 2 := by
    rw [inter_comm]
    exact hS.inter_closure_sdiff_eq_image_stdSimplexBoundary hr hDS
  have hQ : IsPLBall 2 Q := hS.isPLBall_closure_sdiff ⟨r, hr⟩ hDS
  obtain ⟨q, hq⟩ := hQ
  have hqJ : q '' stdSimplexBoundary 2 = r '' stdSimplexBoundary 2 :=
    (hS.image_stdSimplexBoundary_complement ⟨r, hr⟩ hDS hq).trans hQD
  have hPB : P ⊆ B.space := closure_minimal sdiff_subset (isPolyhedron_space B).isClosed
  have hQA : Q ⊆ A.space := (closure_minimal sdiff_subset hS.isPolyhedron.isClosed).trans
    (boundaryComplex_space_subset 3 A)
  have hPR : P ∩ Q = r '' stdSimplexBoundary 2 := by
    apply Subset.antisymm
    · rintro x ⟨hxP, hxQ⟩
      exact hQD.subset ⟨hxQ, hQA hxQ, hPB hxP⟩
    · intro x hx
      exact ⟨(hPQ.symm.subset hx).1, (hQD.symm.subset hx).1⟩
  have hPD : P ∪ D = B.space := by
    apply Subset.antisymm (union_subset hPB hDB)
    intro x hx
    by_cases hxD : x ∈ D
    · exact Or.inr hxD
    · exact Or.inl (subset_closure ⟨hx, fun hxA => hxD ⟨hxA, hx⟩⟩)
  have hdiff' : S \ B.space = S \ D := by
    ext x
    constructor
    · rintro ⟨hxS, hxB⟩
      exact ⟨hxS, fun hxD => hxB hxD.2⟩
    · rintro ⟨hxS, hxD⟩
      exact ⟨hxS, fun hxB => hxD ⟨boundaryComplex_space_subset 3 A hxS, hxB⟩⟩
  have hnew : (boundaryComplex 3 R).space = P ∪ Q := by
    rw [boundaryComplex_space_of_closure_sdiff K A R hK
      hA.isCombinatorialManifoldWithBoundary hAK hR hRspace]
    exact congrArg (P ∪ ·) (congrArg closure hdiff')
  have hP : IsPolyhedron P := (isPolyhedron_space B).closure_sdiff (isPolyhedron_space A)
  obtain ⟨H, hH, hfix⟩ := exists_isPLHomeomorphOn_replace_ball hP hr hq rfl hqJ hPQ hPR
  rw [hPD, ← hnew] at hH
  exact ⟨H, hH, hfix⟩

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_isPLHomeomorphOn_boundary_complement
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hA : IsPLBall 3 A.space)
    (hAK : A.space ⊆ K.space) (hD : IsPLBall 2 (A.space ∩ (boundaryComplex 3 K).space)) :
    ∃ (R : Geometry.SimplicialComplex ℝ E) (H : E → E), R.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 3 R ∧ R.space = closure (K.space \ A.space) ∧
      IsPLHomeomorphOn H (boundaryComplex 3 K).space (boundaryComplex 3 R).space ∧
      EqOn H id (closure ((boundaryComplex 3 K).space \ A.space)) := by
  obtain ⟨R, hRfin, hR, hRspace⟩ :=
    hK.exists_isCombinatorialManifoldWithBoundary_closure_sdiff hA hAK hD
  let _ : Finite R.faces := hRfin.to_subtype
  obtain ⟨H, hH, hfix⟩ :=
    DifferentialGeometry.Topology.PiecewiseLinear.exists_isPLHomeomorphOn_boundary_complement
      K A R hK hA hAK hD hR hRspace
  exact ⟨R, H, hRfin, hR, hRspace, hH, hfix⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BoundaryBallReplacement.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BoundaryBallComplement.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable local instance boundaryBallComplementDecidableEq :
    DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _

open Classical in
theorem IsCombinatorialManifoldWithBoundary.isPLBall_of_isPLSphere_boundaryComplex
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hB : IsPLSphere 2 (boundaryComplex 3 K).space) : IsPLBall 3 K.space := by
  have hfront : frontier K.space = (boundaryComplex 3 K).space :=
    frontier_space_eq_boundaryComplex_space hK
  have hopen : IsOpen (K.space \ (boundaryComplex 3 K).space) := by
    rw [← hfront, self_sdiff_frontier]
    exact isOpen_interior
  have hne : (K.space \ (boundaryComplex 3 K).space).Nonempty :=
    closure_nonempty_iff.mp ((hB.nonempty.mono (boundaryComplex_space_subset 3 K)).mono
      hK.space_subset_closure_sdiff_boundaryComplex_space)
  exact (hB.isPLBall_of_isOpen_sdiff (isPolyhedron_space K).isCompact
    (boundaryComplex_space_subset 3 K) hopen hne).1

open Classical in
theorem isPLBall_closure_sdiff_of_boundary_disk_euclidean
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    (hK : IsPLBall 3 K.space) {A : Set (EuclideanSpace ℝ (Fin 3))}
    (hA : IsPLBall 3 A) (hAK : A ⊆ K.space)
    (hD : IsPLBall 2 (A ∩ (boundaryComplex 3 K).space)) :
    IsPLBall 3 (closure (K.space \ A)) := by
  obtain ⟨C, hCfin, hCspace⟩ := hA.isPolyhedron.exists_simplicialComplex
  let _ : Finite C.faces := hCfin.to_subtype
  obtain ⟨R, H, hRfin, hR, hRspace, hH, -⟩ :=
    hK.isCombinatorialManifoldWithBoundary.exists_isPLHomeomorphOn_boundary_complement K C
      (hCspace.symm ▸ hA) (hCspace.symm ▸ hAK) (by rw [hCspace]; exact hD)
  let _ : Finite R.faces := hRfin.to_subtype
  have hsphere := (isPLSphere_boundaryComplex_space_of_isPLBall K hK).of_isPLHomeomorphOn hH
  have hball := hR.isPLBall_of_isPLSphere_boundaryComplex R hsphere
  simpa only [hRspace, hCspace] using hball

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem isPLBall_closure_sdiff_of_boundary_disk
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLBall 3 K.space)
    {A : Set E} (hA : IsPLBall 3 A) (hAK : A ⊆ K.space)
    (hD : IsPLBall 2 (A ∩ (boundaryComplex 3 K).space)) :
    IsPLBall 3 (closure (K.space \ A)) := by
  classical
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  obtain ⟨T, hT, hcard, -, -, -⟩ := exists_affineIndependent_openSimplex_subset
    (n := 2) (by simp) (0 : EuclideanSpace ℝ (Fin 3)) Filter.univ_mem
  let R := simplexComplex T hT
  let _ : Finite R.faces := (simplexComplex_faces_finite T hT).to_subtype
  have hRspace : R.space = convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 3))) :=
    simplexComplex_space T hT (Finset.card_pos.mp (by omega))
  have hR : IsPLBall 3 R.space := hRspace.symm ▸
    isPLBall_convexHull_of_affineIndependent T hT hcard
  obtain ⟨f, hf⟩ := hK
  obtain ⟨g, hg⟩ := hR
  have hK : IsPLBall 3 K.space := ⟨f, hf⟩
  have hR : IsPLBall 3 R.space := ⟨g, hg⟩
  let u := g ∘ Function.invFunOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 4))
  have hu : IsPLHomeomorphOn u K.space R.space := hf.symm.trans hg
  have hA' := hA.of_isPLHomeomorphOn (hu.restrict hA.isPolyhedron hAK)
  have hD' : IsPLBall 2 ((u '' A) ∩ (boundaryComplex 3 R).space) := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn K R
      hK.isCombinatorialManifoldWithBoundary hu,
      ← hu.bijOn.injOn.image_inter hAK (boundaryComplex_space_subset 3 K)]
    exact hD.of_isPLHomeomorphOn
      (hu.restrict hD.isPolyhedron (inter_subset_left.trans hAK))
  have hball := isPLBall_closure_sdiff_of_boundary_disk_euclidean R hR hA'
    ((image_mono hAK).trans hu.image_eq.subset) hD'
  have himage : u '' closure (K.space \ A) = closure (R.space \ u '' A) := by
    rw [hu.image_closure hK.isPolyhedron.isCompact sdiff_subset,
      hu.bijOn.injOn.image_sdiff_subset hAK, hu.image_eq]
  rw [← himage] at hball
  exact hball.of_isPLHomeomorphOn (hu.restrict
    (hK.isPolyhedron.closure_sdiff hA.isPolyhedron)
    (closure_minimal sdiff_subset hK.isPolyhedron.isClosed)).symm

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BoundaryBallComplement.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BoundaryBallFamilyComplement.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLBall.closure_sdiff_eq_of_inter_isPLBall {n m : ℕ} {A B : Set E}
    (hA : IsPLBall (n + 1) A) (hI : IsPLBall m (A ∩ B)) (hm : m < n + 1) :
    closure (A \ B) = A := by
  have heq : A \ B = A \ (A ∩ B) := by ext x; simp only [mem_sdiff, mem_inter_iff]; tauto
  rw [heq]
  exact hA.closure_sdiff_eq_of_isPLBall hI inter_subset_left hm

open Classical in
theorem boundary_contact_after_ball_deletion
    (K C R Z : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] [Finite C.faces] [Finite R.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hC : IsPLBall 3 C.space)
    (hZ : IsPLBall 3 Z.space) (hCK : C.space ⊆ K.space) (hZK : Z.space ⊆ K.space)
    (hR : IsCombinatorialManifoldWithBoundary 3 R)
    (hRspace : R.space = closure (K.space \ C.space))
    (hZB : IsPLBall 2 (Z.space ∩ (boundaryComplex 3 K).space))
    (hI : Disjoint Z.space C.space ∨
      IsPLBall 2 (Z.space ∩ C.space) ∧
        IsPLBall 1 (Z.space ∩ C.space ∩ (boundaryComplex 3 K).space)) :
    Z.space ⊆ R.space ∧ Z.space ∩ (boundaryComplex 3 R).space =
      (Z.space ∩ (boundaryComplex 3 K).space) ∪ (Z.space ∩ C.space) := by
  have hbd := boundaryComplex_space_of_closure_sdiff K C R hK
    hC.isCombinatorialManifoldWithBoundary hCK hR hRspace
  have hclosedK : IsClosed (boundaryComplex 3 K).space :=
    let _ : Finite (boundaryComplex 3 K).faces := (boundaryComplex_faces_finite 3 K).to_subtype
    (isPolyhedron_space (boundaryComplex 3 K)).isClosed
  have hclosedC : IsClosed (boundaryComplex 3 C).space :=
    let _ : Finite (boundaryComplex 3 C).faces := (boundaryComplex_faces_finite 3 C).to_subtype
    (isPolyhedron_space (boundaryComplex 3 C)).isClosed
  have hsubK : closure ((boundaryComplex 3 K).space \ C.space) ⊆
      (boundaryComplex 3 K).space := closure_minimal sdiff_subset hclosedK
  have hsubC : closure ((boundaryComplex 3 C).space \ (boundaryComplex 3 K).space) ⊆ C.space :=
    (closure_minimal sdiff_subset hclosedC).trans (boundaryComplex_space_subset 3 C)
  have hleft : Z.space ∩ (boundaryComplex 3 R).space ⊆
      (Z.space ∩ (boundaryComplex 3 K).space) ∪ (Z.space ∩ C.space) := by
    rw [hbd]
    rintro x ⟨hxZ, hx | hx⟩
    · exact Or.inl ⟨hxZ, hsubK hx⟩
    · exact Or.inr ⟨hxZ, hsubC hx⟩
  rcases hI with hdis | ⟨hI, hIB⟩
  · refine ⟨?_, Subset.antisymm hleft ?_⟩
    · rw [hRspace]
      exact fun x hx => subset_closure ⟨hZK hx, fun hxC => disjoint_left.mp hdis hx hxC⟩
    · rw [hbd]
      rintro x (⟨hxZ, hxB⟩ | ⟨hxZ, hxC⟩)
      · exact ⟨hxZ, Or.inl (subset_closure
          ⟨hxB, fun hxC => disjoint_left.mp hdis hxZ hxC⟩)⟩
      · exact (disjoint_left.mp hdis hxZ hxC).elim
  · have hZdense := hZ.closure_sdiff_eq_of_inter_isPLBall hI (by omega)
    have hZd : Z.space ⊆ R.space := by
      rw [hRspace, ← hZdense]
      exact closure_mono (sdiff_subset_sdiff_left hZK)
    have hIdC : Z.space ∩ C.space ⊆ (boundaryComplex 3 C).space := by
      rw [inter_comm] at hI ⊢
      exact hK.inter_subset_boundaryComplex_of_isPLBall C hC hCK hZ hZK hI
    have hIdense := hI.closure_sdiff_eq_of_inter_isPLBall hIB (by omega)
    have hZIB : IsPLBall 1 ((Z.space ∩ (boundaryComplex 3 K).space) ∩ C.space) := by
      convert hIB using 1
      ext x
      simp only [mem_inter_iff]
      tauto
    have hBdense := hZB.closure_sdiff_eq_of_inter_isPLBall hZIB (by omega)
    refine ⟨hZd, Subset.antisymm hleft ?_⟩
    rw [hbd]
    rintro x (hxB | hxI)
    · refine ⟨hxB.1, Or.inl ?_⟩
      have hsub : Z.space ∩ (boundaryComplex 3 K).space ⊆
          closure ((boundaryComplex 3 K).space \ C.space) := by
        rw [← hBdense]
        exact closure_mono (sdiff_subset_sdiff_left inter_subset_right)
      exact hsub hxB
    · refine ⟨hxI.1, Or.inr ?_⟩
      have hsub : Z.space ∩ C.space ⊆
          closure ((boundaryComplex 3 C).space \ (boundaryComplex 3 K).space) := by
        rw [← hIdense]
        exact closure_mono (sdiff_subset_sdiff_left hIdC)
      exact hsub hxI

open Classical in
theorem isPLBall_boundary_contact_union_of_ball_family
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {ι : Type*}
    (C : ι → Geometry.SimplicialComplex ℝ E) [∀ i, Finite (C i).faces]
    (hC : ∀ i, IsPLBall 3 (C i).space) (hCK : ∀ i, (C i).space ⊆ K.space)
    (hB : ∀ i, IsPLBall 2 ((C i).space ∩ (boundaryComplex 3 K).space))
    (hI : ∀ i j, i ≠ j → Disjoint (C i).space (C j).space ∨
      IsPLBall 2 ((C i).space ∩ (C j).space) ∧
        IsPLBall 1 ((C i).space ∩ (C j).space ∩ (boundaryComplex 3 K).space))
    (htriple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      (C i).space ∩ (C j).space ∩ (C k).space = ∅)
    (d : Finset ι) {i : ι} (hi : i ∉ d) :
    IsPLBall 2 (((C i).space ∩ (boundaryComplex 3 K).space) ∪
      ⋃ j ∈ d, (C i).space ∩ (C j).space) := by
  classical
  let a := d.filter fun j => ¬Disjoint (C i).space (C j).space
  let S := boundaryComplex 3 (C i)
  let A := (C i).space ∩ (boundaryComplex 3 K).space
  let D := fun j => (C i).space ∩ (C j).space
  let _ : Finite S.faces := (boundaryComplex_faces_finite 3 (C i)).to_subtype
  have hne (j : ι) (hj : j ∈ d) : i ≠ j := fun hij => hi (hij ▸ hj)
  have hpair (j : ι) (hj : j ∈ a) :
      IsPLBall 2 (D j) ∧ IsPLBall 1 (D j ∩ (boundaryComplex 3 K).space) :=
    (hI i j (hne j (Finset.mem_filter.mp hj).1)).resolve_left (Finset.mem_filter.mp hj).2
  have hAB : A ⊆ S.space := inter_boundaryComplex_space_subset_of_subset K (C i) hK
    (hC i).isCombinatorialManifoldWithBoundary (hCK i)
  have hDB (j : ι) (hj : j ∈ a) : D j ⊆ S.space :=
    hK.inter_subset_boundaryComplex_of_isPLBall (C i) (hC i) (hCK i)
      (hC j) (hCK j) (hpair j hj).1
  have hDI (j : ι) (hj : j ∈ a) : IsPLBall 1 (A ∩ D j) := by
    convert (hpair j hj).2 using 1
    ext x
    simp only [A, D, mem_inter_iff]
    tauto
  have hdis (j : ι) (hj : j ∈ a) (k : ι) (hk : k ∈ a) (hjk : j ≠ k) :
      Disjoint (D j) (D k) := by
    apply disjoint_left.mpr
    rintro x ⟨hxC, hxj⟩ ⟨-, hxk⟩
    have hx : x ∈ (C i).space ∩ (C j).space ∩ (C k).space := ⟨⟨hxC, hxj⟩, hxk⟩
    rw [htriple i j k (hne j (Finset.mem_filter.mp hj).1)
      (hne k (Finset.mem_filter.mp hk).1) hjk] at hx
    exact hx
  have heq : (⋃ j ∈ a, D j) = ⋃ j ∈ d, D j := by
    apply Subset.antisymm
    · exact iUnion₂_subset fun j hj => subset_iUnion₂_of_subset j
        (Finset.mem_filter.mp hj).1 subset_rfl
    · rintro x hx
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr
        ⟨hj, fun hdis => disjoint_left.mp hdis hxj.1 hxj.2⟩, hxj⟩
  have hS₀ : IsCombinatorialManifold 2 S :=
    isCombinatorialManifold_boundaryComplex (C i) (hC i).isCombinatorialManifoldWithBoundary
  have hS := hS₀.isCombinatorialManifoldWithBoundary
  have h := hS.isPLBall_union_iUnion_of_pairwiseDisjoint_in_surface (hB i) hAB a D
    (fun j hj => (hpair j hj).1) hDB hDI hdis
  rwa [heq] at h

open Classical in
theorem exists_isPLBall_complement_of_finite_boundary_ball_family
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLBall 3 K.space)
    {ι : Type*} (C : ι → Geometry.SimplicialComplex ℝ E) [∀ i, Finite (C i).faces]
    (hC : ∀ i, IsPLBall 3 (C i).space) (hCK : ∀ i, (C i).space ⊆ K.space)
    (hB : ∀ i, IsPLBall 2 ((C i).space ∩ (boundaryComplex 3 K).space))
    (hI : ∀ i j, i ≠ j → Disjoint (C i).space (C j).space ∨
      IsPLBall 2 ((C i).space ∩ (C j).space) ∧
        IsPLBall 1 ((C i).space ∩ (C j).space ∩ (boundaryComplex 3 K).space))
    (htriple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      (C i).space ∩ (C j).space ∩ (C k).space = ∅) (d : Finset ι) :
    ∃ R : Geometry.SimplicialComplex ℝ E, R.faces.Finite ∧ IsPLBall 3 R.space ∧
      R.space = closure (K.space \ ⋃ i ∈ d, (C i).space) ∧
      ∀ i ∉ d, (C i).space ⊆ R.space ∧
        (C i).space ∩ (boundaryComplex 3 R).space =
          ((C i).space ∩ (boundaryComplex 3 K).space) ∪
            ⋃ j ∈ d, (C i).space ∩ (C j).space := by
  classical
  induction d using Finset.induction_on with
  | empty =>
      refine ⟨K, Set.toFinite K.faces, hK, ?_, fun i _ => ⟨hCK i, ?_⟩⟩
      · simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, sdiff_empty]
        exact hK.isPolyhedron.isClosed.closure_eq.symm
      · simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty]
  | @insert a d had ih =>
      obtain ⟨R, hRfin, hR, hRspace, hcontacts⟩ := ih
      let _ : Finite R.faces := hRfin.to_subtype
      have haR := (hcontacts a had).1
      have haB : IsPLBall 2 ((C a).space ∩ (boundaryComplex 3 R).space) := by
        rw [(hcontacts a had).2]
        exact isPLBall_boundary_contact_union_of_ball_family K
          hK.isCombinatorialManifoldWithBoundary C hC hCK hB hI htriple d had
      have hball := isPLBall_closure_sdiff_of_boundary_disk R hR (hC a) haR haB
      obtain ⟨S, hSfin, hSspace⟩ := hball.isPolyhedron.exists_simplicialComplex
      let _ : Finite S.faces := hSfin.to_subtype
      have hS : IsPLBall 3 S.space := hSspace.symm ▸ hball
      have hspace : S.space = closure (K.space \ ⋃ i ∈ insert a d, (C i).space) := by
        rw [hSspace, hRspace]
        have hclose : closure (closure (K.space \ ⋃ i ∈ d, (C i).space) \ (C a).space) =
            closure ((K.space \ ⋃ i ∈ d, (C i).space) \ (C a).space) := by
          apply Subset.antisymm
          · apply closure_minimal
            · intro x hx
              have hx' := (hC a).isPolyhedron.isClosed.isOpen_compl.inter_closure
                ⟨hx.2, hx.1⟩
              simpa only [sdiff_eq, inter_comm] using hx'
            · exact isClosed_closure
          · exact closure_mono (sdiff_subset_sdiff_left subset_closure)
        rw [hclose]
        congr 1
        ext x
        simp only [mem_sdiff, mem_iUnion, Finset.mem_insert]
        aesop
      refine ⟨S, hSfin, hS, hspace, fun i hi => ?_⟩
      have hid : i ∉ d := fun hid => hi (Finset.mem_insert_of_mem hid)
      have hia : i ≠ a := fun hia => hi (hia ▸ Finset.mem_insert_self a d)
      have hpair : Disjoint (C i).space (C a).space ∨
          IsPLBall 2 ((C i).space ∩ (C a).space) ∧
            IsPLBall 1 ((C i).space ∩ (C a).space ∩ (boundaryComplex 3 R).space) := by
        rcases hI i a hia with hdis | ⟨hIa, hIaB⟩
        · exact Or.inl hdis
        · refine Or.inr ⟨hIa, ?_⟩
          have heq : (C i).space ∩ (C a).space ∩ (boundaryComplex 3 R).space =
              (C i).space ∩ (C a).space ∩ (boundaryComplex 3 K).space := by
            ext x
            constructor
            · rintro ⟨⟨hxi, hxa⟩, hxR⟩
              rcases (hcontacts i hid).2.subset ⟨hxi, hxR⟩ with hx | hx
              · exact ⟨⟨hxi, hxa⟩, hx.2⟩
              · obtain ⟨j, hj, hxij⟩ := mem_iUnion₂.mp hx
                have hx : x ∈ (C i).space ∩ (C a).space ∩ (C j).space :=
                  ⟨⟨hxi, hxa⟩, hxij.2⟩
                rw [htriple i a j hia (fun hij => hid (hij ▸ hj))
                  (fun haj => had (haj ▸ hj))] at hx
                exact hx.elim
            · rintro ⟨⟨hxi, hxa⟩, hxK⟩
              exact ⟨⟨hxi, hxa⟩, ((hcontacts i hid).2.symm.subset (Or.inl ⟨hxi, hxK⟩)).2⟩
          rw [heq]
          exact hIaB
      have hiB : IsPLBall 2 ((C i).space ∩ (boundaryComplex 3 R).space) := by
        rw [(hcontacts i hid).2]
        exact isPLBall_boundary_contact_union_of_ball_family K
          hK.isCombinatorialManifoldWithBoundary C hC hCK hB hI htriple d hid
      obtain ⟨hiS, hiB⟩ := boundary_contact_after_ball_deletion R (C a) S (C i)
        hR.isCombinatorialManifoldWithBoundary (hC a) (hC i) haR (hcontacts i hid).1
        hS.isCombinatorialManifoldWithBoundary hSspace hiB hpair
      refine ⟨hiS, ?_⟩
      rw [hiB, (hcontacts i hid).2]
      simp only [Finset.set_biUnion_insert]
      ac_rfl

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BoundaryBallFamilyComplement.lean ======
