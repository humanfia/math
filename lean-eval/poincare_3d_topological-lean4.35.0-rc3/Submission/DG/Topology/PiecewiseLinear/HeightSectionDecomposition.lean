-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/FiberFilling.lean, DifferentialGeometry/Topology/PiecewiseLinear/DiskCover.lean, DifferentialGeometry/Topology/PiecewiseLinear/HeightSectionDecomposition.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.PlanarSpanningDisk
import Submission.DG.Topology.PiecewiseLinear.HeightFiberCircle
import Submission.DG.Topology.PlanarJordan.RegionRecognition
import Submission.DG.Topology.PiecewiseLinear.SchoenfliesInput
import Submission.DG.Topology.PiecewiseLinear.ManifoldSubcomplexBoundary
import Submission.DG.Topology.PiecewiseLinear.BallDensity
import Submission.DG.Topology.PiecewiseLinear.SimplexSection

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/FiberFilling.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_isPLHomeomorphOn_closure_inter_fiber
    {U : Set E} (hU : IsOpen U) (hbounded : Bornology.IsBounded U)
    (hdim : Module.finrank ℝ E = 3) (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) {r : ℝ}
    (hJ : IsPLSphere 1 (frontier U ∩ {x | ℓ x = r}))
    (hne : (U ∩ {x | ℓ x = r}).Nonempty) :
    ∃ f : (Fin 3 → ℝ) → E,
      IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (closure U ∩ {x | ℓ x = r}) ∧
      f '' stdSimplexBoundary 2 = frontier U ∩ {x | ℓ x = r} := by
  obtain ⟨e, π, hleft, hfixed, hheight⟩ := exists_affine_coordinates_of_linear_fiber hdim ℓ hℓ r
  let J := frontier U ∩ {x | ℓ x = r}
  let W := e ⁻¹' U
  have hπinj : InjOn π J := by
    intro x hx y hy hxy
    exact ((hfixed x).mpr hx.2).symm.trans ((congrArg e hxy).trans ((hfixed y).mpr hy.2))
  have hπ : IsPLHomeomorphOn π J (π '' J) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hJ.isPolyhedron
      ((isPiecewiseAffineOn_of_affine π.toAffineMap isOpen_univ).mono_of_isPolyhedron
        hJ.isPolyhedron (subset_univ _)) hπinj.bijOn_image
  have hJ' : IsPLSphere 1 (π '' J) := hJ.of_isPLHomeomorphOn hπ
  have hpreJ : e ⁻¹' frontier U = π '' J := by
    ext y
    constructor
    · intro hy
      exact ⟨e y, ⟨hy, hheight y⟩, hleft y⟩
    · rintro ⟨x, hx, rfl⟩
      change e (π x) ∈ frontier U
      rw [(hfixed x).mpr hx.2]
      exact hx.1
  have hWopen : IsOpen W := hU.preimage e.continuous_of_finiteDimensional
  have hWbounded : Bornology.IsBounded W :=
    ((LinearMap.toContinuousLinearMap π).lipschitzWith.isBounded_image hbounded).subset
      (fun y hy => ⟨e y, hy, hleft y⟩)
  have hWne : W.Nonempty := by
    obtain ⟨x, hxU, hxr⟩ := hne
    refine ⟨π x, ?_⟩
    change e (π x) ∈ U
    rwa [(hfixed x).mpr hxr]
  have hWfront : frontier W ⊆ π '' J :=
    (e.continuous_of_finiteDimensional.frontier_preimage_subset U).trans_eq hpreJ
  have hWdis : Disjoint W (π '' J) := by
    rw [← hpreJ]
    exact (show Disjoint U (frontier U) from
      disjoint_interior_frontier.mono_left hU.interior_eq.symm.subset).preimage e
  have hW : W = Schoenflies.inside (π '' J) :=
    PlanarJordan.eq_inside_of_isOpen_isBounded_frontier_subset
      (isJordanCurve_of_isPLSphere_one hJ') hWopen hWbounded hWne hWfront hWdis
  have hA : IsPLBall 2 (closure W) := by
    rw [hW]
    exact isPLBall_closure_inside_of_isPLSphere_one hJ'
  have hfront : frontier (closure W) = π '' J := by
    rw [hW]
    exact frontier_closure_inside_of_isPLSphere_one hJ'
  have hpre : e ⁻¹' closure U = closure W := by
    rw [closure_eq_self_union_frontier U, preimage_union, hpreJ]
    change W ∪ π '' J = closure W
    rw [hW, closure_eq_self_union_frontier]
    exact congrArg (fun A => Schoenflies.inside (π '' J) ∪ A)
      (Schoenflies.jordan_curve_theorem (isJordanCurve_of_isPLSphere_one hJ')).frontier_inside.symm
  have himage : e '' closure W = closure U ∩ {x | ℓ x = r} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hpre.symm.subset hy, hheight y⟩
    · rintro ⟨hx, hxr⟩
      refine ⟨π x, hpre.subset ?_, (hfixed x).mpr hxr⟩
      change e (π x) ∈ closure U
      rwa [(hfixed x).mpr hxr]
  have he : IsPLHomeomorphOn e (closure W) (closure U ∩ {x | ℓ x = r}) := by
    rw [← himage]
    exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hA.isPolyhedron
      ((isPiecewiseAffineOn_of_affine e isOpen_univ).mono_of_isPolyhedron
        hA.isPolyhedron (subset_univ _)) hleft.injective.injOn.bijOn_image
  have heπJ : e '' (π '' J) = J := by
    rw [image_image]
    have heq : EqOn (e ∘ π) id J := fun x hx => (hfixed x).mpr hx.2
    exact heq.image_eq.trans (image_id _)
  obtain ⟨g, hg⟩ := hA
  refine ⟨e ∘ g, hg.trans he, ?_⟩
  rw [image_comp, hg.image_stdSimplexBoundary, hfront, heπJ]

theorem exists_isPLHomeomorphOn_filling_fiber_of_heightIndex_eq_zero
    (L R : Geometry.SimplicialComplex ℝ E) [Finite L.faces] [Finite R.faces]
    (hL : IsPLSphere 2 L.space) (hdim : Module.finrank ℝ E = 3)
    (hRfront : frontier R.space = L.space) (hRcl : closure (interior R.space) = R.space)
    (hRconn : IsPreconnected (interior R.space))
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ L.vertices)
    (hzero : heightIndex L.space ℓ = 0) (r : ℝ)
    (hbelow : ∃ x ∈ L.space, ℓ x < r) (habove : ∃ y ∈ L.space, r < ℓ y) :
    ∃ f : (Fin 3 → ℝ) → E,
      IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (R.space ∩ {x | ℓ x = r}) ∧
      f '' stdSimplexBoundary 2 = L.space ∩ {x | ℓ x = r} := by
  have hUfront : frontier (interior R.space) = L.space := by
    rw [frontier, hRcl, interior_interior, ← (isPolyhedron_space R).isClosed.frontier_eq, hRfront]
  have hJ : IsPLSphere 1 (frontier (interior R.space) ∩ {x | ℓ x = r}) := by
    rw [hUfront]
    exact isPLSphere_one_fiber_of_heightIndex_eq_zero L hL hdim ℓ hℓ hinj hzero r hbelow habove
  have hne : (interior R.space ∩ {x | ℓ x = r}).Nonempty := by
    obtain ⟨x, hx, hxr⟩ := hbelow
    obtain ⟨y, hy, hry⟩ := habove
    have hxcl : x ∈ closure (interior R.space) :=
      frontier_subset_closure (hUfront.symm.subset hx)
    have hycl : y ∈ closure (interior R.space) :=
      frontier_subset_closure (hUfront.symm.subset hy)
    obtain ⟨a, har, ha⟩ := mem_closure_iff.mp hxcl {z | ℓ z < r}
      (isOpen_lt ℓ.continuous continuous_const) hxr
    obtain ⟨b, hrb, hb⟩ := mem_closure_iff.mp hycl {z | r < ℓ z}
      (isOpen_lt continuous_const ℓ.continuous) hry
    obtain ⟨z, hz, hzr⟩ := hRconn.intermediate_value ha hb
      ℓ.continuous.continuousOn ⟨har.le, hrb.le⟩
    exact ⟨z, hz, hzr⟩
  have hlinear : ℓ.toLinearMap ≠ 0 := by
    intro hz
    apply hℓ
    ext x
    exact congrArg (fun f : E →ₗ[ℝ] ℝ => f x) hz
  obtain ⟨f, hf, hfJ⟩ := exists_isPLHomeomorphOn_closure_inter_fiber isOpen_interior
    ((isPolyhedron_space R).isCompact.isBounded.subset interior_subset) hdim ℓ.toLinearMap hlinear
        hJ hne
  exact ⟨f, hRcl ▸ hf, hUfront ▸ hfJ⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/FiberFilling.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DiskCover.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_isPLDiskDecomposition_of_cover
    {P : Set E} (hP : IsPLBall 2 P) (cells : Finset (Set E))
    (hcell : ∀ C ∈ cells, IsPLBall 2 C) (hcover : P = ⋃ C ∈ cells, C)
    (hinter : ∀ C ∈ cells, ∀ D ∈ cells, C ≠ D → (C ∩ D).Nonempty →
      IsPLBall 0 (C ∩ D) ∨ IsPLBall 1 (C ∩ D)) :
    ∃ K : Geometry.SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = P ∧
      IsPLDiskDecomposition K cells := by
  obtain ⟨K, hKfin, hKP⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hsub (C : Set E) (hC : C ∈ cells) : C ⊆ P := by
    rw [hcover]
    exact subset_iUnion_of_subset C (subset_iUnion_of_subset hC Subset.rfl)
  obtain ⟨L, hLK, hLfin, hpieces⟩ := exists_isSubdivision_subcomplexes K
    (fun C : cells => (C : Set E)) (fun C => (hcell C C.property).isPolyhedron)
    (fun C => by rw [hKP]; exact hsub C C.property)
  let _ : Finite L.faces := hLfin.to_subtype
  have hLP : L.space = P := hLK.space_eq.trans hKP
  have hL : IsPLBall 2 L.space := hLP.symm ▸ hP
  have hspaces (C : Set E) (hC : C ∈ cells) : (restrict L C).space = C :=
    restrict_space_of_eq_biUnion L C (hpieces ⟨C, hC⟩)
  refine ⟨L, hLfin, hLP, hLfin, hL, hcell, hspaces, hLP.trans hcover, ?_, hinter⟩
  intro C hC D hD hne x hx
  let _ : Finite (restrict L C).faces := (restrict_faces_finite L C).to_subtype
  have hA : IsPLBall 2 (restrict L C).space := (hspaces C hC).symm ▸ hcell C hC
  have hbd := inter_closure_sdiff_subset_boundaryComplex L (restrict L C)
    hL.isCombinatorialManifoldWithBoundary hA.isCombinatorialManifoldWithBoundary
    (space_mono_of_faces_subset (restrict_faces_subset L C))
  rw [hspaces C hC] at hbd
  have hdiff : D \ (C ∩ D) = D \ C := by
    ext y
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  have hdense : closure (D \ C) = D := by
    rw [← hdiff]
    rcases hinter C hC D hD hne ⟨x, hx⟩ with hI | hI
    · exact (hcell D hD).closure_sdiff_eq_of_isPLBall hI inter_subset_right (by decide)
    · exact (hcell D hD).closure_sdiff_eq_of_isPLBall hI inter_subset_right (by decide)
  have hDL : D ⊆ L.space := by rw [hLP]; exact hsub D hD
  exact hbd ⟨hx.1, closure_mono (sdiff_subset_sdiff_left hDL) (hdense.symm.subset hx.2)⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DiskCover.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/HeightSectionDecomposition.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
noncomputable def heightSectionCells (n : ℕ) (K : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] (ℓ : E →ₗ[ℝ] ℝ) (r : ℝ) : Finset (Set E) :=
  ((Set.toFinite K.faces).toFinset.filter fun s => s.card = n + 2 ∧
    (∃ v ∈ s, ℓ v < r) ∧ ∃ w ∈ s, r < ℓ w).image
      (fun s : Finset E => convexHull ℝ (s : Set E) ∩ {x | ℓ x = r})

theorem mem_heightSectionCells_iff {n : ℕ} {K : Geometry.SimplicialComplex ℝ E}
    [Finite K.faces] {ℓ : E →ₗ[ℝ] ℝ} {r : ℝ} {C : Set E} :
    C ∈ heightSectionCells n K ℓ r ↔
      ∃ s ∈ K.faces, s.card = n + 2 ∧ (∃ v ∈ s, ℓ v < r) ∧
        (∃ w ∈ s, r < ℓ w) ∧ C = convexHull ℝ (s : Set E) ∩ {x | ℓ x = r} := by
  classical
  constructor
  · intro hC
    obtain ⟨s, hs, hC⟩ := Finset.mem_image.mp hC
    obtain ⟨hs, hcard, hbelow, habove⟩ := Finset.mem_filter.mp hs
    exact ⟨s, (Set.toFinite K.faces).mem_toFinset.mp hs, hcard, hbelow, habove, hC.symm⟩
  · rintro ⟨s, hs, hcard, hbelow, habove, rfl⟩
    exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr
      ⟨(Set.toFinite K.faces).mem_toFinset.mpr hs, hcard, hbelow, habove⟩, rfl⟩

theorem subset_fiber_of_mem_heightSectionCells {n : ℕ} {K : Geometry.SimplicialComplex ℝ E}
    [Finite K.faces] {ℓ : E →ₗ[ℝ] ℝ} {r : ℝ} {C : Set E}
    (hC : C ∈ heightSectionCells n K ℓ r) : C ⊆ K.space ∩ {x | ℓ x = r} := by
  obtain ⟨s, hs, -, -, -, rfl⟩ := mem_heightSectionCells_iff.mp hC
  exact inter_subset_inter_left _ (K.convexHull_subset_space hs)

variable [FiniteDimensional ℝ E]

theorem isPLBall_of_mem_heightSectionCells {n : ℕ} {K : Geometry.SimplicialComplex ℝ E}
    [Finite K.faces] {ℓ : E →ₗ[ℝ] ℝ} {r : ℝ} {C : Set E}
    (hC : C ∈ heightSectionCells n K ℓ r) : IsPLBall n C := by
  obtain ⟨s, hs, hcard, hbelow, habove, rfl⟩ := mem_heightSectionCells_iff.mp hC
  exact isPLBall_convexHull_inter_fiber_of_affineIndependent s (K.indep hs) hcard
    ℓ.toAffineMap hbelow habove

theorem biUnion_heightSectionCells_eq_fiber
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hdim : Module.finrank ℝ E = 3) (hK : closure (interior K.space) = K.space)
    (ℓ : E →ₗ[ℝ] ℝ) (hinj : InjOn ℓ K.vertices) (r : ℝ)
    (hD : IsPLBall 2 (K.space ∩ {x | ℓ x = r})) :
    (⋃ C ∈ heightSectionCells 2 K ℓ r, C) = K.space ∩ {x | ℓ x = r} := by
  have hclosed : IsClosed (⋃ C ∈ heightSectionCells 2 K ℓ r, C) :=
    (heightSectionCells 2 K ℓ r).finite_toSet.isClosed_biUnion
      (fun _ hC => (isPLBall_of_mem_heightSectionCells hC).isPolyhedron.isClosed)
  have hverts : K.vertices.Finite :=
    (Set.toFinite K.faces).preimage Finset.singleton_injective.injOn
  have hsub : (K.space ∩ {x | ℓ x = r}) \ K.vertices ⊆ ⋃ C ∈ heightSectionCells 2 K ℓ r, C := by
    rintro x ⟨⟨hx, hxr⟩, hxnot⟩
    obtain ⟨s, hs, hcard, hxs⟩ := exists_face_card_eq_finrank_succ_of_mem_closure
      K isOpen_interior interior_subset (hK.symm.subset hx)
    have hscard : s.card = 4 := by simpa only [hdim] using hcard
    have hsverts : (s : Set E) ⊆ K.vertices := fun v hv =>
      K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    rcases convexHull_inter_fiber_eq_singleton_or_exists_lt_and_gt s (K.indep hs)
      ℓ (hinj.mono hsverts) ⟨x, hxs, hxr⟩ with ⟨v, hv, heq⟩ | ⟨hbelow, habove⟩
    · have hxv : x = v := heq.subset ⟨hxs, hxr⟩
      exact (hxnot (hxv.symm ▸ hsverts hv)).elim
    · refine mem_iUnion₂.mpr ⟨convexHull ℝ (s : Set E) ∩ {x | ℓ x = r}, ?_, hxs, hxr⟩
      exact mem_heightSectionCells_iff.mpr ⟨s, hs, hscard, hbelow, habove, rfl⟩
  apply Subset.antisymm
  · exact iUnion₂_subset fun _ hC => subset_fiber_of_mem_heightSectionCells hC
  · have h := closure_mono hsub
    rwa [hD.closure_sdiff_of_finite hverts, hclosed.closure_eq] at h

theorem isPLBall_zero_or_one_inter_heightSectionCells
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (ℓ : E →ₗ[ℝ] ℝ) (hinj : InjOn ℓ K.vertices) (r : ℝ) {C D : Set E}
    (hC : C ∈ heightSectionCells 2 K ℓ r) (hD : D ∈ heightSectionCells 2 K ℓ r)
    (hne : C ≠ D) (hinter : (C ∩ D).Nonempty) :
    IsPLBall 0 (C ∩ D) ∨ IsPLBall 1 (C ∩ D) := by
  obtain ⟨s, hs, hscard, -, -, rfl⟩ := mem_heightSectionCells_iff.mp hC
  obtain ⟨t, ht, htcard, -, -, rfl⟩ := mem_heightSectionCells_iff.mp hD
  exact isPLBall_zero_or_one_inter_face_fibers K hs ht hscard.le htcard.le
    (fun heq => hne (heq ▸ rfl)) ℓ hinj r hinter

theorem exists_isPLDiskDecomposition_heightSectionCells
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hdim : Module.finrank ℝ E = 3) (hK : closure (interior K.space) = K.space)
    (ℓ : E →ₗ[ℝ] ℝ) (hinj : InjOn ℓ K.vertices) (r : ℝ)
    (hD : IsPLBall 2 (K.space ∩ {x | ℓ x = r})) :
    ∃ L : Geometry.SimplicialComplex ℝ E, L.faces.Finite ∧
      L.space = K.space ∩ {x | ℓ x = r} ∧
      IsPLDiskDecomposition L (heightSectionCells 2 K ℓ r) := by
  exact exists_isPLDiskDecomposition_of_cover hD (heightSectionCells 2 K ℓ r)
    (fun _ hC => isPLBall_of_mem_heightSectionCells hC)
    (biUnion_heightSectionCells_eq_fiber K hdim hK ℓ hinj r hD).symm
    (fun _ hC _ hD hne hnonempty =>
      isPLBall_zero_or_one_inter_heightSectionCells K ℓ hinj r hC hD hne hnonempty)

open Classical in
theorem exists_isPLDiskDecomposition_fiber_of_heightIndex_eq_zero
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hS : IsPLSphere 2 (frontier K.space)) (hdim : Module.finrank ℝ E = 3)
    (hreg : closure (interior K.space) = K.space) (hconn : IsPreconnected (interior K.space))
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    (hzero : heightIndex (frontier K.space) ℓ = 0) (r : ℝ)
    (hbelow : ∃ x ∈ frontier K.space, ℓ x < r) (habove : ∃ y ∈ frontier K.space, r < ℓ y) :
    ∃ L : Geometry.SimplicialComplex ℝ E, L.faces.Finite ∧
      L.space = K.space ∩ {x | ℓ x = r} ∧
      IsPLDiskDecomposition L (heightSectionCells 2 K ℓ.toLinearMap r) ∧
      ∃ g : (Fin 3 → ℝ) → E,
        IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (K.space ∩ {x | ℓ x = r}) ∧
        g '' stdSimplexBoundary 2 = frontier K.space ∩ {x | ℓ x = r} := by
  let B := boundaryComplex 3 K
  let _ : Finite B.faces := (boundaryComplex_faces_finite 3 K).to_subtype
  have hBfront : frontier K.space = B.space :=
    frontier_space_eq_boundaryComplex_space_of_finrank hdim K hK
  have hB : IsPLSphere 2 B.space := hBfront ▸ hS
  have hBinj : InjOn ℓ B.vertices := hinj.mono (fun _ hv => boundaryComplex_faces_subset 3 K hv)
  obtain ⟨g, hg, hgB⟩ := exists_isPLHomeomorphOn_filling_fiber_of_heightIndex_eq_zero
    B K hB hdim hBfront hreg hconn ℓ hℓ hBinj (hBfront ▸ hzero) r
      (hBfront ▸ hbelow) (hBfront ▸ habove)
  obtain ⟨L, hLfin, hLspace, hcells⟩ := exists_isPLDiskDecomposition_heightSectionCells
    K hdim hreg ℓ.toLinearMap hinj r ⟨g, hg⟩
  exact ⟨L, hLfin, hLspace, hcells, g, hg, hBfront.symm ▸ hgB⟩
end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/HeightSectionDecomposition.lean ======
