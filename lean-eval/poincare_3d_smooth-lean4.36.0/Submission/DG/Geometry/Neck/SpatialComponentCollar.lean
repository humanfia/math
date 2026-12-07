-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/SmoothBoundaryAtlas/Inclusion.lean, DifferentialGeometry/Geometry/Neck/BoundaryAtlas.lean, DifferentialGeometry/Topology/Connected/ComponentCollar.lean, DifferentialGeometry/Topology/Manifold/SmoothBoundaryAtlas/ConnectedComponents.lean, DifferentialGeometry/Geometry/Neck/SpatialComponentCollar.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Submission.DG.Topology.Manifold.SmoothBoundaryAtlas
import Submission.DG.Topology.Manifold.FiniteCollarBoundaryAtlas
import Submission.DG.Geometry.Neck.Spatial
import Mathlib.Topology.Instances.Real.Lemmas
import Submission.DG.Topology.Connected.RegularClosedComponents
import Submission.DG.Topology.Manifold.ConnectedInterior
import Submission.DG.Geometry.Neck.SpatialLevelEmbedding

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/SmoothBoundaryAtlas/Inclusion.lean ======
section


noncomputable section

open Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} [NeZero n] {K : Set M} (C : SmoothBoundaryAtlas I n K)

private def boundarylessModelInverse [I.Boundaryless] :
    PartialDiffeomorph 𝓘(ℝ, E) I E H ∞ where
  toPartialEquiv := I.toHomeomorph.symm.toPartialEquiv
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := by
    change ContMDiffOn 𝓘(ℝ, E) I ∞ I.symm univ
    simpa only [I.range_eq_univ] using I.contMDiffOn_symm (n := ∞)
  contMDiffOn_invFun := I.contMDiff.contMDiffOn

theorem isSmoothEmbedding_subtype_val [I.Boundaryless] [IsManifold I ∞ M] :
    let _ := C.toChartedSpace
    IsSmoothEmbedding (𝓡∂ n) I ∞ (Subtype.val : K → M) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  refine ⟨IsImmersionOfComplement.isImmersion (F := PUnit.{1}) ?_,
    _root_.Topology.IsEmbedding.subtypeVal⟩
  intro x
  let a := C.ambientChart x
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] E :=
    ((a.isLocalDiffeomorphAt I (𝓡 n) ∞ (C.mem_source x)).mfderivToContinuousLinearEquiv
      (by simp)).symm
  let b := (a.trans L.toDiffeomorph.toPartialDiffeomorph).trans
    (boundarylessModelInverse (I := I))
  have hb (y : M) (hy : y ∈ a.source) : y ∈ b.source := by
    change (y ∈ a.source ∧ True) ∧ True
    exact ⟨⟨hy, trivial⟩, trivial⟩
  have hbmax : b.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas I ∞ M :=
    b.toOpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
      b.contMDiffOn_toFun b.contMDiffOn_invFun
  have hformula (y : K) (hy : y ∈ (C.chart x).source) :
      b.toOpenPartialHomeomorph.extend I y.val = L ((C.chart x).extend (𝓡∂ n) y) := by
    change I (I.symm (L (a y.val))) = L ((C.chart x y).val)
    rw [I.right_inv (by rw [I.range_eq_univ]; trivial)]
    exact congrArg L (OpenPartialHomeomorph.restrictSubtypes_apply
      (C.ambientChart x).toOpenPartialHomeomorph K
      {v : EuclideanSpace ℝ (Fin n) | 0 ≤ v 0} x (0 : EuclideanHalfSpace n)
      (C.mem_iff x) y hy).symm
  refine IsImmersionAtOfComplement.mk_of_charts
    ((ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin n)) PUnit.{1}).trans L)
    (C.chart x) b.toOpenPartialHomeomorph (C.mem_source x) (hb x.val (C.mem_source x))
    (IsManifold.chart_mem_maximalAtlas x) hbmax (fun y hy => hb y.val hy) ?_
  intro u hu
  let y := ((C.chart x).extend (𝓡∂ n)).symm u
  have hy : y ∈ (C.chart x).source := by
    simpa only [OpenPartialHomeomorph.extend_source] using
      ((C.chart x).extend (𝓡∂ n)).map_target hu
  change b.toOpenPartialHomeomorph.extend I y.val = L u
  rw [hformula y hy]
  exact congrArg L (((C.chart x).extend (𝓡∂ n)).right_inv hu)

theorem isBoundaryPoint_iff_mem_frontier
    (hzero : ∀ x : K, C.ambientChart x x.val 0 = 0 ↔ x.val ∈ frontier K) (x : K) :
    let _ := C.toChartedSpace
    (𝓡∂ n).IsBoundaryPoint x ↔ x.val ∈ frontier K := by
  let _ := C.toChartedSpace
  exact (C.isBoundaryPoint_iff x).trans (hzero x)

theorem isInteriorPoint_iff_mem_interior
    (hzero : ∀ x : K, C.ambientChart x x.val 0 = 0 ↔ x.val ∈ frontier K) (x : K) :
    let _ := C.toChartedSpace
    (𝓡∂ n).IsInteriorPoint x ↔ x.val ∈ interior K := by
  let _ := C.toChartedSpace
  change (𝓡∂ n).IsInteriorPoint x ↔ x.val ∈ interior K
  have hb : (𝓡∂ n).IsBoundaryPoint x ↔ x.val ∈ frontier K :=
    C.isBoundaryPoint_iff_mem_frontier hzero x
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, hb,
    mem_interior_iff_notMem_frontier x.property]

theorem image_boundary_subtype_val (hclosed : IsClosed K)
    (hzero : ∀ x : K, C.ambientChart x x.val 0 = 0 ↔ x.val ∈ frontier K) :
    let _ := C.toChartedSpace
    Subtype.val '' ((𝓡∂ n).boundary K) = frontier K := by
  let _ := C.toChartedSpace
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (C.isBoundaryPoint_iff_mem_frontier hzero y).mp hy
  · intro hx
    exact ⟨⟨x, hclosed.frontier_subset hx⟩,
      (C.isBoundaryPoint_iff_mem_frontier hzero _).mpr hx, rfl⟩

theorem image_interior_subtype_val
    (hzero : ∀ x : K, C.ambientChart x x.val 0 = 0 ↔ x.val ∈ frontier K) :
    let _ := C.toChartedSpace
    Subtype.val '' ((𝓡∂ n).interior K) = interior K := by
  let _ := C.toChartedSpace
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (C.isInteriorPoint_iff_mem_interior hzero y).mp hy
  · intro hx
    exact ⟨⟨x, interior_subset hx⟩,
      (C.isInteriorPoint_iff_mem_interior hzero _).mpr hx, rfl⟩

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SmoothBoundaryAtlas/Inclusion.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/BoundaryAtlas.lean ======
section


noncomputable section
open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

theorem exists_smoothBoundaryAtlas_of_finite_spatial_neck_levels
    {M ι : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold I3 ∞ M] [T2Space M] [Finite ι]
    (g : SmoothRiemannianMetric I3 M) {eps : ℝ}
    (point : ι → M) (neck : ∀ i, SpatialNeck g eps (point i))
    (level : ι → ℝ) (hlevel : ∀ i, |level i| < eps⁻¹)
    (param : ι → Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2)
    (hdisjoint : Pairwise (fun i j => Disjoint
      (range (fun q => (neck i).map (param i q, level i)))
      (range (fun q => (neck j).map (param j q, level j)))))
    {K : Set M} (hregular : closure (interior K) = K)
    (hfrontier : frontier K ⊆ ⋃ i, range (fun q => (neck i).map (param i q, level i))) :
    ∃ C : DifferentialGeometry.Topology.SmoothBoundaryAtlas I3 3 K,
      ∀ x : K, C.ambientChart x x.val 0 = 0 ↔ x.val ∈ frontier K := by
  let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) (by norm_num : (0 : ℝ) ≤ 1))
  let e : ι → PartialDiffeomorph IC I3 Cylinder M ∞ := fun i =>
    ((param i).prodCongr (DifferentialGeometry.Topology.translateDiffeomorph (level i)))
      |>.toPartialDiffeomorph.trans (neck i).map
  have heq (i : ι) (q : Sphere 2) (t : ℝ) :
      e i (q, t) = (neck i).map (param i q, t + level i) := rfl
  have hzero (i : ι) (q : Sphere 2) : (q, (0 : ℝ)) ∈ (e i).source := by
    refine ⟨mem_univ _, ?_⟩
    change (param i q, 0 + level i) ∈ (neck i).map.source
    rw [zero_add]
    exact (neck i).domain ⟨mem_univ _, (abs_lt.mp (hlevel i)).1, (abs_lt.mp (hlevel i)).2⟩
  apply DifferentialGeometry.Topology.exists_smoothBoundaryAtlas_of_finite_disjoint_collars
    e hzero
  · simpa only [heq, zero_add] using hdisjoint
  · exact hregular
  · simpa only [heq, zero_add] using hfrontier

theorem exists_isManifold_of_finite_spatial_neck_levels
    {M ι : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold I3 ∞ M] [T2Space M] [Finite ι]
    (g : SmoothRiemannianMetric I3 M) {eps : ℝ}
    (point : ι → M) (neck : ∀ i, SpatialNeck g eps (point i))
    (level : ι → ℝ) (hlevel : ∀ i, |level i| < eps⁻¹)
    (param : ι → Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2)
    (hdisjoint : Pairwise (fun i j => Disjoint
      (range (fun q => (neck i).map (param i q, level i)))
      (range (fun q => (neck j).map (param j q, level j)))))
    {K : Set M} (hregular : closure (interior K) = K)
    (hfrontier : frontier K ⊆ ⋃ i, range (fun q => (neck i).map (param i q, level i))) :
    ∃ charts : ChartedSpace (EuclideanHalfSpace 3) K,
      let _ := charts
      IsManifold (𝓡∂ 3) ∞ K ∧
        IsSmoothEmbedding (𝓡∂ 3) I3 ∞ (Subtype.val : K → M) ∧
        Subtype.val '' ((𝓡∂ 3).boundary K) = frontier K ∧
        Subtype.val '' ((𝓡∂ 3).interior K) = interior K := by
  obtain ⟨C, hC⟩ := exists_smoothBoundaryAtlas_of_finite_spatial_neck_levels
    g point neck level hlevel param hdisjoint hregular hfrontier
  refine ⟨C.toChartedSpace, C.isManifold, C.isSmoothEmbedding_subtype_val, ?_,
    C.image_interior_subtype_val hC⟩
  exact C.image_boundary_subtype_val (hregular ▸ isClosed_closure) hC

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/BoundaryAtlas.lean ======

-- ====== begin DifferentialGeometry/Topology/Connected/ComponentCollar.lean ======
section


set_option autoImplicit false
noncomputable section
open Set

namespace DifferentialGeometry.Topology

theorem connectedComponentIn_interval_side
    {X Z : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {K : Set X} {x : X} {r : ℝ} (f : Z → ℝ → X)
    (hcontinuous : ∀ z, ContinuousOn (f z) (Ioo (-r) r))
    (hside : ∀ z, ∀ t ∈ Ioo (-r) r, f z t ∈ K ↔ t ≤ 0)
    (hinterior : ∀ z, ∀ t ∈ Ioo (-r) r, f z t ∈ interior K ↔ t < 0)
    (hzero : ∀ z, f z 0 ∈ connectedComponentIn K x) :
    (∀ z, ∀ t ∈ Ioo (-r) r,
      f z t ∈ connectedComponentIn K x ↔ t ≤ 0) ∧
    ∀ z, ∀ t ∈ Ioo (-r) r,
      f z t ∈ interior (connectedComponentIn K x) ↔ t < 0 := by
  have hmem : ∀ z, ∀ t ∈ Ioo (-r) r,
      f z t ∈ connectedComponentIn K x ↔ t ≤ 0 := by
    intro z t ht
    constructor
    · intro h
      exact (hside z t ht).mp (connectedComponentIn_subset K x h)
    · intro ht0
      let γ : ℝ → X := f z
      have hr : 0 < r := neg_lt_zero.mp (ht.1.trans_le ht0)
      have hI : Icc t 0 ⊆ Ioo (-r) r := by
        intro s hs
        exact ⟨ht.1.trans_le hs.1, hs.2.trans_lt hr⟩
      have hγ : ContinuousOn γ (Icc t 0) := (hcontinuous z).mono hI
      have hsub : γ '' Icc t 0 ⊆ K := by
        rintro w ⟨s, hs, rfl⟩
        exact (hside z s (hI hs)).mpr hs.2
      have hzero' : γ 0 ∈ connectedComponentIn K x := by
        simpa only [γ] using hzero z
      rw [connectedComponentIn_eq hzero']
      exact (isPreconnected_Icc.image γ hγ).subset_connectedComponentIn
        (mem_image_of_mem γ ⟨ht0, le_rfl⟩) hsub (mem_image_of_mem γ ⟨le_rfl, ht0⟩)
  refine ⟨hmem, ?_⟩
  intro z t ht
  constructor
  · intro h
    exact (hinterior z t ht).mp (interior_mono (connectedComponentIn_subset K x) h)
  · intro ht0
    apply (mem_interior_iff_notMem_frontier ((hmem z t ht).mpr ht0.le)).mpr
    intro hf
    exact (frontier_connectedComponentIn_subset K x hf).2
      ((hinterior z t ht).mpr ht0)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Connected/ComponentCollar.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SmoothBoundaryAtlas/ConnectedComponents.lean ======
section


open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} [NeZero n] {K : Set M} (C : SmoothBoundaryAtlas I n K)

theorem ambientChart_eq_zero_iff_mem_frontier (x : K) :
    C.ambientChart x x.val 0 = 0 ↔ x.val ∈ frontier K := by
  have h : (C.ambientChart x).toOpenPartialHomeomorph.IsImage K
      {v : EuclideanSpace ℝ (Fin n) | 0 ≤ v 0} := by
    intro y hy
    exact (C.mem_iff x y hy).symm
  have hf := h.frontier (C.mem_source x)
  rw [frontier_halfSpace] at hf
  change (0 = C.ambientChart x x.val 0 ↔ x.val ∈ frontier K) at hf
  exact eq_comm.trans hf

include C in
theorem isPreconnected_interior_connectedComponentIn
    (x : M) : IsPreconnected (interior (connectedComponentIn K x)) := by
  by_cases hx : x ∈ K
  · let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : LocallyConnectedSpace K :=
      ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace n) K
    have h := (Manifold.isPreconnected_manifold_interior_inter_connectedComponent
      (I := 𝓡∂ n) (⟨x, hx⟩ : K)).image Subtype.val continuous_subtype_val.continuousOn
    have heq : Subtype.val '' ((𝓡∂ n).interior K ∩ connectedComponent (⟨x, hx⟩ : K)) =
        interior (connectedComponentIn K x) := by
      rw [interior_connectedComponentIn_eq_inter, connectedComponentIn_eq_image hx,
        ← C.image_interior_subtype_val C.ambientChart_eq_zero_iff_mem_frontier,
        image_inter Subtype.val_injective]
    exact heq ▸ h
  · rw [connectedComponentIn_eq_empty hx, interior_empty]
    exact isPreconnected_empty
include C in
theorem connectedComponentIn_interior_eq_interior_connectedComponentIn
    {x : M} (hx : x ∈ interior K) :
    connectedComponentIn (interior K) x = interior (connectedComponentIn K x) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : LocallyConnectedSpace K :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace n) K
  apply Subset.antisymm
  · rw [interior_connectedComponentIn_eq_inter]
    exact subset_inter (connectedComponentIn_subset (interior K) x)
      (connectedComponentIn_mono x interior_subset)
  · apply (C.isPreconnected_interior_connectedComponentIn x).subset_connectedComponentIn
    · rw [interior_connectedComponentIn_eq_inter]
      exact ⟨hx, mem_connectedComponentIn (interior_subset hx)⟩
    · exact interior_mono (connectedComponentIn_subset K x)

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
end
-- ====== end DifferentialGeometry/Topology/Manifold/SmoothBoundaryAtlas/ConnectedComponents.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/SpatialComponentCollar.lean ======
section


set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M]
    {g : SmoothRiemannianMetric I3 M} {eps : ℝ} {p : M} (nk : SpatialNeck g eps p)

theorem SpatialNeck.signed_collar_connectedComponentIn
    {K : Set M} {x : M} {level σ r : ℝ}
    (hsource : ∀ z, ∀ t ∈ Ioo (-r) r, (z, level + σ * t) ∈ nk.map.source)
    (hside : ∀ z, ∀ t ∈ Ioo (-r) r, nk.map (z, level + σ * t) ∈ K ↔ t ≤ 0)
    (hinterior : ∀ z, ∀ t ∈ Ioo (-r) r,
      nk.map (z, level + σ * t) ∈ interior K ↔ t < 0)
    (hzero : ∀ z, nk.map (z, level) ∈ connectedComponentIn K x) :
    (∀ z, ∀ t ∈ Ioo (-r) r,
      nk.map (z, level + σ * t) ∈ connectedComponentIn K x ↔ t ≤ 0) ∧
    ∀ z, ∀ t ∈ Ioo (-r) r,
      nk.map (z, level + σ * t) ∈ interior (connectedComponentIn K x) ↔ t < 0 := by
  let _ : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ThreeSpace M
  apply DifferentialGeometry.Topology.connectedComponentIn_interval_side
    (fun z t => nk.map (z, level + σ * t))
  · intro z
    have hcurve : ContinuousOn (fun t : ℝ => (z, level + σ * t)) (Ioo (-r) r) := by
      exact (continuous_const.prodMk (continuous_const.add
        (continuous_const.mul continuous_id))).continuousOn
    exact nk.map.contMDiffOn_toFun.continuousOn.comp hcurve
      (fun t ht => hsource z t ht)
  · exact hside
  · exact hinterior
  · simpa only [mul_zero, add_zero] using hzero

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

theorem spatial_neck_component_union_meeting
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold I3 ∞ M] [T2Space M] {ι : Type*} [Finite ι]
    (g : SmoothRiemannianMetric I3 M) {eps : ℝ} (point : ι → M)
    (neck : ∀ i, SpatialNeck g eps (point i)) (level : ι → ℝ)
    (hlevel : ∀ i, |level i| < eps⁻¹)
    (hdisjoint : Pairwise (fun i j => Disjoint
      (range (fun q : Sphere 2 => (neck i).map (q, level i)))
      (range (fun q : Sphere 2 => (neck j).map (q, level j)))))
    {W L : Set M} (hWcompact : IsCompact W) (hWregular : closure (interior W) = W)
    (hfrontier : frontier W = ⋃ i, range (fun q : Sphere 2 => (neck i).map (q, level i)))
    (hL : L ⊆ interior W) :
    let R := ⋃ y ∈ L, connectedComponentIn W y
    let alive := {i : ι | (range (fun q : Sphere 2 => (neck i).map (q, level i)) ∩ R).Nonempty}
    IsCompact R ∧ R ⊆ W ∧ L ⊆ interior R ∧ closure (interior R) = R ∧
      frontier R = ⋃ i ∈ alive, range (fun q : Sphere 2 => (neck i).map (q, level i)) ∧
      (∀ x ∈ interior R, ∃ a ∈ connectedComponentIn (interior R) x, a ∈ L) ∧
      (∃ atlas : DifferentialGeometry.Topology.SmoothBoundaryAtlas I3 3 R,
        ∀ x : R, atlas.ambientChart x x.val 0 = 0 ↔ x.val ∈ frontier R) ∧
      ∀ i ∈ alive, ∀ (r σ : ℝ),
        (∀ q t, t ∈ Ioo (-r) r → (q, level i + σ * t) ∈ (neck i).map.source) →
        (∀ q t, t ∈ Ioo (-r) r → ((neck i).map (q, level i + σ * t) ∈ W ↔ t ≤ 0)) →
        (∀ q t, t ∈ Ioo (-r) r →
          ((neck i).map (q, level i + σ * t) ∈ interior W ↔ t < 0)) →
        (∀ q t, t ∈ Ioo (-r) r → ((neck i).map (q, level i + σ * t) ∈ R ↔ t ≤ 0)) ∧
        (∀ q t, t ∈ Ioo (-r) r →
          ((neck i).map (q, level i + σ * t) ∈ interior R ↔ t < 0)) := by
  obtain ⟨atlasW, _⟩ := exists_smoothBoundaryAtlas_of_finite_spatial_neck_levels
    g point neck level hlevel (fun _ => Diffeomorph.refl I2 (Sphere 2) ∞)
    (by simpa only [Diffeomorph.coe_refl, id_eq] using hdisjoint) hWregular (by
      simpa only [Diffeomorph.coe_refl, id_eq] using hfrontier.subset)
  let _ := atlasW.toChartedSpace
  let _ := atlasW.isManifold
  let _ : LocallyConnectedSpace W :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) W
  let R := ⋃ y ∈ L, connectedComponentIn W y
  let F (i : ι) := range (fun q : Sphere 2 => (neck i).map (q, level i))
  have hF (i : ι) : IsPreconnected (F i) := by
    let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
      (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
        (0 : ThreeSpace) (by norm_num : (0 : ℝ) ≤ 1))
    exact isPreconnected_range ((neck i).isSmoothEmbedding_level (hlevel i)).contMDiff.continuous
  obtain ⟨hRcompact, hRW, hLR, hRregular, hRfrontsub, _⟩ :=
    DifferentialGeometry.Topology.component_union_meeting_compact_regular_closed
      hWcompact hWregular hL
  have hRfront := DifferentialGeometry.Topology.frontier_component_union_meeting_eq_iUnion
    (L := L) hWcompact.isClosed F hF hfrontier
  have hanchor := DifferentialGeometry.Topology.component_union_meeting_interior_anchor hL
    (fun y _ => atlasW.isPreconnected_interior_connectedComponentIn y)
  have hatlas := exists_smoothBoundaryAtlas_of_finite_spatial_neck_levels
    g point neck level hlevel (fun _ => Diffeomorph.refl I2 (Sphere 2) ∞)
    (by simpa only [Diffeomorph.coe_refl, id_eq] using hdisjoint) hRregular (by
      simpa only [Diffeomorph.coe_refl, id_eq] using hRfrontsub.trans hfrontier.subset)
  refine ⟨hRcompact, hRW, hLR, hRregular, hRfront, hanchor, hatlas, ?_⟩
  intro i hi r σ hsource hside hinside
  obtain ⟨z, hzF, hzR⟩ := hi
  obtain ⟨y, hyL, hzy⟩ := mem_iUnion₂.mp hzR
  have hFW : F i ⊆ W := by
    intro w hw
    exact hWcompact.isClosed.frontier_subset (hfrontier.symm ▸ mem_iUnion.mpr ⟨i, hw⟩)
  have hFC : F i ⊆ connectedComponentIn W y := by
    rw [connectedComponentIn_eq hzy]
    exact (hF i).subset_connectedComponentIn hzF hFW
  have hCsub : connectedComponentIn W y ⊆ R := subset_iUnion₂_of_subset y hyL subset_rfl
  obtain ⟨hclosedside, hopenSide⟩ := (neck i).signed_collar_connectedComponentIn
    hsource hside hinside (fun q => hFC (mem_range_self q))
  constructor
  · intro q t ht
    exact ⟨fun h => (hside q t ht).mp (hRW h),
      fun h => hCsub ((hclosedside q t ht).mpr h)⟩
  · intro q t ht
    exact ⟨fun h => (hinside q t ht).mp (interior_mono hRW h),
      fun h => interior_mono hCsub ((hopenSide q t ht).mpr h)⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/SpatialComponentCollar.lean ======
