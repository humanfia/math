-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Connected/RelativeBoundary.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexIncidentFacesFinite.lean, DifferentialGeometry/Topology/PiecewiseLinear/PLCellBoundaryDiskSeparation.lean, DifferentialGeometry/Topology/PiecewiseLinear/PLCellBoundaryInnermostDisk.lean, DifferentialGeometry/Topology/PiecewiseLinear/PLCellBoundaryCircleFilling.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicVertexCompression.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Connected.Clopen
import Submission.DG.Topology.PiecewiseLinear.DiskBallNeighborhoodImage
import Submission.DG.Topology.PiecewiseLinear.Section34Frame
import Submission.DG.Topology.PiecewiseLinear.PLCellPullback
import Submission.DG.Topology.PiecewiseLinear.PLCellBoundaryComplement
import Submission.DG.Topology.PiecewiseLinear.LocalInnermostDisk
import Submission.DG.Topology.PiecewiseLinear.PLModelIntersection
import Submission.DG.Topology.PiecewiseLinear.PolyhedralSphereInclusion
import Submission.DG.Topology.PiecewiseLinear.Section34CapDeletion
import Submission.DG.Topology.PiecewiseLinear.SphereSchoenflies
import Submission.DG.Topology.PiecewiseLinear.Section34MouthConnectivity
import Submission.DG.Topology.PiecewiseLinear.Section34VertexFrontier

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Connected/RelativeBoundary.lean ======
section


open Set

namespace DifferentialGeometry.Topology

variable {X : Type*} [TopologicalSpace X]

theorem IsPreconnected.subset_or_disjoint_of_disjoint_relativeBoundary
    {Y T D : Set X} (hY : IsPreconnected Y) (hYT : Y ⊆ T) (hD : IsClosed D)
    (hYB : Disjoint Y (D ∩ closure (T \ D))) : Y ⊆ D ∨ Disjoint D Y := by
  have hcover : Y ⊆ D ∪ closure (T \ D) := fun x hx => by
    by_cases hxD : x ∈ D
    · exact Or.inl hxD
    · exact Or.inr (subset_closure ⟨hYT hx, hxD⟩)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hY D (closure (T \ D))
      hD isClosed_closure hcover hYB.inter_eq with h | h
  · exact Or.inl h
  · exact Or.inr (disjoint_left.mpr fun x hxD hxY =>
      disjoint_left.mp hYB hxY ⟨hxD, h hxY⟩)

theorem subset_or_disjoint_of_pairwiseDisjoint_boundary
    {ι : Type*} {F : ι → Set X} {T D : Set X}
    (hF : ∀ i, IsPreconnected (F i)) (hFT : ∀ i, F i ⊆ T)
    (hdis : Pairwise fun i j => Disjoint (F i) (F j)) (hD : IsClosed D)
    (i₀ : ι) (hboundary : D ∩ closure (T \ D) = F i₀) :
    ∀ i, i ≠ i₀ → F i ⊆ D ∨ Disjoint D (F i) := by
  intro i hi
  exact IsPreconnected.subset_or_disjoint_of_disjoint_relativeBoundary (hF i) (hFT i) hD
    (hboundary.symm ▸ hdis hi)

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Connected/RelativeBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexIncidentFacesFinite.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}

theorem finite_setOf_section34Faces_incident_vertex
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex)
    (w : Section34VertexIndex 𝒦 𝒦') (k : ℕ) :
    {s : Section34SimplexIndex 𝒦 k | Section34Incident w.1 s.1}.Finite := by
  obtain ⟨a, ha⟩ := 𝒦'.complex.nonempty_of_mem_faces w.2.1
  have haK : a ∈ 𝒦.complex.space := by
    rw [← hsub.space_eq]
    exact 𝒦'.complex.convexHull_subset_space w.2.1
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr ha))
  refine Set.Finite.of_finite_image (f := fun s : Section34SimplexIndex 𝒦 k => s.1)
    ((𝒦.finite_faces_inter_of_isCompact (isCompact_singleton (x := a))
      (singleton_subset_iff.mpr haK)).subset ?_) Subtype.val_injective.injOn
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨s.2.1, a, hs (Finset.mem_coe.mpr ha), mem_singleton a⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexIncidentFacesFinite.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLCellBoundaryDiskSeparation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]

theorem IsPLCellOn.inter_closure_boundary_sdiff_eq_boundary
    {V S D J : Set M} (hV : IsPLCellOn 3 V S) (hD : IsPLCellOn 2 D J) (hDS : D ⊆ S) :
    D ∩ closure (S \ D) = J := by
  obtain ⟨P, p, u, hp, hu, hVP, hSP⟩ := hV
  have hP : IsPLBall 3 P := ⟨p, hp⟩
  have hfrP : frontier P ⊆ P := hP.isPolyhedron.isClosed.frontier_subset
  rw [IsPLHomeomorphOn.image_stdSimplexBoundary (n := 2) hp] at hSP
  let g := Function.invFunOn u P
  have hleft : LeftInvOn g u P := hu.injOn.leftInvOn_invFunOn
  have hDP : D ⊆ u '' P := by
    rw [← hVP]
    exact hDS.trans (by rw [hSP, hVP]; exact image_mono hfrP)
  obtain ⟨q, hq, hqJ⟩ := hD.exists_isPLHomeomorphOn_invFunOn hu hDP
  have hright : ∀ y ∈ u '' P, u (g y) = y :=
    fun y hy => hu.injOn.bijOn_image.invOn_invFunOn.2 hy
  have hDimage : u '' (g '' D) = D := by
    rw [image_image]
    calc
      (u ∘ g) '' D = id '' D := image_congr fun y hy => hright y (hDP hy)
      _ = D := image_id _
  have hJimage : u '' (g '' J) = J := by
    rw [image_image]
    calc
      (u ∘ g) '' J = id '' J :=
        image_congr fun y hy => hright y (hDP (hD.boundary_subset hy))
      _ = J := image_id _
  have hDfr : g '' D ⊆ frontier P := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hSP.subset (hDS hy)
    rw [← hzy, hleft (hfrP hz)]
    exact hz
  have hsource := hP.isPLSphere_frontier.inter_closure_sdiff_eq_image_stdSimplexBoundary
    hq hDfr
  have hclosure : closure (frontier P \ g '' D) ⊆ frontier P :=
    closure_minimal sdiff_subset isClosed_frontier
  have hclosed : IsClosed (u '' closure (frontier P \ g '' D)) :=
    ((hP.isPolyhedron.isCompact.of_isClosed_subset isClosed_closure
      (hclosure.trans hfrP)).image_of_continuousOn
        (hu.continuousOn.mono (hclosure.trans hfrP))).isClosed
  have hcl : closure (u '' (frontier P \ g '' D)) =
      u '' closure (frontier P \ g '' D) :=
    subset_antisymm (closure_minimal (image_mono subset_closure) hclosed)
      (ContinuousOn.image_closure (hu.continuousOn.mono (hclosure.trans hfrP)))
  have hdiff : u '' (frontier P \ g '' D) = S \ D := by
    rw [(hu.injOn.mono hfrP).image_sdiff_subset hDfr, ← hSP, hDimage]
  have hinter : u '' ((g '' D) ∩ closure (frontier P \ g '' D)) =
      (u '' (g '' D)) ∩ (u '' closure (frontier P \ g '' D)) :=
    image_inter_on fun x hx y hy hxy => hu.injOn (hclosure.trans hfrP hx)
      (hDfr.trans hfrP hy) hxy
  calc
    D ∩ closure (S \ D) = (u '' (g '' D)) ∩
        (u '' closure (frontier P \ g '' D)) := by rw [hDimage, ← hcl, hdiff]
    _ = u '' ((g '' D) ∩ closure (frontier P \ g '' D)) := hinter.symm
    _ = J := by rw [hsource, ← hqJ, hJimage]

theorem IsPLCellOn.inter_closure_sdiff_of_eventually_eq
    {V S T D J : Set M} (hV : IsPLCellOn 3 V S) (hD : IsPLCellOn 2 D J) (hDS : D ⊆ S)
    (hlocal : ∀ x ∈ D, ∀ᶠ y in 𝓝 x, y ∈ T ↔ y ∈ S) :
    D ∩ closure (T \ D) = J := by
  have hcl : ∀ x ∈ D, x ∈ closure (T \ D) ↔ x ∈ closure (S \ D) := by
    intro x hx
    obtain ⟨O, hOO, hO, hxO⟩ := _root_.mem_nhds_iff.mp (hlocal x hx)
    constructor
    · intro hxcl
      have hsub : O ∩ (T \ D) ⊆ S \ D := fun y hy => ⟨(hOO hy.1).mp hy.2.1, hy.2.2⟩
      exact closure_mono hsub (hO.inter_closure ⟨hxO, hxcl⟩)
    · intro hxcl
      have hsub : O ∩ (S \ D) ⊆ T \ D := fun y hy => ⟨(hOO hy.1).mpr hy.2.1, hy.2.2⟩
      exact closure_mono hsub (hO.inter_closure ⟨hxO, hxcl⟩)
  have heq : D ∩ closure (T \ D) = D ∩ closure (S \ D) := by
    ext x
    exact ⟨fun hx => ⟨hx.1, (hcl x hx.1).mp hx.2⟩,
      fun hx => ⟨hx.1, (hcl x hx.1).mpr hx.2⟩⟩
  exact heq.trans (hV.inter_closure_boundary_sdiff_eq_boundary hD hDS)

theorem IsPLCellOn.subset_or_disjoint_disk_of_eventually_eq
    {V S T D J Y : Set M} (hV : IsPLCellOn 3 V S) (hD : IsPLCellOn 2 D J) (hDS : D ⊆ S)
    (hlocal : ∀ x ∈ D, ∀ᶠ y in 𝓝 x, y ∈ T ↔ y ∈ S)
    (hY : IsPreconnected Y) (hYT : Y ⊆ T) (hYJ : Disjoint Y J) :
    Y ⊆ D ∨ Disjoint D Y :=
  DifferentialGeometry.Topology.IsPreconnected.subset_or_disjoint_of_disjoint_relativeBoundary
    hY hYT hD.isCompact.isClosed
    ((hV.inter_closure_sdiff_of_eventually_eq hD hDS hlocal).symm ▸ hYJ)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLCellBoundaryDiskSeparation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLCellBoundaryInnermostDisk.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem IsPLCellOn.exists_innermost_disk_subset_of_eventually_eq
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
    {V S T D₀ : Set M} (hV : IsPLCellOn 3 V S)
    {ι : Type*} [Finite ι] {F : ι → Set M}
    (hF : ∀ i, IsPolyhedralSphere (n := 3) 1 (F i))
    (hFT : ∀ i, F i ⊆ T) (hdis : Pairwise fun i j => Disjoint (F i) (F j))
    (i₀ : ι) (hD₀ : IsPLCellOn 2 D₀ (F i₀)) (hD₀S : D₀ ⊆ S)
    (hlocal : ∀ x ∈ D₀, ∀ᶠ y in 𝓝 x, y ∈ T ↔ y ∈ S) :
    ∃ (i : ι) (D : Set M), IsPLCellOn 2 D (F i) ∧ D ⊆ D₀ ∧
      ∀ j, j ≠ i → Disjoint D (F j) := by
  obtain ⟨P, p, u, hp, hu, hVP, hSP⟩ := hV
  have hP : IsPLBall 3 P := ⟨p, hp⟩
  have hfrP : frontier P ⊆ P := hP.isPolyhedron.isClosed.frontier_subset
  rw [IsPLHomeomorphOn.image_stdSimplexBoundary (n := 2) hp] at hSP
  let g := Function.invFunOn u P
  have hleft : LeftInvOn g u P := hu.injOn.leftInvOn_invFunOn
  have hD₀P : D₀ ⊆ u '' P := by
    rw [← hVP]
    exact hD₀S.trans (by rw [hSP, hVP]; exact image_mono hfrP)
  have hright : ∀ y ∈ u '' P, u (g y) = y :=
    fun y hy => hu.injOn.bijOn_image.invOn_invFunOn.2 hy
  have hD₀fr : g '' D₀ ⊆ frontier P := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hSP.subset (hD₀S hy)
    rw [← hzy, hleft (hfrP hz)]
    exact hz
  let I := {i : ι // F i ⊆ D₀}
  let G : I → Set E3 := fun i => g '' F i
  have hG : ∀ i, IsPLSphere 1 (G i) :=
    fun i => hu.isPLSphere_invFunOn_image (hF i) (i.2.trans hD₀P)
  have hGfr : ∀ i, G i ⊆ frontier P := fun i => (image_mono i.2).trans hD₀fr
  have hGdis : Pairwise fun i j => Disjoint (G i) (G j) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro x ⟨y, hy, hyx⟩ ⟨z, hz, hzx⟩
    have hyz : y = z := by
      rw [← hright y (hD₀P (i.2 hy)), ← hright z (hD₀P (j.2 hz)), hyx, hzx]
    exact disjoint_left.mp (hdis (fun heq => hij (Subtype.ext heq))) hy (hyz.symm ▸ hz)
  obtain ⟨q₀, hq₀, hq₀J⟩ := hD₀.exists_isPLHomeomorphOn_invFunOn hu hD₀P
  let k₀ : I := ⟨i₀, hD₀.boundary_subset⟩
  obtain ⟨k, D, q, hq, hDD₀, hqG, hclean⟩ :=
    hP.isPLSphere_frontier.exists_innermost_disk_subset_of_eventually_eq
      hq₀ hD₀fr (fun _ _ => Filter.Eventually.of_forall fun _ => Iff.rfl)
      hG hGfr hGdis k₀ hq₀J.symm
  have hDP : D ⊆ P := hDD₀.trans (hD₀fr.trans hfrP)
  have hDpoly : IsPolyhedron D := (IsPLBall.isPolyhedron ⟨q, hq⟩)
  have himageG : u '' G k = F k := by
    rw [image_image]
    calc
      (u ∘ g) '' F k = id '' F k := image_congr fun y hy => hright y (hD₀P (k.2 hy))
      _ = F k := image_id _
  have hcell : IsPLCellOn 2 (u '' D) (F k) :=
    ⟨D, q, u, hq, hu.mono_of_polyhedron hDpoly hDP, rfl, by rw [hqG, himageG]⟩
  have himageD : u '' D ⊆ D₀ := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, hyz⟩ := hDD₀ hz
    rw [← hyz, hright y (hD₀P hy)]
    exact hy
  refine ⟨k, u '' D, hcell, himageD, fun j hjk => ?_⟩
  by_cases hj : F j ⊆ D₀
  · apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ hxj
    apply disjoint_left.mp (hclean ⟨j, hj⟩ (fun heq => hjk (congrArg Subtype.val heq))) hx
    exact ⟨u x, hxj, hleft (hDP hx)⟩
  · have hji : j ≠ i₀ := fun heq => hj (heq.symm ▸ hD₀.boundary_subset)
    have hV' : IsPLCellOn 3 V S := ⟨P, p, u, hp, hu, hVP, by
      rw [IsPLHomeomorphOn.image_stdSimplexBoundary (n := 2) hp]
      exact hSP⟩
    rcases hV'.subset_or_disjoint_disk_of_eventually_eq hD₀ hD₀S hlocal
        (hF j).isConnected.isPreconnected (hFT j) (hdis hji) with h | h
    · exact (hj h).elim
    · exact h.mono_left himageD

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLCellBoundaryInnermostDisk.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLCellBoundaryCircleFilling.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPLCellOn.exists_boundary_disk_disjoint_of_isPreconnected
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
    {V S Y J : Set M} (hV : IsPLCellOn 3 V S) (hY : IsPreconnected Y) (hYS : Y ⊆ S)
    (hJ : IsPolyhedralSphere (n := 3) 1 J) (hJS : J ⊆ S) (hYJ : Disjoint Y J) :
    ∃ D : Set M, IsPLCellOn 2 D J ∧ D ⊆ S ∧ Disjoint Y D := by
  obtain ⟨P, p, u, hp, hu, -, hSP⟩ := hV
  have hP : IsPLBall 3 P := ⟨p, hp⟩
  have hfrP : frontier P ⊆ P := hP.isPolyhedron.isClosed.frontier_subset
  rw [IsPLHomeomorphOn.image_stdSimplexBoundary (n := 2) hp] at hSP
  let g := Function.invFunOn u P
  have hleft : LeftInvOn g u P := hu.injOn.leftInvOn_invFunOn
  have hSuP : S ⊆ u '' P := by rw [hSP]; exact image_mono hfrP
  have hright : ∀ y ∈ u '' P, u (g y) = y :=
    fun y hy => hu.injOn.bijOn_image.invOn_invFunOn.2 hy
  have hgfr : g '' S ⊆ frontier P := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hSP.subset hy
    rw [← hzy, hleft (hfrP hz)]
    exact hz
  have hJmodel : IsPLSphere 1 (g '' J) :=
    hu.isPLSphere_invFunOn_image hJ (hJS.trans hSuP)
  have hYmodel : IsPreconnected (g '' Y) := hY.image g
    ((show ContinuousOn g (u '' P) from fun x hx =>
      (hu.isPLOn_inverse hu.injOn.leftInvOn_invFunOn x hx).continuousWithinAt).mono
        (hYS.trans hSuP))
  have hdis : Disjoint (g '' Y) (g '' J) := by
    apply disjoint_left.mpr
    rintro x ⟨y, hy, hyx⟩ ⟨z, hz, hzx⟩
    have hyz : y = z := by
      rw [← hright y (hSuP (hYS hy)), ← hright z (hSuP (hJS hz)), hyx, hzx]
    exact disjoint_left.mp hYJ hy (hyz.symm ▸ hz)
  obtain ⟨D, q, hq, hDfr, hYD, hqJ⟩ :=
    hP.isPLSphere_frontier.exists_isPLBall_with_boundary_disjoint_of_isPreconnected
      hYmodel ((image_mono hYS).trans hgfr) hJmodel ((image_mono hJS).trans hgfr) hdis
  have hDP : D ⊆ P := hDfr.trans hfrP
  have hDpoly : IsPolyhedron D := (IsPLBall.isPolyhedron ⟨q, hq⟩)
  have himageJ : u '' (g '' J) = J := by
    rw [image_image]
    calc
      (u ∘ g) '' J = id '' J := image_congr fun y hy => hright y (hSuP (hJS hy))
      _ = J := image_id _
  refine ⟨u '' D, ⟨D, q, u, hq, hu.mono_of_polyhedron hDpoly hDP, rfl, ?_⟩, ?_, ?_⟩
  · rw [hqJ, himageJ]
  · rw [hSP]
    exact image_mono hDfr
  · apply disjoint_left.mpr
    rintro y hy ⟨z, hz, hzy⟩
    apply disjoint_left.mp hYD (show z ∈ g '' Y from ?_) hz
    exact ⟨y, hy, by rw [← hzy, hleft (hDP hz)]⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLCellBoundaryCircleFilling.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicVertexCompression.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {f₁ h : M₁ → M₂}
  {H : Finset Ea → Set M₂} {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}

open Classical in
theorem exists_section34_vertex_disk_avoiding_all_split_disks
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : IsPLHomeomorphInto 3 f₁ (section34CutNeighborhood src))
    (s : Section34SimplexIndex 𝒦 3) (w : Section34VertexIndex 𝒦 𝒦')
    {J : Set M₂} (hJ : IsPolyhedralSphere (n := 3) 1 J) (hJP : J ⊆ fblBd s)
    (hJV : J ⊆ section34VertexBallImage src f₁ w)
    (hJN : J ⊆ frontier (⋃ v, section34VertexBallImage src f₁ v))
    (hJE : ∀ e : Section34EdgeIndex 𝒦 𝒦', Disjoint J (section34SplitDiskImage src f₁ e))
    (hfill : ∀ t : Section34SimplexIndex 𝒦 3, Section34Incident w.1 t.1 →
      Disjoint J (fblBd t) →
      (∀ e : Section34EdgeIndex 𝒦 𝒦', Section34Incident e.1 t.1 →
        Disjoint J (section34SplitDiskImage srcBd f₁ e)) →
      ∃ D : Set M₂, IsPLCellOn 2 D J ∧ D ⊆ section34VertexBallImage srcBd f₁ w ∧
        ∀ e : Section34EdgeIndex 𝒦 𝒦', Section34Incident e.1 t.1 →
          Disjoint D (section34SplitDiskImage src f₁ e)) :
    ∃ D : Set M₂, IsPLCellOn 2 D J ∧ D ⊆ section34VertexBallImage srcBd f₁ w ∧
      ∀ e : Section34EdgeIndex 𝒦 𝒦', Disjoint D (section34SplitDiskImage src f₁ e) := by
  have hV := hcut.isPLCellOn_vertexBallImage hf₁ w
  have hJS : J ⊆ section34VertexBallImage srcBd f₁ w := by
    rw [hV.boundary_eq_frontier]
    exact fun x hx => ⟨subset_closure (hJV hx), fun hi =>
      (hJN hx).2 (interior_mono (subset_iUnion _ w) hi)⟩
  have hws : Section34Incident w.1 s.1 := by
    by_contra hnot
    obtain ⟨x, hx⟩ := hJ.isConnected.nonempty
    exact notMem_empty x (hinv.2.2.1 s w hnot ▸
      ⟨(hinv.1 s).boundary_subset (hJP hx), hJV hx⟩)
  obtain ⟨Y, hY, hYS, hEY⟩ := exists_section34_connected_set_containing_split_disks
    hcut hf₁ hinv s w hws hJP hJN hJE hfill
  obtain ⟨D, hD, hDS, hYD⟩ := hV.exists_boundary_disk_disjoint_of_isPreconnected
    hY.isPreconnected (hYS.trans sdiff_subset) hJ hJS
      (disjoint_left.mpr fun x hx hxJ => (hYS hx).2 hxJ)
  refine ⟨D, hD, hDS, fun e => ?_⟩
  by_cases hwe : w.1 ⊆ e.1
  · exact (hYD.mono_left (hEY e hwe)).symm
  · apply disjoint_left.mpr
    intro x hxD hxE
    exact hwe (hcut.subset_of_mem_splitDiskImage hf₁.injOn hxE
      (hV.boundary_subset (hDS hxD)))

open Classical in
theorem exists_section34_compression_of_vertex_trace_circle
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : IsPLHomeomorphInto 3 f₁ (section34CutNeighborhood src))
    (hfamily : ∀ t : Section34SimplexIndex 𝒦 3,
      ∃ (ι : Type) (_ : Finite ι) (F : ι → Set M₂),
        (∀ i, IsPolyhedralSphere (n := 3) 1 (F i)) ∧
        (Pairwise fun i j => Disjoint (F i) (F j)) ∧
        fblBd t ∩ frontier (⋃ v, section34VertexBallImage src f₁ v) = ⋃ i, F i)
    (s : Section34SimplexIndex 𝒦 3) (w : Section34VertexIndex 𝒦 𝒦')
    {J : Set M₂} (hJ : IsPolyhedralSphere (n := 3) 1 J) (hJP : J ⊆ fblBd s)
    (hJV : J ⊆ section34VertexBallImage src f₁ w)
    (hJN : J ⊆ frontier (⋃ v, section34VertexBallImage src f₁ v))
    (hJE : ∀ e : Section34EdgeIndex 𝒦 𝒦', Disjoint J (section34SplitDiskImage src f₁ e))
    (hfill : ∀ t : Section34SimplexIndex 𝒦 3, Section34Incident w.1 t.1 →
      Disjoint J (fblBd t) →
      (∀ e : Section34EdgeIndex 𝒦 𝒦', Section34Incident e.1 t.1 →
        Disjoint J (section34SplitDiskImage srcBd f₁ e)) →
      ∃ D : Set M₂, IsPLCellOn 2 D J ∧ D ⊆ section34VertexBallImage srcBd f₁ w ∧
        ∀ e : Section34EdgeIndex 𝒦 𝒦', Section34Incident e.1 t.1 →
          Disjoint D (section34SplitDiskImage src f₁ e)) :
    ∃ t : Section34SimplexIndex 𝒦 3,
      Section34Compression 𝒦 𝒦' (section34VertexBallImage srcBd f₁)
        (section34SplitDiskImage src f₁) fbl fblBd t := by
  have hV := hcut.isPLCellOn_vertexBallImage hf₁ w
  let T := frontier (⋃ v, section34VertexBallImage src f₁ v)
  obtain ⟨D₀, hD₀, hD₀S, hD₀E⟩ := exists_section34_vertex_disk_avoiding_all_split_disks
    hinv hcut hf₁ s w hJ hJP hJV hJN hJE hfill
  have hlocal : ∀ x ∈ D₀, ∀ᶠ y in 𝓝 x, y ∈ T ↔
      y ∈ section34VertexBallImage srcBd f₁ w := by
    intro x hx
    exact hcut.frontier_eventually_eq_vertexBallBoundary hf₁ w
      (hV.boundary_subset (hD₀S hx)) fun e hxe => disjoint_left.mp (hD₀E e) hx hxe
  have hD₀T : D₀ ⊆ T := fun x hx => (hlocal x hx).self_of_nhds.mpr (hD₀S hx)
  have hws : Section34Incident w.1 s.1 := by
    by_contra hnot
    obtain ⟨x, hx⟩ := hJ.isConnected.nonempty
    exact notMem_empty x (hinv.2.2.1 s w hnot ▸
      ⟨(hinv.1 s).boundary_subset (hJP hx), hJV hx⟩)
  let A := {t : Section34SimplexIndex 𝒦 3 // Section34Incident w.1 t.1}
  let _ : Finite A := (finite_setOf_section34Faces_incident_vertex hcut.2.1 w 3).to_subtype
  choose I hI F hF hdis htrace using fun t : A => hfamily t
  let _ : ∀ t : A, Finite (I t) := hI
  let B := Σ t : A, I t
  let G : B → Set M₂ := fun i => F i.1 i.2
  have hG : ∀ i, IsPolyhedralSphere (n := 3) 1 (G i) := fun i => hF i.1 i.2
  have hGP : ∀ i, G i ⊆ fblBd i.1.1 := fun i x hx =>
    (htrace i.1).symm.subset (mem_iUnion.mpr ⟨i.2, hx⟩) |>.1
  have hGT : ∀ i, G i ⊆ T := fun i x hx =>
    (htrace i.1).symm.subset (mem_iUnion.mpr ⟨i.2, hx⟩) |>.2
  have hGdis : Pairwise fun i j => Disjoint (G i) (G j) := by
    rintro ⟨t, i⟩ ⟨v, j⟩ hne
    by_cases htv : t = v
    · subst v
      exact hdis t (fun hij => hne (by cases hij; rfl))
    · apply disjoint_left.mpr
      intro x hxi hxj
      exact (hGT ⟨t, i⟩ hxi).2 (hinv.2.2.2.1 t v
        (fun heq => htv (Subtype.ext heq))
        ⟨(hinv.1 t).boundary_subset (hGP ⟨t, i⟩ hxi),
          (hinv.1 v).boundary_subset (hGP ⟨v, j⟩ hxj)⟩)
  have hJU : J ⊆ ⋃ i, G i := by
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp ((htrace ⟨s, hws⟩).subset ⟨hJP hx, hJN hx⟩)
    exact mem_iUnion.mpr ⟨⟨⟨s, hws⟩, i⟩, hxi⟩
  have hpair : (range G).PairwiseDisjoint id := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact hGdis (fun hij => hne (congrArg G hij))
  have hmem : J ∈ range G :=
    (setOf_isPolyhedralSphere_one_subset_sUnion_eq (finite_range G)
      (by rintro _ ⟨i, rfl⟩; exact hG i) hpair).subset
        ⟨hJ, by simpa only [sUnion_range] using hJU⟩
  obtain ⟨i₀, hi₀⟩ := hmem
  obtain ⟨i, D, hD, hDD₀, hclean⟩ :=
    hV.exists_innermost_disk_subset_of_eventually_eq hG hGT hGdis i₀
      (hi₀.symm ▸ hD₀) hD₀S hlocal
  have hDT : D ⊆ T := hDD₀.trans hD₀T
  have hDV : D ⊆ section34VertexBallImage src f₁ w :=
    (hDD₀.trans hD₀S).trans hV.boundary_subset
  have hDG : D ∩ fblBd i.1.1 = G i := by
    apply Subset.antisymm
    · rintro x ⟨hxD, hxP⟩
      obtain ⟨j, hxj⟩ := mem_iUnion.mp ((htrace i.1).subset ⟨hxP, hDT hxD⟩)
      by_cases hji : (⟨i.1, j⟩ : B) = i
      · exact hji ▸ hxj
      · exact (disjoint_left.mp (hclean ⟨i.1, j⟩ hji) hxD hxj).elim
    · exact fun x hx => ⟨hD.boundary_subset hx, hGP i hx⟩
  have hball : ∀ t : Section34SimplexIndex 𝒦 3, t ≠ i.1.1 → Disjoint D (fbl t) := by
    intro t hti
    by_cases hwt : Section34Incident w.1 t.1
    · have hbd : Disjoint D (fblBd t) := by
        apply disjoint_left.mpr
        intro x hxD hxP
        obtain ⟨j, hxj⟩ := mem_iUnion.mp ((htrace ⟨t, hwt⟩).subset ⟨hxP, hDT hxD⟩)
        exact disjoint_left.mp (hclean ⟨⟨t, hwt⟩, j⟩
          (fun heq => hti (congrArg (fun k : B => k.1.1) heq))) hxD hxj
      have hfr : Disjoint D (frontier (fbl t)ᶜ) := by
        rw [frontier_compl, ← (hinv.1 t).boundary_eq_frontier]
        exact hbd
      obtain ⟨x, hx⟩ := (hG i).isConnected.nonempty
      have hnot : x ∉ fbl t := fun hxt => (hGT i hx).2
        (hinv.2.2.2.1 i.1.1 t hti.symm
          ⟨(hinv.1 i.1.1).boundary_subset (hGP i hx), hxt⟩)
      have hsub : D ⊆ (fbl t)ᶜ := IsPreconnected.subset_of_disjoint_frontier
        hD.isConnected.isPreconnected ⟨x, hD.boundary_subset hx, hnot⟩ hfr
      exact disjoint_left.mpr fun y hy hyt => hsub hy hyt
    · exact disjoint_left.mpr fun x hxD hxF =>
        notMem_empty x (hinv.2.2.1 t w hwt ▸ ⟨hxF, hDV hxD⟩)
  exact ⟨i.1.1, w, D, G i, hD, hDD₀.trans hD₀S, hGP i, hDG,
    fun e => (hD₀E e).mono_left hDD₀, fun t hti => (hball t hti).mono_left sdiff_subset⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicVertexCompression.lean ======
