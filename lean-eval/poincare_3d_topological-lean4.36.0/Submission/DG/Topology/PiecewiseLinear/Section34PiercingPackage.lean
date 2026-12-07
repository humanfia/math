-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/ChartRelativeGeneralPosition.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingCircles.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingConditionsOfCrossings.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexApproximation.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingSourceSides.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingSourceBuffers.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingSideStability.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingRegionStability.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingBufferStability.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingAuxiliaryScales.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexChartScales.lean, DifferentialGeometry/Topology/PiecewiseLinear/CrossingTracePolyhedron.lean, DifferentialGeometry/Topology/PiecewiseLinear/CrossingSurfaceLineChart.lean, DifferentialGeometry/Topology/PiecewiseLinear/PolyhedralSurfaceCharts.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingAnnularCrossings.lean, DifferentialGeometry/Topology/PiecewiseLinear/DisjointSupportedHomeomorphs.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexSupportedMoves.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingIntersectionConfinement.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingSurfacePatches.lean, DifferentialGeometry/Topology/PiecewiseLinear/SupportedSurfaceGeneralPosition.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34RelativeVertexCrossings.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingPackage.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.GeneralPosition
import Submission.DG.Topology.PiecewiseLinear.ChartConjugate
import Submission.DG.Topology.PiecewiseLinear.CrossingTraceCircles
import Submission.DG.Topology.PiecewiseLinear.PLSphereLocallyPlanar
import Submission.DG.Topology.PiecewiseLinear.ChartComplexPiece
import Submission.DG.Topology.PiecewiseLinear.Section34Frame
import Submission.DG.Topology.PiecewiseLinear.IsPLHomeomorphIntoMonoOfIsPLCellOn
import Submission.DG.Topology.PiecewiseLinear.CompactEmbeddingApproximation
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingSourceBicollar
import Submission.DG.Topology.PiecewiseLinear.IsAnnulusOnCompact
import Submission.DG.Topology.PiecewiseLinear.PLCellOnInteriorRegionStability
import Submission.DG.Topology.PiecewiseLinear.BallReplacement
import Submission.DG.Topology.PiecewiseLinear.Section34IncidentEdgeFinite
import Submission.DG.Topology.PiecewiseLinear.PieceParametrization
import Submission.DG.Topology.PiecewiseLinear.PLCellOnBoundary
import Submission.DG.Topology.PiecewiseLinear.Section34FaceBallUpdate
import Mathlib.Topology.Homeomorph.Lemmas
import Submission.DG.Topology.PiecewiseLinear.Pasting
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.NhdsWithin
import Submission.DG.Topology.PiecewiseLinear.Exhaustion
import Submission.DG.Topology.PiecewiseLinear.PieceMap
import Submission.DG.Topology.PiecewiseLinear.PLCellOnBoundarySphere
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingNonempty

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ChartRelativeGeneralPosition.lean ======
section


open Set Topology Metric
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_small_isPL_homeomorph_generalPosition_off_polyhedron_in_chart
    {X : Type*} [MetricSpace X] [ChartedSpace E3 X]
    (e : OpenPartialHomeomorph X E3) (he : e ∈ (plGroupoid 3).maximalAtlas X)
    (K L : Geometry.SimplicialComplex ℝ E3) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (hL : IsCombinatorialManifoldWithBoundary 2 L) {Q : Set E3} (hQ : IsPolyhedron Q)
    {U : Set X} (hU : IsOpen U) (hKU : K.space ⊆ e '' (e.source ∩ U))
    (hQU : Q ⊆ e '' (e.source ∩ U)) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : X ≃ₜ X, IsPL 3 3 h ∧ IsPL 3 3 h.symm ∧
      (∀ x, dist (h x) x < ε) ∧ EqOn h id Uᶜ ∧
      EqOn h id (e.symm '' Q) ∧ MapsTo h e.source e.source ∧
      IsPLHomeomorphOn (e ∘ h ∘ e.symm) K.space ((e ∘ h ∘ e.symm) '' K.space) ∧
      IsPolyhedron (((e ∘ h ∘ e.symm) '' K.space) ∩ L.space) ∧
      ∀ z ∈ ((e ∘ h ∘ e.symm) '' K.space) ∩ L.space, z ∉ Q →
        HasPLCrossingAt ((e ∘ h ∘ e.symm) '' K.space) L.space z := by
  classical
  let V := e '' (e.source ∩ U)
  have hV : IsOpen V := e.isOpen_image_source_inter hU
  have hVt : V ⊆ e.target := by
    rintro z ⟨x, hx, rfl⟩
    exact e.map_source hx.1
  have hcompact : IsCompact (K.space ∪ Q) := (isPolyhedron_space K).isCompact.union hQ.isCompact
  obtain ⟨r, hr, hrV⟩ := hcompact.exists_cthickening_subset_open hV
    (union_subset hKU hQU)
  let C := cthickening r (K.space ∪ Q)
  let O := thickening r (K.space ∪ Q)
  have hC : IsCompact C := isCompact_of_isClosed_isBounded isClosed_cthickening
    hcompact.isBounded.cthickening
  have hCt : C ⊆ e.target := hrV.trans hVt
  have hOC : O ⊆ C := thickening_subset_cthickening r (K.space ∪ Q)
  obtain ⟨δ, hδ, hδbound⟩ := e.exists_uniform_conjugateMap_radius hC hCt hε
  obtain ⟨k, -, -, -, -, hk, hkclose, hkfix, hkQ, hkcross⟩ :=
    exists_small_homeomorph_generalPosition_off_polyhedron_with_lipschitz_displacement
      K L hK hL (by simp) hQ isOpen_thickening
      (subset_union_left.trans (self_subset_thickening hr _))
      (subset_union_right.trans (self_subset_thickening hr _)) hδ zero_lt_one
  let k₀ : E3 ≃ₜ E3 :=
    { toFun := k
      invFun := Function.invFunOn k univ
      left_inv := fun z => hk.bijOn.invOn_invFunOn.1 (mem_univ z)
      right_inv := fun z => hk.bijOn.invOn_invFunOn.2 (mem_univ z)
      continuous_toFun := continuousOn_univ.mp hk.isPiecewiseAffineOn.continuousOn
      continuous_invFun := continuousOn_univ.mp hk.isPiecewiseAffineOn_invFunOn.continuousOn }
  have hkC : EqOn k₀ id Cᶜ := fun z hz => hkfix (fun hzO => hz (hOC hzO))
  obtain ⟨hkmap, hclose⟩ := hδbound k₀ (fun z _ => hkclose z) hkC
  let h := e.conjugateHomeomorph k₀ hC hCt hkC
  have hmap : MapsTo h e.source e.source := by
    intro x hx
    rw [show h x = e.conjugateMap k₀ x from rfl, e.conjugateMap_of_mem k₀ hx]
    exact e.map_target (hkmap (e.map_source hx))
  have hcoord : EqOn (e ∘ h ∘ e.symm) k K.space := by
    intro z hz
    have hzt := hVt (hKU hz)
    change e (e.conjugateMap k₀ (e.symm z)) = k z
    rw [e.conjugateMap_of_mem k₀ (e.map_target hzt), e.right_inv hzt,
      e.right_inv (hkmap hzt)]
    rfl
  have himage : (e ∘ h ∘ e.symm) '' K.space = k '' K.space := hcoord.image_eq
  have hkCsymm : EqOn k₀.symm id Cᶜ := by
    intro z hz
    have hfixed := congrArg k₀.symm (hkC hz)
    simpa only [Homeomorph.symm_apply_apply, id_eq] using hfixed.symm
  have hplsymm : IsPL 3 3 h.symm :=
    isPL_conjugateHomeomorph e he k₀.symm hk.isPiecewiseAffineOn_invFunOn hC hCt hkCsymm
  refine ⟨h, isPL_conjugateHomeomorph e he k₀ hk.isPiecewiseAffineOn hC hCt hkC,
    hplsymm, hclose, ?_, ?_, hmap, ?_, ?_, ?_⟩
  · intro x hx
    apply e.conjugateMap_eqOn_compl hkC
    rintro ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hwz⟩ := hrV hz
    have heq : e.symm z = w := by rw [← hwz, e.left_inv hw.1]
    exact hx (heq.symm ▸ hw.2)
  · rintro x ⟨z, hz, rfl⟩
    have hzt := hVt (hQU hz)
    change e.conjugateMap k₀ (e.symm z) = e.symm z
    rw [e.conjugateMap_of_mem k₀ (e.map_target hzt), e.right_inv hzt]
    exact congrArg e.symm (hkQ hz)
  · rw [himage]
    exact (hk.restrict (isPolyhedron_space K) (subset_univ _)).congr hcoord
  · rw [himage]
    exact ((isPolyhedron_space K).image_of_isPiecewiseAffineOn
      (hk.isPiecewiseAffineOn.mono_of_isPolyhedron (isPolyhedron_space K) (subset_univ _))
      (hk.bijOn.injOn.mono (subset_univ _))).inter (isPolyhedron_space L)
  · rw [himage]
    exact hkcross

theorem exists_small_isPL_homeomorph_sphere_crossing_in_chart
    {X : Type*} [MetricSpace X] [ChartedSpace E3 X]
    (e : OpenPartialHomeomorph X E3) (he : e ∈ (plGroupoid 3).maximalAtlas X)
    (K L : Geometry.SimplicialComplex ℝ E3) [Finite K.faces] [Finite L.faces]
    (hK : IsPLSphere 2 K.space) {P : Set E3} (hP : IsPLBall 3 P)
    (hLP : L.space = frontier P) {Q : Set E3} (hQ : IsPolyhedron Q)
    (hQL : Disjoint Q L.space) {U : Set X} (hU : IsOpen U)
    (hKU : K.space ⊆ e '' (e.source ∩ U)) (hQU : Q ⊆ e '' (e.source ∩ U))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : X ≃ₜ X, IsPL 3 3 h ∧ IsPL 3 3 h.symm ∧
      (∀ x, dist (h x) x < ε) ∧ EqOn h id Uᶜ ∧
      EqOn h id (e.symm '' Q) ∧ MapsTo h e.source e.source ∧
      IsPLHomeomorphOn (e ∘ h ∘ e.symm) K.space ((e ∘ h ∘ e.symm) '' K.space) ∧
      IsPolyhedron (((e ∘ h ∘ e.symm) '' K.space) ∩ L.space) ∧
      (∀ z ∈ ((e ∘ h ∘ e.symm) '' K.space) ∩ L.space,
        HasPLCrossingAt ((e ∘ h ∘ e.symm) '' K.space) L.space z) ∧
      ∀ z ∈ ((e ∘ h ∘ e.symm) '' K.space) ∩ L.space,
        ∃ (V : Set E3) (φ : E3 → ℝ × ℝ × ℝ) (ρ : ℝ), IsOpen V ∧ z ∈ V ∧ 0 < ρ ∧
          IsPLHomeomorphOn φ V (Metric.ball 0 ρ) ∧ φ z = 0 ∧
          ∀ y ∈ V, (y ∈ (e ∘ h ∘ e.symm) '' K.space ↔ (φ y).2.2 = 0) ∧
            (y ∈ L.space ↔ (φ y).2.1 = 0) := by
  have hKman : IsCombinatorialManifold 2 K :=
    IsPLSphere.isCombinatorialManifold (n := 1) hK
  have hLsphere : IsPLSphere 2 L.space := by
    rw [hLP]
    exact hP.isPLSphere_frontier
  have hLman : IsCombinatorialManifold 2 L :=
    IsPLSphere.isCombinatorialManifold (n := 1) hLsphere
  obtain ⟨h, hh, hhsymm, hclose, hfix, hfixQ, hmap, hcoord, hpoly, hcross⟩ :=
    exists_small_isPL_homeomorph_generalPosition_off_polyhedron_in_chart e he K L
      hKman.isCombinatorialManifoldWithBoundary hLman.isCombinatorialManifoldWithBoundary
      hQ hU hKU hQU hε
  have hcrossAll : ∀ z ∈ ((e ∘ h ∘ e.symm) '' K.space) ∩ L.space,
      HasPLCrossingAt ((e ∘ h ∘ e.symm) '' K.space) L.space z :=
    fun z hz => hcross z hz (fun hzQ => Set.disjoint_left.mp hQL hzQ hz.2)
  refine ⟨h, hh, hhsymm, hclose, hfix, hfixQ, hmap, hcoord, hpoly, hcrossAll, ?_⟩
  intro z hz
  have hS := hK.of_isPLHomeomorphOn hcoord
  have hzP : z ∈ frontier P := hLP ▸ hz.2
  have hzcl : z ∈ closure (interior P) := by
    rw [hP.closure_interior]
    exact hP.isPolyhedron.isClosed.frontier_subset hzP
  have hcrossP := hcrossAll z hz
  rw [hLP] at hcrossP ⊢
  exact hcrossP.exists_lineChart hz.1 (hS.exists_isOpen_inter_homeomorph_of_two hz.1)
    hP.isPolyhedron.isClosed hzcl

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ChartRelativeGeneralPosition.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingCircles.lean ======
section


open Set Topology
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem isPolyhedralSphere_symm_image_of_mem_maximalAtlas
    {n m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hc : c ∈ (plGroupoid n).maximalAtlas M) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsPLSphere m C) (hCc : C ⊆ c.target) :
    IsPolyhedralSphere (n := n) m (c.symm '' C) := by
  obtain ⟨K, hfin, hKC⟩ := hC.isPolyhedron.exists_simplicialComplex
  rw [← hKC] at hC hCc ⊢
  refine ⟨⟨n, {
    complex := K
    finite_faces := hfin
    map := c.symm
    bijOn := (injOn_symm_of_subset_target c hCc).bijOn_image
    continuousOn := c.continuousOn_symm.mono hCc
    isPiecewiseAffineOn_chart := ?_
    isPiecewiseAffineOn_chart_symm := ?_ }⟩, hC⟩
  · intro e he
    have ht := (mem_plGroupoid_iff.mp ((mem_maximalAtlas_iff.mp hc e he).1)).1
    have hdom : (c.symm ≫ₕ e).source ∩ K.space = K.space ∩ c.symm ⁻¹' e.source := by
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
      ext x
      exact ⟨fun hx => ⟨hx.2, hx.1.2⟩, fun hx => ⟨⟨hCc hx.1, hx.2⟩, hx.1⟩⟩
    have hp := ht.inter_of_isPolyhedron hC.isPolyhedron
    rw [hdom] at hp
    exact hp.congr fun _ _ => rfl
  · intro e he
    have ht := (mem_plGroupoid_iff.mp ((mem_maximalAtlas_iff.mp hc e he).2)).1
    have himg : c.symm '' K.space = c.source ∩ c ⁻¹' K.space :=
      c.symm_image_eq_source_inter_preimage hCc
    have hdom : (e.symm ≫ₕ c).source ∩ (e.symm ≫ₕ c) ⁻¹' K.space =
        e.target ∩ e.symm ⁻¹' (c.symm '' K.space) := by
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, himg]
      ext x
      simp only [mem_inter_iff, mem_preimage, OpenPartialHomeomorph.trans_apply]
      tauto
    have hp := ht.inter_preimage_of_isPolyhedron hC.isPolyhedron
    rw [hdom] at hp
    refine hp.congr fun x hx => ?_
    have hxC : e.symm x ∈ c.source ∩ c ⁻¹' K.space := himg ▸ hx.2
    change Function.invFunOn c.symm K.space (e.symm x) = c (e.symm x)
    conv_lhs => rw [← c.left_inv hxC.1]
    exact (injOn_symm_of_subset_target c hCc).leftInvOn_invFunOn hxC.2

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_positive_finite_crossing_circle_family {A B : Set E3}
    (hpoly : IsPolyhedron (A ∩ B))
    (hcross : ∀ x ∈ A ∩ B, HasPLCrossingAt A B x)
    (hline : ∀ x ∈ A ∩ B, ∃ (V : Set E3) (φ : E3 → ℝ × ℝ × ℝ) (ρ : ℝ),
      IsOpen V ∧ x ∈ V ∧ 0 < ρ ∧ IsPLHomeomorphOn φ V (Metric.ball 0 ρ) ∧ φ x = 0 ∧
        ∀ y ∈ V, (y ∈ A ↔ (φ y).2.2 = 0) ∧ (y ∈ B ↔ (φ y).2.1 = 0))
    (hne : (A ∩ B).Nonempty) :
    ∃ (cnt : ℕ) (Pg : ℕ → Set E3), 0 < cnt ∧ A ∩ B = ⋃ i < cnt, Pg i ∧
      (∀ i < cnt, IsPLSphere 1 (Pg i) ∧ Pg i ⊆ A ∩ B) ∧
      ∀ i < cnt, ∀ j < cnt, i ≠ j → Disjoint (Pg i) (Pg j) := by
  classical
  obtain ⟨ι, hι, C, hC, hdisj, hcover⟩ :=
    exists_iUnion_isPLSphere_one_of_forall_lineChart hpoly hcross hline
  let _ : Finite ι := hι
  let _ : Fintype ι := Fintype.ofFinite ι
  have hιne : Nonempty ι := by
    obtain ⟨x, hx⟩ := hne
    rw [hcover] at hx
    obtain ⟨i, -⟩ := mem_iUnion.mp hx
    exact ⟨i⟩
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let Pg : ℕ → Set E3 := fun i => if hi : i < Fintype.card ι then C (e ⟨i, hi⟩) else ∅
  have hPg (i : ℕ) (hi : i < Fintype.card ι) : Pg i = C (e ⟨i, hi⟩) := dite_eq_left hi
  refine ⟨Fintype.card ι, Pg, Fintype.card_pos_iff.mpr hιne, ?_, ?_, ?_⟩
  · rw [hcover]
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      refine mem_iUnion₂.mpr ⟨(e.symm i).1, (e.symm i).2, ?_⟩
      rw [hPg _ (e.symm i).2]
      simpa using hi
    · intro hx
      obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
      rw [hPg i hi] at hx
      exact mem_iUnion.mpr ⟨_, hx⟩
  · intro i hi
    rw [hPg i hi]
    exact ⟨hC _, (subset_iUnion C _).trans hcover.symm.subset⟩
  · intro i hi j hj hij
    rw [hPg i hi, hPg j hj]
    exact hdisj fun he => hij (congrArg Fin.val (e.injective he))

theorem exists_positive_finite_piercing_circle_family {M : Type*} [TopologicalSpace M]
    [ChartedSpace E3 M] {A B : Set M} (c : OpenPartialHomeomorph M E3)
    (hc : c ∈ (plGroupoid 3).maximalAtlas M) (htrace : A ∩ B ⊆ c.source)
    (hpoly : IsPolyhedron ((c '' (A ∩ c.source)) ∩ (c '' (B ∩ c.source))))
    (hcross : ∀ x ∈ (c '' (A ∩ c.source)) ∩ (c '' (B ∩ c.source)),
      HasPLCrossingAt (c '' (A ∩ c.source)) (c '' (B ∩ c.source)) x)
    (hline : ∀ x ∈ (c '' (A ∩ c.source)) ∩ (c '' (B ∩ c.source)),
      ∃ (V : Set E3) (φ : E3 → ℝ × ℝ × ℝ) (ρ : ℝ),
        IsOpen V ∧ x ∈ V ∧ 0 < ρ ∧ IsPLHomeomorphOn φ V (Metric.ball 0 ρ) ∧ φ x = 0 ∧
          ∀ y ∈ V, (y ∈ c '' (A ∩ c.source) ↔ (φ y).2.2 = 0) ∧
            (y ∈ c '' (B ∩ c.source) ↔ (φ y).2.1 = 0))
    (hne : (A ∩ B).Nonempty) :
    ∃ (cnt : ℕ) (Pg : ℕ → Set M), 0 < cnt ∧ A ∩ B = ⋃ i < cnt, Pg i ∧
      (∀ i < cnt, IsPolyhedralSphere (n := 3) 1 (Pg i) ∧ Pg i ⊆ A ∩ B) ∧
      (∀ i < cnt, ∀ j < cnt, i ≠ j → Disjoint (Pg i) (Pg j)) ∧
      ∀ y ∈ A ∩ B, ∃ c' ∈ (plGroupoid 3).maximalAtlas M, y ∈ c'.source ∧
        HasPLCrossingAt (c' '' (A ∩ c'.source)) (c' '' (B ∩ c'.source)) (c' y) := by
  have himage : c '' (A ∩ B) = (c '' (A ∩ c.source)) ∩ (c '' (B ∩ c.source)) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨x, ⟨hx.1, htrace hx⟩, rfl⟩, ⟨x, ⟨hx.2, htrace hx⟩, rfl⟩⟩
    · rintro y ⟨⟨x, hx, hxy⟩, z, hz, hzy⟩
      have hxz : x = z := c.injOn hx.2 hz.2 (hxy.trans hzy.symm)
      exact ⟨x, ⟨hx.1, hxz.symm ▸ hz.1⟩, hxy⟩
  have hinverse : c.symm '' ((c '' (A ∩ c.source)) ∩ (c '' (B ∩ c.source))) = A ∩ B := by
    rw [← himage]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      simpa only [c.left_inv (htrace hx)] using hx
    · intro x hx
      exact ⟨c x, ⟨x, hx, rfl⟩, c.left_inv (htrace hx)⟩
  have hne' : ((c '' (A ∩ c.source)) ∩ (c '' (B ∩ c.source))).Nonempty := by
    rw [← himage]
    exact hne.image c
  obtain ⟨cnt, C, hcnt, hcover, hC, hdisj⟩ :=
    exists_positive_finite_crossing_circle_family hpoly hcross hline hne'
  have hCt : ∀ i < cnt, C i ⊆ c.target := by
    intro i hi x hx
    obtain ⟨y, hy, rfl⟩ := ((hC i hi).2 hx).1
    exact c.map_source hy.2
  refine ⟨cnt, fun i => c.symm '' C i, hcnt, ?_, ?_, ?_, ?_⟩
  · rw [← hinverse, hcover]
    simp only [image_iUnion]
  · intro i hi
    exact ⟨isPolyhedralSphere_symm_image_of_mem_maximalAtlas hc (hC i hi).1 (hCt i hi),
      (image_mono (hC i hi).2).trans hinverse.subset⟩
  · intro i hi j hj hij
    apply Set.disjoint_left.mpr
    rintro y ⟨x, hx, hxy⟩ ⟨z, hz, hzy⟩
    have hxz : x = z := c.symm.injOn (hCt i hi hx) (hCt j hj hz) (hxy.trans hzy.symm)
    exact Set.disjoint_left.mp (hdisj i hi j hj hij) hx (hxz.symm ▸ hz)
  · intro y hy
    exact ⟨c, hc, htrace hy, hcross (c y)
      ⟨⟨y, ⟨hy.1, htrace hy⟩, rfl⟩, ⟨y, ⟨hy.2, htrace hy⟩, rfl⟩⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingCircles.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingConditionsOfCrossings.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {h : M₁ → M₂} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂}
  {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ} {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem piercing_conditions_of_crossings_and_margins
    (hframe : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hQlfU : LocallyFinite fun w => {y : h '' U | (y : M₂) ∈ Q w})
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀
      Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hG : ∀ w, IsPLHomeomorphInto 3 (G w) (Cc w))
    (hGdist : ∀ w, ∀ x ∈ Cc w, dist (G w x) (h x) < ε w)
    (himages : ∀ e, Sp e = G (ends e).1 '' Sn e ∧ Tp e = G (ends e).1 '' Tn e)
    (htraceInside : ∀ e,
      G (ends e).1 '' CpBd (ends e).1 ∩ G (ends e).2 '' CpBd (ends e).2 ⊆
        interior (Tp e))
    (hAb₀Inside : ∀ e, G (ends e).1 '' Ab₀ e ⊆ interior (G (ends e).2 '' Cp (ends e).2))
    (hBbInside : ∀ e, G (ends e).2 '' Bb e ⊆ interior (Sp e))
    (hcomponentInside : ∀ e, ∃ y₀ ∈ G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1,
      ∀ z ∈ G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1, z ∉ Tp e →
        z ∈ connectedComponentIn
          (G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1) y₀)
    (hcomponentOutside : ∀ e, ∃ y₀ ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1,
      ∀ z ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1, z ∉ Tp e →
        z ∈ connectedComponentIn
          (G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1) y₀)
    (hcircles : ∀ e, 0 < cnt e ∧
      G (ends e).1 '' Aa e ∩ G (ends e).2 '' Bb e = ⋃ i < cnt e, Pg e i)
    (hcirclesPoly : ∀ e, ∀ i < cnt e, IsPolyhedralSphere (n := 3) 1 (Pg e i) ∧
      Pg e i ⊆ G (ends e).1 '' Aa e ∩ G (ends e).2 '' Bb e)
    (hcirclesDisjoint : ∀ e, ∀ i < cnt e, ∀ j < cnt e, i ≠ j → Disjoint (Pg e i) (Pg e j))
    (hcrossing : ∀ e, ∀ y ∈ G (ends e).1 '' Aa e ∩ G (ends e).2 '' Bb e,
      ∃ c ∈ (plGroupoid 3).maximalAtlas M₂, y ∈ c.source ∧
        HasPLCrossingAt (c '' (G (ends e).1 '' Aa e ∩ c.source))
          (c '' (G (ends e).2 '' Bb e ∩ c.source)) (c y)) :
    Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁
      Sp Tp cnt Pg G := by
  obtain ⟨-, -, hsubs, -, hcpcell, -, -, -, hends, -, -, -, hsncc, -, hAa, hBb, -⟩ := id hprep
  have hCpCc : ∀ w, Cp w ⊆ Cc w := fun w => (hsubs w).2.1
  have hGp : ∀ w, IsPLHomeomorphInto 3 (G w) (Cp w) := fun w =>
    (hG w).mono_of_isPLCellOn (hcpcell w) (hCpCc w)
  obtain ⟨hcellQ, htubeQ, hBbDisjoint, hgraph, htubes, hannuli, hAb₁Disjoint,
    hmarkers, hforeign, hcells⟩ := section34MarginConditions hprep hGdist
  have hSpQ : ∀ e, Sp e ⊆ Q (ends e).1 := by
    intro e
    rw [(himages e).1]
    exact (image_mono (hsncc e _ (Or.inl rfl))).trans (hcellQ _)
  have hlocal : LocallyFinite fun e => {y : h '' U | (y : M₂) ∈ Sp e} :=
    locallyFinite_support_of_section34CutFrame Sp hframe (fun e => (hends e).2.2)
      hSpQ hQlfU
  have hoverlap := section34OverlapConditions hprep (G := G) (fun w z hz => by
    rw [dist_comm]
    exact hGdist w z (hCpCc w hz))
  have hmarker := (section34MarkerConditions hprep hGp hGdist).2.2
  refine ⟨hG, hcellQ, htubeQ, himages, hlocal, ?_, ?_, ?_, ?_, ?_, hGp, ?_, ?_, hcells,
    hcomponentInside, hcomponentOutside, hcircles, ?_, hcirclesDisjoint,
    hcrossing, hoverlap, hmarker⟩
  · intro e d hed
    rw [(himages e).1, (himages d).1]
    exact htubes e d hed
  · intro e
    exact subset_inter (hannuli e) (htraceInside e)
  · exact fun e => ⟨hAb₀Inside e, hAb₁Disjoint e⟩
  · intro e
    refine ⟨hBbInside e, ?_⟩
    rw [(himages e).2]
    exact hBbDisjoint e
  · intro e
    rw [(himages e).1]
    exact hgraph e
  · intro w e
    rw [(himages e).1]
    exact hmarkers w e
  · intro e w hwa hwb
    rw [(himages e).1]
    exact hforeign e w hwa hwb
  · intro e i hi
    refine ⟨(hcirclesPoly e i hi).1, ((hcirclesPoly e i hi).2.trans ?_).trans (hannuli e)⟩
    have hAaBd : Aa e ⊆ CpBd (ends e).1 := by
      rw [(hAa e).1]
      exact inter_subset_left
    exact inter_subset_inter (image_mono hAaBd) (image_mono (hBb e).1)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingConditionsOfCrossings.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexApproximation.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem Moise341.exists_chart_local_cell_approximations (h341 : Moise341)
    {M₁ M₂ ι : Type*} [TopologicalSpace M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [MetricSpace M₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] [HasGroupoid M₂ (plGroupoid 3)]
    {U : Set M₁} {h : M₁ → M₂} (hh : Topology.IsEmbedding (U.domRestrict h))
    (C B : ι → Set M₁) (hC : ∀ i, IsPLCellOn 3 (C i) (B i))
    (hCU : ∀ i, C i ⊆ U)
    (hchart : ∀ i, ∃ c ∈ (plGroupoid 3).maximalAtlas M₂, h '' C i ⊆ c.source)
    (δ : ι → ℝ) (hδ : ∀ i, 0 < δ i) :
    ∃ G : ι → M₁ → M₂, (∀ i, IsPLHomeomorphInto 3 (G i) (C i)) ∧
      ∀ i, ∀ x ∈ C i, dist (G i x) (h x) < δ i := by
  classical
  have hcontU : ContinuousOn h U :=
    continuousOn_iff_continuous_domRestrict.mpr hh.continuous
  have hinjU : InjOn h U := by
    intro x hx y hy hxy
    have hxy' : U.domRestrict h ⟨x, hx⟩ = U.domRestrict h ⟨y, hy⟩ := hxy
    exact congrArg Subtype.val (hh.injective hxy')
  have key : ∀ w : ι, ∃ F : M₁ → M₂,
      IsPLHomeomorphInto 3 F (C w) ∧ ∀ x ∈ C w, dist (F x) (h x) < δ w := by
    intro w
    obtain ⟨P, r, u, hr, hu, hCeq, -⟩ := hC w
    obtain ⟨c, hc, hcsrc⟩ := hchart w
    have hPball : IsPLBall 3 P := ⟨r, hr⟩
    have hmem : ∀ x ∈ P, u x ∈ C w := by
      intro x hx
      rw [hCeq]
      exact ⟨x, hx, rfl⟩
    have hback : ∀ y ∈ C w, ∃ x ∈ P, u x = y := by
      intro y hy
      rw [hCeq] at hy
      exact hy
    have huP : MapsTo u P U := fun x hx => hCU w (hmem x hx)
    have hcont : ContinuousOn (h ∘ u) P := hcontU.comp hu.continuousOn huP
    have hinj : InjOn (h ∘ u) P := hinjU.comp hu.injOn huP
    have hmap : MapsTo (h ∘ u) P c.source := fun x hx => hcsrc ⟨u x, hmem x hx, rfl⟩
    obtain ⟨f, hf, -, hfd⟩ :=
      h341.exists_isPLHomeomorphInto_dist_lt_of_mapsTo_chart hPball hcont hinj c hc hmap
        (τ := fun _ => δ w) continuousOn_const fun _ _ => hδ w
    refine ⟨f ∘ Function.invFunOn u P, ?_, ?_⟩
    · rw [hCeq]
      exact (exists_isPLHomeomorphInto_of_isPLHomeomorphOn hu hf
        hPball.isPolyhedron.isPLHomeomorphOn_id).1
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := hback x hx
      have hzz : Function.invFunOn u P (u z) = z := hu.injOn.leftInvOn_invFunOn hz
      have hd := hfd z hz
      simp only [Function.comp_apply, hzz] at hd ⊢
      exact hd
  choose G hG hGd using key
  exact ⟨G, hG, hGd⟩

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U W : Set M₁} {h : M₁ → M₂}
  {η ψ : M₁ → ℝ} {H : Finset Ea → Set M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ct : Section34SimplexIndex 𝒦 3 → OpenPartialHomeomorph M₂ (EuclideanSpace ℝ (Fin 3))}
  {Sd : Section34SimplexIndex 𝒦 3 → Set (EuclideanSpace ℝ (Fin 3))}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

omit [FiniteDimensional ℝ Ea] in
theorem Moise341.exists_section34VertexApproximation (h341 : Moise341)
    [HasGroupoid M₂ (plGroupoid 3)] (hh : Topology.IsEmbedding (U.domRestrict h))
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε) :
    ∃ G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂,
      (∀ w, IsPLHomeomorphInto 3 (G w) (Cc w)) ∧
        ∀ w, ∀ x ∈ Cc w, dist (G w x) (h x) < ε w := by
  obtain ⟨hε, hcc, hsub, hchart, -⟩ := hprep
  exact h341.exists_chart_local_cell_approximations hh Cc CcBd hcc
    (fun w => (hsub w).2.2) hchart ε hε

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexApproximation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingSourceSides.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem meets_interior_near_frontier {X : Type*} [TopologicalSpace X]
    {N P T : Set X} (hN : IsPreconnected N) (hP : IsClosed P) (hT : IsOpen T)
    (htrace : N ∩ frontier P ⊆ T) (hin : (N ∩ interior P).Nonempty)
    (hout : (N \ P).Nonempty) : (N ∩ T ∩ interior P).Nonempty := by
  by_contra hne
  have hcover : N ⊆ interior P ∪ (Pᶜ ∪ T) := by
    intro x hxN
    by_cases hxP : x ∈ P
    · by_cases hxI : x ∈ interior P
      · exact Or.inl hxI
      · exact Or.inr (Or.inr (htrace ⟨hxN, by rw [hP.frontier_eq]; exact ⟨hxP, hxI⟩⟩))
    · exact Or.inr (Or.inl hxP)
  obtain ⟨y, hyN, hyP⟩ := hout
  obtain ⟨x, hxN, hxP, hx⟩ := hN (interior P) (Pᶜ ∪ T) isOpen_interior
    (hP.isOpen_compl.union hT) hcover hin ⟨y, hyN, Or.inl hyP⟩
  rcases hx with hx | hx
  · exact hx (interior_subset hxP)
  · exact hne ⟨x, ⟨hxN, hx⟩, hxP⟩

theorem IsPLCellOn.isConnected_boundary_three {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S B : Set M} (h : IsPLCellOn 3 S B) :
    IsConnected B := by
  obtain ⟨P, r, u, hr, hu, -, hB⟩ := h
  have hb : IsPLBall 3 P := ⟨r, hr⟩
  rw [IsPLHomeomorphOn.image_stdSimplexBoundary (n := 2) hr] at hB
  rw [hB]
  exact hb.isPLSphere_frontier.isConnected.image u
    (hu.continuousOn.mono hb.isPolyhedron.isClosed.frontier_subset)

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [T2Space M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {h : M₁ → M₂} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}

theorem section34_piercing_source_sides
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀
      Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε) :
    ∀ e, (Bb e ∩ interior (Cp (ends e).1)).Nonempty ∧ (Bb e \ Cp (ends e).1).Nonempty := by
  obtain ⟨-, -, -, -, hCp, -, -, -, -, -, -, -, -, -, hAa, hBb, hTB, -, hBc, hΓ,
    hAb, hcomp, -⟩ := id hprep
  intro e
  obtain ⟨y, hy, -⟩ := (hcomp e).2
  have hAaCp : Aa e ⊆ Cp (ends e).1 := by
    rw [(hAa e).1]
    exact inter_subset_left.trans (hCp _).boundary_subset
  have hinside : (CpBd (ends e).2 ∩ interior (Cp (ends e).1)).Nonempty := by
    rw [(hCp _).boundary_eq_frontier]
    obtain ⟨ha, hb⟩ := (hAa e).2.boundaries_nonempty
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
    apply (hCp _).frontier_inter_interior_nonempty (hCp _).isCompact.isClosed
    · exact ⟨a, hAaCp ((hAa e).2.first_subset ha), (hAb e).1 ha⟩
    · refine ⟨b, hAaCp ((hAa e).2.second_subset hb), ?_⟩
      intro hbCp
      have hbmem : b ∈ Ab₁ e ∩ Cp (ends e).2 := ⟨hb, hbCp⟩
      rw [(hAb e).2] at hbmem
      exact hbmem
  obtain ⟨x, ⟨hxBd, hxT⟩, hxCp⟩ := meets_interior_near_frontier
    (hCp _).isConnected_boundary_three.isPreconnected (hCp _).isCompact.isClosed
    isOpen_interior (show CpBd (ends e).2 ∩ frontier (Cp (ends e).1) ⊆
      interior (Tn e) from by
        intro x hx
        rw [← (hCp _).boundary_eq_frontier] at hx
        exact ((hBc e).2 ((hΓ e ⟨hx.2, hx.1⟩).1)).2)
    hinside ⟨y, (hBb e).1 hy.1, hy.2⟩
  exact ⟨⟨x, (hTB e ⟨interior_subset hxT, hxBd⟩).1, hxCp⟩, y, hy⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingSourceSides.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingSourceBuffers.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [T2Space M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {h : M₁ → M₂} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}

theorem exists_section34_connected_buffers_of_source_sides
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀
      Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hside : ∀ e, (Bb e ∩ interior (Cp (ends e).1)).Nonempty ∧
      (Bb e \ Cp (ends e).1).Nonempty) :
    ∀ e, ∃ K₀ K₁ R : Set M₁, (IsCompact K₀ ∧ IsConnected K₀) ∧
      (IsCompact K₁ ∧ IsConnected K₁) ∧ IsCompact R ∧ K₀ ⊆ Bb e ∧ K₁ ⊆ Bb e ∧
      R ⊆ Bb e ∧ Bb e ⊆ K₀ ∪ K₁ ∪ R ∧ K₀ ⊆ interior (Cp (ends e).1) ∧
      Disjoint K₁ (Cp (ends e).1) ∧ R ⊆ interior (Tn e) := by
  obtain ⟨-, -, -, -, hcp, -, -, -, -, hΓ, hreg, -, -, -, -, hBb, hTnb, -⟩ := id hprep
  intro e
  let J := CpBd (ends e).1 ∩ CpBd (ends e).2
  have hJT : J ⊆ interior (Tn e) :=
    subset_interior_iff_mem_nhdsSet.mpr (hreg e).2.mem_nhdsSet
  have hJB : J ⊆ Bb e := fun x hx => (hTnb e ⟨interior_subset (hJT hx), hx.2⟩).1
  have hfrontier : Bb e ∩ frontier (Cp (ends e).1) = J := by
    ext x
    constructor
    · rintro ⟨hxB, hxF⟩
      exact ⟨(hcp (ends e).1).boundary_eq_frontier.symm ▸ hxF, (hBb e).1 hxB⟩
    · intro hx
      exact ⟨hJB hx, (hcp (ends e).1).boundary_eq_frontier ▸ hx.1⟩
  obtain ⟨W, R, ρ, hWc, hWB, hRc, hRN, hcover, htrace, hWnhds, hρ, hbij, hzero⟩ :=
    (hcp (ends e).2).exists_piercing_bicollar (hΓ e).1 inter_subset_right
      (hBb e).2.isCompact (hBb e).1 isOpen_interior hJT
      (fun x hx => (hTnb e ⟨interior_subset hx.1, hx.2⟩).1)
  let : LocallyConnectedSpace (Bb e) := (hBb e).2.locallyConnectedSpace
  obtain ⟨K₀, K₁, hK₀, hc₀, hK₁, hc₁, hK₀B, hK₁B, hK, hi, ho⟩ :=
    exists_compact_connected_buffers_of_bicollar (hBb e).2.isConnected.isPreconnected
      (hΓ e).1.isConnected (hΓ e).1.isPolyhedralManifold.isCompact hRc hRN hcover htrace
      hWnhds hρ hbij hzero (hcp (ends e).1).isCompact.isClosed hfrontier
      (hside e).1 (hside e).2
  exact ⟨K₀, K₁, W, ⟨hK₀, hc₀⟩, ⟨hK₁, hc₁⟩, hWc, hK₀B, hK₁B,
    hWB.trans inter_subset_left, hK.symm.subset, hi, ho, hWB.trans inter_subset_right⟩

theorem exists_section34_connected_buffers
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀
      Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε) :
    ∀ e, ∃ K₀ K₁ R : Set M₁, (IsCompact K₀ ∧ IsConnected K₀) ∧
      (IsCompact K₁ ∧ IsConnected K₁) ∧ IsCompact R ∧ K₀ ⊆ Bb e ∧ K₁ ⊆ Bb e ∧
      R ⊆ Bb e ∧ Bb e ⊆ K₀ ∪ K₁ ∪ R ∧ K₀ ⊆ interior (Cp (ends e).1) ∧
      Disjoint K₁ (Cp (ends e).1) ∧ R ⊆ interior (Tn e) :=
  exists_section34_connected_buffers_of_source_sides hprep (section34_piercing_source_sides hprep)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingSourceBuffers.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingSideStability.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {h : M₁ → M₂} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}

private theorem exists_vertex_scales_below_edge_bounds
    (hends : ∀ e, (e.1 : Set Ea) =
      ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea))
    (cap : Section34VertexIndex 𝒦 𝒦' → ℝ) (hcap : ∀ w, 0 < cap w)
    (d : Section34EdgeIndex 𝒦 𝒦' → ℝ) (hd : ∀ e, 0 < d e) :
    ∃ δ : Section34VertexIndex 𝒦 𝒦' → ℝ,
      (∀ w, 0 < δ w) ∧ (∀ w, δ w < cap w) ∧
      ∀ w e, w = (ends e).1 ∨ w = (ends e).2 → δ w < d e := by
  classical
  have hw (w : Section34VertexIndex 𝒦 𝒦') :
      ∃ r : ℝ, 0 < r ∧ r < cap w ∧
        ∀ e, w = (ends e).1 ∨ w = (ends e).2 → r < d e := by
    let I := {e : Section34EdgeIndex 𝒦 𝒦' // w = (ends e).1 ∨ w = (ends e).2}
    let _ : Finite I := section34_incident_edges_finite hends w
    let b : Option I → ℝ := fun i => i.elim (cap w) (fun e => d e.1)
    have hb : ∀ i, 0 < b i := by
      intro i
      cases i with
      | none => exact hcap w
      | some e => exact hd e.1
    obtain ⟨i, hi⟩ := Finite.exists_min b
    refine ⟨b i / 2, half_pos (hb i), ?_, ?_⟩
    · exact (half_lt_self (hb i)).trans_le (hi none)
    · intro e he
      exact (half_lt_self (hb i)).trans_le (hi (some ⟨e, he⟩))
  choose δ hδ hcapδ hδd using hw
  exact ⟨δ, hδ, hcapδ, hδd⟩

private theorem isCompact_cell_boundary {S B : Set M₁} (hS : IsPLCellOn 3 S B) :
    IsCompact B := by
  obtain ⟨P, r, u, hr, hu, -, hB⟩ := hS
  rw [hB]
  apply hr.isPLSphere_image_stdSimplexBoundary.isPolyhedron.isCompact.image_of_continuousOn
  apply hu.continuousOn.mono
  rintro _ ⟨x, hx, rfl⟩
  exact hr.bijOn.mapsTo hx.1

private theorem exists_pos_cthickening_inter_cthickening_subset {X : Type*}
    [PseudoEMetricSpace X] {A B O : Set X} (hA : IsCompact A) (hB : IsClosed B)
    (hO : IsOpen O) (hAB : A ∩ B ⊆ O) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.cthickening δ A ∩ Metric.cthickening δ B ⊆ O := by
  have hd : Disjoint (A \ O) B := by
    rw [Set.disjoint_left]
    exact fun x hxA hxB => hxA.2 (hAB ⟨hxA.1, hxB⟩)
  obtain ⟨r, hr, hdr⟩ := hd.exists_cthickenings (hA.diff hO) hB
  have hAO : A ⊆ O ∪ (Metric.cthickening r B)ᶜ := by
    intro x hxA
    by_cases hxO : x ∈ O
    · exact Or.inl hxO
    · exact Or.inr (Set.disjoint_left.mp hdr
        (Metric.self_subset_cthickening (A \ O) ⟨hxA, hxO⟩))
  obtain ⟨s, hs, hAs⟩ := hA.exists_cthickening_subset_open
    (hO.union Metric.isClosed_cthickening.isOpen_compl) hAO
  refine ⟨min s r, lt_min hs hr, ?_⟩
  intro x hx
  rcases hAs (Metric.cthickening_mono (min_le_left s r) A hx.1) with hxO | hxB
  · exact hxO
  · exact (hxB (Metric.cthickening_mono (min_le_right s r) B hx.2)).elim

theorem exists_section34_inner_end_stability_scales
    (hh : Topology.IsEmbedding (U.domRestrict h))
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀
      Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε) :
    ∃ δ : Section34VertexIndex 𝒦 𝒦' → ℝ,
      (∀ w, 0 < δ w) ∧ (∀ w, δ w < ε w) ∧
      ∀ G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂,
        (∀ w, IsPLHomeomorphInto 3 (G w) (Cc w)) →
        (∀ w, ∀ x ∈ Cc w, dist (G w x) (h x) < δ w) →
        ∀ e, G (ends e).1 '' Ab₀ e ⊆ interior (G (ends e).2 '' Cp (ends e).2) := by
  classical
  obtain ⟨hε, -, hsubs, -, hcp, -, -, -, hends, -, -, -, -, -, haa, -, -, -, -, -, hab, -⟩ :=
    id hprep
  have hCpCc : ∀ w, Cp w ⊆ Cc w := fun w => (hsubs w).2.1
  have hCpU : ∀ w, Cp w ⊆ U := fun w => (hCpCc w).trans (hsubs w).2.2
  have hcontU : ContinuousOn h U :=
    continuousOn_iff_continuous_domRestrict.mpr hh.continuous
  have hinjU : InjOn h U := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hh.injective (show
      U.domRestrict h ⟨x, hx⟩ = U.domRestrict h ⟨y, hy⟩ from hxy))
  have hedge (e : Section34EdgeIndex 𝒦 𝒦') :
      ∃ d > 0, ∀ F : M₁ → M₂, IsPLHomeomorphInto 3 F (Cp (ends e).2) →
        (∀ z ∈ Cp (ends e).2, dist (h z) (F z) < d) →
        Metric.cthickening d (h '' Ab₀ e) ⊆ interior (F '' Cp (ends e).2) := by
    apply exists_cthickening_subset_image_interior_stable_of_isPLCellOn
      (hcp (ends e).2) (hcontU.mono (hCpU _)) (hinjU.mono (hCpU _))
      (haa e).2.isCompact_first
    rw [(hcp (ends e).2).sdiff_boundary_eq_interior]
    exact (hab e).1
  choose d hd hstable using hedge
  obtain ⟨δ, hδ, hδε, hδd⟩ :=
    exists_vertex_scales_below_edge_bounds (fun e => (hends e).2.1) ε hε d hd
  refine ⟨δ, hδ, hδε, fun G hG hGdist e => ?_⟩
  have hGb : IsPLHomeomorphInto 3 (G (ends e).2) (Cp (ends e).2) :=
    (hG (ends e).2).mono_of_isPLCellOn (hcp (ends e).2) (hCpCc _)
  have hclose : ∀ z ∈ Cp (ends e).2, dist (h z) (G (ends e).2 z) < d e := by
    intro z hz
    rw [dist_comm]
    exact (hGdist (ends e).2 z (hCpCc _ hz)).trans (hδd _ e (Or.inr rfl))
  rintro y ⟨x, hx, rfl⟩
  apply hstable e (G (ends e).2) hGb hclose
  apply Metric.thickening_subset_cthickening
  have hAaBd : Aa e ⊆ CpBd (ends e).1 := by
    rw [(haa e).1]
    exact inter_subset_left
  have hxCc : x ∈ Cc (ends e).1 :=
    hCpCc _ ((hcp _).boundary_subset (hAaBd ((haa e).2.first_subset hx)))
  apply Metric.mem_thickening_iff.mpr
  exact ⟨h x, mem_image_of_mem h hx,
    (hGdist (ends e).1 x hxCc).trans (hδd _ e (Or.inl rfl))⟩

private theorem exists_trace_interior_stability_scales_at_endpoint
    (v : Section34EdgeIndex 𝒦 𝒦' → Section34VertexIndex 𝒦 𝒦')
    (hv : ∀ e, v e = (ends e).1 ∨ v e = (ends e).2)
    (hh : Topology.IsEmbedding (U.domRestrict h))
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀
      Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε) :
    ∃ δ : Section34VertexIndex 𝒦 𝒦' → ℝ,
      (∀ w, 0 < δ w) ∧ (∀ w, δ w < ε w) ∧
      ∀ G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂,
        (∀ w, IsPLHomeomorphInto 3 (G w) (Cc w)) →
        (∀ w, ∀ x ∈ Cc w, dist (G w x) (h x) < δ w) →
        ∀ e, G (ends e).1 '' CpBd (ends e).1 ∩ G (ends e).2 '' CpBd (ends e).2 ⊆
          interior (G (v e) '' Tn e) := by
  classical
  obtain ⟨hε, hcc, hsubs, -, hcp, -, -, -, hends, -, -, htn, hsn, -, -, -, -, -, hbc,
    hcross, -⟩ := id hprep
  have hcontU : ContinuousOn h U :=
    continuousOn_iff_continuous_domRestrict.mpr hh.continuous
  have hinjU : InjOn h U := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hh.injective (show
      U.domRestrict h ⟨x, hx⟩ = U.domRestrict h ⟨y, hy⟩ from hxy))
  have hBdCc : ∀ w, CpBd w ⊆ Cc w := fun w =>
    (hcp w).boundary_subset.trans (hsubs w).2.1
  have hBdU : ∀ w, CpBd w ⊆ U := fun w => (hBdCc w).trans (hsubs w).2.2
  have hBdCompact : ∀ w, IsCompact (h '' CpBd w) := fun w =>
    (isCompact_cell_boundary (hcp w)).image_of_continuousOn (hcontU.mono (hBdU w))
  have hedge (e : Section34EdgeIndex 𝒦 𝒦') :
      ∃ d > 0, ∀ F Ga Gb : M₁ → M₂, IsPLHomeomorphInto 3 F (Cc (v e)) →
        (∀ x ∈ Cc (v e), dist (F x) (h x) < d) →
        (∀ x ∈ Cc (ends e).1, dist (Ga x) (h x) < d) →
        (∀ x ∈ Cc (ends e).2, dist (Gb x) (h x) < d) →
        Ga '' CpBd (ends e).1 ∩ Gb '' CpBd (ends e).2 ⊆ interior (F '' Tn e) := by
    have hTC : Tn e ⊆ Cc (v e) :=
      ((htn e).1.trans interior_subset).trans (hsn e _ (hv e))
    obtain ⟨r, hr, hrstable⟩ :=
      exists_cthickening_subset_image_interior_stable_of_subset_isPLCellOn
        (hcc (v e)) (hcontU.mono (hsubs _).2.2) (hinjU.mono (hsubs _).2.2)
        hTC (hbc e).1.isCompact ((hbc e).2.trans inter_subset_right)
    have hbase : (h '' CpBd (ends e).1) ∩ (h '' CpBd (ends e).2) ⊆
        Metric.thickening r (h '' Bc e) := by
      rintro y ⟨⟨x, hx, hxy⟩, z, hz, hzy⟩
      have hxz : x = z := hinjU (hBdU _ hx) (hBdU _ hz) (hxy.trans hzy.symm)
      have hxBc : x ∈ Bc e := (hcross e ⟨hx, hxz.symm ▸ hz⟩).1
      exact Metric.self_subset_thickening hr _ ⟨x, hxBc, hxy⟩
    obtain ⟨s, hs, hsinter⟩ := exists_pos_cthickening_inter_cthickening_subset
      (hBdCompact (ends e).1) (hBdCompact (ends e).2).isClosed
      Metric.isOpen_thickening hbase
    refine ⟨min r s, lt_min hr hs, fun F Ga Gb hF hFClose hGaClose hGbClose => ?_⟩
    have himage (w : Section34VertexIndex 𝒦 𝒦') (F : M₁ → M₂)
        (hF : ∀ x ∈ Cc w, dist (F x) (h x) < min r s) :
        F '' CpBd w ⊆ Metric.cthickening s (h '' CpBd w) := by
      rintro y ⟨x, hx, rfl⟩
      apply Metric.thickening_subset_cthickening
      apply Metric.mem_thickening_iff.mpr
      exact ⟨h x, mem_image_of_mem h hx, (hF x (hBdCc w hx)).trans_le (min_le_right r s)⟩
    intro y hy
    apply hrstable F hF (fun z hz => ?_)
      (Metric.thickening_subset_cthickening r _ (hsinter
        ⟨himage _ Ga hGaClose hy.1, himage _ Gb hGbClose hy.2⟩))
    rw [dist_comm]
    exact (hFClose z hz).trans_le (min_le_left r s)
  choose d hd hstable using hedge
  obtain ⟨δ, hδ, hδε, hδd⟩ :=
    exists_vertex_scales_below_edge_bounds (fun e => (hends e).2.1) ε hε d hd
  refine ⟨δ, hδ, hδε, fun G hG hGdist e => ?_⟩
  exact hstable e (G (v e)) (G (ends e).1) (G (ends e).2) (hG (v e))
    (fun x hx => (hGdist _ x hx).trans (hδd _ e (hv e)))
    (fun x hx => (hGdist _ x hx).trans (hδd _ e (Or.inl rfl)))
    (fun x hx => (hGdist _ x hx).trans (hδd _ e (Or.inr rfl)))

theorem exists_section34_trace_interior_stability_scales
    (hh : Topology.IsEmbedding (U.domRestrict h))
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀
      Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε) :
    ∃ δ : Section34VertexIndex 𝒦 𝒦' → ℝ,
      (∀ w, 0 < δ w) ∧ (∀ w, δ w < ε w) ∧
      ∀ G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂,
        (∀ w, IsPLHomeomorphInto 3 (G w) (Cc w)) →
        (∀ w, ∀ x ∈ Cc w, dist (G w x) (h x) < δ w) →
        ∀ e, G (ends e).1 '' CpBd (ends e).1 ∩ G (ends e).2 '' CpBd (ends e).2 ⊆
          interior (G (ends e).1 '' Tn e) := by
  exact exists_trace_interior_stability_scales_at_endpoint (fun e => (ends e).1)
    (fun _ => Or.inl rfl) hh hprep

theorem exists_section34_second_trace_interior_stability_scales
    (hh : Topology.IsEmbedding (U.domRestrict h))
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀
      Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε) :
    ∃ δ : Section34VertexIndex 𝒦 𝒦' → ℝ,
      (∀ w, 0 < δ w) ∧ (∀ w, δ w < ε w) ∧
      ∀ G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂,
        (∀ w, IsPLHomeomorphInto 3 (G w) (Cc w)) →
        (∀ w, ∀ x ∈ Cc w, dist (G w x) (h x) < δ w) →
        ∀ e, G (ends e).1 '' CpBd (ends e).1 ∩ G (ends e).2 '' CpBd (ends e).2 ⊆
          interior (G (ends e).2 '' Tn e) := by
  exact exists_trace_interior_stability_scales_at_endpoint (fun e => (ends e).2)
    (fun _ => Or.inr rfl) hh hprep

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingSideStability.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingRegionStability.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {h : M₁ → M₂} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}

theorem exists_section34_region_image_stability_scales
    (hh : Topology.IsEmbedding (U.domRestrict h))
    (hCc : ∀ w, IsPLCellOn 3 (Cc w) (CcBd w)) (hCcU : ∀ w, Cc w ⊆ U)
    (hends : ∀ e, (e.1 : Set Ea) =
      ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea))
    (hε : ∀ w, 0 < ε w) {R K : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
    (hK : ∀ e, IsCompact (K e)) (hKb : ∀ e, K e ⊆ Cc (ends e).2)
    (hRa : ∀ e, R e ⊆ Cc (ends e).1) (hKR : ∀ e, K e ⊆ interior (R e)) :
    ∃ δ : Section34VertexIndex 𝒦 𝒦' → ℝ,
      (∀ w, 0 < δ w) ∧ (∀ w, δ w < ε w) ∧
      ∀ G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂,
        (∀ w, IsPLHomeomorphInto 3 (G w) (Cc w)) →
        (∀ w, ∀ x ∈ Cc w, dist (G w x) (h x) < δ w) →
        ∀ e, G (ends e).2 '' K e ⊆ interior (G (ends e).1 '' R e) := by
  classical
  have hcont : ContinuousOn h U :=
    continuousOn_iff_continuous_domRestrict.mpr hh.continuous
  have hinj : InjOn h U := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hh.injective (show
      U.domRestrict h ⟨x, hx⟩ = U.domRestrict h ⟨y, hy⟩ from hxy))
  have hedge (e : Section34EdgeIndex 𝒦 𝒦') :
      ∃ d > 0, ∀ F : M₁ → M₂, IsPLHomeomorphInto 3 F (Cc (ends e).1) →
        (∀ z ∈ Cc (ends e).1, dist (h z) (F z) < d) →
        Metric.cthickening d (h '' K e) ⊆ interior (F '' R e) := by
    exact exists_cthickening_subset_image_interior_stable_of_subset_isPLCellOn
      (hCc _) (hcont.mono (hCcU _)) (hinj.mono (hCcU _)) (hRa e) (hK e) (hKR e)
  choose d hd hstable using hedge
  have hw (w : Section34VertexIndex 𝒦 𝒦') :
      ∃ r : ℝ, 0 < r ∧ r < ε w ∧
        ∀ e, w = (ends e).1 ∨ w = (ends e).2 → r < d e := by
    let I := {e : Section34EdgeIndex 𝒦 𝒦' // w = (ends e).1 ∨ w = (ends e).2}
    let _ : Finite I := section34_incident_edges_finite hends w
    let b : Option I → ℝ := fun i => i.elim (ε w) (fun e => d e.1)
    have hb : ∀ i, 0 < b i := by
      intro i
      cases i with
      | none => exact hε w
      | some e => exact hd e.1
    obtain ⟨i, hi⟩ := Finite.exists_min b
    refine ⟨b i / 2, half_pos (hb i), ?_, ?_⟩
    · exact (half_lt_self (hb i)).trans_le (hi none)
    · intro e he
      exact (half_lt_self (hb i)).trans_le (hi (some ⟨e, he⟩))
  choose δ hδ hδε hδd using hw
  refine ⟨δ, hδ, hδε, fun G hG hclose e y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hy
  apply hstable e (G (ends e).1) (hG _)
    (fun z hz => by
      rw [dist_comm]
      exact (hclose _ z hz).trans (hδd _ e (Or.inl rfl)))
  apply Metric.thickening_subset_cthickening
  exact Metric.mem_thickening_iff.mpr ⟨h x, mem_image_of_mem h hx,
    (hclose _ x (hKb e hx)).trans (hδd _ e (Or.inr rfl))⟩

theorem exists_section34_outer_annulus_stability_scales
    (hh : Topology.IsEmbedding (U.domRestrict h))
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀
      Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε) :
    ∃ δ : Section34VertexIndex 𝒦 𝒦' → ℝ,
      (∀ w, 0 < δ w) ∧ (∀ w, δ w < ε w) ∧
      ∀ G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂,
        (∀ w, IsPLHomeomorphInto 3 (G w) (Cc w)) →
        (∀ w, ∀ x ∈ Cc w, dist (G w x) (h x) < δ w) →
        ∀ e, G (ends e).2 '' Bb e ⊆ interior (G (ends e).1 '' Sn e) := by
  obtain ⟨hε, hCc, hsubs, -, hCp, -, -, -, hends, -, -, -, hSn, -, -, hBb, -, hBbSn, -⟩ :=
    id hprep
  exact exists_section34_region_image_stability_scales hh hCc (fun w => (hsubs w).2.2)
    (fun e => (hends e).2.1) hε (fun e => (hBb e).2.isCompact)
    (fun e => (hBb e).1.trans ((hCp _).boundary_subset.trans (hsubs _).2.1))
    (fun e => hSn e _ (Or.inl rfl)) (fun e => (hBbSn e).1)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingRegionStability.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingBufferStability.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [T2Space M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {h : M₁ → M₂} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}

theorem exists_section34_component_stability_scales_of_connected_buffers
    (hh : Topology.IsEmbedding (U.domRestrict h))
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀
      Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    {K₀ K₁ R : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
    (hK₀ : ∀ e, IsCompact (K₀ e) ∧ IsConnected (K₀ e))
    (hK₁ : ∀ e, IsCompact (K₁ e) ∧ IsConnected (K₁ e))
    (hR : ∀ e, IsCompact (R e))
    (hK₀B : ∀ e, K₀ e ⊆ Bb e) (hK₁B : ∀ e, K₁ e ⊆ Bb e)
    (hRb : ∀ e, R e ⊆ Cc (ends e).2)
    (hcover : ∀ e, Bb e ⊆ K₀ e ∪ K₁ e ∪ R e)
    (hinside : ∀ e, K₀ e ⊆ interior (Cp (ends e).1))
    (houtside : ∀ e, Disjoint (K₁ e) (Cp (ends e).1))
    (hRT : ∀ e, R e ⊆ interior (Tn e)) :
    ∃ δ : Section34VertexIndex 𝒦 𝒦' → ℝ,
      (∀ w, 0 < δ w) ∧ (∀ w, δ w < ε w) ∧
      ∀ G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂,
        (∀ w, IsPLHomeomorphInto 3 (G w) (Cc w)) →
        (∀ w, ∀ x ∈ Cc w, dist (G w x) (h x) < δ w) →
        (∀ e, ∃ y₀ ∈ G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1,
          ∀ z ∈ G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1,
            z ∉ G (ends e).1 '' Tn e →
            z ∈ connectedComponentIn
              (G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1) y₀) ∧
        (∀ e, ∃ y₀ ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1,
          ∀ z ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1,
            z ∉ G (ends e).1 '' Tn e →
            z ∈ connectedComponentIn
              (G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1) y₀) := by
  obtain ⟨hε, hCc, hsubs, -, hCp, -, -, -, hends, -, -, hTS, hSn, -, -, hBb, -, hBbSn, -⟩ :=
    id hprep
  have hBbb : ∀ e, Bb e ⊆ Cc (ends e).2 := fun e =>
    (hBb e).1.trans ((hCp _).boundary_subset.trans (hsubs _).2.1)
  obtain ⟨d₀, hd₀, hd₀ε, hstable₀⟩ := exists_section34_region_image_stability_scales hh hCc
    (fun w => (hsubs w).2.2) (fun e => (hends e).2.1) hε (fun e => (hK₀ e).1)
    (fun e => (hK₀B e).trans (hBbb e)) (fun _ => (hsubs _).2.1) hinside
  obtain ⟨dR, hdR, -, hstableR⟩ := exists_section34_region_image_stability_scales hh hCc
    (fun w => (hsubs w).2.2) (fun e => (hends e).2.1) hε hR hRb
    (fun e => (hTS e).1.trans (interior_subset.trans (hSn e _ (Or.inl rfl)))) hRT
  have hK₁region : ∀ e, K₁ e ⊆ interior (Cc (ends e).1 \ Cp (ends e).1) := by
    intro e x hx
    apply interior_maximal (sdiff_subset_sdiff_left interior_subset)
      (isOpen_interior.sdiff (hCp _).isCompact.isClosed)
    exact ⟨interior_mono (hSn e _ (Or.inl rfl)) ((hBbSn e).1 (hK₁B e hx)),
      Set.disjoint_left.mp (houtside e) hx⟩
  obtain ⟨d₁, hd₁, -, hstable₁⟩ := exists_section34_region_image_stability_scales hh hCc
    (fun w => (hsubs w).2.2) (fun e => (hends e).2.1) hε (fun e => (hK₁ e).1)
    (fun e => (hK₁B e).trans (hBbb e)) (fun _ => sdiff_subset) hK₁region
  refine ⟨fun w => min (d₀ w) (min (dR w) (d₁ w)),
    fun w => lt_min (hd₀ w) (lt_min (hdR w) (hd₁ w)),
    fun w => (min_le_left _ _).trans_lt (hd₀ε w), fun G hG hclose => ?_⟩
  have hclose₀ : ∀ w, ∀ x ∈ Cc w, dist (G w x) (h x) < d₀ w :=
    fun w x hx => (hclose w x hx).trans_le (min_le_left _ _)
  have hcloseR : ∀ w, ∀ x ∈ Cc w, dist (G w x) (h x) < dR w :=
    fun w x hx => (hclose w x hx).trans_le
      ((min_le_right _ _).trans (min_le_left _ _))
  have hclose₁ : ∀ w, ∀ x ∈ Cc w, dist (G w x) (h x) < d₁ w :=
    fun w x hx => (hclose w x hx).trans_le
      ((min_le_right _ _).trans (min_le_right _ _))
  have hcomponents (e : Section34EdgeIndex 𝒦 𝒦') :=
    piercing_components_of_connected_buffers (hK₀ e).2 (hK₁ e).2 (hK₀B e) (hK₁B e)
      (hcover e) ((hG _).continuousOn.mono (hBbb e))
      ((hstable₀ G hG hclose₀ e).trans interior_subset) (show
        Disjoint (G (ends e).2 '' K₁ e) (G (ends e).1 '' Cp (ends e).1) from by
          refine Set.disjoint_left.mpr ?_
          intro y hy hyCp
          obtain ⟨x, hx, hxy⟩ := interior_subset (hstable₁ G hG hclose₁ e hy)
          obtain ⟨z, hz, hzy⟩ := hyCp
          have hxz := (hG _).injOn hx.1 ((hsubs _).2.1 hz) (hxy.trans hzy.symm)
          exact hx.2 (hxz ▸ hz))
      ((hstableR G hG hcloseR e).trans interior_subset)
  exact ⟨fun e => (hcomponents e).1, fun e => (hcomponents e).2⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingBufferStability.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingAuxiliaryScales.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [T2Space M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {h : M₁ → M₂} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}

theorem exists_auxiliary_scales_preserving_piercing_sides_of_connected_buffers
    (hh : Topology.IsEmbedding (U.domRestrict h))
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀
      Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hbuffers : ∀ e, ∃ K₀ K₁ R : Set M₁,
      (IsCompact K₀ ∧ IsConnected K₀) ∧ (IsCompact K₁ ∧ IsConnected K₁) ∧ IsCompact R ∧
      K₀ ⊆ Bb e ∧ K₁ ⊆ Bb e ∧ R ⊆ Cc (ends e).2 ∧ Bb e ⊆ K₀ ∪ K₁ ∪ R ∧
      K₀ ⊆ interior (Cp (ends e).1) ∧ Disjoint K₁ (Cp (ends e).1) ∧ R ⊆ interior (Tn e)) :
    ∃ δ : Section34VertexIndex 𝒦 𝒦' → ℝ,
      (∀ w, 0 < δ w) ∧ (∀ w, δ w < ε w) ∧
      ∀ G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂,
        (∀ w, IsPLHomeomorphInto 3 (G w) (Cc w)) →
        (∀ w, ∀ x ∈ Cc w, dist (G w x) (h x) < δ w) →
        (∀ e, G (ends e).1 '' CpBd (ends e).1 ∩ G (ends e).2 '' CpBd (ends e).2 ⊆
          interior (G (ends e).1 '' Tn e)) ∧
        (∀ e, G (ends e).1 '' Ab₀ e ⊆ interior (G (ends e).2 '' Cp (ends e).2)) ∧
        (∀ e, G (ends e).2 '' Bb e ⊆ interior (G (ends e).1 '' Sn e)) ∧
        (∀ e, ∃ y₀ ∈ G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1,
          ∀ z ∈ G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1,
            z ∉ G (ends e).1 '' Tn e →
            z ∈ connectedComponentIn
              (G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1) y₀) ∧
        (∀ e, ∃ y₀ ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1,
          ∀ z ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1,
            z ∉ G (ends e).1 '' Tn e →
            z ∈ connectedComponentIn
              (G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1) y₀) := by
  choose K₀ K₁ R hK₀ hK₁ hR hK₀B hK₁B hRb hcover hinside houtside hRT using hbuffers
  obtain ⟨dC, hdC, hdCε, hcomp⟩ :=
    exists_section34_component_stability_scales_of_connected_buffers hh hprep
      hK₀ hK₁ hR hK₀B hK₁B hRb hcover hinside houtside hRT
  obtain ⟨dT, hdT, -, htrace⟩ := exists_section34_trace_interior_stability_scales hh hprep
  obtain ⟨dI, hdI, -, hinner⟩ := exists_section34_inner_end_stability_scales hh hprep
  obtain ⟨dO, hdO, -, houter⟩ := exists_section34_outer_annulus_stability_scales hh hprep
  refine ⟨fun w => min (dC w) (min (dT w) (min (dI w) (dO w))),
    fun w => lt_min (hdC w) (lt_min (hdT w) (lt_min (hdI w) (hdO w))),
    fun w => (min_le_left _ _).trans_lt (hdCε w), fun G hG hclose => ?_⟩
  have hcloseC : ∀ w, ∀ x ∈ Cc w, dist (G w x) (h x) < dC w :=
    fun w x hx => (hclose w x hx).trans_le (min_le_left _ _)
  have hcloseT : ∀ w, ∀ x ∈ Cc w, dist (G w x) (h x) < dT w :=
    fun w x hx => (hclose w x hx).trans_le
      ((min_le_right _ _).trans (min_le_left _ _))
  have hcloseI : ∀ w, ∀ x ∈ Cc w, dist (G w x) (h x) < dI w :=
    fun w x hx => (hclose w x hx).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hcloseO : ∀ w, ∀ x ∈ Cc w, dist (G w x) (h x) < dO w :=
    fun w x hx => (hclose w x hx).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  exact ⟨htrace G hG hcloseT, hinner G hG hcloseI, houter G hG hcloseO, hcomp G hG hcloseC⟩

theorem exists_auxiliary_scales_preserving_piercing_sides
    (hh : Topology.IsEmbedding (U.domRestrict h))
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀
      Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε) :
    ∃ δ : Section34VertexIndex 𝒦 𝒦' → ℝ,
      (∀ w, 0 < δ w) ∧ (∀ w, δ w < ε w) ∧
      ∀ G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂,
        (∀ w, IsPLHomeomorphInto 3 (G w) (Cc w)) →
        (∀ w, ∀ x ∈ Cc w, dist (G w x) (h x) < δ w) →
        (∀ e, G (ends e).1 '' CpBd (ends e).1 ∩ G (ends e).2 '' CpBd (ends e).2 ⊆
          interior (G (ends e).1 '' Tn e)) ∧
        (∀ e, G (ends e).1 '' Ab₀ e ⊆ interior (G (ends e).2 '' Cp (ends e).2)) ∧
        (∀ e, G (ends e).2 '' Bb e ⊆ interior (G (ends e).1 '' Sn e)) ∧
        (∀ e, ∃ y₀ ∈ G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1,
          ∀ z ∈ G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1,
            z ∉ G (ends e).1 '' Tn e →
            z ∈ connectedComponentIn
              (G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1) y₀) ∧
        (∀ e, ∃ y₀ ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1,
          ∀ z ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1,
            z ∉ G (ends e).1 '' Tn e →
            z ∈ connectedComponentIn
              (G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1) y₀) := by
  obtain ⟨-, -, hsubs, -, hCp, -, -, -, -, -, -, -, -, -, -, hBb, -⟩ := id hprep
  apply exists_auxiliary_scales_preserving_piercing_sides_of_connected_buffers hh hprep
  intro e
  obtain ⟨K₀, K₁, R, hK₀, hK₁, hR, hK₀B, hK₁B, hRB, hcover, hi, ho, hRT⟩ :=
    exists_section34_connected_buffers hprep e
  exact ⟨K₀, K₁, R, hK₀, hK₁, hR, hK₀B, hK₁B,
    hRB.trans ((hBb e).1.trans ((hCp _).boundary_subset.trans (hsubs _).2.1)),
    hcover, hi, ho, hRT⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingAuxiliaryScales.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexChartScales.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_chart_stability_scales_of_isCompact
    {X Y ι : Type*} [TopologicalSpace X] [MetricSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    {C : ι → Set X} {h : X → Y} {ε : ι → ℝ}
    (hC : ∀ i, IsCompact (C i)) (hh : ∀ i, ContinuousOn h (C i))
    (hε : ∀ i, 0 < ε i)
    (hchart : ∀ i, ∃ c ∈ (plGroupoid 3).maximalAtlas Y, h '' C i ⊆ c.source) :
    ∃ (c : ι → OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 3))) (δ : ι → ℝ),
      (∀ i, c i ∈ (plGroupoid 3).maximalAtlas Y) ∧
      (∀ i, 0 < δ i) ∧ (∀ i, δ i < ε i) ∧
      ∀ G : ι → X → Y, (∀ i, ∀ x ∈ C i, dist (G i x) (h x) < δ i) →
        ∀ i, G i '' C i ⊆ (c i).source := by
  classical
  choose c hc hsource using hchart
  have hr (i : ι) : ∃ r : ℝ, 0 < r ∧
      Metric.cthickening r (h '' C i) ⊆ (c i).source :=
    ((hC i).image_of_continuousOn (hh i)).exists_cthickening_subset_open
      (c i).open_source (hsource i)
  choose r hr hcontain using hr
  let δ (i : ι) := min (ε i) (r i) / 2
  have hδ (i : ι) : 0 < δ i := half_pos (lt_min (hε i) (hr i))
  have hδε (i : ι) : δ i < ε i :=
    (half_lt_self (lt_min (hε i) (hr i))).trans_le (min_le_left _ _)
  have hδr (i : ι) : δ i < r i :=
    (half_lt_self (lt_min (hε i) (hr i))).trans_le (min_le_right _ _)
  refine ⟨c, δ, hc, hδ, hδε, fun G hG i => ?_⟩
  rintro y ⟨x, hx, rfl⟩
  apply hcontain i
  apply Metric.thickening_subset_cthickening
  exact Metric.mem_thickening_iff.mpr ⟨h x, ⟨x, hx, rfl⟩, (hG i x hx).trans (hδr i)⟩

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {h : M₁ → M₂} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}

theorem exists_section34_vertex_chart_stability_scales
    (hh : Topology.IsEmbedding (U.domRestrict h))
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀
      Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε) :
    ∃ (c : Section34VertexIndex 𝒦 𝒦' →
        OpenPartialHomeomorph M₂ (EuclideanSpace ℝ (Fin 3)))
      (δ : Section34VertexIndex 𝒦 𝒦' → ℝ),
      (∀ w, c w ∈ (plGroupoid 3).maximalAtlas M₂) ∧
      (∀ w, 0 < δ w) ∧ (∀ w, δ w < ε w) ∧
      ∀ G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂,
        (∀ w, ∀ x ∈ Cc w, dist (G w x) (h x) < δ w) →
        ∀ w, G w '' Cc w ⊆ (c w).source := by
  obtain ⟨hε, hcc, hsubs, hchart, -⟩ := id hprep
  have hcont : ContinuousOn h U :=
    continuousOn_iff_continuous_domRestrict.mpr hh.continuous
  exact exists_chart_stability_scales_of_isCompact (fun w => (hcc w).isCompact)
    (fun w => hcont.mono (hsubs w).2.2) hε hchart

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexChartScales.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CrossingTracePolyhedron.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem HasPLCrossingAt.exists_isPolyhedron_nhdsWithin_inter
    {A B : Set E} {x : E} (hcross : HasPLCrossingAt A B x) :
    ∃ C : Set E, IsPolyhedron C ∧ C ⊆ A ∩ B ∧ C ∈ 𝓝[A ∩ B] x := by
  obtain ⟨U, φ, ρ, α, β, hU, hxU, hρ, hφ, hφx, -, -, hloc⟩ :=
    hcross.exists_coordinateChart
  obtain ⟨P, hP, hPball, hPnhds⟩ := exists_isHPolytope_subset_mem_nhds
    (E := ℝ × ℝ × ℝ) (x := 0)
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))
  let ℓ₁ : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))
  let ℓ₂ : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))
  let R := (((P ∩ ℓ₁ ⁻¹' {0}) ∩ {z | -α z ≤ 0}) ∩ ℓ₂ ⁻¹' {0}) ∩ {z | -β z ≤ 0}
  have hR : IsPolyhedron R :=
    ((((hP.inter_preimage (isHPolytope_singleton (0 : ℝ)) ℓ₁.toAffineMap).inter_affine_le
      (-α).toAffineMap 0).inter_preimage (isHPolytope_singleton (0 : ℝ))
      ℓ₂.toAffineMap).inter_affine_le (-β).toAffineMap 0).isPolyhedron
  have hRiff (z : ℝ × ℝ × ℝ) : z ∈ R ↔
      z ∈ P ∧ ((z.2.2 = 0 ∧ 0 ≤ α z) ∧ (z.2.1 = 0 ∧ 0 ≤ β z)) := by
    simp only [R, ℓ₁, ℓ₂, mem_inter_iff, mem_preimage, mem_singleton_iff,
      LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.fst_apply, mem_ofPred_eq,
      neg_nonpos]
    tauto
  have hRball : R ⊆ Metric.ball 0 ρ := fun z hz => hPball ((hRiff z).mp hz).1
  refine ⟨U ∩ φ ⁻¹' R, hφ.isPolyhedron_preimage hR hRball, ?_, ?_⟩
  · intro y hy
    have hmodel := ((hRiff (φ y)).mp hy.2).2
    exact ⟨(hloc y hy.1).1.mpr hmodel.1, (hloc y hy.1).2.mpr hmodel.2⟩
  · have hcont : ContinuousAt φ x :=
      hφ.isPiecewiseAffineOn.continuousOn.continuousAt (hU.mem_nhds hxU)
    have hpre : φ ⁻¹' P ∈ 𝓝 x := hcont.preimage_mem_nhds (hφx.symm ▸ hPnhds)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU),
      mem_nhdsWithin_of_mem_nhds hpre, self_mem_nhdsWithin] with y hyU hyP hyAB
    exact ⟨hyU, (hRiff (φ y)).mpr ⟨hyP, (hloc y hyU).1.mp hyAB.1,
      (hloc y hyU).2.mp hyAB.2⟩⟩

theorem isLocallyPolyhedral_inter_of_hasPLCrossingAt {A B : Set E}
    (hcross : ∀ x ∈ A ∩ B, HasPLCrossingAt A B x) : IsLocallyPolyhedral (A ∩ B) :=
  fun x hx => (hcross x hx).exists_isPolyhedron_nhdsWithin_inter

theorem isPolyhedron_inter_of_isCompact_of_hasPLCrossingAt {A B : Set E}
    (hcompact : IsCompact (A ∩ B))
    (hcross : ∀ x ∈ A ∩ B, HasPLCrossingAt A B x) : IsPolyhedron (A ∩ B) :=
  (isLocallyPolyhedral_inter_of_hasPLCrossingAt hcross).isPolyhedron_of_isCompact hcompact

theorem isPolyhedron_chart_inter_of_isCompact_of_hasPLCrossingAt
    {M : Type*} [TopologicalSpace M] (c : OpenPartialHomeomorph M E) {A B : Set M}
    (hcompact : IsCompact (A ∩ B)) (hsource : A ∩ B ⊆ c.source)
    (hcross : ∀ x ∈ c '' (A ∩ c.source) ∩ c '' (B ∩ c.source),
      HasPLCrossingAt (c '' (A ∩ c.source)) (c '' (B ∩ c.source)) x) :
    IsPolyhedron (c '' (A ∩ c.source) ∩ c '' (B ∩ c.source)) := by
  have hsets : (A ∩ c.source) ∩ (B ∩ c.source) = A ∩ B := by
    ext x
    exact ⟨fun hx => ⟨hx.1.1, hx.2.1⟩,
      fun hx => ⟨⟨hx.1, hsource hx⟩, ⟨hx.2, hsource hx⟩⟩⟩
  have himage : c '' (A ∩ c.source) ∩ c '' (B ∩ c.source) = c '' (A ∩ B) := by
    rw [← c.injOn.image_inter inter_subset_right inter_subset_right, hsets]
  apply isPolyhedron_inter_of_isCompact_of_hasPLCrossingAt _ hcross
  rw [himage]
  exact hcompact.image_of_continuousOn (c.continuousOn.mono hsource)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CrossingTracePolyhedron.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CrossingSurfaceLineChart.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem exists_local_disks_of_surface_chart
    {E : Type*} [TopologicalSpace E] {A : Set E} {x : E} (hx : x ∈ A)
    (hA : ∃ W : Set E, IsOpen W ∧ x ∈ W ∧ ∃ V : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen V ∧ Nonempty (↥(W ∩ A) ≃ₜ V)) :
    ∀ N ∈ 𝓝 x, ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → E), 0 < r ∧ ContinuousOn g (Metric.ball c r) ∧
        InjOn g (Metric.ball c r) ∧ MapsTo g (Metric.ball c r) (A ∩ N) ∧ g c = x := by
  obtain ⟨W, -, hxW, V, hV, ⟨ψ⟩⟩ := hA
  intro N hN
  obtain ⟨c, r, g, hr, hgc, hgi, hgm, hgx⟩ :=
    exists_ball_chart_of_homeomorph_isOpen hV ψ ⟨hxW, hx⟩
      (mem_nhdsWithin_of_mem_nhds hN)
  exact ⟨c, r, g, hr, hgc, hgi, fun y hy => ⟨(hgm hy).1.2, (hgm hy).2⟩, hgx⟩

theorem HasPLCrossingAt.exists_lineChart_of_local_disks
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A B : Set E} {x : E} (hcross : HasPLCrossingAt A B x)
    (hA : ∀ N ∈ 𝓝 x, ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → E), 0 < r ∧ ContinuousOn g (Metric.ball c r) ∧
        InjOn g (Metric.ball c r) ∧ MapsTo g (Metric.ball c r) (A ∩ N) ∧ g c = x)
    (hB : ∀ N ∈ 𝓝 x, ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → E), 0 < r ∧ ContinuousOn g (Metric.ball c r) ∧
        InjOn g (Metric.ball c r) ∧ MapsTo g (Metric.ball c r) (B ∩ N) ∧ g c = x) :
    ∃ (U : Set E) (φ : E → ℝ × ℝ × ℝ) (ρ : ℝ), IsOpen U ∧ x ∈ U ∧ 0 < ρ ∧
      IsPLHomeomorphOn φ U (Metric.ball 0 ρ) ∧ φ x = 0 ∧
      ∀ y ∈ U, (y ∈ A ↔ (φ y).2.2 = 0) ∧ (y ∈ B ↔ (φ y).2.1 = 0) := by
  obtain ⟨U, φ, ρ, α, β, hU, hxU, hρ, hφ, hφx, hα, hβ, hloc⟩ :=
    hcross.exists_coordinateChart
  have hαzero : α = 0 := hα.resolve_right fun hne =>
    false_of_ballChart_of_halfPlane hU hxU hφ hφx hne
      (fun y hy hyA => (hloc y hy).1.mp hyA)
      hA
  let τ : (ℝ × ℝ × ℝ) ≃ₗᵢ[ℝ] (ℝ × ℝ × ℝ) :=
    { LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ) (LinearEquiv.prodComm ℝ ℝ ℝ) with
      norm_map' := by
        rintro ⟨a, b, c⟩
        change max ‖a‖ (max ‖c‖ ‖b‖) = max ‖a‖ (max ‖b‖ ‖c‖)
        rw [max_comm ‖c‖ ‖b‖] }
  have hτ : IsPLHomeomorphOn τ (Metric.ball 0 ρ) (Metric.ball 0 ρ) := by
    have hτpl := isPLHomeomorphOn_linearEquiv τ.toLinearEquiv
      (V := Metric.ball 0 ρ) Metric.isOpen_ball
    change IsPLHomeomorphOn τ (Metric.ball 0 ρ) (τ '' Metric.ball 0 ρ) at hτpl
    have hτball := τ.image_ball 0 ρ
    rw [map_zero] at hτball
    rwa [hτball] at hτpl
  let ψ : E → ℝ × ℝ × ℝ := τ ∘ φ
  have hψ : IsPLHomeomorphOn ψ U (Metric.ball 0 ρ) := hφ.trans hτ
  have hψx : ψ x = 0 := by simp [ψ, hφx]
  let β' := β.comp τ.symm.toLinearMap
  have hβzero : β = 0 := hβ.resolve_right fun hne => by
    have hβ' : β' (1, 0, 0) ≠ 0 := by simpa [β', τ] using hne
    apply false_of_ballChart_of_halfPlane hU hxU hψ hψx hβ' _
      hB
    intro y hy hyB
    have hyφ := (hloc y hy).2.mp hyB
    refine ⟨hyφ.1, ?_⟩
    simpa [β', ψ] using hyφ.2
  refine ⟨U, φ, ρ, hU, hxU, hρ, hφ, hφx, fun y hy => ⟨?_, ?_⟩⟩
  · simpa [hαzero] using (hloc y hy).1
  · simpa [hβzero] using (hloc y hy).2

theorem HasPLCrossingAt.exists_lineChart_of_surface_charts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A B : Set E} {x : E} (hcross : HasPLCrossingAt A B x) (hx : x ∈ A ∩ B)
    (hA : ∃ W : Set E, IsOpen W ∧ x ∈ W ∧ ∃ V : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen V ∧ Nonempty (↥(W ∩ A) ≃ₜ V))
    (hB : ∃ W : Set E, IsOpen W ∧ x ∈ W ∧ ∃ V : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen V ∧ Nonempty (↥(W ∩ B) ≃ₜ V)) :
    ∃ (U : Set E) (φ : E → ℝ × ℝ × ℝ) (ρ : ℝ), IsOpen U ∧ x ∈ U ∧ 0 < ρ ∧
      IsPLHomeomorphOn φ U (Metric.ball 0 ρ) ∧ φ x = 0 ∧
      ∀ y ∈ U, (y ∈ A ↔ (φ y).2.2 = 0) ∧ (y ∈ B ↔ (φ y).2.1 = 0) := by
  exact hcross.exists_lineChart_of_local_disks
    (exists_local_disks_of_surface_chart hx.1 hA)
    (exists_local_disks_of_surface_chart hx.2 hB)

theorem HasPLCrossingAt.exists_lineChart_of_eventuallyEq_surface_charts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A B A' B' : Set E} {x : E} (hcross : HasPLCrossingAt A B x) (hx : x ∈ A ∩ B)
    (hA : ∃ W : Set E, IsOpen W ∧ x ∈ W ∧ ∃ V : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen V ∧ Nonempty (↥(W ∩ A) ≃ₜ V))
    (hB : ∃ W : Set E, IsOpen W ∧ x ∈ W ∧ ∃ V : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen V ∧ Nonempty (↥(W ∩ B) ≃ₜ V))
    (hAA' : ∀ᶠ y in 𝓝 x, y ∈ A ↔ y ∈ A')
    (hBB' : ∀ᶠ y in 𝓝 x, y ∈ B ↔ y ∈ B') :
    ∃ (U : Set E) (φ : E → ℝ × ℝ × ℝ) (ρ : ℝ), IsOpen U ∧ x ∈ U ∧ 0 < ρ ∧
      IsPLHomeomorphOn φ U (Metric.ball 0 ρ) ∧ φ x = 0 ∧
      ∀ y ∈ U, (y ∈ A' ↔ (φ y).2.2 = 0) ∧ (y ∈ B' ↔ (φ y).2.1 = 0) := by
  have hdisks {S T : Set E} (hxS : x ∈ S)
      (hS : ∃ W : Set E, IsOpen W ∧ x ∈ W ∧ ∃ V : Set (EuclideanSpace ℝ (Fin 2)),
        IsOpen V ∧ Nonempty (↥(W ∩ S) ≃ₜ V))
      (hST : ∀ᶠ y in 𝓝 x, y ∈ S ↔ y ∈ T) :
      ∀ N ∈ 𝓝 x, ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
        (g : EuclideanSpace ℝ (Fin 2) → E), 0 < r ∧ ContinuousOn g (Metric.ball c r) ∧
          InjOn g (Metric.ball c r) ∧ MapsTo g (Metric.ball c r) (T ∩ N) ∧ g c = x := by
    intro N hN
    obtain ⟨c, r, g, hr, hgc, hgi, hgm, hgx⟩ :=
      exists_local_disks_of_surface_chart hxS hS
        (N ∩ {y | y ∈ S ↔ y ∈ T}) (Filter.inter_mem hN hST)
    exact ⟨c, r, g, hr, hgc, hgi,
      fun y hy => ⟨(hgm hy).2.2.mp (hgm hy).1, (hgm hy).2.1⟩, hgx⟩
  exact (hcross.congr hAA' hBB').exists_lineChart_of_local_disks
    (hdisks hx.1 hA hAA') (hdisks hx.2 hB hBB')

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CrossingSurfaceLineChart.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PolyhedralSurfaceCharts.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private noncomputable def subtypePreimageHomeomorph {X : Type*} [TopologicalSpace X]
    (S W : Set X) : ((Subtype.val : S → X) ⁻¹' W) ≃ₜ ↥(W ∩ S) :=
  (IsEmbedding.subtypeVal.homeomorphImage ((Subtype.val : S → X) ⁻¹' W)).trans
    (Homeomorph.setCongr (by rw [Subtype.image_preimage_coe, inter_comm]))

private theorem local_chart_of_homeomorph {X Y H : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace H] {S : Set X} {T : Set Y} (e : S ≃ₜ T)
    {y : Y} (hy : y ∈ T)
    (hlocal : ∃ W : Set X, IsOpen W ∧ (e.symm ⟨y, hy⟩ : X) ∈ W ∧
      ∃ V : Set H, IsOpen V ∧ Nonempty (↥(W ∩ S) ≃ₜ V)) :
    ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧ ∃ V : Set H,
      IsOpen V ∧ Nonempty (↥(W ∩ T) ≃ₜ V) := by
  obtain ⟨W, hW, hyW, V, hV, ⟨ψ⟩⟩ := hlocal
  let D := (Subtype.val : S → X) ⁻¹' W
  have hD : IsOpen D := hW.preimage continuous_subtype_val
  obtain ⟨O, hO, hOE⟩ := isOpen_induced_iff.mp (e.isOpenMap D hD)
  have hpoint : (⟨y, hy⟩ : T) ∈ e '' D :=
    ⟨e.symm ⟨y, hy⟩, hyW, e.apply_symm_apply _⟩
  refine ⟨O, hO, ?_, V, hV, ?_⟩
  · rw [← hOE] at hpoint
    exact hpoint
  · let a : ((Subtype.val : T → Y) ⁻¹' O) ≃ₜ e '' D := Homeomorph.setCongr hOE
    exact ⟨(subtypePreimageHomeomorph T O).symm.trans
      (a.trans ((e.image D).symm.trans ((subtypePreimageHomeomorph S W).trans ψ)))⟩

private theorem local_chart_inter_open {X H : Type*} [TopologicalSpace X]
    [TopologicalSpace H] {S O : Set X} {x : X} (hO : IsOpen O) (hxO : x ∈ O)
    (hlocal : ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∃ V : Set H,
      IsOpen V ∧ Nonempty (↥(W ∩ S) ≃ₜ V)) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∃ V : Set H,
      IsOpen V ∧ Nonempty (↥(W ∩ (S ∩ O)) ≃ₜ V) := by
  obtain ⟨W, hW, hxW, V, hV, ⟨ψ⟩⟩ := hlocal
  let D := (Subtype.val : ↥(W ∩ S) → X) ⁻¹' O
  let V' := (Subtype.val : V → H) '' (ψ '' D)
  have hV' : IsOpen V' := hV.isOpenEmbedding_subtypeVal.isOpenMap _
    (ψ.isOpenMap D (hO.preimage continuous_subtype_val))
  have hdom : O ∩ (W ∩ S) = (W ∩ O) ∩ (S ∩ O) := by
    ext z
    simp only [mem_inter_iff]
    tauto
  let a : D ≃ₜ ↥((W ∩ O) ∩ (S ∩ O)) :=
    (subtypePreimageHomeomorph (W ∩ S) O).trans (Homeomorph.setCongr hdom)
  let b : (ψ '' D) ≃ₜ V' := IsEmbedding.subtypeVal.homeomorphImage (ψ '' D)
  exact ⟨W ∩ O, hW.inter hO, ⟨hxW, hxO⟩, V', hV',
    ⟨a.symm.trans ((ψ.image D).trans b)⟩⟩

theorem IsPolyhedralSphere.exists_isOpen_inter_homeomorph_of_two {M : Type*}
    [TopologicalSpace M] [T2Space M] {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {P : Set M}
    (hP : IsPolyhedralSphere (n := n) 2 P) {y : M} (hy : y ∈ P) :
    ∃ W : Set M, IsOpen W ∧ y ∈ W ∧ ∃ V : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen V ∧ Nonempty (↥(W ∩ P) ≃ₜ V) := by
  obtain ⟨T, hT⟩ := hP
  exact local_chart_of_homeomorph T.piece.homeomorph hy
    (hT.exists_isOpen_inter_homeomorph_of_two (T.piece.homeomorph.symm ⟨y, hy⟩).property)

theorem IsPolyhedralSphere.exists_isOpen_inter_chart_image_homeomorph_of_two {M : Type*}
    [TopologicalSpace M] [T2Space M] {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {P : Set M}
    (hP : IsPolyhedralSphere (n := n) 2 P)
    (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) {y : M}
    (hy : y ∈ P ∩ c.source) :
    ∃ W : Set (EuclideanSpace ℝ (Fin n)), IsOpen W ∧ c y ∈ W ∧
      ∃ V : Set (EuclideanSpace ℝ (Fin 2)), IsOpen V ∧
        Nonempty (↥(W ∩ c '' (P ∩ c.source)) ≃ₜ V) := by
  let e := c.homeomorphOfImageSubsetSource (s := P ∩ c.source) inter_subset_right rfl
  have hcy : c y ∈ c '' (P ∩ c.source) := mem_image_of_mem c hy
  have hback : (e.symm ⟨c y, hcy⟩ : M) = y := c.left_inv hy.2
  apply local_chart_of_homeomorph e hcy
  rw [hback]
  exact local_chart_inter_open c.open_source hy.2
    (hP.exists_isOpen_inter_homeomorph_of_two hy.1)

theorem IsPLCellOn.exists_isOpen_inter_boundary_homeomorph {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B : Set M} (h : IsPLCellOn 3 S B) {y : M} (hy : y ∈ B) :
    ∃ W : Set M, IsOpen W ∧ y ∈ W ∧ ∃ V : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen V ∧ Nonempty (↥(W ∩ B) ≃ₜ V) := by
  obtain ⟨P, r, u, hr, hu, -, hB⟩ := h
  have hb : IsPLBall 3 P := ⟨r, hr⟩
  have hSP : frontier P ⊆ P := hb.isPolyhedron.isClosed.frontier_subset
  rw [IsPLHomeomorphOn.image_stdSimplexBoundary (n := 2) hr] at hB
  let : CompactSpace (frontier P) :=
    isCompact_iff_compactSpace.mp hb.isPLSphere_frontier.isPolyhedron.isCompact
  have hemb : IsClosedEmbedding (fun x : frontier P => u x) :=
    (hu.continuousOn.mono hSP).domRestrict.isClosedEmbedding
      (fun x z hxz => Subtype.ext (hu.injOn (hSP x.property) (hSP z.property) hxz))
  have hrange : range (fun x : frontier P => u x) = B := by
    rw [hB]
    change range (u ∘ (Subtype.val : frontier P → EuclideanSpace ℝ (Fin 3))) = _
    rw [range_comp, Subtype.range_coe]
  let e := hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  exact local_chart_of_homeomorph e hy
    (hb.isPLSphere_frontier.exists_isOpen_inter_homeomorph_of_two (e.symm ⟨y, hy⟩).property)

theorem IsPLCellOn.exists_isOpen_inter_boundary_chart_image_homeomorph {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B : Set M} (h : IsPLCellOn 3 S B)
    (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) {y : M}
    (hy : y ∈ B ∩ c.source) :
    ∃ W : Set (EuclideanSpace ℝ (Fin 3)), IsOpen W ∧ c y ∈ W ∧
      ∃ V : Set (EuclideanSpace ℝ (Fin 2)), IsOpen V ∧
        Nonempty (↥(W ∩ c '' (B ∩ c.source)) ≃ₜ V) := by
  let e := c.homeomorphOfImageSubsetSource (s := B ∩ c.source) inter_subset_right rfl
  have hcy : c y ∈ c '' (B ∩ c.source) := mem_image_of_mem c hy
  have hback : (e.symm ⟨c y, hcy⟩ : M) = y := c.left_inv hy.2
  apply local_chart_of_homeomorph e hcy
  rw [hback]
  exact local_chart_inter_open c.open_source hy.2
    (h.exists_isOpen_inter_boundary_homeomorph hy.1)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PolyhedralSurfaceCharts.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingAnnularCrossings.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem section34_piercing_annular_crossings
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀
      Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hG : ∀ w, IsPLHomeomorphInto 3 (G w) (Cc w))
    (hleft : ∀ e, G (ends e).1 '' CpBd (ends e).1 ∩ G (ends e).2 '' CpBd (ends e).2 ⊆
      interior (G (ends e).1 '' Tn e))
    (hright : ∀ e, G (ends e).1 '' CpBd (ends e).1 ∩ G (ends e).2 '' CpBd (ends e).2 ⊆
      interior (G (ends e).2 '' Tn e))
    (c : Section34EdgeIndex 𝒦 𝒦' → OpenPartialHomeomorph M₂ (EuclideanSpace ℝ (Fin 3)))
    (hcross : ∀ e, ∀ y ∈ G (ends e).1 '' CpBd (ends e).1 ∩
      G (ends e).2 '' CpBd (ends e).2, y ∈ (c e).source →
      HasPLCrossingAt (c e '' ((G (ends e).1 '' CpBd (ends e).1) ∩ (c e).source))
        (c e '' ((G (ends e).2 '' CpBd (ends e).2) ∩ (c e).source)) (c e y)) :
    ∀ e, ∀ x ∈ c e '' ((G (ends e).1 '' Aa e) ∩ (c e).source) ∩
      c e '' ((G (ends e).2 '' Bb e) ∩ (c e).source),
      HasPLCrossingAt (c e '' ((G (ends e).1 '' Aa e) ∩ (c e).source))
        (c e '' ((G (ends e).2 '' Bb e) ∩ (c e).source)) x ∧
      ∃ (V : Set (EuclideanSpace ℝ (Fin 3)))
        (φ : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ) (ρ : ℝ),
        IsOpen V ∧ x ∈ V ∧ 0 < ρ ∧ IsPLHomeomorphOn φ V (Metric.ball 0 ρ) ∧ φ x = 0 ∧
        ∀ z ∈ V, (z ∈ c e '' ((G (ends e).1 '' Aa e) ∩ (c e).source) ↔
          (φ z).2.2 = 0) ∧ (z ∈ c e '' ((G (ends e).2 '' Bb e) ∩ (c e).source) ↔
          (φ z).2.1 = 0) := by
  obtain ⟨-, -, hsubs, -, hcp, -, -, -, -, -, -, htn, hsncc, -, haa, hbb, htb, -⟩ :=
    id hprep
  have hbd (w : Section34VertexIndex 𝒦 𝒦') : CpBd w ⊆ Cc w :=
    (hcp w).boundary_subset.trans (hsubs w).2.1
  have hT (e : Section34EdgeIndex 𝒦 𝒦') (w) (hw : w = (ends e).1 ∨ w = (ends e).2) :
      Tn e ⊆ Cc w := ((htn e).1.trans interior_subset).trans (hsncc e w hw)
  have hcell (w : Section34VertexIndex 𝒦 𝒦') :
      IsPLCellOn 3 (G w '' Cp w) (G w '' CpBd w) :=
    (hcp w).image ((hG w).mono_of_isPLCellOn (hcp w) (hsubs w).2.1)
  intro e x hx
  obtain ⟨y, ⟨hyA, hyc⟩, rfl⟩ := hx.1
  obtain ⟨z, ⟨hzB, hzc⟩, hzy⟩ := hx.2
  have hzy' : z = y := (c e).injOn hzc hyc hzy
  subst z
  have hAa : Aa e ⊆ CpBd (ends e).1 := by rw [(haa e).1]; exact inter_subset_left
  have hy : y ∈ G (ends e).1 '' CpBd (ends e).1 ∩ G (ends e).2 '' CpBd (ends e).2 :=
    ⟨image_mono hAa hyA, image_mono (hbb e).1 hzB⟩
  have heqA : (G (ends e).1 '' CpBd (ends e).1) ∩ interior (G (ends e).1 '' Tn e) =
      (G (ends e).1 '' Aa e) ∩ interior (G (ends e).1 '' Tn e) := by
    apply Subset.antisymm
    · rintro y ⟨⟨a, ha, rfl⟩, hyT⟩
      obtain ⟨b, hb, hba⟩ := interior_subset hyT
      have hba' : b = a := (hG _).injOn (hT e _ (Or.inl rfl) hb) (hbd _ ha) hba
      subst b
      refine ⟨mem_image_of_mem _ ?_, hyT⟩
      rw [(haa e).1]
      exact ⟨ha, hb⟩
    · exact inter_subset_inter_left _ (image_mono hAa)
  have heqB : (G (ends e).2 '' CpBd (ends e).2) ∩ interior (G (ends e).2 '' Tn e) =
      (G (ends e).2 '' Bb e) ∩ interior (G (ends e).2 '' Tn e) := by
    apply Subset.antisymm
    · rintro y ⟨⟨a, ha, rfl⟩, hyT⟩
      obtain ⟨b, hb, hba⟩ := interior_subset hyT
      have hba' : b = a := (hG _).injOn (hT e _ (Or.inr rfl) hb) (hbd _ ha) hba
      subst b
      exact ⟨mem_image_of_mem _ (htb e ⟨hb, ha⟩).1, hyT⟩
    · exact inter_subset_inter_left _ (image_mono (hbb e).1)
  have hAe := eventually_mem_image_inter_source_iff isOpen_interior heqA (hleft e hy) hyc
  have hBe := eventually_mem_image_inter_source_iff isOpen_interior heqB (hright e hy) hyc
  have hc := hcross e y hy hyc
  refine ⟨hc.congr hAe hBe, ?_⟩
  exact hc.exists_lineChart_of_eventuallyEq_surface_charts
    ⟨mem_image_of_mem _ ⟨hy.1, hyc⟩, mem_image_of_mem _ ⟨hy.2, hyc⟩⟩
    ((hcell _).exists_isOpen_inter_boundary_chart_image_homeomorph (c e) ⟨hy.1, hyc⟩)
    ((hcell _).exists_isOpen_inter_boundary_chart_image_homeomorph (c e) ⟨hy.2, hyc⟩)
    hAe hBe

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingAnnularCrossings.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DisjointSupportedHomeomorphs.lean ======
section


open Set Function

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem mapsTo_of_eqOn_compl {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    {S : Set X} (hfix : EqOn f id Sᶜ) : MapsTo f S S := by
  intro x hx
  by_contra hnot
  have heq : f x = x := f.injective (hfix hnot)
  exact hnot (heq.symm ▸ hx)

private theorem image_eq_of_eqOn_compl {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    {S : Set X} (hfix : EqOn f id Sᶜ) : f '' S = S := by
  refine Subset.antisymm (mapsTo_of_eqOn_compl f hfix).image_subset ?_
  intro y hy
  obtain ⟨x, rfl⟩ := f.surjective y
  refine ⟨x, ?_, rfl⟩
  by_contra hx
  exact hx (by simpa only [hfix hx, id_eq] using hy)

theorem exists_isPL_homeomorph_of_finite_disjoint_support {ι M : Type*}
    [TopologicalSpace M] {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (s : Finset ι) (Ω : ι → Set M) (φ : ι → M ≃ₜ M)
    (hdis : Pairwise (Disjoint on Ω)) (hPL : ∀ i ∈ s, IsPL n n (φ i))
    (hPLinv : ∀ i ∈ s, IsPL n n (φ i).symm)
    (hfix : ∀ i ∈ s, EqOn (φ i) id (Ω i)ᶜ) :
    ∃ Φ : M ≃ₜ M, IsPL n n Φ ∧ IsPL n n Φ.symm ∧
      (∀ i ∈ s, EqOn Φ (φ i) (Ω i)) ∧ EqOn Φ id (⋃ i ∈ s, Ω i)ᶜ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Homeomorph.refl M, isPL_id, isPL_id, ?_, fun _ _ => rfl⟩
    simp
  | @insert i s hi ih =>
    obtain ⟨Φ, hΦ, hΦinv, hΦeq, hΦfix⟩ := ih
      (fun j hj => hPL j (Finset.mem_insert_of_mem hj))
      (fun j hj => hPLinv j (Finset.mem_insert_of_mem hj))
      (fun j hj => hfix j (Finset.mem_insert_of_mem hj))
    refine ⟨Φ.trans (φ i), (hPL i (Finset.mem_insert_self _ _)).comp hΦ,
      hΦinv.comp (hPLinv i (Finset.mem_insert_self _ _)), ?_, ?_⟩
    · intro j hj x hx
      rcases Finset.mem_insert.mp hj with hji | hj
      · subst j
        have hxout : x ∉ ⋃ j ∈ s, Ω j := by
          intro hxU
          obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxU
          exact Set.disjoint_left.mp (hdis (show i ≠ j from fun heq => hi (heq.symm ▸ hj))) hx hxj
        change φ i (Φ x) = φ i x
        rw [hΦfix hxout, id_eq]
      · have hji : j ≠ i := fun heq => hi (heq ▸ hj)
        have hy : φ j x ∈ Ω j := mapsTo_of_eqOn_compl (φ j)
          (hfix j (Finset.mem_insert_of_mem hj)) hx
        change φ i (Φ x) = φ j x
        rw [hΦeq j hj hx]
        exact hfix i (Finset.mem_insert_self _ _) (Set.disjoint_left.mp (hdis hji) hy)
    · intro x hx
      have hxi : x ∉ Ω i := fun hxi => hx (mem_iUnion₂.mpr
        ⟨i, Finset.mem_insert_self _ _, hxi⟩)
      have hxs : x ∉ ⋃ j ∈ s, Ω j := by
        intro hxU
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxU
        exact hx (mem_iUnion₂.mpr ⟨j, Finset.mem_insert_of_mem hj, hxj⟩)
      change φ i (Φ x) = x
      rw [hΦfix hxs, id_eq, hfix i (Finset.mem_insert_self _ _) hxi, id_eq]

theorem homeomorph_eqOn_of_disjoint_support {ι M : Type*} [TopologicalSpace M]
    {s : Finset ι} {Ω : ι → Set M} {Φ : M ≃ₜ M}
    (hdis : Pairwise (Disjoint on Ω)) (hfix : EqOn Φ id (⋃ i ∈ s, Ω i)ᶜ)
    {j : ι} (hj : j ∉ s) : EqOn Φ id (Ω j) := by
  intro x hx
  apply hfix
  intro hxU
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxU
  exact Set.disjoint_left.mp (hdis (show j ≠ i from fun heq => hj (heq.symm ▸ hi))) hx hxi

theorem homeomorph_image_eq_of_disjoint_support {ι M : Type*} [TopologicalSpace M]
    {s : Finset ι} {Ω : ι → Set M} {φ : ι → M ≃ₜ M} {Φ : M ≃ₜ M}
    (hdis : Pairwise (Disjoint on Ω)) (hφfix : ∀ i ∈ s, EqOn (φ i) id (Ω i)ᶜ)
    (heq : ∀ i ∈ s, EqOn Φ (φ i) (Ω i)) (hfix : EqOn Φ id (⋃ i ∈ s, Ω i)ᶜ) :
    ∀ i, Φ '' Ω i = Ω i := by
  classical
  intro i
  by_cases hi : i ∈ s
  · rw [image_congr (heq i hi)]
    exact image_eq_of_eqOn_compl (φ i) (hφfix i hi)
  · rw [image_congr (homeomorph_eqOn_of_disjoint_support hdis hfix hi), image_id]

theorem dist_lt_of_disjoint_support {ι M : Type*} [PseudoMetricSpace M]
    {s : Finset ι} {Ω : ι → Set M} {φ : ι → M → M} {Φ : M → M} {ε : M → ℝ}
    (hε : ∀ x, 0 < ε x) (heq : ∀ i ∈ s, EqOn Φ (φ i) (Ω i))
    (hfix : EqOn Φ id (⋃ i ∈ s, Ω i)ᶜ)
    (hdist : ∀ i ∈ s, ∀ x ∈ Ω i, dist (φ i x) x < ε x) :
    ∀ x, dist (Φ x) x < ε x := by
  intro x
  by_cases hx : x ∈ ⋃ i ∈ s, Ω i
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    rw [heq i hi hxi]
    exact hdist i hi x hxi
  · rw [hfix hx, id_eq, dist_self]
    exact hε x

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DisjointSupportedHomeomorphs.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexSupportedMoves.lean ======
section


open Set Function

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type*} [TopologicalSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [PseudoMetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Ω : Section34EdgeIndex 𝒦 𝒦' → Set M₂}
  {δ : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {φ : Section34EdgeIndex 𝒦 𝒦' → M₂ ≃ₜ M₂}

theorem exists_section34_vertex_supported_moves
    (hends : ∀ e, (e.1 : Set Ea) =
      ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea))
    (hdis : Pairwise (Disjoint on Ω)) (hδ : ∀ w, 0 < δ w)
    (hφ : ∀ e, IsPL 3 3 (φ e)) (hφinv : ∀ e, IsPL 3 3 (φ e).symm)
    (hfix : ∀ e, EqOn (φ e) id (Ω e)ᶜ)
    (hdist : ∀ e, ∀ y ∈ Ω e, dist (φ e y) y < δ (ends e).1) :
    ∃ Φ : Section34VertexIndex 𝒦 𝒦' → M₂ ≃ₜ M₂,
      (∀ w, IsPL 3 3 (Φ w)) ∧ (∀ w, IsPL 3 3 (Φ w).symm) ∧
      (∀ w y, dist (Φ w y) y < δ w) ∧
      (∀ e, EqOn (Φ (ends e).1) (φ e) (Ω e)) ∧
      (∀ w e, w ≠ (ends e).1 → EqOn (Φ w) id (Ω e)) ∧
      (∀ w e, Φ w '' Ω e = Ω e) ∧
      ∀ w, EqOn (Φ w) id (⋃ e : Section34EdgeIndex 𝒦 𝒦', ⋃ (_ : (ends e).1 = w), Ω e)ᶜ := by
  classical
  have hfinite (w : Section34VertexIndex 𝒦 𝒦') :
      {e : Section34EdgeIndex 𝒦 𝒦' | (ends e).1 = w}.Finite := by
    have hi : {e : Section34EdgeIndex 𝒦 𝒦' |
        w = (ends e).1 ∨ w = (ends e).2}.Finite :=
      Set.finite_coe_iff.mp (section34_incident_edges_finite hends w)
    exact hi.subset fun _ he => Or.inl he.symm
  let s (w : Section34VertexIndex 𝒦 𝒦') := (hfinite w).toFinset
  have hmem (w : Section34VertexIndex 𝒦 𝒦') (e : Section34EdgeIndex 𝒦 𝒦') :
      e ∈ s w ↔ (ends e).1 = w := (hfinite w).mem_toFinset
  have hw (w : Section34VertexIndex 𝒦 𝒦') :=
    exists_isPL_homeomorph_of_finite_disjoint_support (s w) Ω φ hdis
      (fun e _ => hφ e) (fun e _ => hφinv e) (fun e _ => hfix e)
  choose Φ hΦ hΦinv heq hΦfix using hw
  refine ⟨Φ, hΦ, hΦinv, ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    apply dist_lt_of_disjoint_support (fun _ => hδ w) (heq w) (hΦfix w)
    intro e he y hy
    rw [← (hmem w e).mp he]
    exact hdist e y hy
  · intro e
    exact heq _ e ((hmem _ e).mpr rfl)
  · intro w e hwe
    exact homeomorph_eqOn_of_disjoint_support hdis (hΦfix w)
      (fun he => hwe ((hmem w e).mp he).symm)
  · intro w
    exact homeomorph_image_eq_of_disjoint_support hdis (fun e _ => hfix e) (heq w) (hΦfix w)
  · intro w
    simpa only [hmem] using hΦfix w

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexSupportedMoves.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingIntersectionConfinement.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem exists_isOpen_of_mem_nhdsWithin
    {X : Type*} [TopologicalSpace X] {C A W : Set X}
    (hW : ∀ x ∈ C, W ∈ 𝓝[A] x) :
    ∃ V : Set X, IsOpen V ∧ C ⊆ V ∧ V ∩ A ⊆ W := by
  choose V hV hCV hVW using fun x : C => mem_nhdsWithin.mp (hW x x.2)
  refine ⟨⋃ x : C, V x, isOpen_iUnion hV, ?_, ?_⟩
  · exact fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hCV ⟨x, hx⟩⟩
  · rintro x ⟨hxV, hxA⟩
    obtain ⟨y, hy⟩ := mem_iUnion.mp hxV
    exact hVW y ⟨hy, hxA⟩

theorem exists_intersection_confinement_of_compact
    {X : Type*} [MetricSpace X] {A B Wa Wb : Set X}
    (hA : IsCompact A) (hB : IsCompact B)
    (hWa : ∀ x ∈ A ∩ B, Wa ∈ 𝓝[A] x)
    (hWb : ∀ x ∈ A ∩ B, Wb ∈ 𝓝[B] x) :
    ∃ (Va Vb : Set X) (δ : ℝ), IsOpen Va ∧ IsOpen Vb ∧ A ∩ B ⊆ Va ∩ Vb ∧
      Va ∩ A ⊆ Wa ∧ Vb ∩ B ⊆ Wb ∧ 0 < δ ∧
      ∀ f : X → X, (∀ x ∈ A, dist (f x) x < δ) →
        f '' A ∩ B ⊆ f '' (Va ∩ A) ∩ Vb := by
  obtain ⟨Va, hVa, htraceVa, hVaWa⟩ := exists_isOpen_of_mem_nhdsWithin hWa
  obtain ⟨Vb, hVb, htraceVb, hVbWb⟩ := exists_isOpen_of_mem_nhdsWithin hWb
  have ha : Disjoint (A \ Va) B := Set.disjoint_left.mpr fun x hxA hxB =>
    hxA.2 (htraceVa ⟨hxA.1, hxB⟩)
  have hb : Disjoint A (B \ Vb) := Set.disjoint_left.mpr fun x hxA hxB =>
    hxB.2 (htraceVb ⟨hxA, hxB.1⟩)
  obtain ⟨a, haPos, haSep⟩ := ha.exists_cthickenings (hA.diff hVa) hB.isClosed
  obtain ⟨b, hbPos, hbSep⟩ := hb.exists_cthickenings hA (hB.diff hVb).isClosed
  refine ⟨Va, Vb, min a b, hVa, hVb, subset_inter htraceVa htraceVb, hVaWa, hVbWb,
    lt_min haPos hbPos, ?_⟩
  intro f hf y hy
  obtain ⟨x, hxA, rfl⟩ := hy.1
  have hfxa : dist (f x) x ≤ a := (hf x hxA).le.trans (min_le_left _ _)
  have hfxb : dist (f x) x ≤ b := (hf x hxA).le.trans (min_le_right _ _)
  have hxVa : x ∈ Va := by
    by_contra hxVa
    exact Set.disjoint_left.mp haSep
      (mem_cthickening_of_dist_le (f x) x a (A \ Va) ⟨hxA, hxVa⟩ hfxa)
      (self_subset_cthickening B hy.2)
  refine ⟨⟨x, ⟨hxVa, hxA⟩, rfl⟩, ?_⟩
  by_contra hfxVb
  exact Set.disjoint_left.mp hbSep
    (mem_cthickening_of_dist_le (f x) x b A hxA hfxb)
    (self_subset_cthickening (B \ Vb) ⟨hy.2, hfxVb⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingIntersectionConfinement.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingSurfacePatches.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem image_mem_nhdsWithin_of_piece
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] {S : Set X}
    (T : PLPieceIn E n X S) {x : E} (hx : x ∈ T.complex.space) {A : Set E}
    (hA : A ∈ 𝓝[T.complex.space] x) : T.map '' A ∈ 𝓝[S] T.map x := by
  have : Finite T.complex.faces := T.finite_faces.to_subtype
  obtain ⟨O, hO, hxO, hOA⟩ := mem_nhdsWithin.mp hA
  have hclosed := (((isPolyhedron_space T.complex).isCompact.diff hO).image_of_continuousOn
    (T.continuousOn.mono sdiff_subset)).isClosed
  have hxnot : T.map x ∉ T.map '' (T.complex.space \ O) := by
    rintro ⟨y, ⟨hy, hyO⟩, hxy⟩
    exact hyO ((T.bijOn.injOn hy hx hxy).symm ▸ hxO)
  refine mem_nhdsWithin.mpr ⟨_, hclosed.isOpen_compl, hxnot, ?_⟩
  rintro y ⟨hy, hyS⟩
  obtain ⟨z, hz, rfl⟩ := T.bijOn.surjOn hyS
  have hzO : z ∈ O := by
    by_contra hzO
    exact hy ⟨z, ⟨hz, hzO⟩, rfl⟩
  exact mem_image_of_mem _ (hOA ⟨hzO, hz⟩)

theorem IsPolyhedralManifoldWithBoundary.exists_patch
    {n m : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] {S C O : Set X}
    (hS : IsPolyhedralManifoldWithBoundary (n := n) (m + 1) S)
    (hC : IsCompact C) (hCS : C ⊆ S) (hO : IsOpen O) (hCO : C ⊆ O) :
    ∃ W : Set X, IsPolyhedralManifoldWithBoundary (n := n) (m + 1) W ∧
      W ⊆ S ∩ O ∧ C ⊆ W ∧ ∀ x ∈ C, W ∈ 𝓝[S] x := by
  classical
  obtain ⟨P, hP⟩ := hS
  let T := P.piece
  have : Finite T.complex.faces := T.finite_faces.to_subtype
  have hcompact := (isPolyhedron_space T.complex).isCompact
  obtain ⟨V, hV, hpre⟩ := continuousOn_iff'.mp T.continuousOn O hO
  have hpreC : IsCompact (T.complex.space ∩ T.map ⁻¹' C) :=
    hcompact.of_isClosed_subset
      (T.continuousOn.preimage_isClosed_of_isClosed hcompact.isClosed hC.isClosed)
      inter_subset_left
  have hCV : T.complex.space ∩ T.map ⁻¹' C ⊆ V := by
    intro z hz
    have hzO : z ∈ T.map ⁻¹' O ∩ T.complex.space := ⟨hCO hz.2, hz.1⟩
    rw [hpre] at hzO
    exact hzO.1
  obtain ⟨K, L, hK, hKfin, hLK, hL, hLV, hnhds⟩ :=
    hP.exists_isSubdivision_neighborhood hpreC inter_subset_left hV hCV
  let Q := (T.subdivide K hK hKfin).restrict L hLK
  have hLS : L.space ⊆ T.complex.space := by
    rw [← hK.space_eq]
    exact space_mono_of_faces_subset hLK
  have hWnhds : ∀ x ∈ C, T.map '' L.space ∈ 𝓝[S] x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := T.bijOn.surjOn (hCS hx)
    exact image_mem_nhdsWithin_of_piece T hy (hnhds y ⟨hy, hx⟩)
  refine ⟨T.map '' L.space, isPolyhedralManifoldWithBoundary_of_pieceIn Q hL, ?_,
    fun x hx => mem_of_mem_nhdsWithin (hCS hx) (hWnhds x hx), hWnhds⟩
  rintro y ⟨x, hx, rfl⟩
  refine ⟨T.bijOn.mapsTo (hLS hx), ?_⟩
  have hxV : x ∈ V ∩ T.complex.space := ⟨hLV hx, hLS hx⟩
  rw [← hpre] at hxV
  exact hxV.1

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingSurfacePatches.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SupportedSurfaceGeneralPosition.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPolyhedralManifoldWithBoundary.exists_chart_complex
    {n m : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] {S : Set X}
    (hS : IsPolyhedralManifoldWithBoundary (n := n) m S)
    (c : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))
    (hc : c ∈ (plGroupoid n).maximalAtlas X)
    (hSc : S ⊆ c.source) :
    ∃ K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)),
      K.faces.Finite ∧ K.space = c '' S ∧
      IsCombinatorialManifoldWithBoundary m K := by
  classical
  obtain ⟨T, hT⟩ := hS
  have : Finite T.piece.complex.faces := T.piece.finite_faces.to_subtype
  have hid : IsPiecewiseAffineOn (id : EuclideanSpace ℝ (Fin T.ambientDim) → _)
      T.piece.complex.space :=
    (isPiecewiseAffineOn_id isOpen_univ).mono_of_isPolyhedron T.piece.isPolyhedron_space
      (subset_univ _)
  have hmap : IsPLOn T.ambientDim n T.piece.map T.piece.complex.space := by
    simpa only [Function.comp_id] using T.piece.isPLOn_comp hid (mapsTo_id _)
  obtain ⟨K, hKfin, hKspace, hKpl, -⟩ :=
    hmap.exists_isPLHomeomorphOn_chart_image T.piece.isPolyhedron_space T.piece.bijOn.injOn
      c hc (fun x hx => hSc (T.piece.bijOn.mapsTo hx))
  have : Finite K.faces := hKfin.to_subtype
  refine ⟨K, hKfin, ?_, hT.of_isPLHomeomorphOn hKpl⟩
  rw [hKspace, image_comp, T.piece.bijOn.image_eq]

theorem eventually_mem_chart_image_iff_of_eventually
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A B : Set X} {x : X}
    (c : OpenPartialHomeomorph X Y) (hx : x ∈ c.source)
    (hAB : ∀ᶠ y in 𝓝 x, y ∈ A ↔ y ∈ B) :
    ∀ᶠ z in 𝓝 (c x), z ∈ c '' (A ∩ c.source) ↔ z ∈ c '' (B ∩ c.source) := by
  have hback : Filter.Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    have hcont := (c.continuousAt_symm (c.map_source hx)).tendsto
    rwa [c.left_inv hx] at hcont
  filter_upwards [hback.eventually hAB, c.open_target.mem_nhds (c.map_source hx)] with z hz hzT
  have hmem (S : Set X) : z ∈ c '' (S ∩ c.source) ↔ c.symm z ∈ S := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [c.left_inv hy.2]
      exact hy.1
    · intro hy
      exact ⟨c.symm z, ⟨hy, c.map_target hzT⟩, c.right_inv hzT⟩
  exact (hmem A).trans (hz.trans (hmem B).symm)

theorem exists_small_isPL_homeomorph_surface_crossing_in_chart
    {X : Type*} [MetricSpace X] [ChartedSpace E3 X]
    {A B Ω : Set X} (hA : IsPolyhedralManifoldWithBoundary (n := 3) 2 A)
    (hB : IsPolyhedralManifoldWithBoundary (n := 3) 2 B)
    (c : OpenPartialHomeomorph X E3) (hc : c ∈ (plGroupoid 3).maximalAtlas X)
    (hΩ : IsOpen Ω) (htrace : A ∩ B ⊆ Ω ∩ c.source) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : X ≃ₜ X, IsPL 3 3 φ ∧ IsPL 3 3 φ.symm ∧
      (∀ x, dist (φ x) x < ε) ∧ EqOn φ id Ωᶜ ∧ MapsTo φ c.source c.source ∧
      φ '' A ∩ B ⊆ Ω ∩ c.source ∧
      ∀ y ∈ φ '' A ∩ B,
        HasPLCrossingAt (c '' ((φ '' A) ∩ c.source)) (c '' (B ∩ c.source)) (c y) := by
  classical
  have hcompact : IsCompact (A ∩ B) := hA.isCompact.inter_right hB.isCompact.isClosed
  obtain ⟨Wa, hWa, hWaSub, -, hWaN⟩ :=
    hA.exists_patch hcompact inter_subset_left (hΩ.inter c.open_source) htrace
  obtain ⟨Wb, hWb, hWbSub, -, hWbN⟩ :=
    hB.exists_patch hcompact inter_subset_right (hΩ.inter c.open_source) htrace
  obtain ⟨Va, Vb, δ, hVa, hVb, -, hVaWa, hVbWb, hδ, hconfine⟩ :=
    exists_intersection_confinement_of_compact hA.isCompact hB.isCompact hWaN hWbN
  have hWaC : Wa ⊆ c.source := fun x hx => (hWaSub hx).2.2
  have hWbC : Wb ⊆ c.source := fun x hx => (hWbSub hx).2.2
  obtain ⟨K, hKfin, hKspace, hK⟩ := hWa.exists_chart_complex c hc hWaC
  obtain ⟨L, hLfin, hLspace, hL⟩ := hWb.exists_chart_complex c hc hWbC
  have : Finite K.faces := hKfin.to_subtype
  have : Finite L.faces := hLfin.to_subtype
  have hKU : K.space ⊆ c '' (c.source ∩ Ω) := by
    rw [hKspace]
    exact image_mono fun x hx => ⟨hWaC hx, (hWaSub hx).2.1⟩
  obtain ⟨φ, hφ, hφsymm, hclose, hfix, -, hmap, -, -, hcross⟩ :=
    exists_small_isPL_homeomorph_generalPosition_off_polyhedron_in_chart c hc K L hK hL
      IsPolyhedron.empty hΩ hKU (empty_subset _) (lt_min hε hδ)
  have hconf : φ '' A ∩ B ⊆ φ '' (Va ∩ A) ∩ Vb :=
    hconfine φ fun x _ => (hclose x).trans_le (min_le_right _ _)
  have hnew : φ '' A ∩ B ⊆ Ω ∩ c.source := by
    intro y hy
    exact (hWbSub (hVbWb ⟨(hconf hy).2, hy.2⟩)).2
  have hWaImage : φ '' Wa ⊆ c.source := image_subset_iff.mpr fun x hx => hmap (hWaC hx)
  have hcoord : (c ∘ φ ∘ c.symm) '' K.space = c '' (φ '' Wa) := by
    rw [hKspace, image_image, image_image]
    apply image_congr
    intro x hx
    simp only [Function.comp_apply, c.left_inv (hWaC hx)]
  have hpatchCross : ∀ y ∈ φ '' A ∩ B,
      HasPLCrossingAt (c '' ((φ '' Wa) ∩ c.source)) (c '' (Wb ∩ c.source)) (c y) := by
    intro y hy
    have hyWa : y ∈ φ '' Wa := (image_mono hVaWa) (hconf hy).1
    have hyWb : y ∈ Wb := hVbWb ⟨(hconf hy).2, hy.2⟩
    have hcross' := hcross (c y)
    rw [hcoord, hLspace] at hcross'
    simpa only [inter_eq_left.mpr hWaImage, inter_eq_left.mpr hWbC] using
      hcross' ⟨mem_image_of_mem c hyWa, mem_image_of_mem c hyWb⟩ (notMem_empty _)
  refine ⟨φ, hφ, hφsymm, fun x => (hclose x).trans_le (min_le_left _ _), hfix, hmap,
    hnew, ?_⟩
  intro y hy
  have hyVa : y ∈ φ '' Va := image_mono inter_subset_left (hconf hy).1
  have ha : ∀ᶠ z in 𝓝 y, z ∈ φ '' Wa ↔ z ∈ φ '' A := by
    filter_upwards [(φ.isOpenMap Va hVa).mem_nhds hyVa] with z hz
    constructor
    · intro hzWa
      exact (image_mono (fun x hx => (hWaSub hx).1)) hzWa
    · rintro ⟨x, hxA, rfl⟩
      obtain ⟨w, hw, heq⟩ := hz
      have hxVa : x ∈ Va := φ.injective heq ▸ hw
      exact mem_image_of_mem φ (hVaWa ⟨hxVa, hxA⟩)
  have hb : ∀ᶠ z in 𝓝 y, z ∈ Wb ↔ z ∈ B := by
    filter_upwards [hVb.mem_nhds (hconf hy).2] with z hz
    exact ⟨fun hzW => (hWbSub hzW).1, fun hzB => hVbWb ⟨hz, hzB⟩⟩
  exact (hpatchCross y hy).congr
    (eventually_mem_chart_image_iff_of_eventually c (hnew hy).2 ha)
    (eventually_mem_chart_image_iff_of_eventually c (hnew hy).2 hb)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SupportedSurfaceGeneralPosition.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34RelativeVertexCrossings.lean ======
section


open Set Topology Function

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem mapsTo_of_fixed_complement {X : Type*} [TopologicalSpace X]
    (f : X ≃ₜ X) {S : Set X} (hf : EqOn f id Sᶜ) : MapsTo f S S := by
  intro x hx
  by_contra hnot
  have heq : f x = x := f.injective (hf hnot)
  exact hnot (heq.symm ▸ hx)

private theorem image_eq_of_fixed_complement {X : Type*} [TopologicalSpace X]
    (f : X ≃ₜ X) {S : Set X} (hf : EqOn f id Sᶜ) : f '' S = S := by
  apply Subset.antisymm (image_subset_iff.mpr (mapsTo_of_fixed_complement f hf))
  intro y hy
  refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
  by_contra hnot
  have heq : y = f.symm y := (f.apply_symm_apply y).symm.trans (hf hnot)
  exact hnot (heq ▸ hy)

private theorem image_mem_iff_of_eqOn {X : Type*} [TopologicalSpace X]
    {f g : X ≃ₜ X} {S A : Set X} {y : X} (hy : y ∈ S)
    (hf : f '' S = S) (hg : g '' S = S) (heq : EqOn f g S) :
    y ∈ f '' A ↔ y ∈ g '' A := by
  have hback (k : X ≃ₜ X) (hk : k '' S = S) {x : X} (hx : k x = y) : x ∈ S := by
    obtain ⟨z, hz, hzy⟩ := hk.symm.subset hy
    exact k.injective (hzy.trans hx.symm) ▸ hz
  constructor
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, hx, (heq (hback f hf hxy)).symm.trans hxy⟩
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, hx, (heq (hback g hg hxy)).trans hxy⟩

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [HasGroupoid M₁ (plGroupoid 3)]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  [HasGroupoid M₂ (plGroupoid 3)]
  {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {h : M₁ → M₂} {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {ε κ : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {G₀ : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}
  {c : Section34VertexIndex 𝒦 𝒦' → OpenPartialHomeomorph M₂ (EuclideanSpace ℝ (Fin 3))}

theorem exists_section34_relative_vertex_crossings
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends
      Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hG₀ : ∀ w, IsPLHomeomorphInto 3 (G₀ w) (Cc w))
    (hclose : ∀ w, ∀ x ∈ Cc w, dist (G₀ w x) (h x) < ε w)
    (hc : ∀ w, c w ∈ (plGroupoid 3).maximalAtlas M₂)
    (hchart : ∀ w, G₀ w '' Cc w ⊆ (c w).source) (hκ : ∀ w, 0 < κ w) :
    ∃ G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂,
      (∀ w, IsPLHomeomorphInto 3 (G w) (Cc w)) ∧
      (∀ w x, dist (G w x) (G₀ w x) < κ w) ∧
      (∀ w, G w '' Cc w ⊆ (c w).source) ∧
      ∀ e, ∀ y ∈ (G (ends e).1 '' CpBd (ends e).1) ∩
          (G (ends e).2 '' CpBd (ends e).2),
        HasPLCrossingAt
          (c (ends e).1 '' ((G (ends e).1 '' CpBd (ends e).1) ∩ (c (ends e).1).source))
          (c (ends e).1 '' ((G (ends e).2 '' CpBd (ends e).2) ∩ (c (ends e).1).source))
          (c (ends e).1 y) := by
  classical
  obtain ⟨-, hCc, hsub, -, hCp, -, -, -, hends, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdis⟩ := hprep
  let V := section34CellThickening h Cp ε
  let Ω (e : Section34EdgeIndex 𝒦 𝒦') :=
    (V (ends e).1 ∩ V (ends e).2) ∩ (c (ends e).1).source
  let A (w : Section34VertexIndex 𝒦 𝒦') := G₀ w '' CpBd w
  have hA (w : Section34VertexIndex 𝒦 𝒦') :
      IsPolyhedralManifoldWithBoundary (n := 3) 2 (A w) := by
    have hb := (hCp w).image ((hG₀ w).mono_of_isPLCellOn (hCp w) (hsub w).2.1)
    exact hb.isPolyhedralSphere_boundary.isPolyhedralManifold.isPolyhedralManifoldWithBoundary
  have hAV (w : Section34VertexIndex 𝒦 𝒦') : A w ⊆ V w := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_iUnion₂.mpr ⟨x, (hCp w).boundary_subset hx,
      hclose w x ((hsub w).2.1 ((hCp w).boundary_subset hx))⟩
  have hAC (w : Section34VertexIndex 𝒦 𝒦') : A w ⊆ (c w).source :=
    (image_mono ((hCp w).boundary_subset.trans (hsub w).2.1)).trans (hchart w)
  have hVopen (w : Section34VertexIndex 𝒦 𝒦') : IsOpen (V w) :=
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hΩopen (e : Section34EdgeIndex 𝒦 𝒦') : IsOpen (Ω e) :=
    ((hVopen _).inter (hVopen _)).inter (c _).open_source
  have hΩdis : Pairwise (Disjoint on Ω) :=
    fun e d hed => (hdis e d hed).mono inter_subset_left inter_subset_left
  have hmove (e : Section34EdgeIndex 𝒦 𝒦') :=
    exists_small_isPL_homeomorph_surface_crossing_in_chart (hA (ends e).1) (hA (ends e).2)
      (c (ends e).1) (hc _) (hΩopen e)
      (fun y hy => ⟨⟨⟨hAV _ hy.1, hAV _ hy.2⟩, hAC _ hy.1⟩, hAC _ hy.1⟩)
      (hκ (ends e).1)
  choose φ hφ hφinv hφclose hφfix hφchart hφtrace hφcross using hmove
  obtain ⟨Φ, hΦ, -, hΦclose, hΦeq, hΦid, hΦimage, hΦfix⟩ :=
    exists_section34_vertex_supported_moves (fun e => (hends e).2.1) hΩdis hκ hφ hφinv
      hφfix (fun e y _ => hφclose e y)
  let G (w : Section34VertexIndex 𝒦 𝒦') := Φ w ∘ G₀ w
  have hGimage (w : Section34VertexIndex 𝒦 𝒦') : G w '' CpBd w = Φ w '' A w :=
    image_comp _ _ _
  have hΦV (w : Section34VertexIndex 𝒦 𝒦') : MapsTo (Φ w) (V w) (V w) := by
    apply mapsTo_of_fixed_complement
    intro x hx
    apply hΦfix w
    intro hs
    obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hs
    apply hx
    simpa only [← he] using hxe.1.1
  have hΦC (w : Section34VertexIndex 𝒦 𝒦') :
      MapsTo (Φ w) (c w).source (c w).source := by
    apply mapsTo_of_fixed_complement
    intro x hx
    apply hΦfix w
    intro hs
    obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hs
    apply hx
    simpa only [← he] using hxe.2
  have hGC (w : Section34VertexIndex 𝒦 𝒦') : G w '' Cc w ⊆ (c w).source := by
    rintro _ ⟨x, hx, rfl⟩
    exact hΦC w (hchart w (mem_image_of_mem _ hx))
  refine ⟨G, ?_, fun w x => hΦclose w (G₀ w x), hGC, ?_⟩
  · intro w
    exact ((hΦ w).comp_isPLOn (hG₀ w).isPLOn).isPLHomeomorphInto (hCc w).isCompact
      (fun x hx y hy hxy => (hG₀ w).injOn hx hy ((Φ w).injective hxy))
  · intro e y hy
    have hyΩ : y ∈ Ω e := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · obtain ⟨x, hx, hxy⟩ := hy.1
        rw [← hxy]
        exact hΦV _ (hAV _ ⟨x, hx, rfl⟩)
      · obtain ⟨x, hx, hxy⟩ := hy.2
        rw [← hxy]
        exact hΦV _ (hAV _ ⟨x, hx, rfl⟩)
      · exact hGC _ (image_mono ((hCp _).boundary_subset.trans (hsub _).2.1) hy.1)
    have hφΩ : φ e '' Ω e = Ω e := image_eq_of_fixed_complement _ (hφfix e)
    have ha (z : M₂) (hz : z ∈ Ω e) :
        z ∈ φ e '' A (ends e).1 ↔ z ∈ G (ends e).1 '' CpBd (ends e).1 := by
      rw [hGimage]
      exact (image_mem_iff_of_eqOn hz (hΦimage _ e) hφΩ (hΦeq e)).symm
    have hb (z : M₂) (hz : z ∈ Ω e) :
        z ∈ A (ends e).2 ↔ z ∈ G (ends e).2 '' CpBd (ends e).2 := by
      rw [hGimage]
      have hi := hΦid (ends e).2 e (hends e).1.symm
      have hh := image_mem_iff_of_eqOn (g := Homeomorph.refl M₂) (A := A (ends e).2)
        hz (hΦimage _ e) (by simp) hi
      simpa using hh.symm
    have hycross : y ∈ φ e '' A (ends e).1 ∩ A (ends e).2 :=
      ⟨(ha y hyΩ).mpr hy.1, (hb y hyΩ).mpr hy.2⟩
    apply (hφcross e y hycross).congr
    · apply eventually_mem_chart_image_iff_of_eventually (c (ends e).1) hyΩ.2
      filter_upwards [(hΩopen e).mem_nhds hyΩ] with z hz
      exact ha z hz
    · apply eventually_mem_chart_image_iff_of_eventually (c (ends e).1) hyΩ.2
      filter_upwards [(hΩopen e).mem_nhds hyΩ] with z hz
      exact hb z hz

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34RelativeVertexCrossings.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingPackage.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section Leaves

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U W : Set M₁} {h : M₁ → M₂}
  {η ψ : M₁ → ℝ} {H : Finset Ea → Set M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ct : Section34SimplexIndex 𝒦 3 → OpenPartialHomeomorph M₂ (EuclideanSpace ℝ (Fin 3))}
  {Sd : Section34SimplexIndex 𝒦 3 → Set (EuclideanSpace ℝ (Fin 3))}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem exists_section34PiercingPackage [T2Space M₁] [SecondCountableTopology M₁]
    [SecondCountableTopology M₂] [HasGroupoid M₁ (plGroupoid 3)] [HasGroupoid M₂ (plGroupoid 3)]
    (h341 : Moise341) (hU : IsOpen U) (hh : Topology.IsEmbedding (U.domRestrict h))
    (hframe : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hN : IsLocallyFiniteRegularNeighborhoodOf (n := 3) (section34CutNeighborhood src)
      (graphSkeletonSpace 𝒦) U)
    (hQsub : ∀ w, Q w ⊆ h '' U)
    (hQlfU : LocallyFinite fun w => {y : h '' U | (y : M₂) ∈ Q w})
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε) :
    ∃ (Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂) (cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ)
      (Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂)
      (G' : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂),
      Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁
          Sp Tp cnt Pg G' ∧
        ∀ w, ∀ x ∈ Cc w, dist (G' w x) (h x) < ε w := by
  let _ := (inferInstance : SecondCountableTopology M₁)
  let _ := (inferInstance : SecondCountableTopology M₂)
  let _ := (inferInstance : FiniteDimensional ℝ Ea)
  let _ := hU
  let _ := hN
  let _ := hQsub
  obtain ⟨δs, hδs, hδsε, hsides⟩ := exists_auxiliary_scales_preserving_piercing_sides hh hprep
  obtain ⟨c, δc, hc, hδc, -, hcharts⟩ :=
    exists_section34_vertex_chart_stability_scales hh hprep
  obtain ⟨δr, hδr, -, hright⟩ :=
    exists_section34_second_trace_interior_stability_scales hh hprep
  let δ (w : Section34VertexIndex 𝒦 𝒦') := min (δs w) (min (δc w) (δr w))
  have hδ (w : Section34VertexIndex 𝒦 𝒦') : 0 < δ w :=
    lt_min (hδs w) (lt_min (hδc w) (hδr w))
  have hδε (w : Section34VertexIndex 𝒦 𝒦') : δ w < ε w :=
    (min_le_left _ _).trans_lt (hδsε w)
  obtain ⟨-, hcc, hsubs, hchart, -⟩ := id hprep
  obtain ⟨G₀, hG₀, hG₀dist⟩ := h341.exists_chart_local_cell_approximations hh Cc CcBd hcc
    (fun w => (hsubs w).2.2) hchart (fun w => δ w / 3)
    (fun w => div_pos (hδ w) (by norm_num))
  let A (F : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂) (e : Section34EdgeIndex 𝒦 𝒦') :=
    F (ends e).1 '' Aa e
  let B (F : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂) (e : Section34EdgeIndex 𝒦 𝒦') :=
    F (ends e).2 '' Bb e
  have hG₀δ : ∀ w, ∀ x ∈ Cc w, dist (G₀ w x) (h x) < δ w := by
    intro w x hx
    linarith [hG₀dist w x hx, hδ w]
  have hG₀chart := hcharts G₀ (fun w x hx =>
    (hG₀δ w x hx).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨G, hG, hGG₀, -, hboundaryCross⟩ := exists_section34_relative_vertex_crossings hprep
    hG₀ (fun w x hx => (hG₀δ w x hx).trans (hδε w)) hc hG₀chart
    (fun w => div_pos (hδ w) (show (0 : ℝ) < 3 by norm_num))
  have hGδ : ∀ w, ∀ x ∈ Cc w, dist (G w x) (h x) < δ w := by
    intro w x hx
    have ht := dist_triangle (G w x) (G₀ w x) (h x)
    linarith [hGG₀ w x, hG₀dist w x hx, hδ w]
  have hGdist : ∀ w, ∀ x ∈ Cc w, dist (G w x) (h x) < ε w :=
    fun w x hx => (hGδ w x hx).trans (hδε w)
  obtain ⟨htraceInside, hAb₀Inside, hBbInside, hcomponentInside, hcomponentOutside⟩ :=
    hsides G hG (fun w x hx => (hGδ w x hx).trans_le (min_le_left _ _))
  have hGchart := hcharts G (fun w x hx =>
    (hGδ w x hx).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have htraceRight := hright G hG (fun w x hx =>
    (hGδ w x hx).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have htraceCharts := section34_piercing_annular_crossings hprep hG htraceInside htraceRight
    (fun e => c (ends e).1) (fun e y hy _ => hboundaryCross e y hy)
  obtain ⟨-, -, -, -, hcp, -, -, -, -, -, -, -, -, -, haa, hbb, -⟩ := id hprep
  have hAaCc (e : Section34EdgeIndex 𝒦 𝒦') : Aa e ⊆ Cc (ends e).1 := by
    rw [(haa e).1]
    exact inter_subset_left.trans ((hcp _).boundary_subset.trans (hsubs _).2.1)
  have hGp : ∀ w, IsPLHomeomorphInto 3 (G w) (Cp w) := fun w =>
    (hG w).mono_of_isPLCellOn (hcp w) (hsubs w).2.1
  have hne := section34_piercing_trace_nonempty hprep hGp hGdist hAb₀Inside
  have hfamily (e : Section34EdgeIndex 𝒦 𝒦') :
      ∃ (cnt : ℕ) (Pg : ℕ → Set M₂), 0 < cnt ∧ A G e ∩ B G e = ⋃ i < cnt, Pg i ∧
        (∀ i < cnt, IsPolyhedralSphere (n := 3) 1 (Pg i) ∧ Pg i ⊆ A G e ∩ B G e) ∧
        (∀ i < cnt, ∀ j < cnt, i ≠ j → Disjoint (Pg i) (Pg j)) ∧
        ∀ y ∈ A G e ∩ B G e, ∃ c ∈ (plGroupoid 3).maximalAtlas M₂, y ∈ c.source ∧
          HasPLCrossingAt (c '' (A G e ∩ c.source)) (c '' (B G e ∩ c.source)) (c y) := by
    have hcross := fun x hx => (htraceCharts e x hx).1
    have hline := fun x hx => (htraceCharts e x hx).2
    have hsource : A G e ∩ B G e ⊆ (c (ends e).1).source :=
      inter_subset_left.trans ((image_mono (hAaCc e)).trans (hGchart _))
    have hAc : IsCompact (A G e) := (haa e).2.isCompact.image_of_continuousOn
      ((hG _).continuousOn.mono (hAaCc e))
    have hBc : IsCompact (B G e) := (hbb e).2.isCompact.image_of_continuousOn
      ((hG _).continuousOn.mono ((hbb e).1.trans
        ((hcp _).boundary_subset.trans (hsubs _).2.1)))
    have hpoly := isPolyhedron_chart_inter_of_isCompact_of_hasPLCrossingAt
      (c (ends e).1) (hAc.inter hBc) hsource hcross
    exact exists_positive_finite_piercing_circle_family (c (ends e).1) (hc _) hsource
      hpoly hcross hline (hne e)
  choose cnt Pg hcnt hcover hcircles hdisj hcross using hfamily
  let Sp (e : Section34EdgeIndex 𝒦 𝒦') := G (ends e).1 '' Sn e
  let Tp (e : Section34EdgeIndex 𝒦 𝒦') := G (ends e).1 '' Tn e
  refine ⟨Sp, Tp, cnt, Pg, G, ?_, hGdist⟩
  exact piercing_conditions_of_crossings_and_margins hframe hQlfU hprep hG hGdist
    (fun _ => ⟨rfl, rfl⟩) htraceInside hAb₀Inside hBbInside hcomponentInside hcomponentOutside
    (fun e => ⟨hcnt e, hcover e⟩) hcircles hdisj hcross

end Leaves

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingPackage.lean ======
