-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCircleCharts.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCircleCells.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCircleLinks.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCircleSheets.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34InteriorSurfaceCaps.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCircleMarkedCellParameters.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCircleMarkedCellHits.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34CrossingSideConnectivity
import Submission.DG.Topology.PiecewiseLinear.CrossHalfPlaneCharts
import Submission.DG.Topology.PiecewiseLinear.DerivedCellCover
import Submission.DG.Topology.PiecewiseLinear.DerivedCrossingArcs
import Submission.DG.Topology.PiecewiseLinear.DerivedSurfaceCap
import Submission.DG.Topology.PiecewiseLinear.SphericalDiskComplement
import Submission.DG.Topology.PiecewiseLinear.IntervalHomeomorph

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCircleCharts.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem HasPLCrossingAt.exists_full_plane_coordinate_chart {A B : Set E} {x : E}
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B]
    (hcross : HasPLCrossingAt A B x) (hxA : x ∈ A) (hxB : x ∈ B) :
    ∃ (U : Set E) (φ : E → ℝ × ℝ × ℝ) (ρ : ℝ),
      IsOpen U ∧ x ∈ U ∧ 0 < ρ ∧ IsPLHomeomorphOn φ U (Metric.ball 0 ρ) ∧ φ x = 0 ∧
        ∀ y ∈ U, (y ∈ A ↔ (φ y).2.2 = 0) ∧ (y ∈ B ↔ (φ y).2.1 = 0) := by
  obtain ⟨U, φ, ρ, α, β, hU, hxU, hρ, hφ, hφx, hα, hβ, hloc⟩ :=
    hcross.exists_coordinateChart
  have hα0 : α = 0 := by
    rcases hα with h | h
    · exact h
    · exact (false_of_ballChart_of_halfPlane hU hxU hφ hφx h
        (fun y hy hyA => (hloc y hy).1.mp hyA)
        (fun _ hN => exists_ball_chart_of_mem_nhdsWithin_surface hxA
          self_mem_nhdsWithin hN)).elim
  let L : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ) :=
    (LinearEquiv.refl ℝ ℝ).prodCongr (LinearEquiv.prodComm ℝ ℝ ℝ)
  have hLn (z : ℝ × ℝ × ℝ) : ‖L z‖ = ‖z‖ := by
    simp [L, Prod.norm_def, max_comm]
  have hLB : L '' Metric.ball 0 ρ = Metric.ball 0 ρ := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa only [mem_ball_zero_iff, hLn] using hw
    · intro hz
      refine ⟨L.symm z, ?_, L.apply_symm_apply z⟩
      rw [mem_ball_zero_iff] at hz ⊢
      calc
        ‖L.symm z‖ = ‖L (L.symm z)‖ := (hLn _).symm
        _ = ‖z‖ := congrArg norm (L.apply_symm_apply z)
        _ < ρ := hz
  have hLφ : IsPLHomeomorphOn (L ∘ φ) U (Metric.ball 0 ρ) := by
    simpa only [hLB] using hφ.trans (isPLHomeomorphOn_linearEquiv L Metric.isOpen_ball)
  have hβ0 : β = 0 := by
    rcases hβ with h | h
    · exact h
    · let β' := β.comp L.symm.toLinearMap
      have hβ' : β' (1, 0, 0) ≠ 0 := by simpa [β', L] using h
      apply False.elim
      apply false_of_ballChart_of_halfPlane hU hxU hLφ
        (by simp only [Function.comp_apply, hφx, map_zero]) hβ'
      · intro y hy hyB
        simpa [β', L] using (hloc y hy).2.mp hyB
      · exact fun _ hN => exists_ball_chart_of_mem_nhdsWithin_surface hxB
          self_mem_nhdsWithin hN
  refine ⟨U, φ, ρ, hU, hxU, hρ, hφ, hφx, fun y hy => ?_⟩
  simpa only [hα0, hβ0, LinearMap.zero_apply, le_refl, and_true] using hloc y hy

theorem HasPLCrossingAt.exists_isolated_circle_chart {A B J N : Set E} {x : E}
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B]
    (hcross : HasPLCrossingAt A B x) (hxJ : x ∈ J) (hJ : J ⊆ A ∩ B)
    (hN : IsOpen N) (hxN : x ∈ N) (htrace : (A ∩ B) ∩ N ⊆ J) :
    ∃ (ψ : (ℝ × ℝ) × ℝ → E) (V : Set ((ℝ × ℝ) × ℝ)) (Ω : Set E),
      IsOpen V ∧ IsOpen Ω ∧ x ∈ Ω ∧ Ω ⊆ N ∧ IsPLHomeomorphOn ψ V Ω ∧
        (∀ p ∈ V, (ψ p ∈ A ↔ p.1.2 = 0) ∧ (ψ p ∈ B ↔ p.1.1 = 0)) ∧
        (∀ p ∈ V, ψ p ∈ A ∪ B ↔ p ∈ crossPlanes) ∧
        ∀ p ∈ V, ψ p ∈ J ↔ p.1 = 0 := by
  obtain ⟨U, φ, ρ, hU, hxU, -, hφ, -, hloc⟩ :=
    hcross.exists_full_plane_coordinate_chart (hJ hxJ).1 (hJ hxJ).2
  let L : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] ((ℝ × ℝ) × ℝ) :=
    LinearEquiv.prodComm ℝ ℝ (ℝ × ℝ)
  let χ : E → (ℝ × ℝ) × ℝ := L ∘ φ
  have hV : IsOpen (L '' Metric.ball (0 : ℝ × ℝ × ℝ) ρ) :=
    L.toContinuousLinearEquiv.toHomeomorph.isOpenMap _ Metric.isOpen_ball
  have hL : IsPLHomeomorphOn L (Metric.ball 0 ρ) (L '' Metric.ball 0 ρ) := by
    refine ⟨L.injective.injOn.bijOn_image,
      isPiecewiseAffineOn_of_affine L.toLinearMap.toAffineMap Metric.isOpen_ball, ?_⟩
    apply (isPiecewiseAffineOn_of_affine L.symm.toLinearMap.toAffineMap hV).congr
    rintro y ⟨z, hz, rfl⟩
    change Function.invFunOn (⇑L) (Metric.ball 0 ρ) (L z) = L.symm (L z)
    rw [L.injective.injOn.leftInvOn_invFunOn hz, L.symm_apply_apply]
  have hχ : IsPLHomeomorphOn χ U (L '' Metric.ball 0 ρ) := hφ.trans hL
  have hO := hU.inter hN
  have hχO := hχ.isOpen_image_of_isOpen hV hO inter_subset_left
  have hχ' := hχ.restrict_isOpen hO inter_subset_left hχO
  let ψ := Function.invFunOn χ (U ∩ N)
  have hread : ∀ p ∈ χ '' (U ∩ N),
      (ψ p ∈ A ↔ p.1.2 = 0) ∧ (ψ p ∈ B ↔ p.1.1 = 0) := by
    intro p hp
    have hy := hχ'.symm.bijOn.mapsTo hp
    have heq := hχ'.bijOn.invOn_invFunOn.2 hp
    have hh := hloc (ψ p) hy.1
    change χ (ψ p) = p at heq
    have h₁ := congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.2) heq
    have h₂ := congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.1) heq
    change (φ (ψ p)).2.2 = p.1.2 at h₁
    change (φ (ψ p)).2.1 = p.1.1 at h₂
    rwa [h₁, h₂] at hh
  refine ⟨ψ, χ '' (U ∩ N), U ∩ N, hχO, hO, ⟨hxU, hxN⟩,
    inter_subset_right, hχ'.symm, hread, ?_, ?_⟩
  · intro p hp
    change (ψ p ∈ A ∨ ψ p ∈ B) ↔ p.1.1 = 0 ∨ p.1.2 = 0
    rw [(hread p hp).1, (hread p hp).2, or_comm]
  · intro p hp
    have hy := hχ'.symm.bijOn.mapsTo hp
    rw [Prod.ext_iff]
    change (ψ p ∈ J) ↔ p.1.1 = 0 ∧ p.1.2 = 0
    rw [← (hread p hp).1, ← (hread p hp).2, and_comm]
    exact ⟨fun h => hJ h, fun h => htrace ⟨h, hy.2⟩⟩

theorem HasPLCrossingAt.exists_isolated_circle_disks {A B J N : Set E} {x : E}
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B]
    (hcross : HasPLCrossingAt A B x) (hxJ : x ∈ J) (hJ : J ⊆ A ∩ B)
    (hN : IsOpen N) (hxN : x ∈ N) (htrace : (A ∩ B) ∩ N ⊆ J) :
    ∃ (ψ : (ℝ × ℝ) × ℝ → E) (V : Set ((ℝ × ℝ) × ℝ)) (Ω W : Set E)
      (P : Fin 4 → Set E) (q : Fin 4 → (Fin 3 → ℝ) → E),
      IsOpen V ∧ IsOpen Ω ∧ IsOpen W ∧ x ∈ W ∧ W ⊆ Ω ∧ Ω ⊆ N ∧
      IsPLHomeomorphOn ψ V Ω ∧
      (∀ p ∈ V, (ψ p ∈ A ↔ p.1.2 = 0) ∧ (ψ p ∈ B ↔ p.1.1 = 0)) ∧
      (∀ p ∈ V, ψ p ∈ A ∪ B ↔ p ∈ crossPlanes) ∧
      (∀ p ∈ V, ψ p ∈ J ↔ p.1 = 0) ∧
      (∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (P i)) ∧
      (∀ i, P i ⊆ N ∩ (A ∪ B)) ∧
      (∀ y ∈ W, ∀ i, y ∈ P i ↔ Function.invFunOn ψ V y ∈ crossHalfPlane i) ∧
      ∀ y ∈ W, ∀ i, y ∈ q i '' stdSimplexBoundary 2 ↔ y ∈ J := by
  obtain ⟨ψ, V, Ω, hV, hΩ, hxΩ, hΩN, hψ, hAB, hF, hΓ⟩ :=
    hcross.exists_isolated_circle_chart hxJ hJ hN hxN htrace
  have hψ' : IsPLHomeomorphOn ψ V (N ∩ Ω) := by
    simpa only [inter_eq_right.mpr hΩN] using hψ
  obtain ⟨W, P, q, hW, hxW, hWΩ, hq, hP, hread, hbd⟩ :=
    hψ'.exists_crossHalfPlane_disks hV hΩ hF hΓ ⟨hxN, hxΩ⟩ hxJ
  exact ⟨ψ, V, Ω, W, P, q, hV, hΩ, hW, hxW, hWΩ, hΩN, hψ, hAB, hF, hΓ, hq, hP,
    fun y hy => hread y ⟨hΩN (hWΩ hy), hy⟩,
    fun y hy => hbd y ⟨hΩN (hWΩ hy), hy⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCircleCharts.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCircleCells.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_subdivision_isolated_crossing_circle_disks
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {A B J N : Set E}
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B]
    (hJ : IsPLSphere 1 J) (hJA : J ⊆ A ∩ B) (hJK : J ⊆ interior K.space)
    (hcross : ∀ x ∈ J, HasPLCrossingAt A B x)
    (hN : IsOpen N) (hJN : J ⊆ N) (htrace : (A ∩ B) ∩ N ⊆ J) :
    ∃ (t : Finset J) (R : Geometry.SimplicialComplex ℝ E)
      (ψ : t → (ℝ × ℝ) × ℝ → E) (V : t → Set ((ℝ × ℝ) × ℝ))
      (Ω W : t → Set E) (P : t → Fin 4 → Set E)
      (q : t → Fin 4 → (Fin 3 → ℝ) → E),
      IsSubdivision R K ∧ R.faces.Finite ∧
      (PiecewiseLinear.restrict R J).space = J ∧
      (∀ j, IsOpen (V j) ∧ IsOpen (Ω j) ∧ IsOpen (W j) ∧ W j ⊆ Ω j ∧
        Ω j ⊆ N ∩ interior K.space ∧
        IsPLHomeomorphOn (ψ j) (V j) (R.space ∩ Ω j) ∧
        (∀ p ∈ V j, (ψ j p ∈ A ↔ p.1.2 = 0) ∧ (ψ j p ∈ B ↔ p.1.1 = 0)) ∧
        (∀ p ∈ V j, ψ j p ∈ A ∪ B ↔ p ∈ crossPlanes) ∧
        (∀ p ∈ V j, ψ j p ∈ J ↔ p.1 = 0) ∧
        ∀ i, IsPLHomeomorphOn (q j i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (P j i) ∧
          P j i ⊆ K.space ∩ (A ∪ B) ∧
          (PiecewiseLinear.restrict R (P j i)).space = P j i ∧
          ∀ x ∈ R.space ∩ W j,
            (x ∈ P j i ↔ Function.invFunOn (ψ j) (V j) x ∈ crossHalfPlane i) ∧
            (x ∈ q j i '' stdSimplexBoundary 2 ↔ x ∈ J)) ∧
      ∀ s ∈ (PiecewiseLinear.restrict R J).faces,
        ∃ j, (⋃ v ∈ s, closedStar R v) ⊆ W j ∧
          (derivedNeighborhoodCell R s).space ⊆ W j := by
  choose ψ V Ω W P q hV hΩ hW hxW hWΩ hΩN hψ hAB hF hΓ hq hP hread hbd using
    (fun x : J => (hcross x x.2).exists_isolated_circle_disks x.2 hJA
      (hN.inter isOpen_interior) ⟨hJN x.2, hJK x.2⟩
      (fun _ h => htrace ⟨h.1, h.2.1⟩))
  have hcover : J ⊆ ⋃ x : J, W x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hJ.isPolyhedron.isCompact.elim_finite_subcover W hW hcover
  have hcoverE : ∀ x ∈ J, ∃ j : t, x ∈ W j.1 := by
    intro x hx
    obtain ⟨j, hjt, hxj⟩ := mem_iUnion₂.mp (ht hx)
    exact ⟨⟨j, hjt⟩, hxj⟩
  have hPpoly : ∀ j : t × Fin 4, IsPolyhedron (P j.1.1 j.2) := fun j =>
    (show IsPLBall 2 (P j.1.1 j.2) from ⟨q j.1.1 j.2, hq j.1.1 j.2⟩).isPolyhedron
  have hPK : ∀ j : t × Fin 4, P j.1.1 j.2 ⊆ K.space := by
    intro j x hx
    exact interior_subset (hP j.1.1 j.2 hx).1.2
  obtain ⟨R, hRK, hRfin, hJR, hPR, hcells⟩ :=
    exists_isSubdivision_derivedCells_subset_cover K hJ.isPolyhedron
      (hJK.trans interior_subset) (fun j : t × Fin 4 => P j.1.1 j.2) hPpoly hPK
      (fun j : t => W j.1) (fun j => hW j.1) hcoverE
  refine ⟨t, R, fun j => ψ j.1, fun j => V j.1, fun j => Ω j.1, fun j => W j.1,
    fun j => P j.1, fun j => q j.1, hRK, hRfin, hJR, ?_, hcells⟩
  intro j
  have hΩR : Ω j.1 ⊆ R.space := by
    rw [hRK.space_eq]
    exact fun _ hx => interior_subset (hΩN j.1 hx).2
  refine ⟨hV j.1, hΩ j.1, hW j.1, hWΩ j.1, hΩN j.1, ?_,
    hAB j.1, hF j.1, hΓ j.1, fun i => ?_⟩
  · simpa only [inter_eq_right.mpr hΩR] using hψ j.1
  · exact ⟨hq j.1 i, fun _ hx => ⟨hPK (j, i) hx, (hP j.1 i hx).2⟩,
      hPR (j, i), fun x hx => ⟨hread j.1 x hx.2 i, hbd j.1 x hx.2 i⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCircleCells.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCircleLinks.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifold.exists_two_poles_on_derived_cell_base
    (R Γ : Geometry.SimplicialComplex ℝ E) [Finite Γ.faces]
    (hΓ : IsCombinatorialManifold 1 Γ) (hΓR : Γ.faces ⊆ R.faces)
    {s : Finset E} (hs : s ∈ Γ.faces) :
    ∃ y₀ y₁ : E, y₀ ≠ y₁ ∧
      Γ.space ∩ (derivedNeighborhoodCellBase R s).space = {y₀, y₁} := by
  have hS : IsPLSphere 0 (derivedNeighborhoodCellBase Γ s).space :=
    hΓ.barycentricSubdivision.isPLSphere_upperLink _
      (singleton_centroid_mem_barycentricSubdivision Γ hs) (k := 0)
      (Finset.card_singleton _) le_rfl
  obtain ⟨y₀, y₁, hne, hpair⟩ := isPLSphere_zero_iff.mp hS
  refine ⟨y₀, y₁, hne, ?_⟩
  rw [inter_comm, derivedNeighborhoodCellBase_inter_subcomplex R Γ hΓR hs, hpair]

open Classical in
theorem exists_four_arc_trace_of_circle_disks
    (R Γ : Geometry.SimplicialComplex ℝ E) [Finite R.faces] [Finite Γ.faces]
    (hR : IsCombinatorialManifoldWithBoundary 3 R)
    (hΓ : IsCombinatorialManifold 1 Γ) (hΓR : Γ.faces ⊆ R.faces)
    {s : Finset E} (hs : s ∈ Γ.faces) (hsB : s ∉ (boundaryComplex 3 R).faces)
    {ψ : (ℝ × ℝ) × ℝ → E} {V : Set ((ℝ × ℝ) × ℝ)} {Ω W : Set E}
    (hψ : IsPLHomeomorphOn ψ V (R.space ∩ Ω)) (hWΩ : W ⊆ Ω)
    (haxis : ∀ p ∈ V, ψ p ∈ Γ.space ↔ p.1 = 0)
    {P : Fin 4 → Set E} {q : Fin 4 → (Fin 3 → ℝ) → E}
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (P i))
    (hPR : ∀ i, (PiecewiseLinear.restrict R (P i)).space = P i)
    (hread : ∀ x ∈ R.space ∩ W, ∀ i,
      x ∈ P i ↔ Function.invFunOn ψ V x ∈ crossHalfPlane i)
    (hbd : ∀ x ∈ R.space ∩ W, ∀ i, x ∈ q i '' stdSimplexBoundary 2 ↔ x ∈ Γ.space)
    (hcell : (derivedNeighborhoodCell R s).space ⊆ W) :
    ∃ (y₀ y₁ : E) (γ : Fin 4 → ℝ → E), y₀ ≠ y₁ ∧
      IsPLSphere 2 (derivedNeighborhoodCellBase R s).space ∧
      Γ.space ∩ (derivedNeighborhoodCellBase R s).space = {y₀, y₁} ∧
      (∀ i, IsPLHomeomorphOn (γ i) (Icc 0 1)
        ((derivedNeighborhoodCellBase R s).space ∩ P i)) ∧
      (∀ i, γ i 0 = y₀) ∧ (∀ i, γ i 1 = y₁) ∧
      (∀ i j, i ≠ j →
        ((derivedNeighborhoodCellBase R s).space ∩ P i) ∩
          ((derivedNeighborhoodCellBase R s).space ∩ P j) = {y₀, y₁}) ∧
      ∀ i : Fin 4, ∀ U ⊆ (derivedNeighborhoodCellBase R s).space \
        (((derivedNeighborhoodCellBase R s).space ∩ P i) ∪
          ((derivedNeighborhoodCellBase R s).space ∩ P (i + 2))),
        IsPreconnected U →
        (U ∩ ((derivedNeighborhoodCellBase R s).space ∩ P (i + 1))).Nonempty →
        (U ∩ ((derivedNeighborhoodCellBase R s).space ∩ P (i + 3))).Nonempty → False := by
  obtain ⟨y₀, y₁, hne, hpoles⟩ := hΓ.exists_two_poles_on_derived_cell_base R Γ hΓR hs
  obtain ⟨γ, hγ, hzero, hone, hpair, hsep⟩ :=
    exists_fourArcTrace_of_crossHalfPlane_disks R Γ hΓR hs hψ hWΩ haxis hq hPR
      hread hbd hcell hpoles
  exact ⟨y₀, y₁, γ, hne,
    hR.isPLSphere_upperLink_centroid_of_not_mem_boundaryComplex (hΓR hs) hsB,
    hpoles, hγ, hzero, hone, hpair, hsep⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCircleLinks.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCircleSheets.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem even_half_planes (p : (ℝ × ℝ) × ℝ) :
    p ∈ crossHalfPlane 0 ∪ crossHalfPlane 2 ↔ p.1.2 = 0 := by
  constructor
  · rintro (⟨a, -, ha⟩ | ⟨a, -, ha⟩) <;>
      simp [ha, fourSpokeModelLeaf]
  · intro hp
    by_cases ha : 0 ≤ p.1.1
    · exact Or.inl ⟨p.1.1, ha, by ext <;> simp [fourSpokeModelLeaf, hp]⟩
    · exact Or.inr ⟨-p.1.1, neg_nonneg.mpr (not_le.mp ha).le,
        by ext <;> simp [fourSpokeModelLeaf, hp]⟩

private theorem odd_half_planes (p : (ℝ × ℝ) × ℝ) :
    p ∈ crossHalfPlane 1 ∪ crossHalfPlane 3 ↔ p.1.1 = 0 := by
  constructor
  · rintro (⟨a, -, ha⟩ | ⟨a, -, ha⟩) <;>
      simp [ha, fourSpokeModelLeaf]
  · intro hp
    by_cases ha : 0 ≤ p.1.2
    · exact Or.inl ⟨p.1.2, ha, by ext <;> simp [fourSpokeModelLeaf, hp]⟩
    · exact Or.inr ⟨-p.1.2, neg_nonneg.mpr (not_le.mp ha).le,
        by ext <;> simp [fourSpokeModelLeaf, hp]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem cone_union (p : E) (X Y : Set E) :
    coneSet p (X ∪ Y) = coneSet p X ∪ coneSet p Y := by
  ext x
  simp only [mem_coneSet_iff, mem_union, exists_or, or_and_right]
  aesop

open Classical in
theorem derived_cell_inter_crossing_sheets_eq_cones
    (R Γ : Geometry.SimplicialComplex ℝ E) (hΓR : Γ.faces ⊆ R.faces)
    {s : Finset E} (hs : s ∈ Γ.faces) {A B Ω W : Set E}
    {ψ : (ℝ × ℝ) × ℝ → E} {V : Set ((ℝ × ℝ) × ℝ)}
    (hψ : IsPLHomeomorphOn ψ V (R.space ∩ Ω)) (hWΩ : W ⊆ Ω)
    (haxis : ∀ p ∈ V, ψ p ∈ Γ.space ↔ p.1 = 0)
    (hsheets : ∀ p ∈ V, (ψ p ∈ A ↔ p.1.2 = 0) ∧ (ψ p ∈ B ↔ p.1.1 = 0))
    {P : Fin 4 → Set E} (hPR : ∀ i, (PiecewiseLinear.restrict R (P i)).space = P i)
    (hread : ∀ x ∈ R.space ∩ W, ∀ i,
      x ∈ P i ↔ Function.invFunOn ψ V x ∈ crossHalfPlane i)
    (hcell : (derivedNeighborhoodCell R s).space ⊆ W) :
    (derivedNeighborhoodCell R s).space ∩ A =
      coneSet (s.centroid ℝ id)
        (((derivedNeighborhoodCellBase R s).space ∩ P 0) ∪
          ((derivedNeighborhoodCellBase R s).space ∩ P 2)) ∧
    (derivedNeighborhoodCell R s).space ∩ B =
      coneSet (s.centroid ℝ id)
        (((derivedNeighborhoodCellBase R s).space ∩ P 1) ∪
          ((derivedNeighborhoodCellBase R s).space ∩ P 3)) := by
  let χ := Function.invFunOn ψ V
  have hCW : (derivedNeighborhoodCell R s).space ⊆ R.space ∩ W :=
    fun _ hx => ⟨derivedNeighborhoodCell_space_subset R s hx, hcell hx⟩
  have hCΩ : (derivedNeighborhoodCell R s).space ⊆ R.space ∩ Ω :=
    fun _ hx => ⟨(hCW hx).1, hWΩ (hCW hx).2⟩
  have hχV : ∀ x ∈ (derivedNeighborhoodCell R s).space, χ x ∈ V :=
    fun _ hx => hψ.symm.bijOn.mapsTo (hCΩ hx)
  have hψχ : ∀ x ∈ (derivedNeighborhoodCell R s).space, ψ (χ x) = x :=
    fun _ hx => hψ.bijOn.invOn_invFunOn.2 (hCΩ hx)
  have hcC : s.centroid ℝ id ∈ (derivedNeighborhoodCell R s).space := by
    rw [derivedNeighborhoodCell_space_eq_coneSet R (hΓR hs)]
    exact apex_mem_coneSet _ _
  have hcΓ : s.centroid ℝ id ∈ Γ.space :=
    Γ.convexHull_subset_space hs (s.centroid_mem_convexHull (Γ.nonempty_of_mem_faces hs))
  have hcχ : (χ (s.centroid ℝ id)).1 = 0 :=
    (haxis _ (hχV _ hcC)).mp ((hψχ _ hcC).symm ▸ hcΓ)
  have hcone (i : Fin 4) : (derivedNeighborhoodCell R s).space ∩ P i =
      coneSet (s.centroid ℝ id) ((derivedNeighborhoodCellBase R s).space ∩ P i) := by
    let L := PiecewiseLinear.restrict R (P i)
    have hLR : L.faces ⊆ R.faces := restrict_faces_subset R (P i)
    have hsL : s ∈ L.faces := by
      apply mem_faces_of_mem_openSimplex_of_mem_space hLR (hΓR hs)
        (centroid_mem_openSimplex_of_mem_faces R s (hΓR hs))
      rw [show L.space = P i from hPR i]
      exact (hread _ (hCW hcC) i).mpr ⟨0, le_rfl, by rw [zero_smul]; exact hcχ⟩
    rw [← hPR i, derivedNeighborhoodCell_inter_subcomplex R L hLR hsL,
      derivedNeighborhoodCellBase_inter_subcomplex R L hLR hsL]
    exact derivedNeighborhoodCell_space_eq_coneSet L hsL
  have hlocal (x : E) (hx : x ∈ (derivedNeighborhoodCell R s).space) :
      (x ∈ A ↔ x ∈ P 0 ∪ P 2) ∧ (x ∈ B ↔ x ∈ P 1 ∪ P 3) := by
    have hh := hsheets (χ x) (hχV x hx)
    rw [hψχ x hx] at hh
    simp only [mem_union, hread x (hCW hx)]
    exact ⟨hh.1.trans (even_half_planes _).symm, hh.2.trans (odd_half_planes _).symm⟩
  constructor
  · rw [cone_union, ← hcone 0, ← hcone 2, ← inter_union_distrib_left]
    ext x
    exact ⟨fun h => ⟨h.1, (hlocal x h.1).1.mp h.2⟩,
      fun h => ⟨h.1, (hlocal x h.1).1.mpr h.2⟩⟩
  · rw [cone_union, ← hcone 1, ← hcone 3, ← inter_union_distrib_left]
    ext x
    exact ⟨fun h => ⟨h.1, (hlocal x h.1).2.mp h.2⟩,
      fun h => ⟨h.1, (hlocal x h.1).2.mpr h.2⟩⟩

open Classical in
theorem comparable_circle_face_mem_page_boundary [FiniteDimensional ℝ E]
    (R Γ : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (hΓR : Γ.faces ⊆ R.faces) {s : Finset E} (hs : s ∈ Γ.faces)
    {W : Set E} {P : Fin 4 → Set E} {q : Fin 4 → (Fin 3 → ℝ) → E}
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (P i))
    (hPR : ∀ i, (PiecewiseLinear.restrict R (P i)).space = P i)
    (hbd : ∀ x ∈ R.space ∩ W, ∀ i, x ∈ q i '' stdSimplexBoundary 2 ↔ x ∈ Γ.space)
    (hstar : (⋃ v ∈ s, closedStar R v) ⊆ W)
    {t : Finset E} (ht : t ∈ Γ.faces) (hcomp : s ⊆ t ∨ t ⊆ s) (i : Fin 4) :
    t ∈ (boundaryComplex 2 (PiecewiseLinear.restrict R (P i))).faces := by
  let L := PiecewiseLinear.restrict R (P i)
  let _ : Finite L.faces := (restrict_faces_finite R _).to_subtype
  have hLsp : L.space = P i := hPR i
  have hLbd := (hq i).image_stdSimplexBoundary_eq_boundaryComplex L hLsp
  obtain ⟨v, hvs, hvt⟩ : ∃ v, v ∈ s ∧ v ∈ t := by
    rcases hcomp with h | h
    · obtain ⟨v, hv⟩ := Γ.nonempty_of_mem_faces hs
      exact ⟨v, hv, h hv⟩
    · obtain ⟨v, hv⟩ := Γ.nonempty_of_mem_faces ht
      exact ⟨v, h hv, hv⟩
  have hc : t.centroid ℝ id ∈ convexHull ℝ (t : Set E) :=
    t.centroid_mem_convexHull (Γ.nonempty_of_mem_faces ht)
  have hcW : t.centroid ℝ id ∈ W :=
    hstar (mem_iUnion₂.mpr ⟨v, hvs, mem_iUnion₂.mpr
      ⟨t, ⟨hΓR ht, subset_convexHull ℝ _ hvt⟩, hc⟩⟩)
  apply mem_faces_of_mem_openSimplex_of_mem_space
    ((boundaryComplex_faces_subset 2 L).trans (restrict_faces_subset R _)) (hΓR ht)
    (centroid_mem_openSimplex_of_mem_faces R t (hΓR ht))
  rw [← hLbd]
  exact (hbd _ ⟨R.convexHull_subset_space (hΓR ht) hc, hcW⟩ i).mpr
    (Γ.convexHull_subset_space ht hc)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCircleSheets.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34InteriorSurfaceCaps.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_singleton_interior_cap_boundary_inter_surface
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : IsCombinatorialManifoldWithBoundary 2 L)
    (hLK : L.faces ⊆ K.faces) {s t : Finset E}
    (hs : s ∈ (boundaryComplex 2 L).faces) (ht : t ∈ (boundaryComplex 2 L).faces)
    (hsB : s ∉ (boundaryComplex 3 K).faces)
    (hne : s ≠ t) (hcomp : s ⊆ t ∨ t ⊆ s) {q : (Fin 3 → ℝ) → E}
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
      ((derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K t).space)) :
    ∃ x : E, q '' stdSimplexBoundary 2 ∩
      ((derivedNeighborhoodCellBase K s).space ∩ L.space) = {x} ∧
      ((derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K t).space) ∩ L.space =
        segment ℝ (({s.centroid ℝ id, t.centroid ℝ id} : Finset E).centroid ℝ id) x := by
  have hsL := boundaryComplex_faces_subset 2 L hs
  have htL := boundaryComplex_faces_subset 2 L ht
  have hsK := hLK hsL
  have htK := hLK htL
  let e : Finset E := {s.centroid ℝ id, t.centroid ℝ id}
  have he : e ∈ (barycentricSubdivision K).faces :=
    pair_centroid_mem_barycentricSubdivision_of_subset_or_subset K hsK htK hcomp
  let A := dualCell (barycentricSubdivision K) e he
  let _ : Finite A.faces := (dualCell_faces_finite _ he).to_subtype
  let _ : Finite (upperLink (barycentricSubdivision K) e).faces :=
    (upperLink_faces_finite _ _).to_subtype
  have hAspace : A.space =
      (derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K t).space :=
    (derivedNeighborhoodCell_space_inter K hsK htK hcomp).symm
  have hqb := hq.image_stdSimplexBoundary_eq_boundaryComplex A hAspace
  have hS : IsPLSphere 1 (upperLink (barycentricSubdivision K) e).space :=
    hK.isPLSphere_upperLink_pair_centroid_of_interior_face hsK htK hsB hne hcomp
  have hAb : (boundaryComplex 2 A).space =
      (upperLink (barycentricSubdivision K) e).space :=
    (isConeBase_upperLink (barycentricSubdivision K) he).boundaryComplex_space_of_isPLSphere hS
  let _ : Finite (boundaryComplex 2 L).faces := (boundaryComplex_faces_finite 2 L).to_subtype
  have heB : e ∈ (boundaryComplex 2 (barycentricSubdivision L)).faces := by
    rw [boundaryComplex_barycentricSubdivision L hL]
    exact pair_centroid_mem_barycentricSubdivision_of_subset_or_subset _ hs ht hcomp
  have hecard : e.card = 1 + 1 :=
    Finset.card_pair (centroid_ne_centroid_of_ne K hsK htK hne)
  have hball : IsPLBall 0 (upperLink (barycentricSubdivision L) e).space :=
    hL.barycentricSubdivision.isPLBall_upperLink_of_mem_boundaryComplex _ heB hecard
  obtain ⟨x, hx⟩ := isPLBall_zero_iff.mp hball
  have hsub : (upperLink (barycentricSubdivision K) e).space ⊆
      (derivedNeighborhoodCellBase K s).space := by
    apply space_mono_of_faces_subset
    rintro u ⟨d, hd, hdne, hlt, rfl⟩
    refine ⟨d, hd, hdne, fun f hf => ?_, rfl⟩
    exact (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)).trans_ssubset
      (hlt f hf)
  refine ⟨x, ?_, ?_⟩
  · rw [hqb, hAb]
    calc
      (upperLink (barycentricSubdivision K) e).space ∩
          ((derivedNeighborhoodCellBase K s).space ∩ L.space) =
          (upperLink (barycentricSubdivision K) e).space ∩ L.space := by
        ext y
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hsub h.1, h.2⟩⟩
      _ = (upperLink (barycentricSubdivision L) e).space := by
        rw [← (barycentricSubdivision_isSubdivision L).space_eq]
        exact upperLink_space_inter_subcomplex _ _ (barycentricSubdivision_faces_subset hLK) e
      _ = {x} := hx
  · calc
      ((derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K t).space) ∩ L.space =
          ((derivedNeighborhoodCell K s).space ∩ L.space) ∩
            ((derivedNeighborhoodCell K t).space ∩ L.space) := by
        ext y
        simp only [mem_inter_iff]
        tauto
      _ = (derivedNeighborhoodCell L s).space ∩ (derivedNeighborhoodCell L t).space := by
        rw [derivedNeighborhoodCell_inter_subcomplex K L hLK hsL,
          derivedNeighborhoodCell_inter_subcomplex K L hLK htL]
      _ = coneSet (e.centroid ℝ id) (upperLink (barycentricSubdivision L) e).space :=
        derivedNeighborhoodCell_inter_eq_coneSet L hsL htL hcomp
      _ = segment ℝ (e.centroid ℝ id) x := by
        rw [hx, coneSet_eq_iUnion_segment (singleton_nonempty x), biUnion_singleton]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34InteriorSurfaceCaps.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCircleMarkedCellParameters.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem interval_marking {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < 1) :
    ∃ f : ℝ → ℝ, IsPLHomeomorphOn f (Icc 0 1) (Icc 0 1) ∧
      f 0 = 0 ∧ f 1 = 1 ∧ f (1 / 4) = s ∧ f (3 / 4) = t := by
  obtain ⟨f, hf, hf0, hf1, hfI⟩ := exists_isPLHomeomorphOn_Icc_map_Icc
    (a₀ := 0) (a₁ := 1 / 4) (a₂ := 3 / 4) (a₃ := 1)
    (by norm_num) (by norm_num) (by norm_num) hs hst ht
  have hmono := ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one
    (by rw [hf0, hf1]; exact zero_le_one) hf.isPiecewiseAffineOn.continuousOn hf.bijOn.injOn
  have hsub : Icc (1 / 4 : ℝ) (3 / 4) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (by norm_num) (by norm_num)
  have hs' : f (1 / 4) ∈ Icc s t := hfI ▸ mem_image_of_mem f
    (show (1 / 4 : ℝ) ∈ Icc (1 / 4) (3 / 4) by norm_num)
  have ht' : f (3 / 4) ∈ Icc s t := hfI ▸ mem_image_of_mem f
    (show (3 / 4 : ℝ) ∈ Icc (1 / 4) (3 / 4) by norm_num)
  obtain ⟨u, hu, hfu⟩ : s ∈ f '' Icc (1 / 4) (3 / 4) := hfI.symm ▸ ⟨le_rfl, hst.le⟩
  obtain ⟨v, hv, hfv⟩ : t ∈ f '' Icc (1 / 4) (3 / 4) := hfI.symm ▸ ⟨hst.le, le_rfl⟩
  refine ⟨f, hf, hf0, hf1, le_antisymm ?_ hs'.1, le_antisymm ht'.2 ?_⟩
  · rw [← hfu]
    exact hmono.monotoneOn (by norm_num) (hsub hu) hu.1
  · rw [← hfv]
    exact hmono.monotoneOn (hsub hv) (by norm_num) hv.2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_arc_parametrization_marking_disjoint_caps
    {S D₀ D₁ T : Set E} {γ : ℝ → E} {q₀ q₁ : (Fin 3 → ℝ) → E} {x₀ x₁ : E}
    (hS : IsPLSphere 2 S) (hγ : IsPLHomeomorphOn γ (Icc 0 1) T) (hTS : T ⊆ S)
    (hq₀ : IsPLHomeomorphOn q₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀)
    (hq₁ : IsPLHomeomorphOn q₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁)
    (hD₀S : D₀ ⊆ S) (hdis : Disjoint D₀ D₁)
    (hzero : γ 0 ∈ D₀)
    (hzeroB : γ 0 ∉ q₀ '' stdSimplexBoundary 2)
    (honeB : γ 1 ∉ q₁ '' stdSimplexBoundary 2)
    (hb₀ : q₀ '' stdSimplexBoundary 2 ∩ T = {x₀})
    (hb₁ : q₁ '' stdSimplexBoundary 2 ∩ T = {x₁}) :
    ∃ δ : ℝ → E, IsPLHomeomorphOn δ (Icc 0 1) T ∧
      δ 0 = γ 0 ∧ δ 1 = γ 1 ∧ δ (1 / 4) = x₀ ∧ δ (3 / 4) = x₁ := by
  have hx₀ : x₀ ∈ q₀ '' stdSimplexBoundary 2 ∩ T := hb₀.symm ▸ mem_singleton x₀
  have hx₁ : x₁ ∈ q₁ '' stdSimplexBoundary 2 ∩ T := hb₁.symm ▸ mem_singleton x₁
  have hbd₀ : q₀ '' stdSimplexBoundary 2 ⊆ D₀ := by
    rw [← hq₀.image_eq]
    exact image_mono (fun _ h => h.1)
  have hbd₁ : q₁ '' stdSimplexBoundary 2 ⊆ D₁ := by
    rw [← hq₁.image_eq]
    exact image_mono (fun _ h => h.1)
  have hxne : x₀ ≠ x₁ := fun h =>
    disjoint_left.mp hdis (hbd₀ hx₀.1) (h ▸ hbd₁ hx₁.1)
  obtain ⟨s, hs, hγs⟩ := hγ.bijOn.surjOn hx₀.2
  obtain ⟨t, ht, hγt⟩ := hγ.bijOn.surjOn hx₁.2
  have hs0 : 0 < s := lt_of_le_of_ne hs.1 fun h => hzeroB (h.symm ▸ hγs.symm ▸ hx₀.1)
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h => honeB (h ▸ hγt.symm ▸ hx₁.1)
  have hst : s < t := by
    have hU : IsPreconnected (γ '' Icc 0 t) := isPreconnected_Icc.image γ
      (hγ.isPiecewiseAffineOn.continuousOn.mono (Icc_subset_Icc le_rfl ht.2))
    have hUS : γ '' Icc 0 t ⊆ S :=
      (image_subset_iff.mpr (hγ.bijOn.mapsTo.mono_left (Icc_subset_Icc le_rfl ht.2))).trans hTS
    have hcover : γ '' Icc 0 t ⊆ D₀ ∪ closure (S \ D₀) := by
      intro y hy
      by_cases hyD : y ∈ D₀
      · exact Or.inl hyD
      · exact Or.inr (subset_closure ⟨hUS hy, hyD⟩)
    obtain ⟨y, hyU, hyD, hyC⟩ := isPreconnected_closed_iff.mp hU D₀ (closure (S \ D₀))
      (show IsPLBall 2 D₀ from ⟨q₀, hq₀⟩).isPolyhedron.isClosed isClosed_closure hcover
      ⟨γ 0, ⟨0, ⟨le_rfl, ht.1⟩, rfl⟩, hzero⟩
      ⟨x₁, ⟨t, ⟨ht.1, le_rfl⟩, hγt⟩,
        subset_closure ⟨hTS hx₁.2, fun h => disjoint_left.mp hdis h (hbd₁ hx₁.1)⟩⟩
    have hyB : y ∈ q₀ '' stdSimplexBoundary 2 :=
      hS.inter_closure_sdiff_eq_image_stdSimplexBoundary hq₀ hD₀S ▸ ⟨hyD, hyC⟩
    obtain ⟨r, hr, hγr⟩ := hyU
    have hyT : y ∈ T := hγr ▸ hγ.bijOn.mapsTo ⟨hr.1, hr.2.trans ht.2⟩
    have hyx : y = x₀ := mem_singleton_iff.mp (hb₀ ▸ ⟨hyB, hyT⟩)
    have hrs : r = s := hγ.bijOn.injOn ⟨hr.1, hr.2.trans ht.2⟩ hs
      (hγr.trans (hyx.trans hγs.symm))
    apply lt_of_le_of_ne (hrs ▸ hr.2)
    intro heq
    exact hxne (hγs.symm.trans (heq ▸ hγt))
  obtain ⟨f, hf, hf0, hf1, hfs, hft⟩ := interval_marking hs0 hst ht1
  exact ⟨γ ∘ f, hf.trans hγ, by simp [hf0], by simp [hf1],
    by change γ (f (1 / 4)) = x₀; rw [hfs, hγs],
    by change γ (f (3 / 4)) = x₁; rw [hft, hγt]⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCircleMarkedCellParameters.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCircleMarkedCellHits.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem interior_derived_cap_center_not_mem_rim
    (R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 3 R) {s t : Finset E}
    (hs : s ∈ R.faces) (ht : t ∈ R.faces) (hsB : s ∉ (boundaryComplex 3 R).faces)
    (hne : s ≠ t) (hcomp : s ⊆ t ∨ t ⊆ s) {q : (Fin 3 → ℝ) → E}
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
      ((derivedNeighborhoodCell R s).space ∩ (derivedNeighborhoodCell R t).space)) :
    ({s.centroid ℝ id, t.centroid ℝ id} : Finset E).centroid ℝ id ∉
      q '' stdSimplexBoundary 2 := by
  let e : Finset E := {s.centroid ℝ id, t.centroid ℝ id}
  have he : e ∈ (barycentricSubdivision R).faces :=
    pair_centroid_mem_barycentricSubdivision_of_subset_or_subset R hs ht hcomp
  let C := dualCell (barycentricSubdivision R) e he
  let _ : Finite C.faces := (dualCell_faces_finite _ he).to_subtype
  let _ : Finite (upperLink (barycentricSubdivision R) e).faces :=
    (upperLink_faces_finite _ _).to_subtype
  have hC : C.space =
      (derivedNeighborhoodCell R s).space ∩ (derivedNeighborhoodCell R t).space :=
    (derivedNeighborhoodCell_space_inter R hs ht hcomp).symm
  have hqb := hq.image_stdSimplexBoundary_eq_boundaryComplex C hC
  have hS : IsPLSphere 1 (upperLink (barycentricSubdivision R) e).space :=
    hR.isPLSphere_upperLink_pair_centroid_of_interior_face hs ht hsB hne hcomp
  have hCb : (boundaryComplex 2 C).space =
      (upperLink (barycentricSubdivision R) e).space :=
    (isConeBase_upperLink (barycentricSubdivision R) he).boundaryComplex_space_of_isPLSphere hS
  rw [hqb, hCb]
  exact (isConeBase_upperLink (barycentricSubdivision R) he).notMem_space

open Classical in
theorem exists_marked_arcs_of_interior_derived_cell
    (R Γ : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 3 R) (hΓR : Γ.faces ⊆ R.faces)
    {s : Finset E} (hs : s ∈ Γ.faces) (hsB : s ∉ (boundaryComplex 3 R).faces)
    {t : Fin 2 → Finset E} (ht : ∀ j, t j ∈ Γ.faces)
    (hne : ∀ j, s ≠ t j) (hcomp : ∀ j, s ⊆ t j ∨ t j ⊆ s)
    {D : Fin 2 → Set E} (hD : ∀ j, D j =
      (derivedNeighborhoodCell R s).space ∩ (derivedNeighborhoodCell R (t j)).space)
    {qcap : Fin 2 → (Fin 3 → ℝ) → E}
    (hcap : ∀ j, IsPLHomeomorphOn (qcap j) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D j))
    (hDS : ∀ j, D j ⊆ (derivedNeighborhoodCellBase R s).space)
    (hdis : Disjoint (D 0) (D 1)) {y : Fin 2 → E}
    (hy : ∀ j, y j = ({s.centroid ℝ id, (t j).centroid ℝ id} : Finset E).centroid ℝ id)
    {P : Fin 4 → Set E} {q : Fin 4 → (Fin 3 → ℝ) → E}
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (P i))
    (hPR : ∀ i, (PiecewiseLinear.restrict R (P i)).space = P i)
    {W : Set E} (hbd : ∀ x ∈ R.space ∩ W, ∀ i,
      x ∈ q i '' stdSimplexBoundary 2 ↔ x ∈ Γ.space)
    (hstar : (⋃ v ∈ s, closedStar R v) ⊆ W) {γ : Fin 4 → ℝ → E}
    (hγ : ∀ i, IsPLHomeomorphOn (γ i) (Icc 0 1)
      ((derivedNeighborhoodCellBase R s).space ∩ P i))
    (hzero : ∀ i, γ i 0 = y 0) (hone : ∀ i, γ i 1 = y 1) :
    ∃ δ : Fin 4 → ℝ → E,
      (∀ i, IsPLHomeomorphOn (δ i) (Icc 0 1)
        ((derivedNeighborhoodCellBase R s).space ∩ P i)) ∧
      (∀ i, δ i 0 = y 0) ∧ (∀ i, δ i 1 = y 1) ∧
      (∀ i, qcap 0 '' stdSimplexBoundary 2 ∩
        ((derivedNeighborhoodCellBase R s).space ∩ P i) = {δ i (1 / 4)}) ∧
      (∀ i, qcap 1 '' stdSimplexBoundary 2 ∩
        ((derivedNeighborhoodCellBase R s).space ∩ P i) = {δ i (3 / 4)}) ∧
      (∀ i, D 0 ∩ P i = segment ℝ (y 0) (δ i (1 / 4))) ∧
      ∀ i, D 1 ∩ P i = segment ℝ (y 1) (δ i (3 / 4)) := by
  have hsP (i : Fin 4) := comparable_circle_face_mem_page_boundary R Γ hΓR hs
    hq hPR hbd hstar hs (Or.inl Finset.Subset.rfl) i
  have htP (j : Fin 2) (i : Fin 4) := comparable_circle_face_mem_page_boundary R Γ hΓR hs
    hq hPR hbd hstar (ht j) (hcomp j) i
  have hraw : ∀ j i, ∃ x : E, qcap j '' stdSimplexBoundary 2 ∩
      ((derivedNeighborhoodCellBase R s).space ∩ P i) = {x} ∧
      D j ∩ P i = segment ℝ (y j) x := by
    intro j i
    let L := PiecewiseLinear.restrict R (P i)
    let _ : Finite L.faces := (restrict_faces_finite R _).to_subtype
    have hLsp : L.space = P i := hPR i
    have hL : IsPLBall 2 L.space := hLsp.symm ▸ ⟨q i, hq i⟩
    obtain ⟨x, hx, harm⟩ := exists_singleton_interior_cap_boundary_inter_surface R L hR
      hL.isCombinatorialManifoldWithBoundary (restrict_faces_subset R _) (hsP i) (htP j i)
      hsB (hne j) (hcomp j) ((hD j) ▸ hcap j)
    exact ⟨x, by simpa only [hLsp] using hx,
      by simpa only [← hD j, ← hy j, hLsp] using harm⟩
  choose x hx harm using hraw
  have hnot (j : Fin 2) : y j ∉ qcap j '' stdSimplexBoundary 2 := by
    rw [hy j]
    exact interior_derived_cap_center_not_mem_rim R hR (hΓR hs) (hΓR (ht j)) hsB
      (hne j) (hcomp j) ((hD j) ▸ hcap j)
  have hyD (j : Fin 2) : y j ∈ D j := by
    rw [hD j, hy j, derivedNeighborhoodCell_inter_eq_coneSet R
      (hΓR hs) (hΓR (ht j)) (hcomp j)]
    exact apex_mem_coneSet _ _
  have hS := hR.isPLSphere_upperLink_centroid_of_not_mem_boundaryComplex (hΓR hs) hsB
  choose δ hδ hδ0 hδ1 hδq hδt using fun i =>
    exists_arc_parametrization_marking_disjoint_caps hS (hγ i) inter_subset_left
      (hcap 0) (hcap 1) (hDS 0) hdis (hzero i ▸ hyD 0)
      (hzero i ▸ hnot 0) (hone i ▸ hnot 1) (hx 0 i) (hx 1 i)
  exact ⟨δ, hδ, fun i => (hδ0 i).trans (hzero i), fun i => (hδ1 i).trans (hone i),
    fun i => by rw [hx 0 i, hδq i], fun i => by rw [hx 1 i, hδt i],
    fun i => by rw [harm 0 i, hδq i], fun i => by rw [harm 1 i, hδt i]⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCircleMarkedCellHits.lean ======
