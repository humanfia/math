-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentFillingRegions.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentPairedCornerModel.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentFillingBoundaryCollar.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34ActualFillingRegions
import Submission.DG.Topology.PiecewiseLinear.Section34ActualFillingBoundaryCollar

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentFillingRegions.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphInto.filling_regions_of_cell_contacts
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P R : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) {A As B Bs D F J : Set M}
    (hcellA : IsPLCellOn 3 A As) (hcellB : IsPLCellOn 3 B Bs)
    (hRint : R ⊆ interior P) (hclosed : IsClosed R)
    (hreg : closure (interior R) = R) (hconn : IsConnected (interior R))
    (hfront : u '' frontier R = D ∪ F)
    (hcontactA : As ∩ u '' R = F) (hcontactB : Bs ∩ u '' R = D)
    (hJDF : J ⊆ D ∩ F) :
    let X := closure (interior (P ∩ u ⁻¹' A))
    let Y := closure (interior (P ∩ u ⁻¹' B))
    let τ := Function.invFunOn u P
    R ⊆ interior P ∧ IsClosed X ∧ IsClosed Y ∧
      closure (interior X) = X ∧ closure (interior Y) = Y ∧
      (∀ x ∈ interior P,
        (x ∈ frontier X ↔ u x ∈ As) ∧
        (x ∈ frontier Y ↔ u x ∈ Bs)) ∧
      IsClosed R ∧ closure (interior R) = R ∧
      IsConnected (interior R) ∧
      R ∩ frontier X = τ '' F ∧ R ∩ frontier Y = τ '' D ∧
      R ∩ frontier X ⊆ frontier R ∧
      R ∩ frontier Y ⊆ frontier R ∧
      frontier R ⊆ frontier X ∪ frontier Y ∧ τ '' J ⊆ R := by
  let X := closure (interior (P ∩ u ⁻¹' A))
  let Y := closure (interior (P ∩ u ⁻¹' B))
  let τ := Function.invFunOn u P
  have hleft : LeftInvOn τ u P := hu.injOn.leftInvOn_invFunOn
  have hRP : R ⊆ P := hRint.trans interior_subset
  have hregA : closure (interior A) =
      A := by
    rw [← hcellA.sdiff_boundary_eq_interior]
    exact hcellA.closure_sdiff_boundary
  have hregB : closure (interior B) =
      B := by
    rw [← hcellB.sdiff_boundary_eq_interior]
    exact hcellB.closure_sdiff_boundary
  have hread (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ interior P) :
      (x ∈ frontier X ↔ u x ∈ As) ∧
      (x ∈ frontier Y ↔ u x ∈ Bs) := by
    constructor
    · rw [hu.regularized_clipped_region_frontier hregA hx |>.1,
        ← hcellA.boundary_eq_frontier]
    · rw [hu.regularized_clipped_region_frontier hregB hx |>.1,
        ← hcellB.boundary_eq_frontier]
  have hfrontR : frontier R ⊆ R := hclosed.frontier_subset
  have hcontact (S : Set M) (Z : Set (EuclideanSpace ℝ (Fin 3))) (E : Set M)
      (hSZ : ∀ x ∈ R, x ∈ Z ↔ u x ∈ S)
      (hSE : S ∩ u '' R = E) : R ∩ Z = τ '' E := by
    apply Subset.antisymm
    · intro x hx
      exact ⟨u x, hSE.subset ⟨(hSZ x hx.1).mp hx.2, x, hx.1, rfl⟩,
        hleft (hRP hx.1)⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨hyS, x, hx, rfl⟩ := hSE.symm.subset hy
      rw [hleft (hRP hx)]
      exact ⟨hx, (hSZ x hx).mpr hyS⟩
  have hfirst : R ∩ frontier X = τ '' F :=
    hcontact _ _ _ (fun x hx => (hread x (hRint hx)).1) hcontactA
  have hsecond : R ∩ frontier Y = τ '' D :=
    hcontact _ _ _ (fun x hx => (hread x (hRint hx)).2) hcontactB
  have hbackfront : τ '' (D ∪ F) ⊆ frontier R := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hfront.symm.subset hy
    rw [hleft (hRP (hfrontR hx))]
    exact hx
  refine ⟨hRint, isClosed_closure, isClosed_closure, closure_interior_idem,
    closure_interior_idem, hread, hclosed, hreg, hconn, hfirst, hsecond, ?_, ?_, ?_, ?_⟩
  · rw [hfirst]
    exact (image_mono subset_union_right).trans hbackfront
  · rw [hsecond]
    exact (image_mono subset_union_left).trans hbackfront
  · intro x hx
    rcases hfront.subset ⟨x, hx, rfl⟩ with hxD | hxF
    · exact Or.inr ((hread x (hRint (hfrontR hx))).2.mpr
        (hcontactB.symm.subset hxD).1)
    · exact Or.inl ((hread x (hRint (hfrontR hx))).1.mpr
        (hcontactA.symm.subset hxF).1)
  · exact ((image_mono (hJDF.trans inter_subset_left)).trans
      (image_mono subset_union_left)).trans (hbackfront.trans hfrontR)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentFillingRegions.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentPairedCornerModel.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem paired_filling_model_regions_of_cell_contacts
    {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {A As B Bs D F J₀ J₁ : Set M}
    (hcellA : IsPLCellOn 3 A As) (hcellB : IsPLCellOn 3 B Bs)
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hP : IsPLBall 3 P) (hu : IsPLHomeomorphInto 3 u P)
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 3 R)
    (hsolid : IsTopologicalSolidTorus R.space) (hRint : R.space ⊆ interior P)
    (hfront : u '' frontier R.space = D ∪ F)
    (hcontactA : As ∩ u '' R.space = F)
    (hcontactB : Bs ∩ u '' R.space = D)
    (hJDF : J₀ ∪ J₁ ⊆ D ∩ F)
    {C : Fin 2 → Set (EuclideanSpace ℝ (Fin 3))}
    {f : Fin 2 → (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hC : ∀ k, IsPolyhedron (C k)) (hCP : ∀ k, C k ⊆ interior P)
    (hf : ∀ k, IsCylindricalDiagram (f k) spliceSquare (C k))
    (haxis : ∀ k, u '' (f k '' section34MarkedAxis) = ![J₀, J₁] k)
    (hfirst : ∀ k, u '' (f k '' (section34MarkedRibbon 0 ∪ section34MarkedRibbon 2)) =
      u '' C k ∩ As)
    (hsecond : ∀ k, u '' (f k '' (section34MarkedRibbon 1 ∪ section34MarkedRibbon 3)) =
      u '' C k ∩ Bs)
    (hpages : ∀ k, ∀ l : Fin 4, u '' (f k '' section34MarkedRibbon l) = u '' C k ∩
      ![As ∩ B,
        Bs ∩ A,
        As \ interior (B),
        Bs \ interior (A)] l)
    (hJC : ∀ k, ![J₀, J₁] k ⊆ interior (u '' C k)) :
    let X := closure (interior (P ∩ u ⁻¹' (A)))
    let Y := closure (interior (P ∩ u ⁻¹' (B)))
    let Z := (f 0 '' section34MarkedAxis) ∪ (f 1 '' section34MarkedAxis)
    R.space ⊆ interior P ∧ IsClosed X ∧ IsClosed Y ∧
      closure (interior X) = X ∧ closure (interior Y) = Y ∧
      IsClosed R.space ∧ closure (interior R.space) = R.space ∧
      IsConnected (interior R.space) ∧
      R.space ∩ frontier X ⊆ frontier R.space ∧
      R.space ∩ frontier Y ⊆ frontier R.space ∧
      frontier R.space ⊆ frontier X ∪ frontier Y ∧
      (∀ k, f k '' (section34MarkedRibbon 0 ∪ section34MarkedRibbon 2) = C k ∩ frontier X ∧
        f k '' (section34MarkedRibbon 1 ∪ section34MarkedRibbon 3) = C k ∩ frontier Y ∧
        (∀ l : Fin 4, f k '' section34MarkedRibbon l = C k ∩
          ![frontier X ∩ Y, frontier Y ∩ X, frontier X \ interior Y,
            frontier Y \ interior X] l) ∧ f k '' section34MarkedAxis ⊆ interior (C k)) ∧
      IsPolyhedron Z ∧ Z ⊆ frontier R.space ∧
      Z = Function.invFunOn u P '' (J₀ ∪ J₁) := by
  let X := closure (interior (P ∩ u ⁻¹' (A)))
  let Y := closure (interior (P ∩ u ⁻¹' (B)))
  let τ := Function.invFunOn u P
  have hleft : LeftInvOn τ u P := hu.injOn.leftInvOn_invFunOn
  have hRP : R.space ⊆ P := hRint.trans interior_subset
  have hclosed : IsClosed R.space := (isPolyhedron_space R).isClosed
  have hreg : closure (interior R.space) = R.space :=
    (closure_minimal interior_subset hclosed).antisymm
      (hR.subset_closure_interior_space (by simp))
  have hconn : IsConnected (interior R.space) :=
    (isConnected_interior_space_and_compl (Set.toFinite R.faces) hR
      (hsolid.isConnected_frontier hclosed) hsolid.interior_nonempty).1
  obtain ⟨-, hX, hY, hregX, hregY, -, hclosedR, hregR, hconnR, -, -, hRX, hRY, hFR, -⟩ :=
    hu.filling_regions_of_cell_contacts hcellA hcellB hRint hclosed hreg hconn
      hfront hcontactA hcontactB hJDF
  have hregA : closure (interior (A)) =
      A := by
    rw [← hcellA.sdiff_boundary_eq_interior]
    exact hcellA.closure_sdiff_boundary
  have hregB : closure (interior (B)) =
      B := by
    rw [← hcellB.sdiff_boundary_eq_interior]
    exact hcellB.closure_sdiff_boundary
  have hcanonical (k : Fin 2) :
      f k '' (section34MarkedRibbon 0 ∪ section34MarkedRibbon 2) = C k ∩ frontier X ∧
      f k '' (section34MarkedRibbon 1 ∪ section34MarkedRibbon 3) = C k ∩ frontier Y ∧
      ∀ l : Fin 4, f k '' section34MarkedRibbon l = C k ∩
        ![frontier X ∩ Y, frontier Y ∩ X, frontier X \ interior Y, frontier Y \ interior X] l := by
    have hA := hfirst k
    have hB := hsecond k
    have hpg := hpages k
    rw [hcellA.boundary_eq_frontier] at hA hpg
    rw [hcellB.boundary_eq_frontier] at hB hpg
    exact hu.crossing_traces_of_image hP.isPolyhedron.isClosed (hCP k) (hf k)
      hcellA.isCompact.isClosed hcellB.isCompact.isClosed hregA hregB hA hB hpg
  have haxisSub : section34MarkedAxis ⊆ spliceCylinder :=
    (section34_marked_axis_subset_ribbon 0).trans (section34_marked_ribbon_subset_cylinder 0)
  have haxisIn (k : Fin 2) : f k '' section34MarkedAxis ⊆ C k :=
    (image_mono haxisSub).trans (hf k).image_eq.subset
  have haxisInt (k : Fin 2) : f k '' section34MarkedAxis ⊆ interior (C k) := by
    intro x hx
    have hux := hJC k ((haxis k).subset (mem_image_of_mem u hx))
    rw [← hu.image_interior_of_isCompact_subset_interior (hC k).isCompact (hCP k)] at hux
    obtain ⟨y, hy, heq⟩ := hux
    exact hu.injOn (interior_subset (hCP k (interior_subset hy)))
      (interior_subset (hCP k (haxisIn k hx))) heq ▸ hy
  have haxisBack (k : Fin 2) : f k '' section34MarkedAxis = τ '' (![J₀, J₁] k) := by
    rw [← haxis k, image_image]
    symm
    exact (image_congr fun x hx => hleft (interior_subset (hCP k (haxisIn k hx)))).trans
      (image_id' _)
  have haxisFront (k : Fin 2) : f k '' section34MarkedAxis ⊆ frontier R.space := by
    intro x hx
    have hux := (haxis k).subset (mem_image_of_mem u hx)
    have hJ : ![J₀, J₁] k ⊆ D ∩ F := by
      fin_cases k
      · exact subset_union_left.trans hJDF
      · exact subset_union_right.trans hJDF
    obtain ⟨y, hy, hyx⟩ := (hcontactB.symm.subset (hJ hux).1).2
    have hyx' : y = x := hu.injOn (hRP hy) (interior_subset (hCP k (haxisIn k hx))) hyx
    have hxR : x ∈ R.space := hyx' ▸ hy
    have hxX : x ∈ frontier X := ((hcanonical k).1.subset
      (image_mono ((section34_marked_axis_subset_ribbon 0).trans subset_union_left) hx)).2
    exact hRX ⟨hxR, hxX⟩
  have haxisPoly (k : Fin 2) : IsPolyhedron (f k '' section34MarkedAxis) := by
    have hp : IsPolyhedron section34MarkedAxis :=
      (isHPolytope_singleton (0 : ℝ × ℝ)).isPolyhedron.prod isHPolytope_Icc.isPolyhedron
    exact ((hf k).isPiecewiseAffineOn.mono_of_isPolyhedron hp haxisSub).isPolyhedron_image hp
  refine ⟨hRint, hX, hY, hregX, hregY, hclosedR, hregR, hconnR, hRX, hRY, hFR,
    fun k => ⟨(hcanonical k).1, (hcanonical k).2.1, (hcanonical k).2.2, haxisInt k⟩,
    (haxisPoly 0).union (haxisPoly 1), union_subset (haxisFront 0) (haxisFront 1), ?_⟩
  rw [haxisBack 0, haxisBack 1, image_union]
  rfl

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentPairedCornerModel.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentFillingBoundaryCollar.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_filling_boundary_exterior_collar_of_cell_contacts
    {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {A As B Bs D F J₀ J₁ S : Set M}
    (hcellA : IsPLCellOn 3 A As) (hcellB : IsPLCellOn 3 B Bs)
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hP : IsPLBall 3 P) (hu : IsPLHomeomorphInto 3 u P)
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 3 R)
    (hsolid : IsTopologicalSolidTorus R.space) (hRint : R.space ⊆ interior P)
    (hRS : u '' R.space ⊆ interior S)
    (hfront : u '' frontier R.space = D ∪ F)
    (hcontactA : As ∩ u '' R.space = F)
    (hcontactB : Bs ∩ u '' R.space = D)
    (hJDF : J₀ ∪ J₁ ⊆ D ∩ F)
    {C : Fin 2 → Set (EuclideanSpace ℝ (Fin 3))}
    {f : Fin 2 → (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hC : ∀ k, IsPolyhedron (C k)) (hCP : ∀ k, C k ⊆ interior P)
    (hf : ∀ k, IsCylindricalDiagram (f k) spliceSquare (C k))
    (haxis : ∀ k, u '' (f k '' section34MarkedAxis) = ![J₀, J₁] k)
    (hfirst : ∀ k, u '' (f k '' (section34MarkedRibbon 0 ∪ section34MarkedRibbon 2)) =
      u '' C k ∩ As)
    (hsecond : ∀ k, u '' (f k '' (section34MarkedRibbon 1 ∪ section34MarkedRibbon 3)) =
      u '' C k ∩ Bs)
    (hpages : ∀ k, ∀ l : Fin 4, u '' (f k '' section34MarkedRibbon l) = u '' C k ∩
      ![As ∩ B,
        Bs ∩ A,
        As \ interior (B),
        Bs \ interior (A)] l)
    (hJC : ∀ k, ![J₀, J₁] k ⊆ interior (u '' C k))
    (hends : ∀ k, ∀ p ∈ spliceSquare, f k (p, 0) = f k (p, 1)) (a b : Fin 2 → Bool)
    (hquad : ∀ k, f k '' (section34CrossingQuadrant (a k) (b k) ×ˢ Icc (0 : ℝ) 1) =
      C k ∩ R.space) (hdis : Disjoint (C 0) (C 1)) :
    let J := (f 0 '' section34MarkedAxis) ∪ (f 1 '' section34MarkedAxis)
    let B := fun k => f k '' (section34CornerBase (a k) (b k) ×ˢ Icc (0 : ℝ) 1)
    ∃ (c : ℝ) (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
      (W : Set (EuclideanSpace ℝ (Fin 3)))
      (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)),
      0 < c ∧ c ≤ 1 ∧ L.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 2 L ∧
      L.space ⊆ frontier R.space ∩ (B 0 ∪ B 1) ∧ J ⊆ L.space ∧
      (∀ x ∈ J, L.space ∈ 𝓝[frontier R.space] x) ∧
      J = Function.invFunOn u P '' (J₀ ∪ J₁) ∧
      IsPolyhedron W ∧ W ⊆ interior P ∧ u '' W ⊆ interior S ∧
      IsPLHomeomorphOn ρ (frontier R.space ×ˢ Icc (0 : ℝ) c) W ∧
      (∀ x ∈ frontier R.space, ρ (x, 0) = x) ∧ W ∩ R.space = frontier R.space ∧
      MapsTo ρ (frontier R.space ×ˢ Ioc (0 : ℝ) c) (interior P \ R.space) ∧
      ∀ k, ∀ p ∈ section34CornerBase (a k) (b k), ∀ s ∈ Icc (0 : ℝ) 1,
        f k (p, s) ∈ L.space → ∀ t ∈ Icc (0 : ℝ) c,
          ρ (f k (p, s), t) = f k (section34CornerExteriorPush (a k) (b k) (p, t), s) ∧
          (u (ρ (f k (p, s), t)) ∈ As ↔
            p.2 = (if b k then t / 2 else -t / 2)) ∧
          (u (ρ (f k (p, s), t)) ∈ Bs ↔
            p.1 = (if a k then t / 2 else -t / 2)) := by
  obtain ⟨hRint, hX, hY, -, -, hclosedR, hregR, hconnR, hRX, hRY, hfrontR,
      hmodelData, -, -, haxisModel⟩ :=
    paired_filling_model_regions_of_cell_contacts hcellA hcellB hP hu R hR hsolid hRint
      hfront hcontactA hcontactB hJDF hC hCP hf haxis hfirst hsecond hpages hJC
  let O := interior P ∩ u ⁻¹' interior S
  have hO : IsOpen O :=
    (hu.continuousOn.mono interior_subset).isOpen_inter_preimage isOpen_interior isOpen_interior
  have hRO : frontier R.space ⊆ O := by
    intro x hx
    exact ⟨hRint (hclosedR.frontier_subset hx),
      hRS ⟨x, hclosedR.frontier_subset hx, rfl⟩⟩
  have hOnhds : O ∈ 𝓝ˢ[P] (frontier R.space) :=
    mem_nhdsSetWithin.mpr ⟨O, hO, hRO, inter_subset_left⟩
  obtain ⟨c, L, W, ρ, hc, hc1, hLfin, hL, hLB, hJL, hLnhds, hW, hWO,
      hρ, hzero, htrace, hpositive, hread⟩ :=
    exists_filling_boundary_exterior_collar_preserving_corners hP R hR hRint hf hends a b
      (fun k => (hmodelData k).1) (fun k => (hmodelData k).2.1)
      (fun k => (hmodelData k).2.2.1) hX hY hquad hRX hRY hfrontR
      (fun k => (hmodelData k).2.2.2) hdis hCP hOnhds
  obtain ⟨-, -, -, -, -, hboundary, -⟩ :=
    hu.filling_regions_of_cell_contacts hcellA hcellB hRint hclosedR hregR hconnR
      hfront hcontactA hcontactB hJDF
  refine ⟨c, L, W, ρ, hc, hc1, hLfin, hL, hLB, hJL, hLnhds, haxisModel,
    hW, hWO.trans inter_subset_left, ?_, hρ, hzero, htrace, hpositive, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hWO hx).2.2
  · intro k p hp s hs hpoint t ht
    have hm := hρ.bijOn.mapsTo
      (show (f k (p, s), t) ∈ frontier R.space ×ˢ Icc (0 : ℝ) c from ⟨(hLB hpoint).1, ht⟩)
    have hlocal := hboundary _ (hWO hm).1
    have hr := hread k p hp s hs hpoint t ht
    exact ⟨hr.1, hlocal.1.symm.trans hr.2.1, hlocal.2.symm.trans hr.2.2⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentFillingBoundaryCollar.lean ======
