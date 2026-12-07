-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Collar/RelativeExtension.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34FillingExteriorModel.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCornerNeighborhood.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PairedCornerCollarExterior.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34FillingBoundaryCollarExterior.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PairedCornerCollarModel.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ActualFillingBoundaryCollar.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.DerivedNeighborhoodSurgery
import Submission.DG.Topology.PiecewiseLinear.Section34AnnularCollarExtensionSupport
import Submission.DG.Topology.PiecewiseLinear.InteriorManifoldComplement
import Submission.DG.Topology.PiecewiseLinear.ExistsIsPLBallSupersetOfExteriorCompression
import Submission.DG.Topology.PiecewiseLinear.ManifoldSubcomplexBoundary
import Submission.DG.Topology.PiecewiseLinear.Section34CrossingCornerCollarExterior
import Submission.DG.Topology.PiecewiseLinear.CellMapTriangulation
import Submission.DG.Topology.PiecewiseLinear.PLHomeomorphGluing
import Submission.DG.Topology.PiecewiseLinear.Section34ActualFillingRegions
import Submission.DG.Topology.PiecewiseLinear.Section34CrossingModelRegions

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Collar/RelativeExtension.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_adapted_polyhedral_collar_base
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Geometry.SimplicialComplex ℝ E) [Finite H.faces]
    (hH : IsCombinatorialManifoldWithBoundary 2 H) {Z P : Set E}
    (hZ : IsPolyhedron Z) (hZH : Z ⊆ H.space) (hP : P ∈ 𝓝ˢ[H.space] Z) :
    ∃ H' L : Geometry.SimplicialComplex ℝ E, IsSubdivision H' H ∧
      H'.faces.Finite ∧ L.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 2 L ∧
      L.space ⊆ H.space ∩ P ∧ (∀ x ∈ Z, L.space ∈ 𝓝[H.space] x) ∧
      ∃ d : Finset {v : E // ({v} : Finset E) ∈ H'.faces},
        L.space = section34AnnularCollarBase H' d := by
  obtain ⟨O, hO, hZO, hOP⟩ := mem_nhdsSetWithin.mp hP
  obtain ⟨δ, hδ, hthick⟩ := hZ.isCompact.exists_cthickening_subset_open hO hZO
  obtain ⟨R, hRH, hRfin, hΓspace, -, hdiam⟩ :=
    exists_isSubdivision_restrict_space_diam_lt H hZ hZH hZ hZH hδ
  let _ : Finite R.faces := hRfin.to_subtype
  let Γ := PiecewiseLinear.restrict R Z
  let _ : Finite Γ.faces := (restrict_faces_finite R Z).to_subtype
  have hΓR : Γ.faces ⊆ R.faces := restrict_faces_subset R Z
  let L := PiecewiseLinear.derivedNeighborhood R Γ
  have hLH : L.space ⊆ H.space := (derivedNeighborhood_space_subset R Γ).trans hRH.space_eq.subset
  have hLO : L.space ⊆ O := by
    have h := derivedNeighborhood_space_subset_cthickening (K := R) (L := Γ) hdiam
    rw [show Γ.space = Z from hΓspace] at h
    exact h.trans hthick
  refine ⟨PiecewiseLinear.barycentricSubdivision R, L,
    (barycentricSubdivision_isSubdivision R).trans hRH,
    Set.toFinite _, derivedNeighborhood_faces_finite R Γ,
    (hH.of_isSubdivision hRH).derivedNeighborhood Γ,
    fun x hx => ⟨hLH hx, hOP ⟨hLO hx, hLH hx⟩⟩, ?_, ?_⟩
  · intro x hx
    rw [← hRH.space_eq]
    exact derivedNeighborhood_mem_nhdsWithin hΓR (hΓspace.symm.subset hx)
  · exact exists_selected_dual_cells_of_derived_neighborhood R Γ hΓR


open Classical in
theorem exists_relative_collar_extension_of_polyhedral_mark
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K H : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite H.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hH : IsCombinatorialManifoldWithBoundary 2 H)
    (hHK : H.space ⊆ (boundaryComplex 3 K).space) {Z P W₀ : Set E}
    (hZ : IsPolyhedron Z) (hZH : Z ⊆ H.space) (hP : P ∈ 𝓝ˢ[H.space] Z)
    {a b : ℝ} (hab : a < b) {ρ₀ : E × ℝ → E}
    (hρ₀ : IsPLHomeomorphOn ρ₀ (P ×ˢ Icc a b) W₀) (hW₀K : W₀ ⊆ K.space)
    (hbottom₀ : ∀ x ∈ P, ρ₀ (x, a) = x)
    (htrace₀ : W₀ ∩ (boundaryComplex 3 K).space = P) :
    ∃ (L : Geometry.SimplicialComplex ℝ E) (W : Set E) (ρ : E × ℝ → E)
      (R : Geometry.SimplicialComplex ℝ E),
      L.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 2 L ∧ L.space ⊆ H.space ∩ P ∧
      (∀ x ∈ Z, L.space ∈ 𝓝[H.space] x) ∧
      IsPolyhedron W ∧ W ⊆ K.space ∧ IsPLHomeomorphOn ρ (H.space ×ˢ Icc a b) W ∧
      EqOn ρ ρ₀ (L.space ×ˢ Icc a b) ∧ (∀ x ∈ H.space, ρ (x, a) = x) ∧
      W ∩ (boundaryComplex 3 K).space = H.space ∧
      MapsTo ρ (H.space ×ˢ Ioc a b) (K.space \ (boundaryComplex 3 K).space) ∧
      R.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 R ∧
      R.space = closure (K.space \ W) ∧
      W ∩ R.space ⊆ (boundaryComplex 3 R).space ∧
      (boundaryComplex 3 K).space ∩ R.space ⊆ (boundaryComplex 3 R).space := by
  obtain ⟨H', L, hH'H, hH'fin, hLfin, hL, hLP, hLnhds, d₀, hLspace⟩ :=
    hH.exists_adapted_polyhedral_collar_base H hZ hZH hP
  let _ : Finite H'.faces := hH'fin.to_subtype
  let _ : Finite L.faces := hLfin.to_subtype
  let W₁ := ρ₀ '' (L.space ×ˢ Icc a b)
  have hρ₁ : IsPLHomeomorphOn ρ₀ (L.space ×ˢ Icc a b) W₁ :=
    hρ₀.restrict ((isPolyhedron_space L).prod isHPolytope_Icc.isPolyhedron)
      (prod_mono (hLP.trans inter_subset_right) subset_rfl)
  have hW₁W₀ : W₁ ⊆ W₀ := (image_mono
    (prod_mono (hLP.trans inter_subset_right) subset_rfl)).trans hρ₀.image_eq.subset
  have hbottom₁ : ∀ x ∈ L.space, ρ₀ (x, a) = x := fun x hx => hbottom₀ x (hLP hx).2
  have htrace₁ : W₁ ∩ (boundaryComplex 3 K).space = L.space := by
    apply Subset.antisymm
    · rintro x ⟨⟨z, hz, hzx⟩, hxB⟩
      have hxP := htrace₀.subset ⟨hW₁W₀ ⟨z, hz, hzx⟩, hxB⟩
      have heq := hρ₀.bijOn.injOn ⟨(hLP hz.1).2, hz.2⟩ ⟨hxP, le_rfl, hab.le⟩
        (hzx.trans (hbottom₀ x hxP).symm)
      have hzx' : z.1 = x := congrArg Prod.fst heq
      exact hzx' ▸ hz.1
    · intro x hx
      exact ⟨⟨(x, a), ⟨hx, le_rfl, hab.le⟩, hbottom₁ x hx⟩, hHK (hLP hx).1⟩
  have hH'K : H'.space ⊆ (boundaryComplex 3 K).space := hH'H.space_eq ▸ hHK
  obtain ⟨W, ρ, R, hW, -, hWK, hρ, hfix, hbottom, htrace, hpositive,
    hRfin, hR, hRspace, hWR, hBR⟩ :=
    exists_annular_collar_extension_of_surface_initial_cells K H' L hK
      (hH.of_isSubdivision hH'H) hL hH'K d₀ hLspace hab (hW₁W₀.trans hW₀K) hρ₁
      hbottom₁ htrace₁
  rw [hH'H.space_eq] at hρ hbottom htrace hpositive
  exact ⟨L, W, ρ, R, hLfin, hL, hLP, hLnhds, hW, hWK, hρ, hfix, hbottom, htrace,
    hpositive, hRfin, hR, hRspace, hWR, hBR⟩


open Classical in
theorem exists_relative_collar_extension_of_polyhedral_mark_with_support
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K H : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite H.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hH : IsCombinatorialManifoldWithBoundary 2 H)
    (hHK : H.space ⊆ (boundaryComplex 3 K).space) {Z P W₀ O : Set E}
    (hZ : IsPolyhedron Z) (hZH : Z ⊆ H.space) (hP : P ∈ 𝓝ˢ[H.space] Z)
    (hO : O ∈ 𝓝ˢ[K.space] H.space) {a b : ℝ} (hab : a < b) {ρ₀ : E × ℝ → E}
    (hρ₀ : IsPLHomeomorphOn ρ₀ (P ×ˢ Icc a b) W₀) (hW₀K : W₀ ⊆ K.space)
    (hbottom₀ : ∀ x ∈ P, ρ₀ (x, a) = x)
    (htrace₀ : W₀ ∩ (boundaryComplex 3 K).space = P) :
    ∃ (c : ℝ) (L : Geometry.SimplicialComplex ℝ E) (W : Set E) (ρ : E × ℝ → E)
      (R : Geometry.SimplicialComplex ℝ E),
      a < c ∧ c ≤ b ∧ L.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 2 L ∧
      L.space ⊆ H.space ∩ P ∧
      (∀ x ∈ Z, L.space ∈ 𝓝[H.space] x) ∧
      IsPolyhedron W ∧ W ⊆ K.space ∩ O ∧ IsPLHomeomorphOn ρ (H.space ×ˢ Icc a c) W ∧
      EqOn ρ ρ₀ (L.space ×ˢ Icc a c) ∧ (∀ x ∈ H.space, ρ (x, a) = x) ∧
      W ∩ (boundaryComplex 3 K).space = H.space ∧
      MapsTo ρ (H.space ×ˢ Ioc a c) (K.space \ (boundaryComplex 3 K).space) ∧
      R.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 R ∧
      R.space = closure (K.space \ W) ∧
      W ∩ R.space ⊆ (boundaryComplex 3 R).space ∧
      (boundaryComplex 3 K).space ∩ R.space ⊆ (boundaryComplex 3 R).space := by
  obtain ⟨L, W, ρ, _, hLfin, hL, hLP, hLnhds, _, hWK, hρ, hfix, hbottom, htrace,
    hpositive, -⟩ :=
    exists_relative_collar_extension_of_polyhedral_mark K H hK hH hHK hZ hZH hP hab
      hρ₀ hW₀K hbottom₀ htrace₀
  obtain ⟨c, hac, hcb, hcO⟩ := exists_short_product_image_subset_of_compact
    (isPolyhedron_space H).isCompact hab hρ.isPiecewiseAffineOn.continuousOn
    (hρ.bijOn.mapsTo.mono_right hWK) (fun x hx => by rw [hbottom x hx]; exact hx) hO
  let W' := ρ '' (H.space ×ˢ Icc a c)
  have hsmall : H.space ×ˢ Icc a c ⊆ H.space ×ˢ Icc a b :=
    prod_mono subset_rfl (Icc_subset_Icc le_rfl hcb)
  have hρ' : IsPLHomeomorphOn ρ (H.space ×ˢ Icc a c) W' :=
    hρ.restrict ((isPolyhedron_space H).prod isHPolytope_Icc.isPolyhedron) hsmall
  have hW'W : W' ⊆ W := (image_mono hsmall).trans hρ.image_eq.subset
  have htrace' : W' ∩ (boundaryComplex 3 K).space = H.space := by
    apply Subset.antisymm
    · exact (inter_subset_inter_left _ hW'W).trans htrace.subset
    · intro x hx
      exact ⟨⟨(x, a), ⟨hx, le_rfl, hac.le⟩, hbottom x hx⟩, hHK hx⟩
  obtain ⟨_, R, -, hRfin, -, hR, -, hRspace, -, hWR, hBR⟩ :=
    exists_complement_of_surface_collar K H hK hH hac hρ' (hW'W.trans hWK) htrace'
  refine ⟨c, L, W', ρ, R, hac, hcb, hLfin, hL, hLP, hLnhds, ?_,
    fun x hx => ⟨hWK (hW'W hx), hcO hx⟩, hρ', ?_, hbottom, htrace', ?_,
    hRfin, hR, hRspace, hWR, hBR⟩
  · have hprod := (isPolyhedron_space H).prod (isHPolytope_Icc (a := a) (b := c)).isPolyhedron
    exact hprod.image_of_isPiecewiseAffineOn hρ'.isPiecewiseAffineOn hρ'.bijOn.injOn
  · exact hfix.mono (prod_mono subset_rfl (Icc_subset_Icc le_rfl hcb))
  · intro x hx
    exact hpositive ⟨hx.1, hx.2.1, hx.2.2.trans hcb⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Collar/RelativeExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34FillingExteriorModel.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem closure_sdiff_topology_of_regular_closed
    {E : Type*} [TopologicalSpace E] {P R : Set E}
    (hR : IsClosed R) (hreg : closure (interior R) = R)
    {x : E} (hx : x ∈ interior P) :
    (x ∈ closure (P \ R) ↔ x ∉ interior R) ∧
      (x ∈ interior (closure (P \ R)) ↔ x ∉ R) ∧
      (x ∈ frontier (closure (P \ R)) ↔ x ∈ frontier R) := by
  have hsub : closure (P \ R) ⊆ (interior R)ᶜ := by
    rw [← closure_compl]
    exact closure_mono (fun _ h => h.2)
  have hmem : x ∈ closure (P \ R) ↔ x ∉ interior R := by
    refine ⟨fun h => hsub h, fun h => ?_⟩
    have hxcl : x ∈ closure Rᶜ := by rwa [closure_compl]
    exact closure_mono (inter_subset_inter_left Rᶜ interior_subset)
      (isOpen_interior.inter_closure ⟨hx, hxcl⟩)
  have hint : x ∈ interior (closure (P \ R)) ↔ x ∉ R := by
    constructor
    · intro h
      have hh := interior_mono hsub h
      rwa [interior_compl, hreg] at hh
    · intro h
      apply interior_mono (subset_closure (s := P \ R))
      rw [sdiff_eq, interior_inter, interior_compl, hR.closure_eq]
      exact ⟨hx, h⟩
  refine ⟨hmem, hint, ?_⟩
  rw [frontier, isClosed_closure.closure_eq, mem_sdiff, hmem, hint,
    frontier, hR.closure_eq, mem_sdiff]
  tauto

open Classical in
theorem exists_section34_filling_exterior_model
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : IsPLBall 3 P)
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 3 R) (hRP : R.space ⊆ interior P) :
    ∃ K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)),
      K.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 K ∧
      K.space = closure (P \ R.space) ∧ K.space ⊆ P ∧
      frontier R.space ⊆ frontier K.space ∧
      ∀ x ∈ interior P,
        (x ∈ K.space ↔ x ∉ interior R.space) ∧
        (x ∈ interior K.space ↔ x ∉ R.space) ∧
        (x ∈ frontier K.space ↔ x ∈ frontier R.space) := by
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  obtain ⟨B, hBfin, hBspace⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite B.faces := hBfin.to_subtype
  have hB : IsCombinatorialManifoldWithBoundary 3 B :=
    (hBspace.symm ▸ hP).isCombinatorialManifoldWithBoundary
  have hRclosed := (isPolyhedron_space R).isClosed
  have hregR : closure (interior R.space) = R.space :=
    (closure_minimal interior_subset hRclosed).antisymm
      (hR.subset_closure_interior_space (by simp))
  have hdis : Disjoint R.space (boundaryComplex 3 B).space := by
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank (by simp) B hB, hBspace]
    exact disjoint_interior_frontier.mono_left hRP
  obtain ⟨K, hKfin, hK, hKspace⟩ :=
    hB.exists_isCombinatorialManifoldWithBoundary_closure_sdiff_of_disjoint_boundary hR
      (hBspace.symm ▸ hRP.trans interior_subset) hdis
  let _ : Finite K.faces := hKfin.to_subtype
  rw [hBspace] at hKspace
  have hread (x) (hx : x ∈ interior P) :
      (x ∈ K.space ↔ x ∉ interior R.space) ∧
      (x ∈ interior K.space ↔ x ∉ R.space) ∧
      (x ∈ frontier K.space ↔ x ∈ frontier R.space) := by
    rw [hKspace]
    exact closure_sdiff_topology_of_regular_closed hRclosed hregR hx
  refine ⟨K, hKfin, hK, hKspace, ?_, ?_, hread⟩
  · rw [hKspace]
    exact closure_minimal sdiff_subset hP.isPolyhedron.isClosed
  · intro x hx
    exact (hread x (hRP (hRclosed.frontier_subset hx))).2.2.mpr hx

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34FillingExteriorModel.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCornerNeighborhood.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem mem_corner_of_small_of_zero {a b : Bool} {p : ℝ × ℝ}
    (hp : p ∈ section34CrossingQuadrant a b)
    (hsmall : p ∈ Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2))
    (hzero : p.1 = 0 ∨ p.2 = 0) : p ∈ section34CornerBase a b := by
  rcases hzero with hx | hy
  · right
    refine ⟨hx, ?_⟩
    have hy := hp.2
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc] at hy ⊢ <;>
      exact ⟨by linarith [hsmall.2.1], by linarith [hsmall.2.2]⟩
  · left
    refine ⟨?_, hy⟩
    have hx := hp.1
    cases a <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc] at hx ⊢ <;>
      exact ⟨by linarith [hsmall.1.1], by linarith [hsmall.1.2]⟩

theorem IsCylindricalDiagram.crossing_corner_base_mem_nhdsSetWithin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (ℝ × ℝ) × ℝ → E} {C X Y R : Set E}
    (hf : IsCylindricalDiagram f spliceSquare C)
    (hends : ∀ p ∈ spliceSquare, f (p, 0) = f (p, 1)) (a b : Bool)
    (hfirst : f '' (section34MarkedRibbon 0 ∪ section34MarkedRibbon 2) = C ∩ frontier X)
    (hsecond : f '' (section34MarkedRibbon 1 ∪ section34MarkedRibbon 3) = C ∩ frontier Y)
    (hpages : ∀ i : Fin 4, f '' section34MarkedRibbon i = C ∩
      ![frontier X ∩ Y, frontier Y ∩ X, frontier X \ interior Y, frontier Y \ interior X] i)
    (hX : IsClosed X) (hY : IsClosed Y) (hR : IsClosed R)
    (hquad : f '' (section34CrossingQuadrant a b ×ˢ Icc (0 : ℝ) 1) = C ∩ R)
    (hfrontR : frontier R ⊆ frontier X ∪ frontier Y)
    (haxisC : f '' section34MarkedAxis ⊆ interior C) :
    f '' (section34CornerBase a b ×ˢ Icc (0 : ℝ) 1) ∈
      𝓝ˢ[frontier R] (f '' section34MarkedAxis) := by
  let V := Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)
  let Z := (spliceSquare \ V) ×ˢ Icc (0 : ℝ) 1
  have hV : IsOpen V := isOpen_Ioo.prod isOpen_Ioo
  have hZ : IsCompact Z :=
    ((isCompact_Icc.prod isCompact_Icc).diff hV).prod isCompact_Icc
  have hZC : Z ⊆ spliceCylinder := prod_mono sdiff_subset subset_rfl
  have himage : IsClosed (f '' Z) :=
    (hZ.image_of_continuousOn (hf.isPiecewiseAffineOn.continuousOn.mono hZC)).isClosed
  let O := interior C \ f '' Z
  have hO : IsOpen O := isOpen_interior.sdiff himage
  have haxisO : f '' section34MarkedAxis ⊆ O := by
    intro x hx
    refine ⟨haxisC hx, ?_⟩
    obtain ⟨p, hp, rfl⟩ := hx
    rintro ⟨q, hq, heq⟩
    have hpC := section34_marked_ribbon_subset_cylinder 0
      (section34_marked_axis_subset_ribbon 0 hp)
    have hqp := hf.fst_eq_of_eq_of_equal_ends hends (hZC hq) hpC heq
    have hp0 : p.1 = 0 := hp.1
    have hq0 : q.1 = 0 := hqp.trans hp0
    apply hq.1.2
    rw [hq0]
    norm_num [V]
  refine mem_nhdsSetWithin.mpr ⟨O, hO, haxisO, ?_⟩
  rintro x ⟨hxO, hxR⟩
  obtain ⟨p, hp, rfl⟩ := hquad.symm.subset ⟨interior_subset hxO.1, hR.frontier_subset hxR⟩
  have hpC : p ∈ spliceCylinder :=
    ⟨section34_crossing_quadrant_subset_square a b hp.1, hp.2⟩
  have hpV : p.1 ∈ V := by
    by_contra hn
    exact hxO.2 ⟨p, ⟨⟨hpC.1, hn⟩, hp.2⟩, rfl⟩
  have hread := hf.crossing_neighborhood_sign_readings hends hfirst hsecond hpages hX hY p hpC
  have hzero : p.1.1 = 0 ∨ p.1.2 = 0 := by
    rcases hfrontR hxR with hx | hy
    · right
      exact le_antisymm (le_of_not_gt fun h => hx.2 (hread.1.mpr h))
        (hread.2.1.mp (hX.frontier_subset hx))
    · left
      exact le_antisymm (le_of_not_gt fun h => hy.2 (hread.2.2.1.mpr h))
        (hread.2.2.2.mp (hY.frontier_subset hy))
  exact ⟨p, ⟨mem_corner_of_small_of_zero hp.1 hpV hzero, hp.2⟩, rfl⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCornerNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PairedCornerCollarExterior.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_paired_crossing_corner_exterior_collar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : Fin 2 → (ℝ × ℝ) × ℝ → E} {C : Fin 2 → Set E} {X Y R : Set E}
    (hf : ∀ k, IsCylindricalDiagram (f k) spliceSquare (C k))
    (hends : ∀ k, ∀ p ∈ spliceSquare, f k (p, 0) = f k (p, 1)) (a b : Fin 2 → Bool)
    (hfirst : ∀ k, f k '' (section34MarkedRibbon 0 ∪ section34MarkedRibbon 2) =
      C k ∩ frontier X)
    (hsecond : ∀ k, f k '' (section34MarkedRibbon 1 ∪ section34MarkedRibbon 3) =
      C k ∩ frontier Y)
    (hpages : ∀ k, ∀ i : Fin 4, f k '' section34MarkedRibbon i = C k ∩
      ![frontier X ∩ Y, frontier Y ∩ X, frontier X \ interior Y, frontier Y \ interior X] i)
    (hX : IsClosed X) (hY : IsClosed Y) (hR : IsClosed R)
    (hquad : ∀ k, f k '' (section34CrossingQuadrant (a k) (b k) ×ˢ Icc (0 : ℝ) 1) = C k ∩ R)
    (hcontactX : R ∩ frontier X ⊆ frontier R)
    (hcontactY : R ∩ frontier Y ⊆ frontier R)
    (hfrontR : frontier R ⊆ frontier X ∪ frontier Y)
    (haxisC : ∀ k, f k '' section34MarkedAxis ⊆ interior (C k))
    (hdis : Disjoint (C 0) (C 1)) :
    let L := fun k => section34CornerBase (a k) (b k)
    let B := fun k => f k '' (L k ×ˢ Icc (0 : ℝ) 1)
    let Q := fun k => section34CornerExteriorPush (a k) (b k) '' (L k ×ˢ Icc (0 : ℝ) 1)
    let W := fun k => f k '' (Q k ×ˢ Icc (0 : ℝ) 1)
    ∃ ρ : E × ℝ → E,
      IsPLHomeomorphOn ρ ((B 0 ∪ B 1) ×ˢ Icc (0 : ℝ) 1) (W 0 ∪ W 1) ∧
      IsPolyhedron (B 0 ∪ B 1) ∧ IsPolyhedron (W 0 ∪ W 1) ∧
      (∀ y ∈ B 0 ∪ B 1, ρ (y, 0) = y) ∧
      (∀ k, ∀ p ∈ L k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        ρ (f k (p, s), t) = f k (section34CornerExteriorPush (a k) (b k) (p, t), s)) ∧
      (∀ k, ρ '' (B k ×ˢ Icc (0 : ℝ) 1) = W k) ∧
      W 0 ∪ W 1 ⊆ (C 0 ∪ C 1) ∩ closure Rᶜ ∧ B 0 ∪ B 1 ⊆ frontier R ∧
      (W 0 ∪ W 1) ∩ R = B 0 ∪ B 1 ∧
      (W 0 ∪ W 1) ∩ frontier R = B 0 ∪ B 1 ∧
      (∀ y ∈ B 0 ∪ B 1, ∀ t ∈ Ioc (0 : ℝ) 1, ρ (y, t) ∉ R) ∧
      (∀ k, ∀ p ∈ L k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        (ρ (f k (p, s), t) ∈ frontier X ↔ p.2 = (if b k then t / 2 else -t / 2)) ∧
        (ρ (f k (p, s), t) ∈ frontier Y ↔ p.1 = (if a k then t / 2 else -t / 2))) ∧
      B 0 ∪ B 1 ∈ 𝓝ˢ[frontier R]
        ((f 0 '' section34MarkedAxis) ∪ (f 1 '' section34MarkedAxis)) := by
  let L := fun k => section34CornerBase (a k) (b k)
  let B := fun k => f k '' (L k ×ˢ Icc (0 : ℝ) 1)
  let Q := fun k => section34CornerExteriorPush (a k) (b k) '' (L k ×ˢ Icc (0 : ℝ) 1)
  let W := fun k => f k '' (Q k ×ˢ Icc (0 : ℝ) 1)
  have hex (k : Fin 2) := (hf k).exists_crossing_corner_collar_outside_filling (hends k)
    (a k) (b k) (hfirst k) (hsecond k) (hpages k) hX hY hR (hquad k)
    hcontactX hcontactY
  choose η hη hzero hconj hWC hWR hWbd hread using hex
  have hBpoly (k : Fin 2) : IsPolyhedron (B k) := by
    have hp : IsPolyhedron (L k ×ˢ Icc (0 : ℝ) 1) :=
      (section34_corner_base_isPolyhedron (a k) (b k)).prod
      isHPolytope_Icc.isPolyhedron
    have hsub : L k ×ˢ Icc (0 : ℝ) 1 ⊆ spliceCylinder :=
      prod_mono_left ((section34_corner_base_subset (a k) (b k)).trans
        (section34_crossing_quadrant_subset_square (a k) (b k)))
    exact ((hf k).isPiecewiseAffineOn.mono_of_isPolyhedron hp hsub).isPolyhedron_image hp
  have hBW (k : Fin 2) : B k ⊆ W k := by
    intro y hy
    exact hzero k y hy ▸ (hη k).bijOn.mapsTo ⟨hy, by norm_num⟩
  have hBd : Disjoint (B 0 ×ˢ Icc (0 : ℝ) 1) (B 1 ×ˢ Icc (0 : ℝ) 1) := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    exact disjoint_left.mp hdis (hWC 0 (hBW 0 hz.1)).1 (hWC 1 (hBW 1 hz'.1)).1
  have hWd : Disjoint (W 0) (W 1) :=
    hdis.mono ((hWC 0).trans inter_subset_left) ((hWC 1).trans inter_subset_left)
  obtain ⟨ρ, hρ, hρ₀, hρ₁⟩ := exists_isPLHomeomorphOn_union
    ((hBpoly 0).prod isHPolytope_Icc.isPolyhedron)
    ((hBpoly 1).prod isHPolytope_Icc.isPolyhedron) (hη 0) (hη 1)
    (by rw [hBd.inter_eq]; exact eqOn_empty _ _)
    (by intro y hy; rw [hWd.inter_eq] at hy; exact hy.elim)
  rw [← union_prod] at hρ
  have heq (k : Fin 2) : EqOn ρ (η k) (B k ×ˢ Icc (0 : ℝ) 1) := by
    fin_cases k
    · exact hρ₀
    · exact hρ₁
  have hρzero (y : E) (hy : y ∈ B 0 ∪ B 1) : ρ (y, 0) = y := by
    rcases hy with hy | hy
    · exact (hρ₀ ⟨hy, by norm_num⟩).trans (hzero 0 y hy)
    · exact (hρ₁ ⟨hy, by norm_num⟩).trans (hzero 1 y hy)
  have hWsub : W 0 ∪ W 1 ⊆ (C 0 ∪ C 1) ∩ closure Rᶜ := by
    rintro x (hx | hx)
    · exact ⟨Or.inl (hWC 0 hx).1, (hWC 0 hx).2⟩
    · exact ⟨Or.inr (hWC 1 hx).1, (hWC 1 hx).2⟩
  have hWfront : (W 0 ∪ W 1) ∩ frontier R = B 0 ∪ B 1 := by
    rw [union_inter_distrib_right, hWbd 0, hWbd 1]
  have hWcontact : (W 0 ∪ W 1) ∩ R = B 0 ∪ B 1 := by
    rw [union_inter_distrib_right, hWR 0, hWR 1]
  have hBfront : B 0 ∪ B 1 ⊆ frontier R :=
    hWfront.symm.subset.trans inter_subset_right
  have hBunion := (hBpoly 0).union (hBpoly 1)
  have hWpoly : IsPolyhedron (W 0 ∪ W 1) := by
    rw [← hρ.image_eq]
    exact (hBunion.prod isHPolytope_Icc.isPolyhedron).image_of_isPiecewiseAffineOn
      hρ.isPiecewiseAffineOn hρ.bijOn.injOn
  refine ⟨ρ, hρ, hBunion, hWpoly, hρzero, ?_, ?_, hWsub, hBfront, hWcontact,
    hWfront, ?_, ?_, ?_⟩
  · intro k p hp s hs t ht
    exact (heq k (show (f k (p, s), t) ∈ B k ×ˢ Icc (0 : ℝ) 1 from
      ⟨mem_image_of_mem (f k) ⟨hp, hs⟩, ht⟩)).trans
      (hconj k p hp s hs t ht)
  · exact fun k => (heq k).image_eq.trans (hη k).image_eq
  · intro y hy t ht
    have hyW := hρ.bijOn.mapsTo
      (show (y, t) ∈ (B 0 ∪ B 1) ×ˢ Icc (0 : ℝ) 1 from ⟨hy, ht.1.le, ht.2⟩)
    intro hyR
    have hyB := hWcontact.subset ⟨hyW, hyR⟩
    have he := hρ.bijOn.injOn ⟨hy, ht.1.le, ht.2⟩
      (show (ρ (y, t), 0) ∈ (B 0 ∪ B 1) ×ˢ Icc (0 : ℝ) 1 from
        ⟨hyB, by norm_num⟩) (hρzero _ hyB).symm
    exact ht.1.ne' (congrArg Prod.snd he)
  · intro k p hp s hs t ht
    rw [heq k (show (f k (p, s), t) ∈ B k ×ˢ Icc (0 : ℝ) 1 from
      ⟨mem_image_of_mem (f k) ⟨hp, hs⟩, ht⟩)]
    exact hread k p hp s hs t ht
  · have hn (k : Fin 2) := (hf k).crossing_corner_base_mem_nhdsSetWithin (hends k)
      (a k) (b k) (hfirst k) (hsecond k) (hpages k) hX hY hR (hquad k) hfrontR (haxisC k)
    obtain ⟨V₀, hV₀, haxis₀, hVB₀⟩ := mem_nhdsSetWithin.mp (hn 0)
    obtain ⟨V₁, hV₁, haxis₁, hVB₁⟩ := mem_nhdsSetWithin.mp (hn 1)
    refine mem_nhdsSetWithin.mpr ⟨V₀ ∪ V₁, hV₀.union hV₁,
      union_subset_union haxis₀ haxis₁, ?_⟩
    rintro x ⟨hx | hx, hxR⟩
    · exact Or.inl (hVB₀ ⟨hx, hxR⟩)
    · exact Or.inr (hVB₁ ⟨hx, hxR⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PairedCornerCollarExterior.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34FillingBoundaryCollarExterior.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem exists_filling_boundary_exterior_collar_preserving_corners
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : IsPLBall 3 P)
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 3 R) (hRP : R.space ⊆ interior P)
    {f : Fin 2 → (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    {C : Fin 2 → Set (EuclideanSpace ℝ (Fin 3))} {X Y O : Set (EuclideanSpace ℝ (Fin 3))}
    (hf : ∀ k, IsCylindricalDiagram (f k) spliceSquare (C k))
    (hends : ∀ k, ∀ p ∈ spliceSquare, f k (p, 0) = f k (p, 1)) (a b : Fin 2 → Bool)
    (hfirst : ∀ k, f k '' (section34MarkedRibbon 0 ∪ section34MarkedRibbon 2) =
      C k ∩ frontier X)
    (hsecond : ∀ k, f k '' (section34MarkedRibbon 1 ∪ section34MarkedRibbon 3) =
      C k ∩ frontier Y)
    (hpages : ∀ k, ∀ i : Fin 4, f k '' section34MarkedRibbon i = C k ∩
      ![frontier X ∩ Y, frontier Y ∩ X, frontier X \ interior Y, frontier Y \ interior X] i)
    (hX : IsClosed X) (hY : IsClosed Y)
    (hquad : ∀ k, f k '' (section34CrossingQuadrant (a k) (b k) ×ˢ Icc (0 : ℝ) 1) =
      C k ∩ R.space)
    (hcontactX : R.space ∩ frontier X ⊆ frontier R.space)
    (hcontactY : R.space ∩ frontier Y ⊆ frontier R.space)
    (hfrontR : frontier R.space ⊆ frontier X ∪ frontier Y)
    (haxisC : ∀ k, f k '' section34MarkedAxis ⊆ interior (C k))
    (hdis : Disjoint (C 0) (C 1)) (hCP : ∀ k, C k ⊆ interior P)
    (hO : O ∈ 𝓝ˢ[P] (frontier R.space)) :
    let J := (f 0 '' section34MarkedAxis) ∪ (f 1 '' section34MarkedAxis)
    let B := fun k => f k '' (section34CornerBase (a k) (b k) ×ˢ Icc (0 : ℝ) 1)
    ∃ (c : ℝ) (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
      (W : Set (EuclideanSpace ℝ (Fin 3)))
      (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)),
      0 < c ∧ c ≤ 1 ∧ L.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 2 L ∧
      L.space ⊆ frontier R.space ∩ (B 0 ∪ B 1) ∧ J ⊆ L.space ∧
      (∀ x ∈ J, L.space ∈ 𝓝[frontier R.space] x) ∧
      IsPolyhedron W ∧ W ⊆ interior P ∩ O ∧
      IsPLHomeomorphOn ρ (frontier R.space ×ˢ Icc (0 : ℝ) c) W ∧
      (∀ x ∈ frontier R.space, ρ (x, 0) = x) ∧ W ∩ R.space = frontier R.space ∧
      MapsTo ρ (frontier R.space ×ˢ Ioc (0 : ℝ) c) (interior P \ R.space) ∧
      ∀ k, ∀ p ∈ section34CornerBase (a k) (b k), ∀ s ∈ Icc (0 : ℝ) 1,
        f k (p, s) ∈ L.space → ∀ t ∈ Icc (0 : ℝ) c,
          ρ (f k (p, s), t) = f k (section34CornerExteriorPush (a k) (b k) (p, t), s) ∧
          (ρ (f k (p, s), t) ∈ frontier X ↔ p.2 = (if b k then t / 2 else -t / 2)) ∧
          (ρ (f k (p, s), t) ∈ frontier Y ↔ p.1 = (if a k then t / 2 else -t / 2)) := by
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  let J := (f 0 '' section34MarkedAxis) ∪ (f 1 '' section34MarkedAxis)
  let B := fun k => f k '' (section34CornerBase (a k) (b k) ×ˢ Icc (0 : ℝ) 1)
  let V := fun k => f k '' ((section34CornerExteriorPush (a k) (b k) ''
    (section34CornerBase (a k) (b k) ×ˢ Icc (0 : ℝ) 1)) ×ˢ Icc (0 : ℝ) 1)
  have hRc := (isPolyhedron_space R).isClosed
  obtain ⟨K, hKfin, hK, -, hKP, hRK, hreadK⟩ :=
    exists_section34_filling_exterior_model hP R hR hRP
  let _ : Finite K.faces := hKfin.to_subtype
  have hKfront : (boundaryComplex 3 K).space = frontier K.space :=
    (frontier_space_eq_boundaryComplex_space_of_finrank (by simp) K hK).symm
  obtain ⟨ρ₀, hρ₀, -, -, hbottom₀, hconj, -, hW₀C, hBfront, -, htrace₀, -, hread₀, hbase⟩ :=
    exists_paired_crossing_corner_exterior_collar hf hends a b hfirst hsecond hpages hX hY
      hRc hquad hcontactX hcontactY hfrontR haxisC hdis
  have hW₀P := hW₀C.trans (inter_subset_left.trans (union_subset (hCP 0) (hCP 1)))
  have hW₀K := fun y hy => (hreadK y (hW₀P hy)).1.mpr
    (by simpa only [closure_compl, mem_compl_iff] using (hW₀C hy).2)
  have htraceK : (V 0 ∪ V 1) ∩ (boundaryComplex 3 K).space = B 0 ∪ B 1 := by
    rw [hKfront]
    apply Subset.antisymm
    · intro y hy
      exact htrace₀.subset ⟨hy.1, (hreadK y (hW₀P hy.1)).2.2.mp hy.2⟩
    · intro y hy
      have hm := htrace₀.symm.subset hy
      exact ⟨hm.1, hRK hm.2⟩
  have hzero (k : Fin 2) : (0 : ℝ × ℝ) ∈ section34CornerBase (a k) (b k) := by
    cases a k <;> cases b k <;> norm_num [section34CornerBase]
  have hJB (k : Fin 2) : f k '' section34MarkedAxis ⊆ B k :=
    image_mono (prod_mono (singleton_subset_iff.mpr (hzero k)) subset_rfl)
  have hJfront : J ⊆ frontier R.space := (union_subset_union (hJB 0) (hJB 1)).trans hBfront
  have haxis : IsPolyhedron section34MarkedAxis :=
    (isHPolytope_singleton (0 : ℝ × ℝ)).isPolyhedron.prod isHPolytope_Icc.isPolyhedron
  have haxissub : section34MarkedAxis ⊆ spliceCylinder :=
    (section34_marked_axis_subset_ribbon 0).trans (section34_marked_ribbon_subset_cylinder 0)
  have hJpoly (k : Fin 2) : IsPolyhedron (f k '' section34MarkedAxis) :=
    ((hf k).isPiecewiseAffineOn.mono_of_isPolyhedron haxis haxissub).isPolyhedron_image haxis
  let H := boundaryComplex 3 R
  let _ : Finite H.faces := (boundaryComplex_faces_finite 3 R).to_subtype
  have hH : IsCombinatorialManifoldWithBoundary 2 H :=
    (isCombinatorialManifold_boundaryComplex R hR).isCombinatorialManifoldWithBoundary
  have hHspace : H.space = frontier R.space :=
    (frontier_space_eq_boundaryComplex_space_of_finrank (by simp) R hR).symm
  have hHK : H.space ⊆ (boundaryComplex 3 K).space := by
    rw [hHspace, hKfront]
    exact hRK
  have hOK : O ∩ interior P ∈ 𝓝ˢ[K.space] H.space := by
    obtain ⟨V, hV, hRV, hVP⟩ := mem_nhdsSetWithin.mp hO
    refine mem_nhdsSetWithin.mpr ⟨V ∩ interior P, hV.inter isOpen_interior, ?_, ?_⟩
    · intro x hx
      exact ⟨hRV (hHspace.subset hx), hRP (hRc.frontier_subset (hHspace.subset hx))⟩
    · intro x hx
      exact ⟨hVP ⟨hx.1.1, hKP hx.2⟩, hx.1.2⟩
  obtain ⟨c, L, W, ρ, _, hc, hc1, hLfin, hL, hLB, hLnhds, hW, hWO, hρ, hfix,
    hbottom, htrace, hpositive, -⟩ :=
    exists_relative_collar_extension_of_polyhedral_mark_with_support K H hK hH hHK
      ((hJpoly 0).union (hJpoly 1)) (by rw [hHspace]; exact hJfront)
      (by rw [hHspace]; exact hbase) hOK (by norm_num : (0 : ℝ) < 1)
      hρ₀ hW₀K hbottom₀ htraceK
  rw [hHspace] at hLB hLnhds hρ hbottom htrace hpositive
  have hfrontW : frontier R.space ⊆ W := htrace.symm.subset.trans inter_subset_left
  have hWR : W ∩ R.space = frontier R.space := by
    apply Subset.antisymm
    · intro x hx
      exact ⟨subset_closure hx.2, (hreadK x (hWO hx.1).2.2).1.mp (hWO hx.1).1⟩
    · exact subset_inter hfrontW hRc.frontier_subset
  refine ⟨c, L, W, ρ, hc, hc1, hLfin, hL, hLB,
    fun x hx => mem_of_mem_nhdsWithin (hJfront hx) (hLnhds x hx), hLnhds,
    hW, fun x hx => ⟨(hWO hx).2.2, (hWO hx).2.1⟩, hρ, hbottom, hWR, ?_, ?_⟩
  · intro z hz
    have hm := hpositive hz
    have hp := (hWO (hρ.bijOn.mapsTo ⟨hz.1, hz.2.1.le, hz.2.2⟩)).2.2
    refine ⟨hp, (hreadK _ hp).2.1.mp ?_⟩
    apply (mem_interior_iff_notMem_frontier hm.1).mpr
    rw [← hKfront]
    exact hm.2
  · intro k p hp s hs hLps t ht
    have he : ρ (f k (p, s), t) = ρ₀ (f k (p, s), t) := hfix ⟨hLps, ht⟩
    refine ⟨he.trans (hconj k p hp s hs t ⟨ht.1, ht.2.trans hc1⟩), ?_⟩
    rw [he]
    exact hread₀ k p hp s hs t ⟨ht.1, ht.2.trans hc1⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34FillingBoundaryCollarExterior.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PairedCornerCollarModel.lean ======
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
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem section34_paired_filling_model_regions
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M₂}
    (hP : IsPLBall 3 P) (hu : IsPLHomeomorphInto 3 u P)
    (hmodel : u '' P = G (ends e).1 '' Cc (ends e).1)
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 3 R)
    (hsolid : IsTopologicalSolidTorus R.space) (hRP : R.space ⊆ P)
    (hRT : u '' R.space ⊆ Tp e) {D F : Set M₂}
    (hfront : u '' frontier R.space = D ∪ F)
    (hcontactA : G (ends e).1 '' CpBd (ends e).1 ∩ u '' R.space = F)
    (hcontactB : G (ends e).2 '' CpBd (ends e).2 ∩ u '' R.space = D)
    {i j : ℕ} (hJDF : Pg e i ∪ Pg e j ⊆ D ∩ F)
    {C : Fin 2 → Set (EuclideanSpace ℝ (Fin 3))}
    {f : Fin 2 → (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hC : ∀ k, IsPolyhedron (C k)) (hCP : ∀ k, C k ⊆ interior P)
    (hf : ∀ k, IsCylindricalDiagram (f k) spliceSquare (C k))
    (haxis : ∀ k, u '' (f k '' section34MarkedAxis) = ![Pg e i, Pg e j] k)
    (hfirst : ∀ k, u '' (f k '' (section34MarkedRibbon 0 ∪ section34MarkedRibbon 2)) =
      u '' C k ∩ G (ends e).1 '' CpBd (ends e).1)
    (hsecond : ∀ k, u '' (f k '' (section34MarkedRibbon 1 ∪ section34MarkedRibbon 3)) =
      u '' C k ∩ G (ends e).2 '' CpBd (ends e).2)
    (hpages : ∀ k, ∀ l : Fin 4, u '' (f k '' section34MarkedRibbon l) = u '' C k ∩
      ![G (ends e).1 '' CpBd (ends e).1 ∩ G (ends e).2 '' Cp (ends e).2,
        G (ends e).2 '' CpBd (ends e).2 ∩ G (ends e).1 '' Cp (ends e).1,
        G (ends e).1 '' CpBd (ends e).1 \ interior (G (ends e).2 '' Cp (ends e).2),
        G (ends e).2 '' CpBd (ends e).2 \ interior (G (ends e).1 '' Cp (ends e).1)] l)
    (hJC : ∀ k, ![Pg e i, Pg e j] k ⊆ interior (u '' C k)) :
    let X := closure (interior (P ∩ u ⁻¹' (G (ends e).1 '' Cp (ends e).1)))
    let Y := closure (interior (P ∩ u ⁻¹' (G (ends e).2 '' Cp (ends e).2)))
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
      Z = Function.invFunOn u P '' (Pg e i ∪ Pg e j) := by
  let X := closure (interior (P ∩ u ⁻¹' (G (ends e).1 '' Cp (ends e).1)))
  let Y := closure (interior (P ∩ u ⁻¹' (G (ends e).2 '' Cp (ends e).2)))
  let τ := Function.invFunOn u P
  have hleft : LeftInvOn τ u P := hu.injOn.leftInvOn_invFunOn
  obtain ⟨hRint, hX, hY, hregX, hregY, -, hclosedR, hregR, hconnR, -, -, hRX, hRY, hFR, -⟩ :=
    section34_actual_filling_regions hprep hpack e hu hmodel R hR hsolid hRP hRT
      hfront hcontactA hcontactB (subset_union_left.trans hJDF)
  obtain ⟨-, -, -, -, hCp, -⟩ := hprep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hGp, -⟩ := hpack
  have hcellA := (hCp (ends e).1).image (hGp (ends e).1)
  have hcellB := (hCp (ends e).2).image (hGp (ends e).2)
  have hregA : closure (interior (G (ends e).1 '' Cp (ends e).1)) =
      G (ends e).1 '' Cp (ends e).1 := by
    rw [← hcellA.sdiff_boundary_eq_interior]
    exact hcellA.closure_sdiff_boundary
  have hregB : closure (interior (G (ends e).2 '' Cp (ends e).2)) =
      G (ends e).2 '' Cp (ends e).2 := by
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
  have haxisBack (k : Fin 2) : f k '' section34MarkedAxis = τ '' (![Pg e i, Pg e j] k) := by
    rw [← haxis k, image_image]
    symm
    exact (image_congr fun x hx => hleft (interior_subset (hCP k (haxisIn k hx)))).trans
      (image_id' _)
  have haxisFront (k : Fin 2) : f k '' section34MarkedAxis ⊆ frontier R.space := by
    intro x hx
    have hux := (haxis k).subset (mem_image_of_mem u hx)
    have hJ : ![Pg e i, Pg e j] k ⊆ D ∩ F := by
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
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PairedCornerCollarModel.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ActualFillingBoundaryCollar.lean ======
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
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem exists_section34_actual_filling_boundary_exterior_collar
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M₂}
    (hP : IsPLBall 3 P) (hu : IsPLHomeomorphInto 3 u P)
    (hmodel : u '' P = G (ends e).1 '' Cc (ends e).1)
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 3 R)
    (hsolid : IsTopologicalSolidTorus R.space) (hRP : R.space ⊆ P)
    (hRT : u '' R.space ⊆ Tp e) {D F : Set M₂}
    (hfront : u '' frontier R.space = D ∪ F)
    (hcontactA : G (ends e).1 '' CpBd (ends e).1 ∩ u '' R.space = F)
    (hcontactB : G (ends e).2 '' CpBd (ends e).2 ∩ u '' R.space = D)
    {i j : ℕ} (hJDF : Pg e i ∪ Pg e j ⊆ D ∩ F)
    {C : Fin 2 → Set (EuclideanSpace ℝ (Fin 3))}
    {f : Fin 2 → (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hC : ∀ k, IsPolyhedron (C k)) (hCP : ∀ k, C k ⊆ interior P)
    (hf : ∀ k, IsCylindricalDiagram (f k) spliceSquare (C k))
    (haxis : ∀ k, u '' (f k '' section34MarkedAxis) = ![Pg e i, Pg e j] k)
    (hfirst : ∀ k, u '' (f k '' (section34MarkedRibbon 0 ∪ section34MarkedRibbon 2)) =
      u '' C k ∩ G (ends e).1 '' CpBd (ends e).1)
    (hsecond : ∀ k, u '' (f k '' (section34MarkedRibbon 1 ∪ section34MarkedRibbon 3)) =
      u '' C k ∩ G (ends e).2 '' CpBd (ends e).2)
    (hpages : ∀ k, ∀ l : Fin 4, u '' (f k '' section34MarkedRibbon l) = u '' C k ∩
      ![G (ends e).1 '' CpBd (ends e).1 ∩ G (ends e).2 '' Cp (ends e).2,
        G (ends e).2 '' CpBd (ends e).2 ∩ G (ends e).1 '' Cp (ends e).1,
        G (ends e).1 '' CpBd (ends e).1 \ interior (G (ends e).2 '' Cp (ends e).2),
        G (ends e).2 '' CpBd (ends e).2 \ interior (G (ends e).1 '' Cp (ends e).1)] l)
    (hJC : ∀ k, ![Pg e i, Pg e j] k ⊆ interior (u '' C k))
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
      J = Function.invFunOn u P '' (Pg e i ∪ Pg e j) ∧
      IsPolyhedron W ∧ W ⊆ interior P ∧ u '' W ⊆ interior (Sp e) ∧
      IsPLHomeomorphOn ρ (frontier R.space ×ˢ Icc (0 : ℝ) c) W ∧
      (∀ x ∈ frontier R.space, ρ (x, 0) = x) ∧ W ∩ R.space = frontier R.space ∧
      MapsTo ρ (frontier R.space ×ˢ Ioc (0 : ℝ) c) (interior P \ R.space) ∧
      ∀ k, ∀ p ∈ section34CornerBase (a k) (b k), ∀ s ∈ Icc (0 : ℝ) 1,
        f k (p, s) ∈ L.space → ∀ t ∈ Icc (0 : ℝ) c,
          ρ (f k (p, s), t) = f k (section34CornerExteriorPush (a k) (b k) (p, t), s) ∧
          (u (ρ (f k (p, s), t)) ∈ G (ends e).1 '' CpBd (ends e).1 ↔
            p.2 = (if b k then t / 2 else -t / 2)) ∧
          (u (ρ (f k (p, s), t)) ∈ G (ends e).2 '' CpBd (ends e).2 ↔
            p.1 = (if a k then t / 2 else -t / 2)) := by
  obtain ⟨hRint, hX, hY, -, -, hclosedR, -, -, hRX, hRY, hfrontR,
      hmodelData, -, -, haxisModel⟩ :=
    section34_paired_filling_model_regions hprep hpack e hP hu hmodel R hR hsolid hRP hRT
      hfront hcontactA hcontactB hJDF hC hCP hf haxis hfirst hsecond hpages hJC
  let O := interior P ∩ u ⁻¹' interior (Sp e)
  have hO : IsOpen O :=
    (hu.continuousOn.mono interior_subset).isOpen_inter_preimage isOpen_interior isOpen_interior
  have hRO : frontier R.space ⊆ O := by
    intro x hx
    exact ⟨hRint (hclosedR.frontier_subset hx),
      section34_inner_tube_subset_interior_outer hprep hpack e
        (hRT ⟨x, hclosedR.frontier_subset hx, rfl⟩)⟩
  have hOnhds : O ∈ 𝓝ˢ[P] (frontier R.space) :=
    mem_nhdsSetWithin.mpr ⟨O, hO, hRO, inter_subset_left⟩
  obtain ⟨c, L, W, ρ, hc, hc1, hLfin, hL, hLB, hJL, hLnhds, hW, hWO,
      hρ, hzero, htrace, hpositive, hread⟩ :=
    exists_filling_boundary_exterior_collar_preserving_corners hP R hR hRint hf hends a b
      (fun k => (hmodelData k).1) (fun k => (hmodelData k).2.1)
      (fun k => (hmodelData k).2.2.1) hX hY hquad hRX hRY hfrontR
      (fun k => (hmodelData k).2.2.2) hdis hCP hOnhds
  obtain ⟨-, -, -, -, -, hboundary, -⟩ :=
    section34_actual_filling_regions hprep hpack e hu hmodel R hR hsolid hRP hRT
      hfront hcontactA hcontactB (subset_union_left.trans hJDF)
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
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ActualFillingBoundaryCollar.lean ======
