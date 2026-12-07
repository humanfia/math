-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularCollarExtensionPrism.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularCollarExtensionComplement.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularCollarExtension.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularCollarExtensionInitial.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularCollarExtensionAdaptation.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularCollarExtensionRelative.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularCollarExtensionSupport.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.BicollarBands
import Submission.DG.Topology.PiecewiseLinear.ManifoldSubcomplexBoundary
import Submission.DG.Topology.PiecewiseLinear.SurfaceCollar
import Submission.DG.Topology.PiecewiseLinear.ManifoldInteriorDensity
import Submission.DG.Topology.PiecewiseLinear.Exhaustion
import Submission.DG.Topology.PiecewiseLinear.SubcomplexMesh

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularCollarExtensionPrism.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem isCombinatorialManifoldWithBoundary_surface_prism
    {L : Geometry.SimplicialComplex ℝ E} [Finite L.faces]
    (hL : IsCombinatorialManifoldWithBoundary 2 L) {a b : ℝ} (hab : a < b)
    (T : Geometry.SimplicialComplex ℝ (E × ℝ)) [Finite T.faces]
    (hT : T.space = L.space ×ˢ Icc a b) :
    IsCombinatorialManifoldWithBoundary 3 T := by
  apply isCombinatorialManifoldWithBoundary_of_isPLBall_neighborhoods T
  intro p hp
  rw [hT] at hp ⊢
  obtain ⟨D, hD, hDL, hDnhds⟩ :=
    hL.exists_isPLBall_subset_of_mem_nhdsWithin hp.1 (U := univ) Filter.univ_mem
  refine ⟨D ×ˢ Icc a b, isPLBall_three_prod hD (isPLBall_Icc hab),
    prod_mono (hDL.trans inter_subset_left) subset_rfl, ?_⟩
  rw [show p = (p.1, p.2) from rfl, nhdsWithin_prod_eq]
  exact Filter.prod_mem_prod hDnhds self_mem_nhdsWithin

open Classical in
theorem boundaryComplex_space_surface_prism [d : DecidableEq (E × ℝ)]
    {L : Geometry.SimplicialComplex ℝ E} [Finite L.faces]
    (hL : IsCombinatorialManifoldWithBoundary 2 L) {a b : ℝ} (hab : a < b)
    (T : Geometry.SimplicialComplex ℝ (E × ℝ)) [Finite T.faces]
    (hT : T.space = L.space ×ˢ Icc a b) :
    (boundaryComplex 3 T).space =
      L.space ×ˢ {a, b} ∪ (boundaryComplex 2 L).space ×ˢ Icc a b := by
  have hd : d = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst hd
  let _ : DecidableEq (E × ℝ) := fun x y => Classical.propDecidable (x = y)
  have hTm := isCombinatorialManifoldWithBoundary_surface_prism hL hab T hT
  have key : ∀ y ∈ L.space, ∀ t ∈ Icc a b,
      ((y, t) ∈ (boundaryComplex 3 T).space ↔
        (t = a ∨ t = b) ∨ y ∈ (boundaryComplex 2 L).space) := by
    intro y hy t ht
    obtain ⟨D, hD, hDL, hDnhds⟩ :=
      hL.exists_isPLBall_subset_of_mem_nhdsWithin hy (U := univ) Filter.univ_mem
    have hDL' : D ⊆ L.space := hDL.trans inter_subset_left
    have hyD : y ∈ D := mem_of_mem_nhdsWithin hy hDnhds
    obtain ⟨Dc, hDcfin, hDcspace⟩ := hD.isPolyhedron.exists_simplicialComplex
    let _ : Finite Dc.faces := hDcfin.to_subtype
    have hDc : IsPLBall 2 Dc.space := hDcspace.symm ▸ hD
    have hprism : IsPLBall 3 (D ×ˢ Icc a b) := isPLBall_three_prod hD (isPLBall_Icc hab)
    obtain ⟨TD, hTDfin, hTDspace⟩ := hprism.isPolyhedron.exists_simplicialComplex
    let _ : Finite TD.faces := hTDfin.to_subtype
    have hTD : IsCombinatorialManifoldWithBoundary 3 TD :=
      IsPLBall.isCombinatorialManifoldWithBoundary (hTDspace.symm ▸ hprism)
    have hTDT : TD.space ⊆ T.space := by
      rw [hTDspace, hT]
      exact prod_mono hDL' subset_rfl
    have hzTD : (y, t) ∈ TD.space := by
      rw [hTDspace]
      exact ⟨hyD, ht⟩
    have hnhds : TD.space ∈ 𝓝[T.space] (y, t) := by
      rw [hTDspace, hT, nhdsWithin_prod_eq]
      exact Filter.prod_mem_prod hDnhds self_mem_nhdsWithin
    have h1 := mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin
      T TD hTm hTD hTDT hzTD hnhds
    have h2 : (boundaryComplex 3 TD).space =
        Dc.space ×ˢ {a, b} ∪ (boundaryComplex 2 Dc).space ×ˢ Icc a b :=
      boundaryComplex_space_prism Dc hDc hab TD (by rw [hTDspace, hDcspace])
    have hDcL : Dc.space ⊆ L.space := by rw [hDcspace]; exact hDL'
    have hyDc : y ∈ Dc.space := by rw [hDcspace]; exact hyD
    have hDcnhds : Dc.space ∈ 𝓝[L.space] y := by rw [hDcspace]; exact hDnhds
    have hyB := mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin
      L Dc hL hDc.isCombinatorialManifoldWithBoundary hDcL hyDc hDcnhds
    change (y, t) ∈ (boundaryComplex 3 TD).space ↔
      (y, t) ∈ (boundaryComplex 3 T).space at h1
    change y ∈ (boundaryComplex 2 Dc).space ↔ y ∈ (boundaryComplex 2 L).space at hyB
    rw [← h1, h2]
    simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff,
      hyDc, true_and, ht, and_true, hyB]
  ext ⟨y, t⟩
  constructor
  · intro h
    have hz := boundaryComplex_space_subset 3 T h
    rw [hT] at hz
    rcases (key y hz.1 t hz.2).mp h with ht | hy
    · exact Or.inl ⟨hz.1, ht⟩
    · exact Or.inr ⟨hy, hz.2⟩
  · rintro (⟨hy, ht⟩ | ⟨hy, ht⟩)
    · have htI : t ∈ Icc a b := by
        rcases ht with rfl | rfl
        · exact ⟨le_rfl, hab.le⟩
        · exact ⟨hab.le, le_rfl⟩
      exact (key y hy t htI).mpr (Or.inl ht)
    · exact (key y (boundaryComplex_space_subset 2 L hy) t ht).mpr (Or.inr hy)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularCollarExtensionPrism.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularCollarExtensionComplement.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem exists_complement_of_surface_collar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hL : IsCombinatorialManifoldWithBoundary 2 L) {a b : ℝ} (hab : a < b)
    {ρ : E × ℝ → E} {W : Set E} (hρ : IsPLHomeomorphOn ρ (L.space ×ˢ Icc a b) W)
    (hWK : W ⊆ K.space) (htrace : W ∩ (boundaryComplex 3 K).space = L.space) :
    ∃ A R : Geometry.SimplicialComplex ℝ E,
      A.faces.Finite ∧ R.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 3 A ∧
      IsCombinatorialManifoldWithBoundary 3 R ∧ A.space = W ∧
      R.space = closure (K.space \ W) ∧
      (boundaryComplex 3 A).space =
        ρ '' (L.space ×ˢ {a, b} ∪ (boundaryComplex 2 L).space ×ˢ Icc a b) ∧
      W ∩ R.space ⊆ (boundaryComplex 3 R).space ∧
      (boundaryComplex 3 K).space ∩ R.space ⊆ (boundaryComplex 3 R).space := by
  have hprod := (isPolyhedron_space L).prod (isHPolytope_Icc (a := a) (b := b)).isPolyhedron
  have hW : IsPolyhedron W := by
    rw [← hρ.image_eq]
    exact hprod.image_of_isPiecewiseAffineOn hρ.isPiecewiseAffineOn hρ.bijOn.injOn
  obtain ⟨T, hTfin, hTspace⟩ := hprod.exists_simplicialComplex
  let _ : Finite T.faces := hTfin.to_subtype
  have hT := isCombinatorialManifoldWithBoundary_surface_prism hL hab T hTspace
  obtain ⟨K', hK', hK'fin, hK'W⟩ := exists_isSubdivision_restrict_space K hW hWK
  let _ : Finite K'.faces := hK'fin.to_subtype
  let A := PiecewiseLinear.restrict K' W
  let _ : Finite A.faces := (restrict_faces_finite K' W).to_subtype
  have hAspace : A.space = W := hK'W
  have hρT : IsPLHomeomorphOn ρ T.space A.space := by
    rw [hTspace, hAspace]
    exact hρ
  have hA : IsCombinatorialManifoldWithBoundary 3 A := hT.of_isPLHomeomorphOn hρT
  let D := PiecewiseLinear.restrict A (boundaryComplex 3 K').space
  let _ : Finite D.faces := (restrict_faces_finite A _).to_subtype
  have hDspace : D.space = L.space := by
    rw [show D.space = (PiecewiseLinear.restrict A (boundaryComplex 3 K').space).space from rfl,
      restrict_space_eq_inter_of_faces_subset K' A (boundaryComplex 3 K')
        (restrict_faces_subset K' W) (boundaryComplex_faces_subset 3 K'), hAspace,
      boundaryComplex_space_of_isSubdivision K K' hK hK', htrace]
  have hD : IsCombinatorialManifoldWithBoundary 2 D := by
    apply hL.of_isPLHomeomorphOn (f := id)
    rw [hDspace]
    exact (isPolyhedron_space L).isPLHomeomorphOn_id
  let R := subcomplexGeneratedBy K' A.facesᶜ
  let _ : Finite R.faces := (subcomplexGeneratedBy_faces_finite K' A.facesᶜ).to_subtype
  have hR : IsCombinatorialManifoldWithBoundary 3 R :=
    (hK.of_isSubdivision hK').complement K' A hA (restrict_faces_subset K' W) hD
  have hRspace : R.space = closure (K.space \ W) := by
    have h := closure_space_sdiff_space_eq_subcomplexGeneratedBy K' K' A Subset.rfl
      (restrict_faces_subset K' W)
    rw [hK'.space_eq, hAspace] at h
    exact h.symm
  have hAK : A.space ⊆ K.space := hAspace ▸ hWK
  have hRK : R.space ⊆ K.space := by
    rw [hRspace]
    exact closure_minimal sdiff_subset (isPolyhedron_space K).isClosed
  refine ⟨A, R, Set.toFinite A.faces, Set.toFinite R.faces, hA, hR, hAspace, hRspace,
    ?_, ?_, ?_⟩
  · exact (boundaryComplex_space_of_isPLHomeomorphOn T A hT hρT).trans
      (congrArg (fun S => ρ '' S) (boundaryComplex_space_surface_prism
        (d := fun x y => Classical.propDecidable (x = y)) hL hab T hTspace))
  · have h := inter_space_complement_subset_boundaryComplex K A R hK hA hAK hR
      (by rw [hAspace]; exact hRspace)
    simpa only [hAspace] using h
  · intro x hx
    exact inter_boundaryComplex_space_subset_of_subset K R hK hR hRK ⟨hx.2, hx.1⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularCollarExtensionComplement.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularCollarExtension.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
noncomputable def section34AnnularCollarBase (H : Geometry.SimplicialComplex ℝ E)
    (d : Finset {v : E // ({v} : Finset E) ∈ H.faces}) : Set E :=
  ⋃ v ∈ d, (dualCell H {v.1} v.2).space

open Classical in
theorem exists_annular_collar_extension_of_initial_cells
    (K H R₀ : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] [Finite H.faces] [Finite R₀.faces]
    (hH : IsCombinatorialManifoldWithBoundary 2 H)
    (hHK : H.space ⊆ (boundaryComplex 3 K).space)
    (d₀ : Finset {v : E // ({v} : Finset E) ∈ H.faces})
    {a b : ℝ} (hab : a < b) {W₀ : Set E} {ρ₀ : E × ℝ → E}
    (hW₀K : W₀ ⊆ K.space)
    (hρ₀ : IsPLHomeomorphOn ρ₀ (section34AnnularCollarBase H d₀ ×ˢ Icc a b) W₀)
    (hbottom₀ : ∀ x ∈ section34AnnularCollarBase H d₀, ρ₀ (x, a) = x)
    (htrace₀ : W₀ ∩ (boundaryComplex 3 K).space = section34AnnularCollarBase H d₀)
    (hR₀ : IsCombinatorialManifoldWithBoundary 3 R₀)
    (hR₀space : R₀.space = closure (K.space \ W₀))
    (hW₀R₀ : W₀ ∩ R₀.space ⊆ (boundaryComplex 3 R₀).space)
    (hBR₀ : (boundaryComplex 3 K).space ∩ R₀.space ⊆ (boundaryComplex 3 R₀).space)
    (hattach₀ : ∀ v ∉ d₀, (dualCell H {v.1} v.2).space ∪
      ρ₀ '' (((dualCell H {v.1} v.2).space ∩ section34AnnularCollarBase H d₀) ×ˢ Icc a b) ⊆
        (boundaryComplex 3 R₀).space) :
    ∃ (W : Set E) (ρ : E × ℝ → E) (R : Geometry.SimplicialComplex ℝ E),
      IsPolyhedron W ∧ W₀ ⊆ W ∧ W ⊆ K.space ∧
      IsPLHomeomorphOn ρ (H.space ×ˢ Icc a b) W ∧
      EqOn ρ ρ₀ (section34AnnularCollarBase H d₀ ×ˢ Icc a b) ∧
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
  let P := section34AnnularCollarBase H
  have hD : ∀ v : V, IsPLBall 2 (D v).space := fun v =>
    hH.isPLBall_dualCell H v.2 (k := 0) (Finset.card_singleton v.1) (by norm_num)
  have hDB : ∀ v : V, (D v).space ⊆ (boundaryComplex 3 K).space := by
    intro v x hx
    apply hHK
    rw [← iUnion_dualCell_singleton_space H]
    exact mem_iUnion.mpr ⟨v, hx⟩
  have hPinsert : ∀ (v : V) (d : Finset V), P (insert v d) = P d ∪ (D v).space := by
    intro v d
    simp [P, section34AnnularCollarBase, D, union_comm]
  have hP : ∀ d : Finset V, IsPolyhedron (P d) := by
    intro d
    induction d using Finset.induction_on with
    | empty => simpa [P, section34AnnularCollarBase] using IsPolyhedron.empty (E := E)
    | @insert v d hv ih => rw [hPinsert]; exact ih.union (hD v).isPolyhedron
  have hW₀ : IsPolyhedron W₀ := by
    rw [← hρ₀.image_eq]
    exact ((hP d₀).prod isHPolytope_Icc.isPolyhedron).image_of_isPiecewiseAffineOn
      hρ₀.isPiecewiseAffineOn hρ₀.bijOn.injOn
  have hind : ∀ d : Finset V,
      ∃ (W : Set E) (ρ : E × ℝ → E) (R : Geometry.SimplicialComplex ℝ E),
        IsPolyhedron W ∧ W ⊆ K.space ∧
        IsPLHomeomorphOn ρ (P (d₀ ∪ d) ×ˢ Icc a b) W ∧
        (∀ x ∈ P (d₀ ∪ d), ρ (x, a) = x) ∧
        W ∩ (boundaryComplex 3 K).space = P (d₀ ∪ d) ∧
        R.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 R ∧
        R.space = closure (K.space \ W) ∧
        W ∩ R.space ⊆ (boundaryComplex 3 R).space ∧
        (boundaryComplex 3 K).space ∩ R.space ⊆ (boundaryComplex 3 R).space ∧
        EqOn ρ ρ₀ (P d₀ ×ˢ Icc a b) ∧
        ∀ v ∉ d₀ ∪ d, (D v).space ∪ ρ '' (((D v).space ∩ P (d₀ ∪ d)) ×ˢ Icc a b) ⊆
          (boundaryComplex 3 R).space := by
    intro d
    induction d using Finset.induction_on with
    | empty =>
      simpa only [Finset.union_empty] using
        (show ∃ (W : Set E) (ρ : E × ℝ → E) (R : Geometry.SimplicialComplex ℝ E),
          IsPolyhedron W ∧ W ⊆ K.space ∧ IsPLHomeomorphOn ρ (P d₀ ×ˢ Icc a b) W ∧
          (∀ x ∈ P d₀, ρ (x, a) = x) ∧ W ∩ (boundaryComplex 3 K).space = P d₀ ∧
          R.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 R ∧
          R.space = closure (K.space \ W) ∧
          W ∩ R.space ⊆ (boundaryComplex 3 R).space ∧
          (boundaryComplex 3 K).space ∩ R.space ⊆ (boundaryComplex 3 R).space ∧
          EqOn ρ ρ₀ (P d₀ ×ˢ Icc a b) ∧
          ∀ v ∉ d₀, (D v).space ∪ ρ '' (((D v).space ∩ P d₀) ×ˢ Icc a b) ⊆
            (boundaryComplex 3 R).space from
          ⟨W₀, ρ₀, R₀, hW₀, hW₀K, hρ₀, hbottom₀, htrace₀, Set.toFinite R₀.faces,
            hR₀, hR₀space, hW₀R₀, hBR₀, fun _ _ => rfl, hattach₀⟩)
    | @insert v d _ ih =>
      by_cases hv : v ∈ d₀ ∪ d
      · simpa only [Finset.union_insert, Finset.insert_eq_of_mem hv] using ih
      obtain ⟨W, ρ, R, hW, hWK, hρ, hbottom, hWB, hRfin, hR, hRspace,
        hWR, hBR, hfix, hfuture⟩ := ih
      let _ : Finite R.faces := hRfin.to_subtype
      obtain ⟨e, -, hE, hcover⟩ :=
        hH.exists_boundary_arcs_cover_inter_dualCell_iUnion H (d₀ ∪ d) hv
      obtain ⟨C, σ, R', hC, hCR, -, hσ, hσρ, hbase, htrace, -, hR'fin, hR', hR'space,
        hWR', hBR', hσC, hCtrace, hCB, hWC⟩ :=
        exists_collar_extension_of_boundary_arcs (D v) R (hD v) hR (hP (d₀ ∪ d))
          (hDB v) hab hρ hbottom hWB e (fun w => (D v).space ∩ (D w).space)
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
        rw [heq, Set.sdiff_sdiff]
      refine ⟨W ∪ C, σ, R', hW.union hC.isPolyhedron, union_subset hWK (hCR.trans hRK),
        ?_, ?_, ?_, hR'fin, hR', hR'global, hWR', hBR', ?_, ?_⟩
      · rwa [Finset.union_insert, hPinsert]
      · rwa [Finset.union_insert, hPinsert]
      · rwa [Finset.union_insert, hPinsert]
      · intro z hz
        have hzP : z.1 ∈ P (d₀ ∪ d) := by
          obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.mp hz.1
          exact mem_iUnion₂.mpr ⟨w, Finset.mem_union_left d hw, hzw⟩
        exact (hσρ ⟨hzP, hz.2⟩).trans (hfix hz)
      · intro u hu
        rw [Finset.union_insert] at hu ⊢
        have hud : u ∉ d₀ ∪ d := fun hud => hu (Finset.mem_insert_of_mem hud)
        have huv : u ≠ v := fun heq => hu (heq ▸ Finset.mem_insert_self v (d₀ ∪ d))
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
          hH.exists_boundary_arcs_cover_inter_dualCell_iUnion H (d₀ ∪ d) hud
        obtain ⟨G, hGfin, hGspace⟩ := hC.isPolyhedron.exists_simplicialComplex
        let _ : Finite G.faces := hGfin.to_subtype
        have hpersist := collar_disk_subset_boundaryComplex_complement (D v) R G R'
          (hD v) hR (hGspace.symm ▸ hCR) hR' (hGspace.symm ▸ hR'space)
          (hP (d₀ ∪ d)) (hD u) (hDB u) hJD hJDb
          (hH.finite_inter_dualCell_singleton_iUnion H (d₀ ∪ d) huv hud hv)
          e' (fun w => (D u).space ∩ (D w).space) (fun w hw => (hE' w hw).1) hcover'
          hab hρ (hGspace.symm ▸ hσC) hσρ (hfuture u hud)
          (hGspace.symm ▸ hCtrace) (hGspace.symm ▸ hCB) (hGspace.symm ▸ hWC)
        rwa [hPinsert]
  have hPall : P (d₀ ∪ Finset.univ) = H.space := by
    rw [Finset.union_eq_right.mpr (Finset.subset_univ d₀)]
    simp only [P, section34AnnularCollarBase, Finset.mem_univ, iUnion_true]
    exact iUnion_dualCell_singleton_space H
  obtain ⟨W, ρ, R, hW, hWK, hρ, hbottom, hWB, hRfin, hR, hRspace,
    hWR, hBR, hfix, -⟩ := hind Finset.univ
  rw [hPall] at hρ hbottom hWB
  have hW₀W : W₀ ⊆ W := by
    rintro x hx
    obtain ⟨z, hz, rfl⟩ := hρ₀.bijOn.surjOn hx
    rw [← hfix hz]
    apply hρ.bijOn.mapsTo
    refine ⟨?_, hz.2⟩
    obtain ⟨v, -, hv⟩ := mem_iUnion₂.mp hz.1
    rw [← iUnion_dualCell_singleton_space H]
    exact mem_iUnion.mpr ⟨v, hv⟩
  refine ⟨W, ρ, R, hW, hW₀W, hWK, hρ, hfix, hbottom, hWB,
    ?_, hRfin, hR, hRspace, hWR, hBR⟩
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
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularCollarExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularCollarExtensionInitial.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem exists_annular_collar_extension_of_surface_initial_cells
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K H L : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] [Finite H.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hH : IsCombinatorialManifoldWithBoundary 2 H)
    (hL : IsCombinatorialManifoldWithBoundary 2 L)
    (hHK : H.space ⊆ (boundaryComplex 3 K).space)
    (d₀ : Finset {v : E // ({v} : Finset E) ∈ H.faces})
    (hLspace : L.space = section34AnnularCollarBase H d₀)
    {a b : ℝ} (hab : a < b) {W₀ : Set E} {ρ₀ : E × ℝ → E}
    (hW₀K : W₀ ⊆ K.space) (hρ₀ : IsPLHomeomorphOn ρ₀ (L.space ×ˢ Icc a b) W₀)
    (hbottom₀ : ∀ x ∈ L.space, ρ₀ (x, a) = x)
    (htrace₀ : W₀ ∩ (boundaryComplex 3 K).space = L.space) :
    ∃ (W : Set E) (ρ : E × ℝ → E) (R : Geometry.SimplicialComplex ℝ E),
      IsPolyhedron W ∧ W₀ ⊆ W ∧ W ⊆ K.space ∧
      IsPLHomeomorphOn ρ (H.space ×ˢ Icc a b) W ∧ EqOn ρ ρ₀ (L.space ×ˢ Icc a b) ∧
      (∀ x ∈ H.space, ρ (x, a) = x) ∧ W ∩ (boundaryComplex 3 K).space = H.space ∧
      MapsTo ρ (H.space ×ˢ Ioc a b) (K.space \ (boundaryComplex 3 K).space) ∧
      R.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 R ∧
      R.space = closure (K.space \ W) ∧
      W ∩ R.space ⊆ (boundaryComplex 3 R).space ∧
      (boundaryComplex 3 K).space ∩ R.space ⊆ (boundaryComplex 3 R).space := by
  obtain ⟨A, R₀, hAfin, hR₀fin, hA, hR₀, hAspace, hR₀space, hAbd, hW₀R₀, hBR₀⟩ :=
    exists_complement_of_surface_collar K L hK hL hab hρ₀ hW₀K htrace₀
  let _ : Finite A.faces := hAfin.to_subtype
  let _ : Finite R₀.faces := hR₀fin.to_subtype
  have hAK : A.space ⊆ K.space := hAspace ▸ hW₀K
  have hfrontR := boundaryComplex_space_of_closure_sdiff K A R₀ hK hA hAK hR₀
    (by rw [hAspace]; exact hR₀space)
  rw [hAspace] at hfrontR
  have hLH : L.space ⊆ H.space := by
    rw [hLspace]
    intro x hx
    obtain ⟨v, -, hv⟩ := mem_iUnion₂.mp hx
    rw [← iUnion_dualCell_singleton_space H]
    exact mem_iUnion.mpr ⟨v, hv⟩
  have hattach : ∀ v ∉ d₀, (dualCell H {v.1} v.2).space ∪
      ρ₀ '' (((dualCell H {v.1} v.2).space ∩ L.space) ×ˢ Icc a b) ⊆
        (boundaryComplex 3 R₀).space := by
    intro v hv
    let D := dualCell H {v.1} v.2
    let _ : Finite D.faces := (dualCell_faces_finite H v.2).to_subtype
    have hD : IsPLBall 2 D.space :=
      hH.isPLBall_dualCell H v.2 (k := 0) (Finset.card_singleton v.1) (by norm_num)
    have hDH : D.space ⊆ H.space := by
      intro x hx
      rw [← iUnion_dualCell_singleton_space H]
      exact mem_iUnion.mpr ⟨v, hx⟩
    obtain ⟨e, -, hE, hcover⟩ :=
      hH.exists_boundary_arcs_cover_inter_dualCell_iUnion H d₀ hv
    have hmeet : D.space ∩ L.space ⊆ (boundaryComplex 2 D).space := by
      rw [hLspace, section34AnnularCollarBase, ← hcover]
      exact iUnion₂_subset fun w hw => (hE w hw).2
    have hdense : D.space ⊆ closure (H.space \ L.space) :=
      hD.isCombinatorialManifoldWithBoundary.space_subset_closure_sdiff_boundaryComplex_space.trans
        (closure_mono fun x hx => ⟨hDH hx.1, fun hxL => hx.2 (hmeet ⟨hx.1, hxL⟩)⟩)
    have hbase : D.space ⊆ (boundaryComplex 3 R₀).space := by
      intro x hx
      rw [hfrontR]
      apply Or.inl
      apply closure_mono (fun y hy => ?_) (hdense hx)
      exact ⟨hHK hy.1, fun hyW => hy.2 (htrace₀.subset ⟨hyW, hHK hy.1⟩)⟩
    have hmeetL : D.space ∩ L.space ⊆ (boundaryComplex 2 L).space := fun x hx =>
      inter_closure_sdiff_subset_boundaryComplex H L hH hL hLH ⟨hx.2, hdense hx.1⟩
    have hpositive : ρ₀ '' ((D.space ∩ L.space) ×ˢ Ioc a b) ⊆
        (boundaryComplex 3 A).space \ (boundaryComplex 3 K).space := by
      rintro y ⟨z, hz, rfl⟩
      have hzI : z.2 ∈ Icc a b := Ioc_subset_Icc_self hz.2
      refine ⟨hAbd.symm.subset ⟨z, Or.inr ⟨hmeetL hz.1, hzI⟩, rfl⟩, ?_⟩
      intro hyB
      have hyL := htrace₀.subset ⟨hρ₀.bijOn.mapsTo ⟨hz.1.2, hzI⟩, hyB⟩
      have heq := hρ₀.bijOn.injOn ⟨hz.1.2, hzI⟩ ⟨hyL, le_rfl, hab.le⟩
        (hbottom₀ _ hyL).symm
      exact hz.2.1.ne' (congrArg Prod.snd heq)
    refine union_subset hbase ?_
    rintro y ⟨z, hz, rfl⟩
    have hzcl : z ∈ closure ((D.space ∩ L.space) ×ˢ Ioc a b) := by
      rw [closure_prod_eq, closure_Ioc hab.ne]
      exact ⟨subset_closure hz.1, hz.2⟩
    have hc := ((hρ₀.isPiecewiseAffineOn.continuousOn z ⟨hz.1.2, hz.2⟩).mono
      (prod_mono inter_subset_right Ioc_subset_Icc_self)).mem_closure_image hzcl
    rw [hfrontR]
    exact Or.inr (closure_mono hpositive hc)
  have hρ₀' : IsPLHomeomorphOn ρ₀ (section34AnnularCollarBase H d₀ ×ˢ Icc a b) W₀ := by
    rwa [← hLspace]
  have hbottom₀' : ∀ x ∈ section34AnnularCollarBase H d₀, ρ₀ (x, a) = x := by
    rwa [← hLspace]
  have htrace₀' : W₀ ∩ (boundaryComplex 3 K).space = section34AnnularCollarBase H d₀ :=
    htrace₀.trans hLspace
  have hattach' : ∀ v ∉ d₀, (dualCell H {v.1} v.2).space ∪
      ρ₀ '' (((dualCell H {v.1} v.2).space ∩ section34AnnularCollarBase H d₀) ×ˢ Icc a b) ⊆
        (boundaryComplex 3 R₀).space := by
    rwa [← hLspace]
  obtain ⟨W, ρ, R, hW, hW₀W, hWK, hρ, hfix, hbottom, htrace, hpos,
    hRfin, hR, hRspace, hWR, hBR⟩ :=
    exists_annular_collar_extension_of_initial_cells K H R₀ hH hHK d₀ hab hW₀K hρ₀'
      hbottom₀' htrace₀' hR₀ hR₀space hW₀R₀ hBR₀ hattach'
  exact ⟨W, ρ, R, hW, hW₀W, hWK, hρ, hLspace ▸ hfix, hbottom, htrace, hpos,
    hRfin, hR, hRspace, hWR, hBR⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularCollarExtensionInitial.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularCollarExtensionAdaptation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem exists_selected_dual_cells_of_derived_neighborhood
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R Γ : Geometry.SimplicialComplex ℝ E) [Finite Γ.faces] (hΓR : Γ.faces ⊆ R.faces) :
    ∃ d : Finset {v : E // ({v} : Finset E) ∈ (barycentricSubdivision R).faces},
      (derivedNeighborhood R Γ).space =
        section34AnnularCollarBase (barycentricSubdivision R) d := by
  let F := {s : Finset E // s ∈ Γ.faces}
  let _ : Fintype F := Fintype.ofFinite F
  let c : F → {v : E // ({v} : Finset E) ∈ (barycentricSubdivision R).faces} := fun s =>
    ⟨s.1.centroid ℝ id, singleton_centroid_mem_barycentricSubdivision R (hΓR s.2)⟩
  let d := Finset.univ.image c
  refine ⟨d, ?_⟩
  rw [← iUnion_derivedNeighborhoodCell_space R Γ hΓR]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
    apply mem_iUnion₂.mpr
    refine ⟨c ⟨s, hs⟩, Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [derivedNeighborhoodCell_eq_dualCell R (hΓR hs)] at hxs
    exact hxs
  · intro x hx
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hx
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hv
    refine mem_iUnion₂.mpr ⟨s.1, s.2, ?_⟩
    rw [derivedNeighborhoodCell_eq_dualCell R (hΓR s.2)]
    exact hxv

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_adapted_boundary_collar_base
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Geometry.SimplicialComplex ℝ E) [Finite H.faces]
    (hH : IsCombinatorialManifoldWithBoundary 2 H) {P : Set E}
    (hP : P ∈ 𝓝ˢ[H.space] (boundaryComplex 2 H).space) :
    ∃ H' L : Geometry.SimplicialComplex ℝ E, IsSubdivision H' H ∧
      H'.faces.Finite ∧ L.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 2 L ∧
      L.space ⊆ H.space ∩ P ∧
      (∀ x ∈ (boundaryComplex 2 H).space, L.space ∈ 𝓝[H.space] x) ∧
      ∃ d : Finset {v : E // ({v} : Finset E) ∈ H'.faces},
        L.space = section34AnnularCollarBase H' d := by
  let B := boundaryComplex 2 H
  let _ : Finite B.faces := (boundaryComplex_faces_finite 2 H).to_subtype
  obtain ⟨O, hO, hBO, hOP⟩ := mem_nhdsSetWithin.mp hP
  obtain ⟨δ, hδ, hthick⟩ := (isPolyhedron_space B).isCompact.exists_cthickening_subset_open hO hBO
  obtain ⟨R, hRH, hRfin, hdiam, hΓsub⟩ :=
    exists_isSubdivision_diam_lt_restrict_isSubdivision H B (boundaryComplex_faces_subset 2 H) hδ
  let _ : Finite R.faces := hRfin.to_subtype
  let Γ := PiecewiseLinear.restrict R B.space
  let _ : Finite Γ.faces := (restrict_faces_finite R B.space).to_subtype
  have hΓspace : Γ.space = B.space := hΓsub.space_eq
  have hΓR : Γ.faces ⊆ R.faces := restrict_faces_subset R B.space
  let L := PiecewiseLinear.derivedNeighborhood R Γ
  have hLH : L.space ⊆ H.space := (derivedNeighborhood_space_subset R Γ).trans hRH.space_eq.subset
  have hLO : L.space ⊆ O := by
    apply derivedNeighborhood_space_subset_of_forall_face
    intro s hs t ht hst z hzt
    apply hthick
    apply Metric.mem_cthickening_of_dist_le z (s.centroid ℝ id) δ B.space
      (hΓspace.subset (Γ.convexHull_subset_space hs
        (s.centroid_mem_convexHull (Γ.nonempty_of_mem_faces hs))))
    exact ((Metric.dist_le_diam_of_mem (t.finite_toSet.isCompact_convexHull ℝ).isBounded
      hzt hst).trans_lt (hdiam t ht)).le
  refine ⟨PiecewiseLinear.barycentricSubdivision R, L,
    (barycentricSubdivision_isSubdivision R).trans hRH,
    Set.toFinite _, derivedNeighborhood_faces_finite R Γ,
    (hH.of_isSubdivision hRH).derivedNeighborhood Γ,
    fun x hx => ⟨hLH hx, hOP ⟨hLO hx, hLH hx⟩⟩, ?_, ?_⟩
  · intro x hx
    rw [← hRH.space_eq]
    exact derivedNeighborhood_mem_nhdsWithin hΓR (hΓspace.symm.subset hx)
  · exact exists_selected_dual_cells_of_derived_neighborhood R Γ hΓR

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularCollarExtensionAdaptation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularCollarExtensionRelative.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem exists_relative_annular_collar_extension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K H : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite H.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hH : IsCombinatorialManifoldWithBoundary 2 H)
    (hHK : H.space ⊆ (boundaryComplex 3 K).space) {P W₀ : Set E}
    (hP : P ∈ 𝓝ˢ[H.space] (boundaryComplex 2 H).space)
    {a b : ℝ} (hab : a < b) {ρ₀ : E × ℝ → E}
    (hρ₀ : IsPLHomeomorphOn ρ₀ (P ×ˢ Icc a b) W₀) (hW₀K : W₀ ⊆ K.space)
    (hbottom₀ : ∀ x ∈ P, ρ₀ (x, a) = x)
    (htrace₀ : W₀ ∩ (boundaryComplex 3 K).space = P) :
    ∃ (L : Geometry.SimplicialComplex ℝ E) (W : Set E) (ρ : E × ℝ → E)
      (R : Geometry.SimplicialComplex ℝ E),
      L.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 2 L ∧ L.space ⊆ H.space ∩ P ∧
      (∀ x ∈ (boundaryComplex 2 H).space, L.space ∈ 𝓝[H.space] x) ∧
      IsPolyhedron W ∧ W ⊆ K.space ∧ IsPLHomeomorphOn ρ (H.space ×ˢ Icc a b) W ∧
      EqOn ρ ρ₀ (L.space ×ˢ Icc a b) ∧ (∀ x ∈ H.space, ρ (x, a) = x) ∧
      W ∩ (boundaryComplex 3 K).space = H.space ∧
      MapsTo ρ (H.space ×ˢ Ioc a b) (K.space \ (boundaryComplex 3 K).space) ∧
      R.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 R ∧
      R.space = closure (K.space \ W) ∧
      W ∩ R.space ⊆ (boundaryComplex 3 R).space ∧
      (boundaryComplex 3 K).space ∩ R.space ⊆ (boundaryComplex 3 R).space := by
  obtain ⟨H', L, hH'H, hH'fin, hLfin, hL, hLP, hLnhds, d₀, hLspace⟩ :=
    hH.exists_adapted_boundary_collar_base H hP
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

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularCollarExtensionRelative.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularCollarExtensionSupport.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_short_product_image_subset_of_compact
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} (hS : IsCompact S) {T V O : Set Y} {a b : ℝ} (hab : a < b)
    {f : X × ℝ → Y} (hf : ContinuousOn f (S ×ˢ Icc a b))
    (hV : MapsTo f (S ×ˢ Icc a b) V) (ha : ∀ x ∈ S, f (x, a) ∈ T)
    (hO : O ∈ 𝓝ˢ[V] T) :
    ∃ c : ℝ, a < c ∧ c ≤ b ∧ f '' (S ×ˢ Icc a c) ⊆ O := by
  have hpre := hf.preimage_mem_nhdsSetWithin hO
  rw [show (S ×ˢ Icc a b) ∩ f ⁻¹' V = S ×ˢ Icc a b from
    inter_eq_left.mpr hV] at hpre
  have hcenter : S ×ˢ {a} ⊆ (S ×ˢ Icc a b) ∩ f ⁻¹' T := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    change t = a at ht
    subst t
    exact ⟨⟨hx, le_rfl, hab.le⟩, ha x hx⟩
  obtain ⟨U, hU, hSU⟩ := generalized_tube_lemma_right hS isCompact_singleton
    ((nhdsSetWithin_mono_left hcenter) hpre)
  rw [nhdsSetWithin_singleton, nhdsWithin_Icc_eq_nhdsGE hab] at hU
  obtain ⟨c, hac, hcU⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hU
  refine ⟨min c b, lt_min hac hab, min_le_right _ _, ?_⟩
  rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
  exact hSU ⟨hx, hcU ⟨ht.1, ht.2.trans (min_le_left _ _)⟩⟩

open Classical in
theorem exists_relative_annular_collar_extension_with_support
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K H : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite H.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hH : IsCombinatorialManifoldWithBoundary 2 H)
    (hHK : H.space ⊆ (boundaryComplex 3 K).space) {P W₀ O : Set E}
    (hP : P ∈ 𝓝ˢ[H.space] (boundaryComplex 2 H).space)
    (hO : O ∈ 𝓝ˢ[K.space] H.space) {a b : ℝ} (hab : a < b) {ρ₀ : E × ℝ → E}
    (hρ₀ : IsPLHomeomorphOn ρ₀ (P ×ˢ Icc a b) W₀) (hW₀K : W₀ ⊆ K.space)
    (hbottom₀ : ∀ x ∈ P, ρ₀ (x, a) = x)
    (htrace₀ : W₀ ∩ (boundaryComplex 3 K).space = P) :
    ∃ (c : ℝ) (L : Geometry.SimplicialComplex ℝ E) (W : Set E) (ρ : E × ℝ → E)
      (R : Geometry.SimplicialComplex ℝ E),
      a < c ∧ c ≤ b ∧ L.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 2 L ∧
      L.space ⊆ H.space ∩ P ∧
      (∀ x ∈ (boundaryComplex 2 H).space, L.space ∈ 𝓝[H.space] x) ∧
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
    exists_relative_annular_collar_extension K H hK hH hHK hP hab hρ₀ hW₀K hbottom₀ htrace₀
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
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularCollarExtensionSupport.lean ======
