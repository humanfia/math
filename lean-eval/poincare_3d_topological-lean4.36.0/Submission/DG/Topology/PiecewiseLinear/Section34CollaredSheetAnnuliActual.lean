-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34CollaredCylinderFrontier.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CollaredSheetAnnuliModel.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CollaredSheetAnnuliRibbons.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CollaredFillingIntersection.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CollaredSheetAnnuli.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CollaredSheetAnnuliActual.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.CombinatorialSolidTorusOfCylindricalDiagram
import Submission.DG.Topology.PiecewiseLinear.CylindricalFrontier
import Submission.DG.Topology.PiecewiseLinear.AnnularChainOpenCellCoordinates
import Submission.DG.Topology.PiecewiseLinear.CircleFourPoints
import Submission.DG.Topology.PiecewiseLinear.Section34CrossingRibbonAnnuli
import Submission.DG.Topology.PiecewiseLinear.PLAnnulusReversal
import Submission.DG.Topology.PiecewiseLinear.Section34ActualSeamCorrection
import Submission.DG.Topology.PiecewiseLinear.Section34SeamMarkedBandFilling

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CollaredCylinderFrontier.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem IsCylindricalDiagram.exists_manifold_complex_of_disk
    {f : E × ℝ → F} {P : Set E} {S : Set F}
    (h : IsCylindricalDiagram f P S) (hP : IsPLBall 2 P) :
    ∃ M : Geometry.SimplicialComplex ℝ F, M.faces.Finite ∧ M.space = S ∧
      IsCombinatorialManifoldWithBoundary 3 M := by
  classical
  have hPc : IsCompact P := hP.isPolyhedron.isCompact
  obtain ⟨C₀, hC₀fin, hC₀sp, hC₀, hC₀lo, -⟩ := h.exists_simplicialComplex_slab hP le_rfl
    (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num) (Or.inr (by norm_num))
  obtain ⟨C₁, hC₁fin, hC₁sp, -, -, -⟩ := h.exists_simplicialComplex_slab hP
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 2 / 3) (by norm_num)
    (Or.inl (by norm_num))
  obtain ⟨C₂, hC₂fin, hC₂sp, hC₂, -, hC₂hi⟩ := h.exists_simplicialComplex_slab hP
    (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1) le_rfl
    (Or.inl (by norm_num))
  let _ : Finite C₀.faces := hC₀fin.to_subtype
  let _ : Finite C₁.faces := hC₁fin.to_subtype
  let _ : Finite C₂.faces := hC₂fin.to_subtype
  have h02 : C₀.space ∩ C₂.space = f '' (P ×ˢ {0}) := by
    rw [hC₀sp, hC₂sp]
    exact h.image_strip_inter_ends (by norm_num) (by norm_num) (by norm_num)
  have hD₀ : IsPLBall 2 (f '' (P ×ˢ {0})) :=
    hP.of_isPLHomeomorphOn (h.isPLHomeomorphOn_slice hP.isPolyhedron (by norm_num))
  have hC₂top : f '' (P ×ˢ {0}) ⊆ (boundaryComplex 3 C₂).space := by
    rw [← h.image_top_eq_bottom]
    exact hC₂hi
  have hunion : C₀.space ∪ C₁.space ∪ C₂.space = S := by
    rw [hC₀sp, hC₁sp, hC₂sp, ← image_union, ← image_union, ← prod_union, ← prod_union,
      Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3),
      Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) ≤ 1),
      h.image_eq]
  have hSpoly : IsPolyhedron S := by
    rw [← hunion]
    exact ((isPolyhedron_space C₀).union (isPolyhedron_space C₁)).union (isPolyhedron_space C₂)
  obtain ⟨M, hMfin, hMsp⟩ := hSpoly.exists_simplicialComplex
  let _ : Finite M.faces := hMfin.to_subtype
  have hseam : IsPLBall 3 (C₀.space ∪ C₂.space) :=
    isPLBall_union_of_boundary_disk C₀ C₂ hC₀ hC₂ (h02 ▸ hD₀) (h02 ▸ hC₀lo) (h02 ▸ hC₂top)
  have hprod := isPLBall_three_prod hP (isPLBall_Icc (by norm_num : (1 / 4 : ℝ) < 3 / 4))
  have hmid : IsPLBall 3 (f '' (P ×ˢ Icc (1 / 4) (3 / 4))) :=
    hprod.of_isPLHomeomorphOn (h.isPLHomeomorphOn_strip hP.isPolyhedron (by norm_num)
      (by norm_num) (Or.inl (by norm_num)))
  have hM : IsCombinatorialManifoldWithBoundary 3 M := by
    refine isCombinatorialManifoldWithBoundary_of_isPLBall_neighborhoods (n := 2) M ?_
    intro p hp
    rw [hMsp] at hp ⊢
    rw [← h.image_eq] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    by_cases hxm : 1 / 4 < x.2 ∧ x.2 < 3 / 4
    · refine ⟨f '' (P ×ˢ Icc (1 / 4) (3 / 4)), hmid, ?_, ?_⟩
      · rw [← h.image_eq]
        exact image_mono (prod_mono subset_rfl (Icc_subset_Icc (by norm_num) (by norm_num)))
      · refine mem_nhdsWithin.mpr ⟨(f '' (P ×ˢ Icc 0 (1 / 4)) ∪ f '' (P ×ˢ Icc (3 / 4) 1))ᶜ,
          ((h.isClosed_image_strip hPc le_rfl (by norm_num)).union
            (h.isClosed_image_strip hPc (by norm_num) le_rfl)).isOpen_compl, ?_, ?_⟩
        · rw [mem_compl_iff, mem_union, not_or]
          exact ⟨h.apply_notMem_image_strip hx le_rfl (by norm_num)
              (fun hmem => by linarith [hmem.2, hxm.1])
              (fun _ => ⟨by linarith [hxm.1], by linarith [hxm.2]⟩),
            h.apply_notMem_image_strip hx (by norm_num) le_rfl
              (fun hmem => by linarith [hmem.1, hxm.2])
              (fun _ => ⟨by linarith [hxm.1], by linarith [hxm.2]⟩)⟩
        · rintro y ⟨hyK, hyS⟩
          rw [mem_compl_iff, mem_union, not_or] at hyK
          rw [← h.image_eq] at hyS
          obtain ⟨z, hz, rfl⟩ := hyS
          by_cases hz1 : z.2 ≤ 1 / 4
          · exact (hyK.1 ⟨z, ⟨hz.1, hz.2.1, hz1⟩, rfl⟩).elim
          · by_cases hz2 : 3 / 4 ≤ z.2
            · exact (hyK.2 ⟨z, ⟨hz.1, hz2, hz.2.2⟩, rfl⟩).elim
            · exact ⟨z, ⟨hz.1, (not_le.mp hz1).le, (not_le.mp hz2).le⟩, rfl⟩
    · have hx' : x.2 ∉ Icc (1 / 3 : ℝ) (2 / 3) := fun hmem =>
        hxm ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      refine ⟨C₀.space ∪ C₂.space, hseam, ?_, ?_⟩
      · rw [← hunion]
        exact union_subset (subset_union_left.trans subset_union_left) subset_union_right
      · refine mem_nhdsWithin.mpr
          ⟨C₁.spaceᶜ, (isPolyhedron_space C₁).isClosed.isOpen_compl, ?_, ?_⟩
        · rw [mem_compl_iff, hC₁sp]
          exact h.apply_notMem_image_strip hx (by norm_num) (by norm_num) hx'
            (fun hend => by norm_num at hend)
        · rintro y ⟨hyC, hyS⟩
          rw [← hunion] at hyS
          rcases hyS with (hy | hy) | hy
          · exact Or.inl hy
          · exact (hyC hy).elim
          · exact Or.inr hy
  exact ⟨M, hMfin, hMsp, hM⟩

theorem IsCylindricalDiagram.frontier_eq_image_base_frontier
    {f : E × ℝ → F} {P : Set E} {S : Set F}
    (hf : IsCylindricalDiagram f P S) (hP : IsPLBall 2 P)
    (hdimE : Module.finrank ℝ E = 2) (hdimF : Module.finrank ℝ F = 3) :
    frontier S = f '' (frontier P ×ˢ Icc (0 : ℝ) 1) := by
  classical
  obtain ⟨D, hDfin, hDsp⟩ := hP.isPolyhedron.exists_simplicialComplex
  obtain ⟨M, hMfin, hMsp, hM⟩ := hf.exists_manifold_complex_of_disk hP
  let _ : Finite D.faces := hDfin.to_subtype
  let _ : Finite M.faces := hMfin.to_subtype
  have hD : IsPLBall 2 D.space := hDsp.symm ▸ hP
  have hfrontD := frontier_space_eq_boundaryComplex_space_of_finrank hdimE D
    hD.isCombinatorialManifoldWithBoundary
  have hfD : IsCylindricalDiagram f D.space M.space := by
    rw [hDsp, hMsp]
    exact hf
  have hfront := hfD.frontier_eq_image_side D M hD hM hdimF
  rwa [← hfrontD, hDsp, hMsp] at hfront

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CollaredCylinderFrontier.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CollaredSheetAnnuliModel.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphOn.isPLAnnulusWithEnds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {J : Set E} {X : Set (EuclideanSpace ℝ (Fin 3))}
    {ρ : E × ℝ → EuclideanSpace ℝ (Fin 3)} (hJ : IsPLSphere 1 J)
    (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (0 : ℝ) 1) X) :
    IsPLAnnulusWithEnds X (ρ '' (J ×ˢ {0})) (ρ '' (J ×ˢ {1})) := by
  let J₀ := ρ '' (J ×ˢ {0})
  let η := fun x : E => ρ (x, 0)
  have hη : IsPLHomeomorphOn η J J₀ :=
    (hJ.isPolyhedron.isPLHomeomorphOn_prod_const 0).trans
      (hρ.restrict (hJ.isPolyhedron.prod (isHPolytope_singleton (0 : ℝ)).isPolyhedron)
        (prod_mono_right (singleton_subset_iff.mpr (by norm_num))))
  let ψ := ρ ∘ Prod.map (Function.invFunOn η J) id
  have hψ : IsPLHomeomorphOn ψ (J₀ ×ˢ Icc (0 : ℝ) 1) X :=
    (hη.symm.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id).trans hρ
  refine ⟨J₀, ψ, hJ.of_isPLHomeomorphOn hη, hψ, ?_, ?_⟩
  · change J₀ = (ρ ∘ Prod.map (Function.invFunOn η J) id) '' (J₀ ×ˢ {0})
    rw [image_comp, prodMap_image_prod, hη.symm.image_eq, image_id]
  · change ρ '' (J ×ˢ {1}) = (ρ ∘ Prod.map (Function.invFunOn η J) id) '' (J₀ ×ˢ {1})
    rw [image_comp, prodMap_image_prod, hη.symm.image_eq, image_id]

theorem IsPLAnnulusWithEnds.union_two_rim_annuli
    {X Y₀ Y₁ J₀ J₁ K₀ K₁ : Set (EuclideanSpace ℝ (Fin 3))}
    (hX : IsPLAnnulusWithEnds X J₀ J₁)
    (hY₀ : IsPLAnnulusWithEnds Y₀ J₀ K₀) (hY₁ : IsPLAnnulusWithEnds Y₁ J₁ K₁)
    (hXY₀ : X ∩ Y₀ = J₀) (hXY₁ : X ∩ Y₁ = J₁) (hdis : Disjoint Y₀ Y₁) :
    IsPLAnnulusWithEnds (X ∪ (Y₀ ∪ Y₁)) K₀ K₁ := by
  have hfirst := hY₀.symm.union hX (inter_comm _ _ ▸ hXY₀)
  have hsecond : (Y₀ ∪ X) ∩ Y₁ = J₁ := by
    rw [union_inter_distrib_right, hdis.inter_eq, empty_union, hXY₁]
  have hall := hfirst.union hY₁ hsecond
  simpa only [union_assoc, union_comm Y₀ X, union_left_comm Y₀ X Y₁] using hall

theorem IsCylindricalDiagram.isPLAnnulusWithEnds_base_arc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E × ℝ → EuclideanSpace ℝ (Fin 3)} {P B : Set E}
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hf : IsCylindricalDiagram f P C)
    (hends : ∀ x ∈ P, f (x, 0) = f (x, 1)) {γ : ℝ → E}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) B) (hBP : B ⊆ P) :
    IsPLAnnulusWithEnds (f '' (B ×ˢ Icc (0 : ℝ) 1))
      (f '' ({γ 0} ×ˢ Icc (0 : ℝ) 1)) (f '' ({γ 1} ×ˢ Icc (0 : ℝ) 1)) := by
  obtain ⟨ρ, hρ, hzero, hone⟩ := hf.exists_annulus_chart_of_base_arc hends hγ hBP
  simpa only [hzero, hone] using hρ.isPLAnnulusWithEnds
    ⟨id, isPolyhedron_stdSimplexBoundary_two.isPLHomeomorphOn_id⟩

theorem IsCylindricalDiagram.isPLAnnulusWithEnds_radial_band
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E × ℝ → EuclideanSpace ℝ (Fin 3)} {P : Set E}
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hf : IsCylindricalDiagram f P C)
    (hends : ∀ x ∈ P, f (x, 0) = f (x, 1)) {v : E} (hv : v ≠ 0)
    {d : ℝ} (hd : 0 < d) (hBP : (fun r : ℝ => r • v) '' Icc 0 d ⊆ P) :
    IsPLAnnulusWithEnds (f '' (((fun r : ℝ => r • v) '' Icc 0 d) ×ˢ Icc (0 : ℝ) 1))
      (f '' ({0} ×ˢ Icc (0 : ℝ) 1)) (f '' ({d • v} ×ˢ Icc (0 : ℝ) 1)) := by
  have hδ : IsPLHomeomorphOn (fun r : ℝ => r • v) (Icc 0 d)
      ((fun r : ℝ => r • v) '' Icc 0 d) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
      (isPiecewiseAffineOn_of_affine_of_isHPolytope
        ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight v).toAffineMap isHPolytope_Icc)
      (smul_left_injective ℝ hv).injOn.bijOn_image
  have hγ := (isPLHomeomorphOn_mul_add_Icc hd
    (show d * 0 + 0 = 0 by ring) (show d * 1 + 0 = d by ring)).trans hδ
  simpa only [Function.comp_apply, mul_zero, zero_add, zero_smul, mul_one, add_zero] using
    hf.isPLAnnulusWithEnds_base_arc hends hγ hBP

theorem IsPLAnnulusWithEnds.rims_subset {X J₀ J₁ : Set (EuclideanSpace ℝ (Fin 3))}
    (hX : IsPLAnnulusWithEnds X J₀ J₁) : J₀ ⊆ X ∧ J₁ ⊆ X := by
  obtain ⟨J, ρ, -, hρ, rfl, rfl⟩ := hX
  exact ⟨(image_mono (prod_mono_right (singleton_subset_iff.mpr (by norm_num)))).trans
    hρ.image_eq.subset,
    (image_mono (prod_mono_right (singleton_subset_iff.mpr (by norm_num)))).trans
      hρ.image_eq.subset⟩

theorem IsPLAnnulusWithEnds.union_two_external_annuli
    {X R Y₀ Y₁ J₀ J₁ K₀ K₁ : Set (EuclideanSpace ℝ (Fin 3))}
    (hX : IsPLAnnulusWithEnds X J₀ J₁) (hXR : X ⊆ R)
    (hY₀ : IsPLAnnulusWithEnds Y₀ J₀ K₀) (hY₁ : IsPLAnnulusWithEnds Y₁ J₁ K₁)
    (hY₀R : Y₀ ∩ R = J₀) (hY₁R : Y₁ ∩ R = J₁) (hdis : Disjoint Y₀ Y₁) :
    IsPLAnnulusWithEnds (X ∪ (Y₀ ∪ Y₁)) K₀ K₁ := by
  have h₀ : X ∩ Y₀ = J₀ := Subset.antisymm
    (fun _ h => hY₀R.subset ⟨h.2, hXR h.1⟩)
    (fun _ h => ⟨hX.rims_subset.1 h, (hY₀R.symm.subset h).1⟩)
  have h₁ : X ∩ Y₁ = J₁ := Subset.antisymm
    (fun _ h => hY₁R.subset ⟨h.2, hXR h.1⟩)
    (fun _ h => ⟨hX.rims_subset.2 h, (hY₁R.symm.subset h).1⟩)
  exact hX.union_two_rim_annuli hY₀ hY₁ h₀ h₁ hdis

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CollaredSheetAnnuliModel.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CollaredSheetAnnuliRibbons.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCylindricalDiagram.inter_region_of_base_inter_eq_zero
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × ℝ → F} {P B Q : Set E} {C R : Set F}
    (hf : IsCylindricalDiagram f P C) (hends : ∀ p ∈ P, f (p, 0) = f (p, 1))
    (hBP : B ⊆ P) (hQP : Q ⊆ P) (hBQ : B ∩ Q = {0})
    (hregion : f '' (Q ×ˢ Icc (0 : ℝ) 1) = C ∩ R) :
    f '' (B ×ˢ Icc (0 : ℝ) 1) ∩ R = f '' ({0} ×ˢ Icc (0 : ℝ) 1) := by
  have hBC : f '' (B ×ˢ Icc (0 : ℝ) 1) ⊆ C :=
    (image_mono (prod_mono_left hBP)).trans hf.image_eq.subset
  calc
    f '' (B ×ˢ Icc (0 : ℝ) 1) ∩ R = f '' (B ×ˢ Icc (0 : ℝ) 1) ∩ (C ∩ R) := by
      ext x
      exact ⟨fun h => ⟨h.1, hBC h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    _ = f '' ({0} ×ˢ Icc (0 : ℝ) 1) := by
      rw [← hregion, hf.inter_images_base_regions hends hBP hQP, hBQ]

theorem section34_outgoing_radial_bases (a b : Bool) {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    let B₀ := (fun r : ℝ => r • (if a then (-1 : ℝ) else 1, (0 : ℝ))) '' Icc 0 d
    let B₁ := (fun r : ℝ => r • ((0 : ℝ), if b then (-1 : ℝ) else 1)) '' Icc 0 d
    B₀ ⊆ spliceSquare ∧ B₁ ⊆ spliceSquare ∧
      B₀ ∩ section34CrossingQuadrant a b = {0} ∧
      B₁ ∩ section34CrossingQuadrant a b = {0} := by
  dsimp only
  have h₀ : (fun r : ℝ => r • (if a then (-1 : ℝ) else 1, (0 : ℝ))) '' Icc 0 d ⊆
      spliceSquare := by
    rintro _ ⟨r, hr, rfl⟩
    cases a <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.smul_mk, smul_eq_mul,
      mul_neg_one, mul_one, mul_zero, spliceSquare, mem_prod, mem_Icc]
    all_goals constructor <;> constructor <;> linarith [hr.1, hr.2]
  have h₁ : (fun r : ℝ => r • ((0 : ℝ), if b then (-1 : ℝ) else 1)) '' Icc 0 d ⊆
      spliceSquare := by
    rintro _ ⟨r, hr, rfl⟩
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.smul_mk, smul_eq_mul,
      mul_neg_one, mul_one, mul_zero, spliceSquare, mem_prod, mem_Icc]
    all_goals constructor <;> constructor <;> linarith [hr.1, hr.2]
  refine ⟨h₀, h₁, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨⟨r, hr, rfl⟩, hq⟩
      have hr0 : r = 0 := by
        cases a <;> cases b <;>
          simp only [section34CrossingQuadrant, Bool.false_eq_true, ↓reduceIte,
            Prod.smul_mk, smul_eq_mul, mul_neg_one, mul_one, mul_zero,
            mem_prod, mem_Icc] at hq <;> linarith [hr.1]
      simp [hr0]
    · rintro p (rfl : p = 0)
      exact ⟨⟨0, ⟨le_rfl, hd⟩, zero_smul _ _⟩,
        by cases a <;> cases b <;> norm_num [section34CrossingQuadrant, Prod.le_def]⟩
  · apply Subset.antisymm
    · rintro _ ⟨⟨r, hr, rfl⟩, hq⟩
      have hr0 : r = 0 := by
        cases a <;> cases b <;>
          simp only [section34CrossingQuadrant, Bool.false_eq_true, ↓reduceIte,
            Prod.smul_mk, smul_eq_mul, mul_neg_one, mul_one, mul_zero,
            mem_prod, mem_Icc] at hq <;> linarith [hr.1]
      simp [hr0]
    · rintro p (rfl : p = 0)
      exact ⟨⟨0, ⟨le_rfl, hd⟩, zero_smul _ _⟩,
        by cases a <;> cases b <;> norm_num [section34CrossingQuadrant, Prod.le_def]⟩

theorem IsCylindricalDiagram.outgoing_ribbon_annuli
    {f : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    {C R : Set (EuclideanSpace ℝ (Fin 3))} (hf : IsCylindricalDiagram f spliceSquare C)
    (hends : ∀ p ∈ spliceSquare, f (p, 0) = f (p, 1)) {a b : Bool} {d : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1)
    (hregion : f '' (section34CrossingQuadrant a b ×ˢ Icc (0 : ℝ) 1) = C ∩ R) :
    let v₀ : ℝ × ℝ := (if a then -1 else 1, 0)
    let v₁ : ℝ × ℝ := (0, if b then -1 else 1)
    let Y₀ := f '' (((fun r : ℝ => r • v₀) '' Icc 0 d) ×ˢ Icc (0 : ℝ) 1)
    let Y₁ := f '' (((fun r : ℝ => r • v₁) '' Icc 0 d) ×ˢ Icc (0 : ℝ) 1)
    IsPLAnnulusWithEnds Y₀ (f '' section34MarkedAxis)
      (f '' ({d • v₀} ×ˢ Icc (0 : ℝ) 1)) ∧
    IsPLAnnulusWithEnds Y₁ (f '' section34MarkedAxis)
      (f '' ({d • v₁} ×ˢ Icc (0 : ℝ) 1)) ∧
    Y₀ ⊆ C ∧ Y₁ ⊆ C ∧ Y₀ ∩ R = f '' section34MarkedAxis ∧
      Y₁ ∩ R = f '' section34MarkedAxis := by
  obtain ⟨hB₀, hB₁, hB₀Q, hB₁Q⟩ := section34_outgoing_radial_bases a b hd.le hd1
  have hv₀ : (if a then (-1 : ℝ) else 1, (0 : ℝ)) ≠ 0 := by cases a <;> norm_num
  have hv₁ : ((0 : ℝ), if b then (-1 : ℝ) else 1) ≠ 0 := by cases b <;> norm_num
  exact ⟨hf.isPLAnnulusWithEnds_radial_band hends hv₀ hd hB₀,
    hf.isPLAnnulusWithEnds_radial_band hends hv₁ hd hB₁,
    (image_mono (prod_mono_left hB₀)).trans hf.image_eq.subset,
    (image_mono (prod_mono_left hB₁)).trans hf.image_eq.subset,
    hf.inter_region_of_base_inter_eq_zero hends hB₀
      (section34_crossing_quadrant_subset_square a b) hB₀Q hregion,
    hf.inter_region_of_base_inter_eq_zero hends hB₁
      (section34_crossing_quadrant_subset_square a b) hB₁Q hregion⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CollaredSheetAnnuliRibbons.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CollaredFillingIntersection.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem Section34SeamMarkedBandFilling.exists_enlargement_with_exact_sheet_intersection
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {Cc Cp Cq As Bs S T D F J₀ J₁ : Set M}
    (h : Section34SeamMarkedBandFilling Cc Cp Cq As Bs S T D F J₀ J₁) :
    ∃ (P V : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → M)
      (H : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)) (c : ℝ),
      IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧ u '' P = Cc ∧
      V ⊆ P ∧ u '' V ⊆ interior S ∧ 0 < c ∧
      IsCombinatorialSolidTorus V ∧
      IsCylindricalDiagram H (Icc (-c) (1 + c) ×ˢ Icc (-c) (1 + c)) V ∧
      (∀ z ∈ Icc (-c) (1 + c) ×ˢ Icc (-c) (1 + c), H (z, 0) = H (z, 1)) ∧
      frontier V = H ''
        (frontier (Icc (-c) (1 + c) ×ˢ Icc (-c) (1 + c)) ×ˢ Icc (0 : ℝ) 1) ∧
      u '' V ∩ (As ∩ Bs) = J₀ ∪ J₁ := by
  have hDF := h.toFaceAlignedBandFilling.face_annuli_and_intersection.2.2
  obtain ⟨P, u, R, g, a, A₀, A₁, δ₀, δ₁, hP, hu, hcell, hRfin, -, hRP, -, -, -, -, -, -,
    hfirst, hsecond, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    C, f, α, β, -, -, -, c, L, W, ρ, H,
    hbase, hH, hHends, -, -, hsupport, hc, -, -, -, -, -, -, -, -, hWP, -, hρ,
    hzero, -, -, hread, hfull, -⟩ := h
  let _ : Finite R.faces := hRfin.to_subtype
  have hdis : Disjoint ((u ∘ ρ) '' (frontier R.space ×ˢ Ioc (0 : ℝ) c)) (As ∩ Bs) :=
    section34_positive_collar_disjoint_sheet_intersection α β
      (fun k p hp s hs hL t ht hB =>
        (hread k p hp s hs hL t ⟨ht.1.le, ht.2⟩).2.2.mp hB)
      (fun x hx t ht hA => (hfull x hx t ht).1.mp hA)
  have hinter := collar_union_preserves_sheet_intersection
    (isPolyhedron_space R).isClosed.frontier_subset hρ.image_eq hzero hdis
  refine ⟨P, R.space ∪ W, u, H, c, hP, hu, hcell,
    union_subset hRP (hWP.trans interior_subset), hsupport, hc,
    hH.isCombinatorialSolidTorus hbase (by simp), hH, hHends,
    hH.frontier_eq_image_base_frontier hbase (by simp) (by simp), ?_⟩
  rw [hinter]
  calc
    u '' R.space ∩ (As ∩ Bs) = (Bs ∩ u '' R.space) ∩ (As ∩ u '' R.space) := by
      ext x
      simp only [mem_inter_iff]
      tauto
    _ = D ∩ F := by rw [hfirst, hsecond]
    _ = J₀ ∪ J₁ := hDF

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CollaredFillingIntersection.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CollaredSheetAnnuli.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem collar_union_trace_eq_radial_bands
    {E M I : Type*} {u : E → M} {ρ : E × ℝ → E} {v : I → ℝ × ℝ → M}
    {R W S : Set E} {A F : Set M} {c : ℝ} (hSR : S ⊆ R)
    (hW : ρ '' (S ×ˢ Icc (0 : ℝ) c) = W)
    (hzero : ∀ x ∈ S, ρ (x, 0) = x) (htrace : u '' R ∩ A = F)
    (hcore : ∀ k, v k '' ({0} ×ˢ Icc (0 : ℝ) 1) ⊆ F)
    (hlevels : ∀ t ∈ Ioc (0 : ℝ) c, (u ∘ ρ) '' (S ×ˢ {t}) ∩ A =
      ⋃ k, v k '' ({t / 2} ×ˢ Icc (0 : ℝ) 1)) :
    u '' (R ∪ W) ∩ A = F ∪ ⋃ k, v k '' (Icc (0 : ℝ) (c / 2) ×ˢ Icc (0 : ℝ) 1) := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x, hx, rfl⟩, hxA⟩
    rcases hx with hx | hx
    · exact Or.inl (htrace.subset ⟨mem_image_of_mem u hx, hxA⟩)
    · obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ := hW.symm.subset hx
      by_cases ht0 : t = 0
      · rw [ht0, hzero y hy] at hxA ⊢
        exact Or.inl (htrace.subset ⟨mem_image_of_mem u (hSR hy), hxA⟩)
      · have htp : t ∈ Ioc (0 : ℝ) c := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
        have hm := (hlevels t htp).subset
          ⟨mem_image_of_mem (u ∘ ρ) (show (y, t) ∈ S ×ˢ {t} from ⟨hy, rfl⟩), hxA⟩
        obtain ⟨k, ⟨⟨r, s⟩, ⟨hr, hs⟩, heq⟩⟩ := mem_iUnion.mp hm
        change r = t / 2 at hr
        refine Or.inr (mem_iUnion.mpr ⟨k, (r, s), ⟨?_, hs⟩, heq⟩)
        rw [hr]
        exact ⟨div_nonneg ht.1 (by norm_num), (div_le_div_iff_of_pos_right (by norm_num)).mpr ht.2⟩
  · rintro _ (hyF | hy)
    · obtain ⟨hyR, hyA⟩ := htrace.symm.subset hyF
      exact ⟨image_mono subset_union_left hyR, hyA⟩
    · obtain ⟨k, ⟨⟨r, s⟩, ⟨hr, hs⟩, rfl⟩⟩ := mem_iUnion.mp hy
      by_cases hr0 : r = 0
      · subst r
        obtain ⟨hyR, hyA⟩ := htrace.symm.subset
          (hcore k (mem_image_of_mem (v k) (show (0, s) ∈ {0} ×ˢ Icc (0 : ℝ) 1 from
            ⟨rfl, hs⟩)))
        exact ⟨image_mono subset_union_left hyR, hyA⟩
      · have hrp : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
        have ht : 2 * r ∈ Ioc (0 : ℝ) c := by constructor <;> linarith [hr.2]
        have hm := (hlevels (2 * r) ht).symm.subset
          (mem_iUnion.mpr ⟨k, (r, s), ⟨by change r = 2 * r / 2; ring, hs⟩, rfl⟩)
        obtain ⟨⟨⟨x, t⟩, ⟨hx, htr⟩, heq⟩, hyA⟩ := hm
        change t = 2 * r at htr
        subst t
        exact ⟨⟨ρ (x, 2 * r), Or.inr (hW.subset
          (mem_image_of_mem ρ ⟨hx, ht.1.le, ht.2⟩)), heq⟩, hyA⟩

theorem Section34SeamMarkedBandFilling.exists_enlargement_with_individual_sheet_traces
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {Cc Cp Cq As Bs S T D F J₀ J₁ : Set M}
    (h : Section34SeamMarkedBandFilling Cc Cp Cq As Bs S T D F J₀ J₁) :
    ∃ (P V : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → M)
      (H : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)) (c : ℝ)
      (C : Fin 2 → Set (EuclideanSpace ℝ (Fin 3)))
      (f : Fin 2 → (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)) (α β : Fin 2 → Bool),
      IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧ u '' P = Cc ∧
      V ⊆ P ∧ u '' V ⊆ interior S ∧ 0 < c ∧ c ≤ 1 ∧
      IsCylindricalDiagram H (Icc (-c) (1 + c) ×ˢ Icc (-c) (1 + c)) V ∧
      (∀ z ∈ Icc (-c) (1 + c) ×ˢ Icc (-c) (1 + c), H (z, 0) = H (z, 1)) ∧
      Disjoint (C 0) (C 1) ∧
      (∀ k, IsCylindricalDiagram (f k) spliceSquare (C k) ∧ C k ⊆ P ∧
        (∀ z ∈ spliceSquare, f k (z, 0) = f k (z, 1)) ∧
        u '' (f k '' section34MarkedAxis) = ![J₀, J₁] k) ∧
      u '' V ∩ As = F ∪ ⋃ k,
        (fun z : ℝ × ℝ => u (f k ((if α k then -z.1 else z.1, 0), z.2))) ''
          (Icc (0 : ℝ) (c / 2) ×ˢ Icc (0 : ℝ) 1) ∧
      u '' V ∩ Bs = D ∪ ⋃ k,
        (fun z : ℝ × ℝ => u (f k ((0, if β k then -z.1 else z.1), z.2))) ''
          (Icc (0 : ℝ) (c / 2) ×ˢ Icc (0 : ℝ) 1) := by
  have hseams := h.toFaceAlignedBandFilling.seams_subset_faces
  obtain ⟨P, u, R, g, a, A₀, A₁, δ₀, δ₁, hP, hu, hcell, hRfin, -, hRP, -, -, -, -, -, -,
    hfirst, hsecond, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    C, f, α, β, hCdis, -, hfamily, c, L, W, ρ, H,
    -, hH, hHends, -, -, hsupport, hc, hc1, -, -, -, -, -, -, -, hWP, -, hρ,
    hzero, -, -, -, -, hlevels, -⟩ := h
  let _ : Finite R.faces := hRfin.to_subtype
  let v₀ := fun (k : Fin 2) (z : ℝ × ℝ) => u (f k ((if α k then -z.1 else z.1, 0), z.2))
  let v₁ := fun (k : Fin 2) (z : ℝ × ℝ) => u (f k ((0, if β k then -z.1 else z.1), z.2))
  have haxis₀ (k : Fin 2) : v₀ k '' ({0} ×ˢ Icc (0 : ℝ) 1) ⊆ F := by
    rintro y ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩
    change r = 0 at hr
    subst r
    have hz : u (f k (0, t)) ∈ ![J₀, J₁] k :=
      (hfamily k).2.2.2.2.1.subset ⟨f k (0, t), ⟨(0, t), ⟨rfl, ht⟩, rfl⟩, rfl⟩
    have hmem : u (f k (0, t)) ∈ J₀ ∪ J₁ := by
      fin_cases k
      · exact Or.inl hz
      · exact Or.inr hz
    have hm := (hseams hmem).2
    change u (f k ((0, 0), t)) ∈ F at hm
    simpa [v₀] using hm
  have haxis₁ (k : Fin 2) : v₁ k '' ({0} ×ˢ Icc (0 : ℝ) 1) ⊆ D := by
    rintro y ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩
    change r = 0 at hr
    subst r
    have hz : u (f k (0, t)) ∈ ![J₀, J₁] k :=
      (hfamily k).2.2.2.2.1.subset ⟨f k (0, t), ⟨(0, t), ⟨rfl, ht⟩, rfl⟩, rfl⟩
    have hmem : u (f k (0, t)) ∈ J₀ ∪ J₁ := by
      fin_cases k
      · exact Or.inl hz
      · exact Or.inr hz
    have hm := (hseams hmem).1
    change u (f k ((0, 0), t)) ∈ D at hm
    simpa [v₁] using hm
  have hlevel₀ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) c) :
      (u ∘ ρ) '' (frontier R.space ×ˢ {t}) ∩ As =
        ⋃ k, v₀ k '' ({t / 2} ×ˢ Icc (0 : ℝ) 1) := by
    rw [(hlevels t ht).1]
    apply iUnion_congr
    intro k
    ext y
    simp only [mem_image, Prod.exists, mem_prod, mem_singleton_iff]
    simp [v₀, neg_div]
  have hlevel₁ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) c) :
      (u ∘ ρ) '' (frontier R.space ×ˢ {t}) ∩ Bs =
        ⋃ k, v₁ k '' ({t / 2} ×ˢ Icc (0 : ℝ) 1) := by
    rw [(hlevels t ht).2]
    apply iUnion_congr
    intro k
    ext y
    simp only [mem_image, Prod.exists, mem_prod, mem_singleton_iff]
    simp [v₁, neg_div]
  refine ⟨P, R.space ∪ W, u, H, c, C, f, α, β, hP, hu, hcell,
    union_subset hRP (hWP.trans interior_subset), hsupport, hc, hc1, hH, hHends,
    hCdis, ?_, ?_, ?_⟩
  · intro k
    exact ⟨(hfamily k).2.2.1, (hfamily k).2.1.trans interior_subset,
      (hfamily k).2.2.2.1, (hfamily k).2.2.2.2.1⟩
  · exact collar_union_trace_eq_radial_bands (isPolyhedron_space R).isClosed.frontier_subset
      hρ.image_eq hzero (inter_comm _ _ ▸ hfirst) haxis₀ hlevel₀
  · exact collar_union_trace_eq_radial_bands (isPolyhedron_space R).isClosed.frontier_subset
      hρ.image_eq hzero (inter_comm _ _ ▸ hsecond) haxis₁ hlevel₁

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CollaredSheetAnnuli.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CollaredSheetAnnuliActual.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem image_radial_band {E B M : Type*} [SMul ℝ B]
    (u : E → M) (f : B × ℝ → E) (v : B) (d : ℝ) :
    u '' (f '' (((fun r : ℝ => r • v) '' Icc 0 d) ×ˢ Icc (0 : ℝ) 1)) =
      (fun z : ℝ × ℝ => u (f (z.1 • v, z.2))) '' (Icc 0 d ×ˢ Icc (0 : ℝ) 1) := by
  rw [← image_comp]
  have hp : ((fun r : ℝ => r • v) '' Icc 0 d) ×ˢ Icc (0 : ℝ) 1 =
      Prod.map (fun r : ℝ => r • v) id '' (Icc 0 d ×ˢ Icc (0 : ℝ) 1) := by
    rw [prodMap_image_prod, image_id]
  rw [hp, ← image_comp]
  rfl

theorem Section34SeamMarkedBandFilling.exists_enlargement_with_sheet_annuli
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {Cc Cp Cq As Bs S T D F J₀ J₁ : Set M}
    (h : Section34SeamMarkedBandFilling Cc Cp Cq As Bs S T D F J₀ J₁) :
    ∃ (P V X Y : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → M)
      (H : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)) (c : ℝ)
      (C : Fin 2 → Set (EuclideanSpace ℝ (Fin 3)))
      (f : Fin 2 → (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)) (α β : Fin 2 → Bool),
      IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧ u '' P = Cc ∧
      V ⊆ P ∧ u '' V ⊆ interior S ∧ 0 < c ∧ c ≤ 1 ∧
      IsCylindricalDiagram H (Icc (-c) (1 + c) ×ˢ Icc (-c) (1 + c)) V ∧
      (∀ z ∈ Icc (-c) (1 + c) ×ˢ Icc (-c) (1 + c), H (z, 0) = H (z, 1)) ∧
      (∀ k, IsCylindricalDiagram (f k) spliceSquare (C k) ∧ C k ⊆ P ∧
        u '' (f k '' section34MarkedAxis) = ![J₀, J₁] k) ∧
      IsPLAnnulusWithEnds X
        (f 0 '' ({(if α 0 then -c / 2 else c / 2, 0)} ×ˢ Icc (0 : ℝ) 1))
        (f 1 '' ({(if α 1 then -c / 2 else c / 2, 0)} ×ˢ Icc (0 : ℝ) 1)) ∧
      IsPLAnnulusWithEnds Y
        (f 0 '' ({(0, if β 0 then -c / 2 else c / 2)} ×ˢ Icc (0 : ℝ) 1))
        (f 1 '' ({(0, if β 1 then -c / 2 else c / 2)} ×ˢ Icc (0 : ℝ) 1)) ∧
      X ⊆ P ∧ Y ⊆ P ∧ u '' X = u '' V ∩ As ∧ u '' Y = u '' V ∩ Bs := by
  obtain ⟨P, u, R, g, a, A₀, A₁, δ₀, δ₁, hP, hu, hcell, hRfin, -, hRP, -,
    hg, hends, -, -, -, hfirst, hsecond, -, -, ha, -, hzero, hone,
    hδ₀, hδ₁, hδ₀₀, hδ₀₁, hδ₁₀, hδ₁₁, hcover, -, hface₀, hface₁,
    C, f, α, β, hCdis, -, hfamily, c, L, W, ρ, H,
    -, hH, hHends, -, -, hsupport, hc, hc1, -, -, -, -, -, -, -, hWP, -, hρ,
    hρzero, -, -, -, -, hlevels, -⟩ := h
  let _ : Finite R.faces := hRfin.to_subtype
  let I := Icc (0 : ℝ) 1
  let X₀ := g '' (A₀ ×ˢ I)
  let X₁ := g '' (A₁ ×ˢ I)
  let v₀ := fun k : Fin 2 => (if α k then (-1 : ℝ) else 1, (0 : ℝ))
  let v₁ := fun k : Fin 2 => ((0 : ℝ), if β k then (-1 : ℝ) else 1)
  let Y₀ := fun k => f k '' (((fun r : ℝ => r • v₀ k) '' Icc 0 (c / 2)) ×ˢ I)
  let Y₁ := fun k => f k '' (((fun r : ℝ => r • v₁ k) '' Icc 0 (c / 2)) ×ˢ I)
  have hA₀ : A₀ ⊆ I ×ˢ I :=
    (subset_union_left.trans hcover.subset).trans (isClosed_Icc.prod isClosed_Icc).frontier_subset
  have hA₁ : A₁ ⊆ I ×ˢ I :=
    (subset_union_right.trans hcover.subset).trans (isClosed_Icc.prod isClosed_Icc).frontier_subset
  have hX₀R : X₀ ⊆ R.space := (image_mono (prod_mono_left hA₀)).trans hg.image_eq.subset
  have hX₁R : X₁ ⊆ R.space := (image_mono (prod_mono_left hA₁)).trans hg.image_eq.subset
  have haxisP (k : Fin 2) : f k '' section34MarkedAxis ⊆ P :=
    ((image_mono (prod_mono_left (singleton_subset_iff.mpr
      (by norm_num [spliceSquare, Prod.le_def])))).trans (hfamily k).2.2.1.image_eq.subset).trans
      ((hfamily k).2.1.trans interior_subset)
  have haxis (k : Fin 2) : g '' ({a k} ×ˢ I) = f k '' section34MarkedAxis := by
    apply (hu.injOn.image_eq_image_iff
      (((image_mono (prod_mono_left (singleton_subset_iff.mpr
        ((isClosed_Icc.prod isClosed_Icc).frontier_subset (ha k))))).trans
          hg.image_eq.subset).trans hRP) (haxisP k)).mp
    rw [(hfamily k).2.2.2.2.1, ← image_comp]
    fin_cases k
    · exact hzero
    · exact hone
  have hX₀ := hg.isPLAnnulusWithEnds_base_arc hends hδ₀ hA₀
  have hX₁ := hg.isPLAnnulusWithEnds_base_arc hends hδ₁ hA₁
  rw [hδ₀₀, hδ₀₁, haxis 0, haxis 1] at hX₀
  rw [hδ₁₀, hδ₁₁, haxis 0, haxis 1] at hX₁
  have hribbons (k : Fin 2) := (hfamily k).2.2.1.outgoing_ribbon_annuli (d := c / 2)
    (hfamily k).2.2.2.1 (div_pos hc (by norm_num)) (by linarith)
    (hfamily k).2.2.2.2.2.2.2.2.2.2
  have hY₀C (k : Fin 2) : Y₀ k ⊆ C k := (hribbons k).2.2.1
  have hY₁C (k : Fin 2) : Y₁ k ⊆ C k := (hribbons k).2.2.2.1
  have hwhole₀ := hX₀.union_two_external_annuli hX₀R
    (hribbons 0).1 (hribbons 1).1 (hribbons 0).2.2.2.2.1 (hribbons 1).2.2.2.2.1
    (hCdis.mono (hY₀C 0) (hY₀C 1))
  have hwhole₁ := hX₁.union_two_external_annuli hX₁R
    (hribbons 0).2.1 (hribbons 1).2.1 (hribbons 0).2.2.2.2.2 (hribbons 1).2.2.2.2.2
    (hCdis.mono (hY₁C 0) (hY₁C 1))
  have hcore₀ (k : Fin 2) : (fun z : ℝ × ℝ => u (f k (z.1 • v₀ k, z.2))) ''
      ({0} ×ˢ I) ⊆ F := by
    rintro _ ⟨⟨r, s⟩, ⟨hr, hs⟩, rfl⟩
    change r = 0 at hr
    subst r
    simp only [zero_smul]
    have hx : f k (0, s) ∈ X₀ := by
      have hz : f k (0, s) ∈ f k '' section34MarkedAxis := ⟨(0, s), ⟨rfl, hs⟩, rfl⟩
      fin_cases k
      · exact hX₀.rims_subset.1 hz
      · exact hX₀.rims_subset.2 hz
    exact hface₀.subset (show u (f k (0, s)) ∈ (u ∘ g) '' (A₀ ×ˢ I) from
      image_comp u g _ ▸ mem_image_of_mem u hx)
  have hcore₁ (k : Fin 2) : (fun z : ℝ × ℝ => u (f k (z.1 • v₁ k, z.2))) ''
      ({0} ×ˢ I) ⊆ D := by
    rintro _ ⟨⟨r, s⟩, ⟨hr, hs⟩, rfl⟩
    change r = 0 at hr
    subst r
    simp only [zero_smul]
    have hx : f k (0, s) ∈ X₁ := by
      have hz : f k (0, s) ∈ f k '' section34MarkedAxis := ⟨(0, s), ⟨rfl, hs⟩, rfl⟩
      fin_cases k
      · exact hX₁.rims_subset.1 hz
      · exact hX₁.rims_subset.2 hz
    exact hface₁.subset (show u (f k (0, s)) ∈ (u ∘ g) '' (A₁ ×ˢ I) from
      image_comp u g _ ▸ mem_image_of_mem u hx)
  have hlevel₀ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) c) :
      (u ∘ ρ) '' (frontier R.space ×ˢ {t}) ∩ As =
        ⋃ k, (fun z : ℝ × ℝ => u (f k (z.1 • v₀ k, z.2))) '' ({t / 2} ×ˢ I) := by
    rw [(hlevels t ht).1]
    apply iUnion_congr
    intro k
    ext y
    simp only [mem_image, Prod.exists, mem_prod, mem_singleton_iff]
    cases hα : α k <;> simp [v₀, hα, Prod.smul_mk, smul_eq_mul, neg_div, I]
  have hlevel₁ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) c) :
      (u ∘ ρ) '' (frontier R.space ×ˢ {t}) ∩ Bs =
        ⋃ k, (fun z : ℝ × ℝ => u (f k (z.1 • v₁ k, z.2))) '' ({t / 2} ×ˢ I) := by
    rw [(hlevels t ht).2]
    apply iUnion_congr
    intro k
    ext y
    simp only [mem_image, Prod.exists, mem_prod, mem_singleton_iff]
    cases hβ : β k <;> simp [v₁, hβ, Prod.smul_mk, smul_eq_mul, neg_div, I]
  have htrace₀ := collar_union_trace_eq_radial_bands (isPolyhedron_space R).isClosed.frontier_subset
    hρ.image_eq hρzero (inter_comm _ _ ▸ hfirst) hcore₀ hlevel₀
  have htrace₁ := collar_union_trace_eq_radial_bands (isPolyhedron_space R).isClosed.frontier_subset
    hρ.image_eq hρzero (inter_comm _ _ ▸ hsecond) hcore₁ hlevel₁
  have htwo (Z : Fin 2 → Set M) : (⋃ k, Z k) = Z 0 ∪ Z 1 := by
    ext y
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨k, hk⟩
      fin_cases k
      · exact Or.inl hk
      · exact Or.inr hk
    · rintro (hy | hy)
      · exact ⟨0, hy⟩
      · exact ⟨1, hy⟩
  refine ⟨P, R.space ∪ W, X₀ ∪ (Y₀ 0 ∪ Y₀ 1), X₁ ∪ (Y₁ 0 ∪ Y₁ 1), u, H, c,
    C, f, α, β, hP, hu, hcell, union_subset hRP (hWP.trans interior_subset), hsupport,
    hc, hc1, hH, hHends, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact ⟨(hfamily k).2.2.1, (hfamily k).2.1.trans interior_subset,
      (hfamily k).2.2.2.2.1⟩
  · simpa only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_ite, mul_neg_one, mul_one,
      neg_div, v₀, X₀, Y₀, I] using hwhole₀
  · simpa only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_ite, mul_neg_one, mul_one,
      neg_div, v₁, X₁, Y₁, I] using hwhole₁
  · exact union_subset (hX₀R.trans hRP) (union_subset
      ((hY₀C 0).trans ((hfamily 0).2.1.trans interior_subset))
      ((hY₀C 1).trans ((hfamily 1).2.1.trans interior_subset)))
  · exact union_subset (hX₁R.trans hRP) (union_subset
      ((hY₁C 0).trans ((hfamily 0).2.1.trans interior_subset))
      ((hY₁C 1).trans ((hfamily 1).2.1.trans interior_subset)))
  · rw [htrace₀, image_union, image_union]
    have hx : u '' X₀ = F := by simpa only [X₀, I, image_comp] using hface₀
    rw [hx, htwo]
    exact congrArg (fun Z => F ∪ Z) (congrArg₂ (· ∪ ·)
      (image_radial_band u (f 0) (v₀ 0) (c / 2))
      (image_radial_band u (f 1) (v₀ 1) (c / 2)))
  · rw [htrace₁, image_union, image_union]
    have hx : u '' X₁ = D := by simpa only [X₁, I, image_comp] using hface₁
    rw [hx, htwo]
    exact congrArg (fun Z => D ∪ Z) (congrArg₂ (· ∪ ·)
      (image_radial_band u (f 0) (v₁ 0) (c / 2))
      (image_radial_band u (f 1) (v₁ 1) (c / 2)))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CollaredSheetAnnuliActual.lean ======
