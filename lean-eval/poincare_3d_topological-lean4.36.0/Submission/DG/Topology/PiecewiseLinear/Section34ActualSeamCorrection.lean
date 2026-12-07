-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34FillingRibbonContacts.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34FillingFaceAnnuli.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCornerBicollar.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCornerCoreAlignment.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34FillingCornerBicollar.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamCorrection.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PairedSeamCorrection.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ActualSeamCorrection.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34CrossingNeighborhoodQuadrants
import Submission.DG.Topology.PiecewiseLinear.Section34CylindricalCancellation
import Submission.DG.Topology.PiecewiseLinear.Section34CylindricalAnnuli
import Submission.DG.Topology.PiecewiseLinear.CylindricalFrontier
import Submission.DG.Topology.PiecewiseLinear.AnnulusBoundary
import Submission.DG.Topology.PiecewiseLinear.Section34CrossingRibbonAnnuli
import Submission.DG.Topology.PiecewiseLinear.Bicollar
import Submission.DG.Topology.PiecewiseLinear.EssentialPolygonProductCoordinates
import Submission.DG.Topology.PiecewiseLinear.Section34SeamCorrectionFromSides
import Submission.DG.Topology.PiecewiseLinear.Section34SeamCorrectionFaceCoordinates
import Submission.DG.Topology.PiecewiseLinear.Section34SeamCorrectionConjugacy
import Submission.DG.Topology.PiecewiseLinear.Section34SeamCorrectionComposition
import Submission.DG.Topology.PiecewiseLinear.Section34RegularCircleCylinder

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34FillingRibbonContacts.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem horizontal_spoke (a : Bool) {p : ℝ × ℝ} :
    p ∈ segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf (if a then 0 else 2)) ↔
      p.1 ∈ (if a then Icc (0 : ℝ) 1 else Icc (-1 : ℝ) 0) ∧ p.2 = 0 := by
  cases a
  · simp only [Bool.false_eq_true, ↓reduceIte, mem_segment_zero_prod_iff]
    constructor
    · rintro ⟨t, ht₀, ht₁, hx, hy⟩
      norm_num [fourSpokeModelLeaf] at hx hy
      exact ⟨⟨by linarith, by linarith⟩, hy⟩
    · rintro ⟨⟨hx₀, hx₁⟩, hy⟩
      exact ⟨-p.1, by linarith, by linarith, by simp [fourSpokeModelLeaf],
        by simpa [fourSpokeModelLeaf] using hy⟩
  · simp only [↓reduceIte, mem_segment_zero_prod_iff]
    constructor
    · rintro ⟨t, ht₀, ht₁, hx, hy⟩
      norm_num [fourSpokeModelLeaf] at hx hy
      exact ⟨⟨by linarith, by linarith⟩, hy⟩
    · rintro ⟨⟨hx₀, hx₁⟩, hy⟩
      exact ⟨p.1, hx₀, hx₁, by simp [fourSpokeModelLeaf],
        by simpa [fourSpokeModelLeaf] using hy⟩

private theorem vertical_spoke (b : Bool) {p : ℝ × ℝ} :
    p ∈ segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf (if b then 1 else 3)) ↔
      p.1 = 0 ∧ p.2 ∈ (if b then Icc (0 : ℝ) 1 else Icc (-1 : ℝ) 0) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, mem_segment_zero_prod_iff]
    constructor
    · rintro ⟨t, ht₀, ht₁, hx, hy⟩
      norm_num [fourSpokeModelLeaf] at hx hy
      exact ⟨hx, by constructor <;> linarith⟩
    · rintro ⟨hx, hy₀, hy₁⟩
      exact ⟨-p.2, by linarith, by linarith,
        by simpa [fourSpokeModelLeaf] using hx, by simp [fourSpokeModelLeaf]⟩
  · simp only [↓reduceIte, mem_segment_zero_prod_iff]
    constructor
    · rintro ⟨t, ht₀, ht₁, hx, hy⟩
      norm_num [fourSpokeModelLeaf] at hx hy
      exact ⟨hx, by constructor <;> linarith⟩
    · rintro ⟨hx, hy₀, hy₁⟩
      exact ⟨p.2, hy₀, hy₁,
        by simpa [fourSpokeModelLeaf] using hx, by simp [fourSpokeModelLeaf]⟩

private theorem quadrant_inter_horizontal (a b : Bool) :
    section34CrossingQuadrant a b ∩
      (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf 0) ∪
        segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf 2)) =
      segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf (if a then 0 else 2)) := by
  ext p
  change (p ∈ section34CrossingQuadrant a b ∧
    (p ∈ segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf (if true then 0 else 2)) ∨
      p ∈ segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf (if false then 0 else 2)))) ↔ _
  rw [horizontal_spoke, horizontal_spoke, horizontal_spoke]
  cases a <;> cases b <;>
    simp only [section34CrossingQuadrant, Bool.false_eq_true, ↓reduceIte, mem_prod, mem_Icc] <;>
    constructor <;> intro h
  all_goals aesop

private theorem quadrant_inter_vertical (a b : Bool) :
    section34CrossingQuadrant a b ∩
      (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf 1) ∪
        segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf 3)) =
      segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf (if b then 1 else 3)) := by
  ext p
  change (p ∈ section34CrossingQuadrant a b ∧
    (p ∈ segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf (if true then 1 else 3)) ∨
      p ∈ segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf (if false then 1 else 3)))) ↔ _
  rw [vertical_spoke, vertical_spoke, vertical_spoke]
  cases a <;> cases b <;>
    simp only [section34CrossingQuadrant, Bool.false_eq_true, ↓reduceIte, mem_prod, mem_Icc] <;>
    constructor <;> intro h
  all_goals aesop

theorem IsCylindricalDiagram.filling_face_ribbon_contacts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (ℝ × ℝ) × ℝ → E} {C R A B F D : Set E}
    (hf : IsCylindricalDiagram f spliceSquare C)
    (hends : ∀ x ∈ spliceSquare, f (x, 0) = f (x, 1))
    (hfirst : f '' (section34MarkedRibbon 0 ∪ section34MarkedRibbon 2) = C ∩ A)
    (hsecond : f '' (section34MarkedRibbon 1 ∪ section34MarkedRibbon 3) = C ∩ B)
    {a b : Bool}
    (hquadrant : f '' (section34CrossingQuadrant a b ×ˢ Icc (0 : ℝ) 1) = C ∩ R)
    (hF : A ∩ R = F) (hD : B ∩ R = D) :
    C ∩ F = f '' section34MarkedRibbon (if a then 0 else 2) ∧
      C ∩ D = f '' section34MarkedRibbon (if b then 1 else 3) := by
  have hleft : C ∩ F = (C ∩ R) ∩ (C ∩ A) := by
    rw [← hF]
    ext x
    simp only [mem_inter_iff]
    tauto
  have hright : C ∩ D = (C ∩ R) ∩ (C ∩ B) := by
    rw [← hD]
    ext x
    simp only [mem_inter_iff]
    tauto
  rw [hleft, hright, ← hquadrant, ← hfirst, ← hsecond]
  simp only [section34MarkedRibbon, ← union_prod]
  constructor
  · rw [hf.inter_images_base_regions hends
      (section34_crossing_quadrant_subset_square a b)
      (union_subset (segment_zero_fourSpokeModelLeaf_subset 0)
        (segment_zero_fourSpokeModelLeaf_subset 2)), quadrant_inter_horizontal]
  · rw [hf.inter_images_base_regions hends
      (section34_crossing_quadrant_subset_square a b)
      (union_subset (segment_zero_fourSpokeModelLeaf_subset 1)
        (segment_zero_fourSpokeModelLeaf_subset 3)), quadrant_inter_vertical]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34FillingRibbonContacts.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34FillingFaceAnnuli.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem IsCylindricalDiagram.exists_base_arc_annulus_complex
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E × ℝ → F} {P A : Set E} {S : Set F}
    (hf : IsCylindricalDiagram f P S) (hends : ∀ x ∈ P, f (x, 0) = f (x, 1))
    {δ : ℝ → E} (hδ : IsPLHomeomorphOn δ (Icc 0 1) A) (hAP : A ⊆ P) :
    ∃ H : Geometry.SimplicialComplex ℝ F, H.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 2 H ∧ IsConnected H.space ∧
      H.space = f '' (A ×ˢ Icc (0 : ℝ) 1) ∧
      (boundaryComplex 2 H).space = f '' ({δ 0} ×ˢ Icc (0 : ℝ) 1) ∪
        f '' ({δ 1} ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨ρ, hρ, hzero, hone⟩ := hf.exists_annulus_chart_of_base_arc hends hδ hAP
  have hcircle : IsPLSphere 1 (stdSimplexBoundary 2) := by
    rw [← simplexBoundary_stdVertices_space 1]
    exact isPLSphere_simplexBoundary_std 1
  obtain ⟨H, hHfin, hH, hconn, hspace, hboundary⟩ :=
    hρ.exists_annulus_complex hcircle (by norm_num)
  refine ⟨H, hHfin, hH, hconn, hspace, ?_⟩
  rw [hboundary, ← singleton_union, prod_union, image_union, hzero, hone]

open Classical in
theorem IsCylindricalDiagram.exists_filling_face_annuli
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 3 R) (hdim : Module.finrank ℝ E = 3)
    {f : (ℝ × ℝ) × ℝ → E}
    (hf : IsCylindricalDiagram f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) R.space)
    (hends : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f (x, 0) = f (x, 1))
    {A : Fin 2 → Set (ℝ × ℝ)} {δ : Fin 2 → ℝ → ℝ × ℝ} {p : Fin 2 → ℝ × ℝ}
    (hδ : ∀ k, IsPLHomeomorphOn (δ k) (Icc 0 1) (A k))
    (hzero : ∀ k, δ k 0 = p 0) (hone : ∀ k, δ k 1 = p 1)
    (hcover : A 0 ∪ A 1 = frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hinter : A 0 ∩ A 1 = {p 0, p 1}) :
    ∃ H : Fin 2 → Geometry.SimplicialComplex ℝ E,
      (∀ k, (H k).faces.Finite ∧ IsCombinatorialManifoldWithBoundary 2 (H k) ∧
        IsConnected (H k).space ∧ (H k).space = f '' (A k ×ˢ Icc (0 : ℝ) 1) ∧
        (boundaryComplex 2 (H k)).space = f '' ({p 0} ×ˢ Icc (0 : ℝ) 1) ∪
          f '' ({p 1} ×ˢ Icc (0 : ℝ) 1)) ∧
      (∀ k, (H k).space ⊆ (boundaryComplex 3 R).space) ∧
      (H 0).space ∪ (H 1).space = (boundaryComplex 3 R).space ∧
      (H 0).space ∩ (H 1).space = f '' ({p 0} ×ˢ Icc (0 : ℝ) 1) ∪
        f '' ({p 1} ×ˢ Icc (0 : ℝ) 1) := by
  let _ : DecidableEq (ℝ × ℝ) := Classical.decEq _
  have hAfront (k : Fin 2) : A k ⊆ frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    rw [← hcover]
    fin_cases k
    · exact subset_union_left
    · exact subset_union_right
  have hAP (k : Fin 2) : A k ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    (hAfront k).trans isPLBall_unit_square.isPolyhedron.isClosed.frontier_subset
  choose H hHfin hH hconn hspace hboundary using
    fun k => hf.exists_base_arc_annulus_complex hends (hδ k) (hAP k)
  obtain ⟨B, hBfin, hBspace⟩ := isPLBall_unit_square.isPolyhedron.exists_simplicialComplex
  let _ : Finite B.faces := hBfin.to_subtype
  have hB : IsPLBall 2 B.space := hBspace.symm ▸ isPLBall_unit_square
  have hfB : IsCylindricalDiagram f B.space R.space := hBspace.symm ▸ hf
  have hside := hfB.frontier_eq_image_side B R hB hR hdim
  have hBfront := frontier_space_eq_boundaryComplex_space_of_finrank
    (by simp : Module.finrank ℝ (ℝ × ℝ) = 2) B hB.isCombinatorialManifoldWithBoundary
  rw [← hBfront, hBspace, frontier_space_eq_boundaryComplex_space_of_finrank hdim R hR] at hside
  have hfull : (H 0).space ∪ (H 1).space = (boundaryComplex 3 R).space := by
    rw [hspace 0, hspace 1, ← image_union, ← union_prod, hcover, ← hside]
  refine ⟨H, ?_, ?_, hfull, ?_⟩
  · intro k
    exact ⟨hHfin k, hH k, hconn k, hspace k, by simpa only [hzero, hone] using hboundary k⟩
  · intro k
    rw [← hfull]
    fin_cases k
    · exact subset_union_left
    · exact subset_union_right
  · rw [hspace 0, hspace 1, hf.inter_images_base_regions hends (hAP 0) (hAP 1),
      hinter, ← singleton_union, union_prod, image_union]

open Classical in
theorem boundary_rim_tube_interiors_mem_nhdsSetWithin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : Geometry.SimplicialComplex ℝ E) {J C : Fin 2 → Set E}
    (hboundary : (boundaryComplex 2 H).space = J 0 ∪ J 1)
    (hJC : ∀ k, J k ⊆ interior (C k)) :
    H.space ∩ (interior (C 0) ∪ interior (C 1)) ∈
      𝓝ˢ[H.space] (boundaryComplex 2 H).space := by
  refine mem_nhdsSetWithin.mpr ⟨interior (C 0) ∪ interior (C 1),
    isOpen_interior.union isOpen_interior, ?_, fun _ hx => ⟨hx.2, hx.1⟩⟩
  rw [hboundary]
  exact union_subset_union (hJC 0) (hJC 1)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34FillingFaceAnnuli.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCornerBicollar.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCylindricalDiagram.exists_signed_crossing_ribbon_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : (ℝ × ℝ) × ℝ → E} {C : Set E} (hf : IsCylindricalDiagram f spliceSquare C)
    (hends : ∀ x ∈ spliceSquare, f (x, 0) = f (x, 1))
    (i j : Fin 4) (hij : i ≠ j) :
    ∃ ρ : (Fin 3 → ℝ) × ℝ → E,
      IsPLHomeomorphOn ρ (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1)
        (f '' section34MarkedRibbon j ∪ f '' section34MarkedRibbon i) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
        ρ (stdTriangleLoop s, t) = f (t • fourSpokeModelLeaf i, s)) ∧
      (∀ t ∈ Icc (-1 : ℝ) 0, ∀ s ∈ Icc (0 : ℝ) 1,
        ρ (stdTriangleLoop s, t) = f ((-t) • fourSpokeModelLeaf j, s)) ∧
      (∀ Q ⊆ Icc (0 : ℝ) 1, ρ '' (stdSimplexBoundary 2 ×ˢ Q) =
        f '' (((fun t : ℝ => t • fourSpokeModelLeaf i) '' Q) ×ˢ Icc (0 : ℝ) 1)) ∧
      ∀ Q ⊆ Icc (-1 : ℝ) 0, ρ '' (stdSimplexBoundary 2 ×ˢ Q) =
        f '' (((fun t : ℝ => (-t) • fourSpokeModelLeaf j) '' Q) ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨τ, hτ, hτf, hτcore, hτzero, -, -⟩ :=
    hf.exists_crossing_ribbon_annulus_charts hends
  have hS := isPolyhedron_stdSimplexBoundary_two
  have hn : IsPLHomeomorphOn (fun t : ℝ => -t) (Icc (-1 : ℝ) 0) (Icc (0 : ℝ) 1) := by
    simpa only [neg_one_mul, add_zero] using
      isPLHomeomorphOn_mul_add_Icc_of_neg (m := (-1 : ℝ)) (c := 0)
        (a := -1) (b := 0) (a' := 0) (b' := 1) (by norm_num) (by norm_num) (by norm_num)
  have hleft := (hS.isPLHomeomorphOn_id.prodMap hn).trans (hτ j)
  have hinter : f '' section34MarkedRibbon j ∩ f '' section34MarkedRibbon i =
      f '' section34MarkedAxis := by
    rw [section34MarkedRibbon, section34MarkedRibbon,
      hf.inter_images_base_regions hends (segment_zero_fourSpokeModelLeaf_subset j)
        (segment_zero_fourSpokeModelLeaf_subset i), segment_zero_fourSpokeModelLeaf_inter hij.symm]
    rfl
  have hagree : EqOn (τ j ∘ Prod.map id (fun t : ℝ => -t)) (τ i)
      ((stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 0) ∩
        (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) := by
    rintro ⟨z, t⟩ ht
    have ht0 : t = 0 := le_antisymm ht.1.2.2 ht.2.2.1
    subst t
    simpa using hτcore j i z ht.1.1
  have hsurj : SurjOn (τ j ∘ Prod.map id (fun t : ℝ => -t))
      ((stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 0) ∩
        (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
      (f '' section34MarkedRibbon j ∩ f '' section34MarkedRibbon i) := by
    intro y hy
    obtain ⟨⟨z, t⟩, ⟨hz, ht⟩, heq⟩ := (hτzero j).symm.subset (hinter.subset hy)
    have ht0 : t = 0 := ht
    subst t
    exact ⟨(z, 0), ⟨⟨hz, by norm_num⟩, ⟨hz, by norm_num⟩⟩, by simpa using heq⟩
  obtain ⟨ρ, hρ, hρneg, hρpos⟩ := exists_isPLHomeomorphOn_union
    (hS.prod isHPolytope_Icc.isPolyhedron) (hS.prod isHPolytope_Icc.isPolyhedron)
    hleft (hτ i) hagree hsurj
  have hunion : (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 0) ∪
      (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) =
      stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1 := by
    rw [← prod_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  rw [hunion] at hρ
  have hp (t) (ht : t ∈ Icc (0 : ℝ) 1) (s) (hs : s ∈ Icc (0 : ℝ) 1) :
      ρ (stdTriangleLoop s, t) = f (t • fourSpokeModelLeaf i, s) :=
    (hρpos ⟨stdTriangleLoop_image.subset (mem_image_of_mem stdTriangleLoop hs), ht⟩).trans
      (hτf i t ht s hs)
  have hm (t) (ht : t ∈ Icc (-1 : ℝ) 0) (s) (hs : s ∈ Icc (0 : ℝ) 1) :
      ρ (stdTriangleLoop s, t) = f ((-t) • fourSpokeModelLeaf j, s) :=
    (hρneg ⟨stdTriangleLoop_image.subset (mem_image_of_mem stdTriangleLoop hs), ht⟩).trans
      (hτf j (-t) (hn.bijOn.mapsTo ht) s hs)
  have hlevels {V : Set ℝ} {γ : ℝ → ℝ × ℝ}
      (hγ : ∀ t ∈ V, ∀ s ∈ Icc (0 : ℝ) 1, ρ (stdTriangleLoop s, t) = f (γ t, s)) :
      ρ '' (stdSimplexBoundary 2 ×ˢ V) = f '' ((γ '' V) ×ˢ Icc (0 : ℝ) 1) := by
    apply Subset.antisymm
    · rintro y ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
      obtain ⟨s, hs, rfl⟩ := stdTriangleLoop_image.symm.subset hz
      exact ⟨(γ t, s), ⟨mem_image_of_mem γ ht, hs⟩, (hγ t ht s hs).symm⟩
    · rintro y ⟨⟨p, s⟩, ⟨⟨t, ht, rfl⟩, hs⟩, rfl⟩
      exact ⟨(stdTriangleLoop s, t),
        ⟨stdTriangleLoop_image.subset (mem_image_of_mem stdTriangleLoop hs), ht⟩, hγ t ht s hs⟩
  exact ⟨ρ, hρ, hp, hm, fun Q hQ => hlevels (fun t ht => hp t (hQ ht)),
    fun Q hQ => hlevels (fun t ht => hm t (hQ ht))⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCornerBicollar.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCornerCoreAlignment.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCylindricalDiagram.exists_signed_ribbon_chart_matching_cylindrical_core
    {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : (ℝ × ℝ) × ℝ → E} {C : Set E} (hf : IsCylindricalDiagram f spliceSquare C)
    (hends : ∀ p ∈ spliceSquare, f (p, 0) = f (p, 1))
    (i j : Fin 4) (hij : i ≠ j)
    {g : A × ℝ → E} {P B : Set A} {R : Set E} (hg : IsCylindricalDiagram g P R)
    (hgends : ∀ p ∈ P, g (p, 0) = g (p, 1)) {γ : ℝ → A}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) B) (hBP : B ⊆ P)
    (haxis : f '' section34MarkedAxis = g '' ({γ 0} ×ˢ Icc (0 : ℝ) 1)) :
    ∃ (ρ : (Fin 3 → ℝ) × ℝ → E) (ν : (Fin 3 → ℝ) → (Fin 3 → ℝ)),
      IsPLHomeomorphOn ρ (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1)
        (f '' section34MarkedRibbon j ∪ f '' section34MarkedRibbon i) ∧
      IsPLHomeomorphOn ν (stdSimplexBoundary 2) (stdSimplexBoundary 2) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ρ (stdTriangleLoop s, 0) = g (γ 0, s)) ∧
      (∀ s, ∀ q ∈ Icc (0 : ℝ) 1,
        ν (stdTriangleLoop s) = stdTriangleLoop q →
        ∀ t ∈ Icc (0 : ℝ) 1, ρ (stdTriangleLoop s, t) =
          f (t • fourSpokeModelLeaf i, q)) ∧
      (∀ s, ∀ q ∈ Icc (0 : ℝ) 1,
        ν (stdTriangleLoop s) = stdTriangleLoop q →
        ∀ t ∈ Icc (-1 : ℝ) 0, ρ (stdTriangleLoop s, t) =
          f ((-t) • fourSpokeModelLeaf j, q)) ∧
      (∀ Q ⊆ Icc (0 : ℝ) 1, ρ '' (stdSimplexBoundary 2 ×ˢ Q) =
        f '' (((fun t : ℝ => t • fourSpokeModelLeaf i) '' Q) ×ˢ Icc (0 : ℝ) 1)) ∧
      ∀ Q ⊆ Icc (-1 : ℝ) 0, ρ '' (stdSimplexBoundary 2 ×ˢ Q) =
        f '' (((fun t : ℝ => (-t) • fourSpokeModelLeaf j) '' Q) ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨τ, hτ, hτpos, hτneg, hτposImage, hτnegImage⟩ :=
    hf.exists_signed_crossing_ribbon_chart hends i j hij
  obtain ⟨ψ, hψ, hψg, hψlevels⟩ :=
    hg.exists_annulus_chart_of_base_arc_with_levels hgends hγ hBP
  have hS := isPolyhedron_stdSimplexBoundary_two
  have hσ : IsPLHomeomorphOn (fun z => ψ (z, 0)) (stdSimplexBoundary 2)
      (f '' section34MarkedAxis) := by
    have h := (hS.isPLHomeomorphOn_prod_const (0 : ℝ)).trans
      (hψ.restrict (hS.prod (isHPolytope_singleton (0 : ℝ)).isPolyhedron)
        (prod_mono_right (by norm_num : ({0} : Set ℝ) ⊆ Icc 0 1)))
    rw [hψlevels {0} (by norm_num), image_singleton, ← haxis] at h
    exact h
  let r : (Fin 3 → ℝ) → E := fun z => τ (z, 0)
  have hr : IsPLHomeomorphOn r (stdSimplexBoundary 2) (f '' section34MarkedAxis) := by
    have h := (hS.isPLHomeomorphOn_prod_const (0 : ℝ)).trans
      (hτ.restrict (hS.prod (isHPolytope_singleton (0 : ℝ)).isPolyhedron)
        (prod_mono_right (by norm_num : ({0} : Set ℝ) ⊆ Icc (-1) 1)))
    have hzero := hτposImage {0} (by norm_num)
    simp only [image_singleton, zero_smul] at hzero
    rw [hzero] at h
    exact h
  let ν := Function.invFunOn r (stdSimplexBoundary 2) ∘ fun z => ψ (z, 0)
  have hν : IsPLHomeomorphOn ν (stdSimplexBoundary 2) (stdSimplexBoundary 2) :=
    hσ.trans hr.symm
  let ρ := τ ∘ Prod.map ν id
  have hρ := (hν.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id).trans hτ
  have hlevel (Q : Set ℝ) : ρ '' (stdSimplexBoundary 2 ×ˢ Q) =
      τ '' (stdSimplexBoundary 2 ×ˢ Q) := by
    rw [show ρ = τ ∘ Prod.map ν id from rfl, image_comp, prodMap_image_prod,
      hν.image_eq, image_id]
  refine ⟨ρ, ν, hρ, hν, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hz := stdTriangleLoop_image.subset (mem_image_of_mem stdTriangleLoop hs)
    exact (hr.bijOn.invOn_invFunOn.2 (hσ.bijOn.mapsTo hz)).trans
      (hψg 0 (by norm_num) s hs)
  · intro s q hq heq t ht
    change τ (ν (stdTriangleLoop s), t) = _
    rw [heq]
    exact hτpos t ht q hq
  · intro s q hq heq t ht
    change τ (ν (stdTriangleLoop s), t) = _
    rw [heq]
    exact hτneg t ht q hq
  · intro Q hQ
    exact (hlevel Q).trans (hτposImage Q hQ)
  · intro Q hQ
    exact (hlevel Q).trans (hτnegImage Q hQ)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingCornerCoreAlignment.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34FillingCornerBicollar.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCylindricalDiagram.exists_filling_corner_chart_matching_core
    {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : (ℝ × ℝ) × ℝ → E} {C R X Y F D : Set E}
    (hf : IsCylindricalDiagram f spliceSquare C)
    (hends : ∀ p ∈ spliceSquare, f (p, 0) = f (p, 1))
    (hfirst : f '' (section34MarkedRibbon 0 ∪ section34MarkedRibbon 2) = C ∩ X)
    (hsecond : f '' (section34MarkedRibbon 1 ∪ section34MarkedRibbon 3) = C ∩ Y)
    {a b : Bool}
    (hquadrant : f '' (section34CrossingQuadrant a b ×ˢ Icc (0 : ℝ) 1) = C ∩ R)
    (hF : X ∩ R = F) (hD : Y ∩ R = D)
    {g : A × ℝ → E} {P B : Set A} {S : Set E} (hg : IsCylindricalDiagram g P S)
    (hgends : ∀ p ∈ P, g (p, 0) = g (p, 1)) {γ : ℝ → A}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) B) (hBP : B ⊆ P)
    (haxis : f '' section34MarkedAxis = g '' ({γ 0} ×ˢ Icc (0 : ℝ) 1)) :
    ∃ (ρ : (Fin 3 → ℝ) × ℝ → E) (ν : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (W : Set E),
      IsPLHomeomorphOn ρ (stdSimplexBoundary 2 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) W ∧
      IsPLHomeomorphOn ν (stdSimplexBoundary 2) (stdSimplexBoundary 2) ∧ W ⊆ F ∪ D ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ρ (stdTriangleLoop s, 0) = g (γ 0, s)) ∧
      ρ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) (1 / 2)) ⊆ F ∧
      ρ '' (stdSimplexBoundary 2 ×ˢ Icc (-(1 / 2) : ℝ) 0) ⊆ D ∧
      (∀ s, ∀ q ∈ Icc (0 : ℝ) 1, ν (stdTriangleLoop s) = stdTriangleLoop q →
        ∀ t ∈ Icc (0 : ℝ) (1 / 2), ρ (stdTriangleLoop s, t) =
          f (t • fourSpokeModelLeaf (if a then 0 else 2), q)) ∧
      (∀ s, ∀ q ∈ Icc (0 : ℝ) 1, ν (stdTriangleLoop s) = stdTriangleLoop q →
        ∀ t ∈ Icc (-(1 / 2) : ℝ) 0, ρ (stdTriangleLoop s, t) =
          f ((-t) • fourSpokeModelLeaf (if b then 1 else 3), q)) ∧
      (∀ Q ⊆ Icc (0 : ℝ) (1 / 2), ρ '' (stdSimplexBoundary 2 ×ˢ Q) =
        f '' (((fun t : ℝ => t • fourSpokeModelLeaf (if a then 0 else 2)) '' Q) ×ˢ
          Icc (0 : ℝ) 1)) ∧
      ∀ Q ⊆ Icc (-(1 / 2) : ℝ) 0, ρ '' (stdSimplexBoundary 2 ×ˢ Q) =
        f '' (((fun t : ℝ => (-t) • fourSpokeModelLeaf (if b then 1 else 3)) '' Q) ×ˢ
          Icc (0 : ℝ) 1) := by
  let i : Fin 4 := if a then 0 else 2
  let j : Fin 4 := if b then 1 else 3
  have hij : i ≠ j := by cases a <;> cases b <;> decide
  obtain ⟨ρ, ν, hρ, hν, hcore, hpos, hneg, hposImage, hnegImage⟩ :=
    hf.exists_signed_ribbon_chart_matching_cylindrical_core hends i j hij hg hgends
      hγ hBP haxis
  obtain ⟨hFi, hDj⟩ := hf.filling_face_ribbon_contacts hends hfirst hsecond hquadrant hF hD
  have hiF : f '' section34MarkedRibbon i ⊆ F := hFi.symm.subset.trans inter_subset_right
  have hjD : f '' section34MarkedRibbon j ⊆ D := hDj.symm.subset.trans inter_subset_right
  have hp : Icc (0 : ℝ) (1 / 2) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc le_rfl (by norm_num)
  have hn : Icc (-(1 / 2) : ℝ) 0 ⊆ Icc (-1 : ℝ) 0 :=
    Icc_subset_Icc (by norm_num) le_rfl
  have hsmall : stdSimplexBoundary 2 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2) ⊆
      stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono_right (Icc_subset_Icc (by norm_num) (by norm_num))
  have hρsmall := hρ.restrict
    (isPolyhedron_stdSimplexBoundary_two.prod isHPolytope_Icc.isPolyhedron) hsmall
  have hspoke (k : Fin 4) : (fun t : ℝ => t • fourSpokeModelLeaf k) '' Icc 0 1 =
      segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf k) := by
    simpa using (segment_eq_image ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf k)).symm
  have hnegSpoke : (fun t : ℝ => (-t) • fourSpokeModelLeaf j) '' Icc (-1 : ℝ) 0 =
      segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf j) := by
    have heq : (fun t : ℝ => -t) '' Icc (-1 : ℝ) 0 = Icc (0 : ℝ) 1 := by
      simp
    rw [show (fun t : ℝ => (-t) • fourSpokeModelLeaf j) =
      (fun t : ℝ => t • fourSpokeModelLeaf j) ∘ (fun t => -t) from rfl,
      image_comp, heq, hspoke]
  have hposAll : ρ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ F := by
    rw [hposImage _ Subset.rfl, hspoke]
    exact hiF
  have hnegAll : ρ '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 0) ⊆ D := by
    rw [hnegImage _ Subset.rfl, hnegSpoke]
    exact hjD
  refine ⟨ρ, ν, _, hρsmall, hν, ?_, hcore,
    (image_mono (prod_mono_right hp)).trans hposAll,
    (image_mono (prod_mono_right hn)).trans hnegAll,
    (fun s q hq heq t ht => hpos s q hq heq t (hp ht)),
    (fun s q hq heq t ht => hneg s q hq heq t (hn ht)),
    (fun Q hQ => hposImage Q (hQ.trans hp)), fun Q hQ => hnegImage Q (hQ.trans hn)⟩
  exact ((image_mono hsmall).trans hρ.image_eq.subset).trans
    (union_subset (hjD.trans subset_union_right) (hiF.trans subset_union_left))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34FillingCornerBicollar.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamCorrection.lean ======
section


open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem IsCylindricalDiagram.exists_one_seam_volume_correction
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLBall 2 K.space)
    {A B : Set E} {δ ε : ℝ → E}
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) A) (hε : IsPLHomeomorphOn ε (Icc 0 1) B)
    (hεzero : ε 0 = δ 0) (hεone : ε 1 = δ 1)
    (hcover : A ∪ B = (boundaryComplex 2 K).space) (hAB : A ∩ B = {δ 0, δ 1})
    {g : E × ℝ → F} {R : Set F} (hg : IsCylindricalDiagram g K.space R)
    (hends : ∀ p ∈ K.space, g (p, 0) = g (p, 1))
    (L : Geometry.SimplicialComplex ℝ F) [Finite L.faces]
    (hL : IsCombinatorialManifoldWithBoundary 2 L)
    (hboundary : g '' ((boundaryComplex 2 K).space ×ˢ Icc (0 : ℝ) 1) = L.space)
    {d : ℝ} (hd : 0 < d) {ρ : (Fin 3 → ℝ) × ℝ → F} {W : Set F}
    (hρ : IsPLHomeomorphOn ρ (stdSimplexBoundary 2 ×ˢ Icc (-d) d) W)
    (hWL : W ⊆ L.space)
    (hzero : ∀ t ∈ Icc (0 : ℝ) 1, ρ (stdTriangleLoop t, 0) = g (δ 0, t))
    (hpos : ρ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) d) ⊆
      g '' (A ×ˢ Icc (0 : ℝ) 1))
    (hneg : ρ '' (stdSimplexBoundary 2 ×ˢ Icc (-d) 0) ⊆
      g '' (B ×ˢ Icc (0 : ℝ) 1)) :
    ∃ (θ : ℝ × ℝ → E) (r s e : ℝ) (H : F → F)
      (κ : (Fin 3 → ℝ) × E → F) (ν : (Fin 3 → ℝ) → (Fin 3 → ℝ)),
      IsPLHomeomorphOn θ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) K.space ∧
      θ (1 / 2, 0) = δ 0 ∧ r ∈ ({0, 1} : Set ℝ) ∧ s ∈ Ioo (0 : ℝ) 1 ∧
      θ (r, s) = δ 1 ∧
      θ '' ({r} ×ˢ Icc (s / 2) ((s + 1) / 2)) ∈
        𝓝[(boundaryComplex 2 K).space] (δ 1) ∧
      0 < e ∧ e ≤ d ∧ e ≤ 1 ∧ IsPLHomeomorphOn H R R ∧
      H '' (g '' (A ×ˢ Icc (0 : ℝ) 1)) = g '' (A ×ˢ Icc (0 : ℝ) 1) ∧
      H '' (g '' (B ×ˢ Icc (0 : ℝ) 1)) = g '' (B ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ p ∈ K.space, ∀ t ∈ Icc (0 : ℝ) 1, κ (stdTriangleLoop t, p) = g (p, t)) ∧
      (∀ z ∈ stdSimplexBoundary 2, ∀ t ∈ Icc (-e) e,
        H (κ (z, θ (t / 2 + 1 / 2, 0))) = ρ (z, t)) ∧
      IsPLHomeomorphOn ν (stdSimplexBoundary 2) (stdSimplexBoundary 2) ∧
      ∀ z ∈ stdSimplexBoundary 2,
        ∀ p ∈ θ '' ({r} ×ˢ Icc (s / 2) ((s + 1) / 2)),
          H (κ (z, p)) = κ (ν z, p) := by
  obtain ⟨θ, r, s, hθ, hθcore, hθbot, hθneg, hθpos, hθtop, -, -, hr, hs,
    hθother, hotherN⟩ := exists_seam_correction_rectangle K hK hδ hε hεzero hεone
      hcover hAB
  let Q := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hθbd : θ '' frontier Q = (boundaryComplex 2 K).space := by
    obtain ⟨q, hq⟩ := isPLBall_unit_square
    rw [← hq.image_stdSimplexBoundary_eq_frontier_real_prod, ← image_comp]
    exact (hq.trans hθ).image_stdSimplexBoundary_eq_boundaryComplex K rfl
  have hAbd : A ⊆ (boundaryComplex 2 K).space := hcover ▸ subset_union_left
  have hBbd : B ⊆ (boundaryComplex 2 K).space := hcover ▸ subset_union_right
  have hAK := hAbd.trans (boundaryComplex_space_subset 2 K)
  have hBK := hBbd.trans (boundaryComplex_space_subset 2 K)
  have hsmall : Icc (0 : ℝ) (1 / 4) ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hbotK : θ '' (Icc (0 : ℝ) 1 ×ˢ {0}) ⊆ K.space := by
    exact (image_mono (prod_mono_right (by norm_num : ({0} : Set ℝ) ⊆ Icc 0 1))).trans
      hθ.image_eq.subset
  have hbotbd : θ '' (Icc (0 : ℝ) 1 ×ˢ {0}) ⊆ (boundaryComplex 2 K).space := by
    rw [hθbot]
    exact union_subset ((image_mono hsmall).trans (hε.image_eq.subset.trans hBbd))
      ((image_mono hsmall).trans (hδ.image_eq.subset.trans hAbd))
  let f := g ∘ Prod.map θ id
  have hf : IsCylindricalDiagram f Q R := hg.precomp_base_equivalence hθ
  have hfends (p) (hp : p ∈ Q) : f (p, 0) = f (p, 1) :=
    hends (θ p) (hθ.bijOn.mapsTo hp)
  have himage (V : Set (ℝ × ℝ)) : f '' (V ×ˢ Icc (0 : ℝ) 1) =
      g '' ((θ '' V) ×ˢ Icc (0 : ℝ) 1) := by
    rw [show f = g ∘ Prod.map θ id from rfl, image_comp, prodMap_image_prod, image_id]
  have hAL : f '' ((Icc (0 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1) ⊆ L.space := by
    rw [himage]
    exact (image_mono (prod_mono_left hbotbd)).trans hboundary.subset
  obtain ⟨hbaseA, hbaseB, -⟩ := inter_initial_arcs_of_common_ends hδ hε
    hεzero hεone hAB
  have hAP : (f '' ((Icc (0 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1)) ∩
      (g '' (A ×ˢ Icc (0 : ℝ) 1)) =
        f '' ((Icc (1 / 2 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1) := by
    rw [himage, himage, hg.inter_images_base_regions hends hbotK hAK,
      hθbot, hθpos, hbaseA]
  have hAN : (f '' ((Icc (0 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1)) ∩
      (g '' (B ×ˢ Icc (0 : ℝ) 1)) =
        f '' ((Icc (0 : ℝ) (1 / 2) ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1) := by
    rw [himage, himage, hg.inter_images_base_regions hends hbotK hBK,
      hθbot, hθneg, hbaseB]
  obtain ⟨e, H, σ, ψ, ν, he, hed, he1, hH, hσ, hσf, hψ, hconj,
    hHneg, hHpos, hmatch, hν⟩ :=
    hf.exists_seam_volume_correction_of_surface_sides hfends L hL hAL hd hρ hWL
      (by
        intro t ht
        change ρ (stdTriangleLoop t, 0) = g (θ (1 / 2, 0), t)
        rw [hθcore]
        exact hzero t ht) hpos hneg hAP hAN
  have hleft : Icc (0 : ℝ) (1 / 2) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc le_rfl (by norm_num)
  have hright : Icc (1 / 2 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (by norm_num) le_rfl
  have hψneg := hσ.image_circle_region_of_preserved_bottom_annulus hσf hψ hconj
    hleft hHneg
  have hψpos := hσ.image_circle_region_of_preserved_bottom_annulus hσf hψ hconj
    hright hHpos
  have hψrim (q : ℝ) (hq : q ∈ ({0, 1} : Set ℝ)) :
      ψ '' (stdSimplexBoundary 2 ×ˢ {q}) = stdSimplexBoundary 2 ×ˢ {q} := by
    conv_lhs => rw [prod_singleton, image_image]
    calc
      (fun z => ψ (z, q)) '' stdSimplexBoundary 2 =
          (fun z => (ν q z, q)) '' stdSimplexBoundary 2 := image_congr (hν q hq).2.1
      _ = stdSimplexBoundary 2 ×ˢ {q} := by
        rw [show (fun z => (ν q z, q)) = (fun z => (z, q)) ∘ ν q from rfl,
          image_comp, (hν q hq).1.image_eq, ← prod_singleton]
  obtain ⟨hUA, hVB, hUbot, hVbot, hUtop, hVtop⟩ := hθ.seam_face_coordinates
    (hθbd.trans hcover.symm) hδ hε hεzero hεone hAB hθbot hθneg hθpos hθtop
  have hfaceA := image_square_face_eq_of_annulus_product_conjugacy hσf hconj
    hψ.image_eq hψrim hright hψpos inter_subset_left hUbot (Or.inl hUtop)
  have hfaceB := image_square_face_eq_of_annulus_product_conjugacy hσf hconj
    hψ.image_eq hψrim hleft hψneg inter_subset_left hVbot (Or.inr hVtop)
  rw [himage, hUA] at hfaceA
  rw [himage, hVB] at hfaceB
  let κ : (Fin 3 → ℝ) × E → F := fun z =>
    σ ((z.1, (Function.invFunOn θ Q z.2).1), (Function.invFunOn θ Q z.2).2)
  have hκθ (z : Fin 3 → ℝ) (p : ℝ × ℝ) (hp : p ∈ Q) :
      κ (z, θ p) = σ ((z, p.1), p.2) := by
    change σ ((z, (Function.invFunOn θ Q (θ p)).1),
      (Function.invFunOn θ Q (θ p)).2) = _
    rw [hθ.bijOn.invOn_invFunOn.1 hp]
  have hκg (p) (hp : p ∈ K.space) (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      κ (stdTriangleLoop t, p) = g (p, t) := by
    obtain ⟨q, hq, rfl⟩ := hθ.bijOn.surjOn hp
    rw [hκθ _ q hq, hσf q.1 hq.1 q.2 hq.2 t ht]
    rfl
  refine ⟨θ, r, s, e, H, κ, ν r, hθ, hθcore, hr, hs, hθother, hotherN,
    he, hed, he1, hH, ?_, ?_, hκg, ?_, (hν r hr).1, ?_⟩
  · exact hfaceA
  · exact hfaceB
  · intro z hz t ht
    obtain ⟨q, hq, rfl⟩ := stdTriangleLoop_image.symm.subset hz
    have hp : (t / 2 + 1 / 2, (0 : ℝ)) ∈ Q := by
      constructor
      · constructor <;> linarith [ht.1, ht.2, he1]
      · norm_num
    rw [hκg _ (hθ.bijOn.mapsTo hp) q hq]
    exact hmatch t ht q hq
  · intro z hz p hp
    obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩ := hp
    have hur : u = r := hu
    subst u
    have hrI : r ∈ Icc (0 : ℝ) 1 := by rcases hr with rfl | rfl <;> norm_num
    have hvI : v ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [hv.1, hv.2, hs.1, hs.2]
    rw [hκθ z (r, v) ⟨hrI, hvI⟩, hκθ (ν r z) (r, v) ⟨hrI, hvI⟩]
    exact (hν r hr).2.2 z hz v hvI

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamCorrection.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PairedSeamCorrection.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem IsCylindricalDiagram.exists_paired_seam_volume_correction
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLBall 2 K.space)
    {A B : Set E} {δ ε : ℝ → E}
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) A) (hε : IsPLHomeomorphOn ε (Icc 0 1) B)
    (hεzero : ε 0 = δ 0) (hεone : ε 1 = δ 1)
    (hcover : A ∪ B = (boundaryComplex 2 K).space) (hAB : A ∩ B = {δ 0, δ 1})
    {g : E × ℝ → F} {R : Set F} (hg : IsCylindricalDiagram g K.space R)
    (hends : ∀ p ∈ K.space, g (p, 0) = g (p, 1))
    (L : Geometry.SimplicialComplex ℝ F) [Finite L.faces]
    (hL : IsCombinatorialManifoldWithBoundary 2 L)
    (hboundary : g '' ((boundaryComplex 2 K).space ×ˢ Icc (0 : ℝ) 1) = L.space)
    {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (hd₁ : 0 < d₁)
    {ρ₀ ρ₁ : (Fin 3 → ℝ) × ℝ → F} {W₀ W₁ : Set F}
    (hρ₀ : IsPLHomeomorphOn ρ₀ (stdSimplexBoundary 2 ×ˢ Icc (-d₀) d₀) W₀)
    (hρ₁ : IsPLHomeomorphOn ρ₁ (stdSimplexBoundary 2 ×ˢ Icc (-d₁) d₁) W₁)
    (hW₀ : W₀ ⊆ L.space) (hW₁ : W₁ ⊆ L.space)
    (hzero₀ : ∀ t ∈ Icc (0 : ℝ) 1, ρ₀ (stdTriangleLoop t, 0) = g (δ 0, t))
    (hzero₁ : ∀ t ∈ Icc (0 : ℝ) 1, ρ₁ (stdTriangleLoop t, 0) = g (δ 1, t))
    (hpos₀ : ρ₀ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) d₀) ⊆
      g '' (A ×ˢ Icc (0 : ℝ) 1))
    (hneg₀ : ρ₀ '' (stdSimplexBoundary 2 ×ˢ Icc (-d₀) 0) ⊆
      g '' (B ×ˢ Icc (0 : ℝ) 1))
    (hpos₁ : ρ₁ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) d₁) ⊆
      g '' (A ×ˢ Icc (0 : ℝ) 1))
    (hneg₁ : ρ₁ '' (stdSimplexBoundary 2 ×ˢ Icc (-d₁) 0) ⊆
      g '' (B ×ˢ Icc (0 : ℝ) 1)) :
    ∃ (H : F → F) (κ : (Fin 3 → ℝ) × E → F) (θ₀ θ₁ : ℝ × ℝ → E)
      (e₀ e₁ : ℝ) (ν₀ ν₁ : (Fin 3 → ℝ) → (Fin 3 → ℝ)),
      IsPLHomeomorphOn H R R ∧ IsCylindricalDiagram (H ∘ g) K.space R ∧
      H '' (g '' (A ×ˢ Icc (0 : ℝ) 1)) = g '' (A ×ˢ Icc (0 : ℝ) 1) ∧
      H '' (g '' (B ×ˢ Icc (0 : ℝ) 1)) = g '' (B ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ p ∈ K.space, ∀ t ∈ Icc (0 : ℝ) 1, κ (stdTriangleLoop t, p) = g (p, t)) ∧
      IsPLHomeomorphOn θ₀ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) K.space ∧
      IsPLHomeomorphOn θ₁ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) K.space ∧
      θ₀ (1 / 2, 0) = δ 0 ∧ θ₁ (1 / 2, 0) = δ 1 ∧
      0 < e₀ ∧ e₀ ≤ d₀ ∧ e₀ ≤ 1 ∧ 0 < e₁ ∧ e₁ ≤ d₁ ∧ e₁ ≤ 1 ∧
      IsPLHomeomorphOn ν₀ (stdSimplexBoundary 2) (stdSimplexBoundary 2) ∧
      IsPLHomeomorphOn ν₁ (stdSimplexBoundary 2) (stdSimplexBoundary 2) ∧
      (∀ z ∈ stdSimplexBoundary 2, ∀ t ∈ Icc (-e₀) e₀,
        H (κ (z, θ₀ (t / 2 + 1 / 2, 0))) = ρ₀ (ν₀ z, t)) ∧
      ∀ z ∈ stdSimplexBoundary 2, ∀ t ∈ Icc (-e₁) e₁,
        H (κ (z, θ₁ (t / 2 + 1 / 2, 0))) = ρ₁ (ν₁ z, t) := by
  obtain ⟨θ₀, r₀, s₀, c₀, H₀, κ₀, μ₀, hθ₀, hθ₀zero, hr₀, hs₀, hθ₀one, -, hc₀,
    hc₀d, hc₀1, hH₀, hH₀A, hH₀B, hκ₀, hmatch₀, hμ₀, hact₀⟩ :=
    hg.exists_one_seam_volume_correction K hK hδ hε hεzero hεone hcover hAB hends L hL
      hboundary hd₀ hρ₀ hW₀ hzero₀ hpos₀ hneg₀
  have hδK (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : δ t ∈ K.space :=
    boundaryComplex_space_subset 2 K
      (hcover.subset (Or.inl (hδ.bijOn.mapsTo ht)))
  have hother : δ 1 ∈ θ₀ '' ({r₀} ×ˢ Icc (s₀ / 2) ((s₀ + 1) / 2)) := by
    refine ⟨(r₀, s₀), ⟨rfl, ?_⟩, hθ₀one⟩
    constructor <;> linarith [hs₀.1, hs₀.2]
  have hρ₁core (z : Fin 3 → ℝ) (hz : z ∈ stdSimplexBoundary 2) :
      ρ₁ (z, 0) = κ₀ (z, δ 1) := by
    obtain ⟨t, ht, rfl⟩ := stdTriangleLoop_image.symm.subset hz
    rw [hzero₁ t ht, hκ₀ (δ 1) (hδK 1 (by norm_num)) t ht]
  let g₁ := H₀ ∘ g
  let ρ₁' := ρ₁ ∘ Prod.map μ₀ id
  let δ' := fun t : ℝ => δ (1 - t)
  let ε' := fun t : ℝ => ε (1 - t)
  have hg₁ : IsCylindricalDiagram g₁ K.space R := hg.postcomp_equivalence hH₀
  have hends₁ (p) (hp : p ∈ K.space) : g₁ (p, 0) = g₁ (p, 1) :=
    congrArg H₀ (hends p hp)
  have hfaces : L.space = g '' (A ×ˢ Icc (0 : ℝ) 1) ∪
      g '' (B ×ˢ Icc (0 : ℝ) 1) := by
    rw [← hboundary, ← hcover, union_prod, image_union]
  have hH₀L : H₀ '' L.space = L.space := by rw [hfaces, image_union, hH₀A, hH₀B]
  have hboundary₁ : g₁ '' ((boundaryComplex 2 K).space ×ˢ Icc (0 : ℝ) 1) = L.space := by
    rw [show g₁ = H₀ ∘ g from rfl, image_comp, hboundary, hH₀L]
  have hρ₁' : IsPLHomeomorphOn ρ₁' (stdSimplexBoundary 2 ×ˢ Icc (-d₁) d₁) W₁ :=
    (hμ₀.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id).trans hρ₁
  have hzero₁' (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      ρ₁' (stdTriangleLoop t, 0) = g₁ (δ' 0, t) := by
    have hz := stdTriangleLoop_image.subset (mem_image_of_mem stdTriangleLoop ht)
    change ρ₁ (μ₀ (stdTriangleLoop t), 0) = H₀ (g (δ (1 - 0), t))
    rw [sub_zero, hρ₁core _ (hμ₀.bijOn.mapsTo hz), ← hact₀ _ hz _ hother,
      hκ₀ (δ 1) (hδK 1 (by norm_num)) t ht]
  have hstrip (I : Set ℝ) : ρ₁' '' (stdSimplexBoundary 2 ×ˢ I) =
      ρ₁ '' (stdSimplexBoundary 2 ×ˢ I) := by
    rw [show ρ₁' = ρ₁ ∘ Prod.map μ₀ id from rfl, image_comp, prodMap_image_prod,
      hμ₀.image_eq, image_id]
  have hpos₁' : ρ₁' '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) d₁) ⊆
      g₁ '' (A ×ˢ Icc (0 : ℝ) 1) := by
    rw [hstrip, show g₁ = H₀ ∘ g from rfl, image_comp, hH₀A]
    exact hpos₁
  have hneg₁' : ρ₁' '' (stdSimplexBoundary 2 ×ˢ Icc (-d₁) 0) ⊆
      g₁ '' (B ×ˢ Icc (0 : ℝ) 1) := by
    rw [hstrip, show g₁ = H₀ ∘ g from rfl, image_comp, hH₀B]
    exact hneg₁
  have hεzero' : ε' 0 = δ' 0 := by simpa only [ε', δ', sub_zero] using hεone
  have hεone' : ε' 1 = δ' 1 := by simpa only [ε', δ', sub_self] using hεzero
  have hAB' : A ∩ B = {δ' 0, δ' 1} := by
    simpa only [δ', sub_zero, sub_self, pair_comm] using hAB
  obtain ⟨θ₁, r₁, s₁, c₁, H₁, κ₁, μ₁, hθ₁, hθ₁zero, -, -, -, hN₁, hc₁,
    hc₁d, hc₁1, hH₁, hH₁A, hH₁B, hκ₁, hmatch₁, hμ₁, hact₁⟩ :=
    hg₁.exists_one_seam_volume_correction K hK (isPLHomeomorphOn_comp_one_sub hδ)
      (isPLHomeomorphOn_comp_one_sub hε) hεzero' hεone' hcover hAB' hends₁ L hL
      hboundary₁ hd₁ hρ₁' hW₁ hzero₁' hpos₁' hneg₁'
  have hκeq (z) (hz : z ∈ stdSimplexBoundary 2) (p) (hp : p ∈ K.space) :
      κ₁ (z, p) = H₀ (κ₀ (z, p)) := by
    obtain ⟨t, ht, rfl⟩ := stdTriangleLoop_image.symm.subset hz
    rw [hκ₁ p hp t ht, hκ₀ p hp t ht]
    rfl
  let γ := fun t : ℝ => θ₀ (t / 2 + 1 / 2, 0)
  have hpath (t) (ht : t ∈ Icc (-c₀) c₀) :
      (t / 2 + 1 / 2, (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    refine ⟨?_, by norm_num⟩
    constructor <;> linarith [ht.1, ht.2]
  have hγcont : ContinuousOn γ (Icc (-c₀) c₀) :=
    hθ₀.isPiecewiseAffineOn.continuousOn.comp (by fun_prop) hpath
  have hθ₀bd : θ₀ '' frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =
      (boundaryComplex 2 K).space := by
    obtain ⟨q, hq⟩ := isPLBall_unit_square
    rw [← hq.image_stdSimplexBoundary_eq_frontier_real_prod, ← image_comp]
    exact (hq.trans hθ₀).image_stdSimplexBoundary_eq_boundaryComplex K rfl
  have hγB : MapsTo γ (Icc (-c₀) c₀) (boundaryComplex 2 K).space := by
    intro t ht
    apply hθ₀bd.subset
    refine ⟨(t / 2 + 1 / 2, 0), ?_, rfl⟩
    rw [frontier_prod_eq, isClosed_Icc.closure_eq, frontier_Icc (zero_le_one' ℝ)]
    exact Or.inl ⟨(hpath t ht).1, by simp⟩
  let N := θ₁ '' ({r₁} ×ˢ Icc (s₁ / 2) ((s₁ + 1) / 2)) ∩ (boundaryComplex 2 K).space
  have hN : N ∈ 𝓝[(boundaryComplex 2 K).space] (γ 0) := by
    have hcore : γ 0 = δ 0 := by simpa only [γ, zero_div, zero_add] using hθ₀zero
    rw [hcore]
    exact Filter.inter_mem (by simpa only [δ', sub_self] using hN₁) self_mem_nhdsWithin
  have hρ₀short := hρ₀.restrict
    (isPolyhedron_stdSimplexBoundary_two.prod isHPolytope_Icc.isPolyhedron)
    (prod_mono_right (Icc_subset_Icc (neg_le_neg hc₀d) hc₀d))
  obtain ⟨e₀, he₀, he₀c, hH, -, hmatch, -⟩ :=
    exists_short_seam_matching_after_uniform_circle_correction hc₀
      (hγcont 0 (by constructor <;> linarith)) hγB hN hH₀ hH₁ hμ₁ hρ₀short hmatch₀
      (by
        intro z hz p hp
        have hpK := boundaryComplex_space_subset 2 K hp.2
        rw [← hκeq z hz p hpK, hact₁ z hz p hp.1,
          hκeq (μ₁ z) (hμ₁.bijOn.mapsTo hz) p hpK])
  have hθ₁core : θ₁ (1 / 2, 0) = δ 1 := by
    simpa only [δ', sub_zero] using hθ₁zero
  refine ⟨H₁ ∘ H₀, κ₀, θ₀, θ₁, e₀, c₁, μ₁, μ₀, hH,
    hg.postcomp_equivalence hH, ?_, ?_, hκ₀, hθ₀, hθ₁, hθ₀zero, hθ₁core,
    he₀, he₀c.trans hc₀d, he₀c.trans hc₀1, hc₁, hc₁d, hc₁1, hμ₁, hμ₀, hmatch, ?_⟩
  · rw [image_comp, hH₀A]
    simpa only [g₁, image_comp, hH₀A] using hH₁A
  · rw [image_comp, hH₀B]
    simpa only [g₁, image_comp, hH₀B] using hH₁B
  · intro z hz t ht
    have htQ : (t / 2 + 1 / 2, (0 : ℝ)) ∈
        Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
      refine ⟨?_, by norm_num⟩
      constructor <;> linarith [ht.1, ht.2]
    change H₁ (H₀ (κ₀ (z, θ₁ (t / 2 + 1 / 2, 0)))) = ρ₁ (μ₀ z, t)
    rw [← hκeq z hz _ (hθ₁.bijOn.mapsTo htQ)]
    exact hmatch₁ z hz t ht

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PairedSeamCorrection.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ActualSeamCorrection.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem exists_actual_paired_seam_correction
    {M : Type*} {P : Set (EuclideanSpace ℝ (Fin 3))}
    {u : EuclideanSpace ℝ (Fin 3) → M} (hu : InjOn u P)
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 3 R) (hRP : R.space ⊆ P)
    {g : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg : IsCylindricalDiagram g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) R.space)
    (hends : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, g (p, 0) = g (p, 1))
    (hside : frontier R.space =
      g '' (frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1))
    {As Bs F D : Set M} (hfirst : As ∩ u '' R.space = F)
    (hsecond : Bs ∩ u '' R.space = D)
    {a : Fin 2 → ℝ × ℝ} {A₀ A₁ : Set (ℝ × ℝ)} {δ₀ δ₁ : ℝ → ℝ × ℝ}
    (hδ₀ : IsPLHomeomorphOn δ₀ (Icc 0 1) A₀)
    (hδ₁ : IsPLHomeomorphOn δ₁ (Icc 0 1) A₁)
    (hδ₀₀ : δ₀ 0 = a 0) (hδ₀₁ : δ₀ 1 = a 1)
    (hδ₁₀ : δ₁ 0 = a 0) (hδ₁₁ : δ₁ 1 = a 1)
    (hcover : A₀ ∪ A₁ = frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hinter : A₀ ∩ A₁ = {a 0, a 1})
    (hface₀ : (u ∘ g) '' (A₀ ×ˢ Icc (0 : ℝ) 1) = F)
    (hface₁ : (u ∘ g) '' (A₁ ×ˢ Icc (0 : ℝ) 1) = D)
    {J : Fin 2 → Set M}
    (hPg : ∀ k, (u ∘ g) '' ({a k} ×ˢ Icc (0 : ℝ) 1) = J k)
    {C : Fin 2 → Set (EuclideanSpace ℝ (Fin 3))}
    {f : Fin 2 → (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hCP : ∀ k, C k ⊆ P) (hf : ∀ k, IsCylindricalDiagram (f k) spliceSquare (C k))
    (hfends : ∀ k p, p ∈ spliceSquare → f k (p, 0) = f k (p, 1))
    (haxis : ∀ k, u '' (f k '' section34MarkedAxis) = J k)
    (hA : ∀ k, u '' (f k '' (section34MarkedRibbon 0 ∪ section34MarkedRibbon 2)) =
      u '' C k ∩ As)
    (hB : ∀ k, u '' (f k '' (section34MarkedRibbon 1 ∪ section34MarkedRibbon 3)) =
      u '' C k ∩ Bs)
    (α β : Fin 2 → Bool)
    (hquad : ∀ k, f k '' (section34CrossingQuadrant (α k) (β k) ×ˢ Icc (0 : ℝ) 1) =
      C k ∩ R.space) :
    ∃ (H : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (θ : Fin 2 → ℝ × ℝ → ℝ × ℝ) (e : Fin 2 → ℝ)
      (ν : Fin 2 → (Fin 3 → ℝ) → (Fin 3 → ℝ)),
      IsPLHomeomorphOn H R.space R.space ∧
      IsCylindricalDiagram (H ∘ g) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) R.space ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (H ∘ g) (p, 0) = (H ∘ g) (p, 1)) ∧
      (u ∘ H ∘ g) '' (A₀ ×ˢ Icc (0 : ℝ) 1) = F ∧
      (u ∘ H ∘ g) '' (A₁ ×ˢ Icc (0 : ℝ) 1) = D ∧
      (∀ k, (u ∘ H ∘ g) '' ({a k} ×ˢ Icc (0 : ℝ) 1) = J k) ∧
      ∀ k, IsPLHomeomorphOn (θ k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧ θ k (1 / 2, 0) = a k ∧
        0 < e k ∧ e k ≤ 1 / 2 ∧
        IsPLHomeomorphOn (ν k) (stdSimplexBoundary 2) (stdSimplexBoundary 2) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
          ν k (stdTriangleLoop s) = stdTriangleLoop q →
          ∀ t ∈ Icc (0 : ℝ) (e k), (H ∘ g) (θ k (t / 2 + 1 / 2, 0), s) =
            f k (t • fourSpokeModelLeaf (if α k then 0 else 2), q)) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
          ν k (stdTriangleLoop s) = stdTriangleLoop q →
          ∀ t ∈ Icc (-e k) 0, (H ∘ g) (θ k (t / 2 + 1 / 2, 0), s) =
            f k ((-t) • fourSpokeModelLeaf (if β k then 1 else 3), q) := by
  let _ : DecidableEq (ℝ × ℝ) := Classical.decEq _
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  let Q := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hAfront : A₀ ⊆ frontier Q := hcover ▸ subset_union_left
  have hBfront : A₁ ⊆ frontier Q := hcover ▸ subset_union_right
  have hA₀Q := hAfront.trans isPLBall_unit_square.isPolyhedron.isClosed.frontier_subset
  have hA₁Q := hBfront.trans isPLBall_unit_square.isPolyhedron.isClosed.frontier_subset
  have haQ (k : Fin 2) : a k ∈ Q := by
    fin_cases k
    · exact hδ₀₀ ▸ hA₀Q (hδ₀.bijOn.mapsTo (by norm_num : (0 : ℝ) ∈ Icc 0 1))
    · exact hδ₀₁ ▸ hA₀Q (hδ₀.bijOn.mapsTo (by norm_num : (1 : ℝ) ∈ Icc 0 1))
  have hgP {V : Set (ℝ × ℝ)} (hV : V ⊆ Q) : g '' (V ×ˢ Icc (0 : ℝ) 1) ⊆ P :=
    ((image_mono (prod_mono_left hV)).trans hg.image_eq.subset).trans hRP
  have hmodel {V Z : Set (EuclideanSpace ℝ (Fin 3))} {T : Set M}
      (hVP : V ⊆ P) (hZP : Z ⊆ P) (hh : u '' V = u '' Z ∩ T) :
      V = Z ∩ u ⁻¹' T := by
    apply (hu.image_eq_image_iff hVP (inter_subset_left.trans hZP)).mp
    rw [image_inter_preimage, hh]
  have hFmodel : u ⁻¹' As ∩ R.space = g '' (A₀ ×ˢ Icc (0 : ℝ) 1) := by
    symm
    have hh : u '' (g '' (A₀ ×ˢ Icc (0 : ℝ) 1)) = u '' R.space ∩ As := by
      rw [← image_comp, hface₀, inter_comm, hfirst]
    exact (hmodel (hgP hA₀Q) hRP hh).trans (inter_comm _ _)
  have hDmodel : u ⁻¹' Bs ∩ R.space = g '' (A₁ ×ˢ Icc (0 : ℝ) 1) := by
    symm
    have hh : u '' (g '' (A₁ ×ˢ Icc (0 : ℝ) 1)) = u '' R.space ∩ Bs := by
      rw [← image_comp, hface₁, inter_comm, hsecond]
    exact (hmodel (hgP hA₁Q) hRP hh).trans (inter_comm _ _)
  have hsheet (k : Fin 2) (i j : Fin 4) :
      f k '' (section34MarkedRibbon i ∪ section34MarkedRibbon j) ⊆ C k :=
    (image_mono (union_subset (section34_marked_ribbon_subset_cylinder i)
      (section34_marked_ribbon_subset_cylinder j))).trans (hf k).image_eq.subset
  have haxisModel (k : Fin 2) : f k '' section34MarkedAxis =
      g '' ({a k} ×ˢ Icc (0 : ℝ) 1) := by
    apply (hu.image_eq_image_iff
      (((image_mono ((section34_marked_axis_subset_ribbon 0).trans
        (section34_marked_ribbon_subset_cylinder 0))).trans (hf k).image_eq.subset).trans
          (hCP k)) (hgP (singleton_subset_iff.mpr (haQ k)))).mp
    rw [haxis k, ← image_comp, hPg k]
  let γ : Fin 2 → ℝ → ℝ × ℝ := ![δ₀, fun t => δ₀ (1 - t)]
  have hγ (k : Fin 2) : IsPLHomeomorphOn (γ k) (Icc 0 1) A₀ := by
    fin_cases k
    · exact hδ₀
    · exact isPLHomeomorphOn_comp_one_sub hδ₀
  have hγzero (k : Fin 2) : γ k 0 = a k := by
    fin_cases k
    · exact hδ₀₀
    · change δ₀ (1 - 0) = a 1
      simpa only [sub_zero] using hδ₀₁
  have hcharts (k : Fin 2) := (hf k).exists_filling_corner_chart_matching_core (hfends k)
    (hmodel ((hsheet k 0 2).trans (hCP k)) (hCP k) (hA k))
    (hmodel ((hsheet k 1 3).trans (hCP k)) (hCP k) (hB k)) (hquad k) hFmodel hDmodel
    hg hends (hγ k) hA₀Q (by rw [hγzero k]; exact haxisModel k)
  choose ρ μ W hρ hμ hW hρcore hρpos hρneg hρp hρn hρpI hρnI using hcharts
  obtain ⟨K, hKfin, hKspace⟩ := isPLBall_unit_square.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsPLBall 2 K.space := hKspace.symm ▸ isPLBall_unit_square
  have hKbd := frontier_space_eq_boundaryComplex_space_of_finrank
    (by simp : Module.finrank ℝ (ℝ × ℝ) = 2) K hK.isCombinatorialManifoldWithBoundary
  rw [hKspace] at hKbd
  let L := boundaryComplex 3 R
  let _ : Finite L.faces := inferInstanceAs (Finite (boundaryComplex 3 R).faces)
  have hL : IsCombinatorialManifoldWithBoundary 2 L :=
    (isCombinatorialManifold_boundaryComplex R hR).isCombinatorialManifoldWithBoundary
  have hRbd := frontier_space_eq_boundaryComplex_space_of_finrank (by simp) R hR
  have hboundary : g '' ((boundaryComplex 2 K).space ×ˢ Icc (0 : ℝ) 1) = L.space := by
    rw [← hKbd, ← hside]
    exact hRbd
  have hWL (k : Fin 2) : W k ⊆ L.space := by
    apply (hW k).trans
    rw [← hRbd, hside, ← hcover, union_prod, image_union]
  obtain ⟨H, κ, θ₀, θ₁, e₀, e₁, ν₀, ν₁, hH, hg', hHA, hHB, hκ, hθ₀, hθ₁,
    hθ₀zero, hθ₁zero, he₀, he₀half, he₀1, he₁, he₁half, he₁1, hν₀, hν₁, hmatch₀,
    hmatch₁⟩ := (hKspace.symm ▸ hg).exists_paired_seam_volume_correction K hK hδ₀ hδ₁
      (hδ₁₀.trans hδ₀₀.symm) (hδ₁₁.trans hδ₀₁.symm) (hcover.trans hKbd)
      (by simpa only [hδ₀₀, hδ₀₁] using hinter) (by simpa only [hKspace] using hends)
      L hL hboundary (by norm_num) (by norm_num) (hρ 0) (hρ 1) (hWL 0) (hWL 1)
      (hρcore 0) (by simpa only [hγzero, hδ₀₁] using hρcore 1)
      (hρpos 0) (hρneg 0) (hρpos 1) (hρneg 1)
  let θ := ![θ₀, θ₁]
  let e := ![e₀, e₁]
  let ν := ![ν₀, ν₁]
  have hθ (k : Fin 2) : IsPLHomeomorphOn (θ k) Q Q := by
    fin_cases k <;> simpa only [θ, Matrix.cons_val_zero, Matrix.cons_val_one, hKspace]
      using (show IsPLHomeomorphOn _ Q K.space from by assumption)
  have hθzero (k : Fin 2) : θ k (1 / 2, 0) = a k := by
    fin_cases k
    · exact hθ₀zero.trans hδ₀₀
    · exact hθ₁zero.trans hδ₀₁
  have he (k : Fin 2) : 0 < e k ∧ e k ≤ 1 / 2 := by fin_cases k <;> exact ⟨by assumption,
    by assumption⟩
  have hν (k : Fin 2) : IsPLHomeomorphOn (ν k) (stdSimplexBoundary 2)
      (stdSimplexBoundary 2) := by fin_cases k <;> assumption
  have hmatch (k : Fin 2) (z) (hz : z ∈ stdSimplexBoundary 2) (t) (ht : t ∈ Icc (-e k) (e k)) :
      H (κ (z, θ k (t / 2 + 1 / 2, 0))) = ρ k (ν k z, t) := by
    fin_cases k
    · exact hmatch₀ z hz t ht
    · exact hmatch₁ z hz t ht
  have hκg (p) (hp : p ∈ Q) (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      κ (stdTriangleLoop t, p) = g (p, t) := hκ p (hKspace.symm ▸ hp) t ht
  have hρzero (k) (s) (hs : s ∈ Icc (0 : ℝ) 1) :
      ρ k (stdTriangleLoop s, 0) = g (a k, s) := by rw [hρcore k s hs, hγzero k]
  have hκimage (p) (hp : p ∈ Q) :
      (fun z => κ (z, p)) '' stdSimplexBoundary 2 = g '' ({p} ×ˢ Icc (0 : ℝ) 1) := by
    rw [← stdTriangleLoop_image, image_image]
    rw [show ({p} : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1 =
      (fun t => (p, t)) '' Icc (0 : ℝ) 1 from singleton_prod]
    rw [image_image]
    exact image_congr (hκg p hp)
  have hHcore (k : Fin 2) : H '' (g '' ({a k} ×ˢ Icc (0 : ℝ) 1)) =
      g '' ({a k} ×ˢ Icc (0 : ℝ) 1) := by
    have heq : EqOn (fun z => H (κ (z, a k))) (fun z => ρ k (ν k z, 0))
        (stdSimplexBoundary 2) := by
      intro z hz
      have hh := hmatch k z hz 0 (by constructor <;> linarith [(he k).1])
      simpa only [zero_div, zero_add, hθzero] using hh
    conv_lhs => rw [← hκimage _ (haQ k), image_image, heq.image_eq]
    rw [show (fun z => ρ k (ν k z, 0)) = (fun z => ρ k (z, 0)) ∘ ν k from rfl,
      image_comp, (hν k).image_eq, ← stdTriangleLoop_image, image_image]
    have hh := image_congr (hρzero k)
    rw [singleton_prod, image_image]
    exact hh
  refine ⟨H, θ, e, fun k => μ k ∘ ν k, hH, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hKspace] using hg'
  · exact fun p hp => congrArg H (hends p hp)
  · rw [image_comp, image_comp, hHA, ← image_comp, hface₀]
  · rw [image_comp, image_comp, hHB, ← image_comp, hface₁]
  · intro k
    rw [image_comp, image_comp, hHcore k, ← image_comp, hPg k]
  · intro k
    refine ⟨hθ k, hθzero k, (he k).1, (he k).2, (hν k).trans (hμ k), ?_, ?_⟩
    all_goals
      intro s hs q hq heq t ht
      have hz := stdTriangleLoop_image.subset (mem_image_of_mem stdTriangleLoop hs)
      obtain ⟨v, hv, hvν⟩ := stdTriangleLoop_image.symm.subset ((hν k).bijOn.mapsTo hz)
      have htfull : t ∈ Icc (-e k) (e k) := by constructor <;> linarith [ht.1, ht.2, (he k).1]
      have hp : (t / 2 + 1 / 2, (0 : ℝ)) ∈ Q := by
        constructor
        · constructor <;> linarith [htfull.1, htfull.2, (he k).2]
        · norm_num
      have hh := hmatch k (stdTriangleLoop s) hz t htfull
      rw [hκg _ ((hθ k).bijOn.mapsTo hp) s hs, ← hvν] at hh
      have heq' : μ k (stdTriangleLoop v) = stdTriangleLoop q := by
        rw [hvν]
        exact heq
      change H (g (θ k (t / 2 + 1 / 2, 0), s)) = _
    · exact hh.trans (hρp k v q hq heq' t ⟨ht.1, ht.2.trans (he k).2⟩)
    · exact hh.trans (hρn k v q hq heq' t ⟨by linarith [ht.1, (he k).2], ht.2⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ActualSeamCorrection.lean ======
