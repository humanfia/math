-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Collar/Thickening.lean, DifferentialGeometry/Topology/PiecewiseLinear/SolidTorusThickening.lean, DifferentialGeometry/Topology/PiecewiseLinear/CylindricalManifold.lean, DifferentialGeometry/Topology/PiecewiseLinear/CylindricalPointedUntwisting.lean, DifferentialGeometry/Topology/PiecewiseLinear/CylindricalMarkedProduct.lean, DifferentialGeometry/Topology/PiecewiseLinear/MarkedCylindricalBuffer.lean, DifferentialGeometry/Topology/PiecewiseLinear/MarkedPrismGluing.lean, DifferentialGeometry/Topology/PiecewiseLinear/CyclicMarkedPrisms.lean, DifferentialGeometry/Topology/PiecewiseLinear/MarkedPrismCycleBuffer.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Tactic.Linarith
import Submission.DG.Topology.BicollaredComplement
import Submission.DG.Topology.Homeomorph.ClosedExtension
import Submission.DG.Topology.VanKampen.BoundaryCollarOrientation
import Submission.DG.Topology.VanKampen.BoundaryCollarRestriction
import Submission.DG.Topology.PiecewiseLinear.BicollarEmbedding
import Submission.DG.Topology.PiecewiseLinear.ExistsGeneralPositionSolidTorusRelative
import Submission.DG.Topology.PiecewiseLinear.CombinatorialSolidTorusOfCylindricalDiagram
import Submission.DG.Topology.PiecewiseLinear.CylindricalClassification
import Submission.DG.Topology.PiecewiseLinear.CellMapTriangulation
import Submission.DG.Topology.PiecewiseLinear.SimplexPointedPseudoIsotopy
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Submission.DG.Topology.PiecewiseLinear.CylindricalProduct
import Submission.DG.Topology.PiecewiseLinear.CenteredDiskSimplexMap
import Submission.DG.Topology.PiecewiseLinear.IntervalHomeomorph
import Submission.DG.Topology.PiecewiseLinear.PrismBoundary
import Submission.DG.Topology.PiecewiseLinear.Product
import Submission.DG.Topology.PiecewiseLinear.CylindricalDiagram

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Collar/Thickening.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar

private noncomputable def intervalExpansion : Icc (-1 : ℝ) 1 ≃ₜ Icc (-1 : ℝ) 1 where
  toFun t := ⟨min ((3 * t + 1) / 2) ((t + 1) / 2), by
    constructor
    · apply le_min <;> linarith [t.property.1]
    · exact (min_le_right _ _).trans (by linarith [t.property.2])⟩
  invFun t := ⟨max ((2 * t - 1) / 3) (2 * t - 1), by
    constructor
    · exact (by linarith [t.property.1] : -1 ≤ (2 * (t : ℝ) - 1) / 3).trans
        (le_max_left _ _)
    · apply max_le <;> linarith [t.property.2]⟩
  left_inv t := by
    apply Subtype.ext
    change max ((2 * min ((3 * (t : ℝ) + 1) / 2) ((t + 1) / 2) - 1) / 3)
      (2 * min ((3 * (t : ℝ) + 1) / 2) ((t + 1) / 2) - 1) = t
    by_cases ht : (t : ℝ) ≤ 0
    · rw [min_eq_left (by linarith)]
      rw [max_eq_left (by linarith)]
      ring
    · rw [min_eq_right (by linarith)]
      rw [max_eq_right (by linarith)]
      ring
  right_inv t := by
    apply Subtype.ext
    change min ((3 * max ((2 * (t : ℝ) - 1) / 3) (2 * t - 1) + 1) / 2)
      ((max ((2 * (t : ℝ) - 1) / 3) (2 * t - 1) + 1) / 2) = t
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [max_eq_left (by linarith)]
      rw [min_eq_left (by linarith)]
      ring
    · rw [max_eq_right (by linarith)]
      rw [min_eq_right (by linarith)]
      ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem intervalExpansion_endpoints (t : Icc (-1 : ℝ) 1)
    (ht : (t : ℝ) = -1 ∨ (t : ℝ) = 1) : intervalExpansion t = t := by
  apply Subtype.ext
  change min ((3 * (t : ℝ) + 1) / 2) ((t + 1) / 2) = t
  rcases ht with ht | ht <;> rw [ht] <;> norm_num

private theorem intervalExpansion_neg_of_nonpos (t : Icc (-1 : ℝ) 1)
    (ht : (intervalExpansion t : ℝ) ≤ 0) : (t : ℝ) < 0 := by
  change min ((3 * (t : ℝ) + 1) / 2) ((t + 1) / 2) ≤ 0 at ht
  rcases min_le_iff.mp ht with ht | ht <;> linarith

variable {B X : Type*} [TopologicalSpace B] [CompactSpace B]
  [TopologicalSpace X] [T2Space X] {e : B → X}

private theorem exists_homeomorph_outward (c : TwoSidedCollar e) {N : Set X}
    (hfront : frontier N = Set.range e)
    (hside : ∀ p : B × ℝ, c.toFun p ∈ N ↔ p.2 ≤ 0) :
    ∃ H : X ≃ₜ X, N ⊆ interior (H '' N) ∧
      H '' N ⊆ N ∪ c.range ∧ ∀ x ∉ c.range, H x = x := by
  let f : B × Icc (-1 : ℝ) 1 → X := fun q => c.toFun (q.1, q.2)
  have hf : IsEmbedding f := c.isOpenEmbedding_toFun.isEmbedding.comp
    (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
  let W := Set.range f
  have hW : IsCompact W := isCompact_range hf.continuous
  let k : B × Icc (-1 : ℝ) 1 ≃ₜ W := hf.toHomeomorph
  let d : W ≃ₜ W := (k.symm.trans ((Homeomorph.refl B).prodCongr intervalExpansion)).trans k
  have hWc : W ⊆ c.range := by
    rintro x ⟨q, rfl⟩
    exact ⟨(q.1, q.2), rfl⟩
  have hdf (q : B × Icc (-1 : ℝ) 1) :
      (d (k q) : X) = c.toFun (q.1, intervalExpansion q.2) := by
    simp only [d, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    rfl
  have hfrontW : ∀ q : B × Icc (-1 : ℝ) 1,
      f q ∈ frontier W → (q.2 : ℝ) = -1 ∨ (q.2 : ℝ) = 1 := by
    intro q hq
    by_contra hne
    have ht : (q.2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by
      push Not at hne
      exact ⟨lt_of_le_of_ne q.2.property.1 hne.1.symm,
        lt_of_le_of_ne q.2.property.2 hne.2⟩
    have hopen : IsOpen (c.toFun '' ((univ : Set B) ×ˢ Ioo (-1 : ℝ) 1)) :=
      c.isOpenEmbedding_toFun.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
    have hsub : c.toFun '' ((univ : Set B) ×ˢ Ioo (-1 : ℝ) 1) ⊆ W := by
      rintro x ⟨⟨b, t⟩, ht, rfl⟩
      exact ⟨(b, ⟨t, ht.2.1.le, ht.2.2.le⟩), rfl⟩
    exact hq.2 (interior_maximal hsub hopen ⟨(q.1, q.2), ⟨mem_univ _, ht⟩, rfl⟩)
  have hdfix : ∀ x : W, (x : X) ∈ frontier W → d x = x := by
    intro x hx
    obtain ⟨q, rfl⟩ := k.surjective x
    apply Subtype.ext
    rw [hdf, intervalExpansion_endpoints q.2 (hfrontW q hx)]
    rfl
  let H : X ≃ₜ X := d.extendById hW.isClosed hdfix
  have hHf (q : B × Icc (-1 : ℝ) 1) :
      H (f q) = c.toFun (q.1, intervalExpansion q.2) := by
    rw [Homeomorph.extendById_apply_of_mem d hW.isClosed hdfix (mem_range_self q)]
    exact hdf q
  have hHfix (x : X) (hx : x ∉ W) : H x = x :=
    d.extendById_apply_of_notMem hW.isClosed hdfix hx
  have hneg (p : B × ℝ) (hp : p.2 < 0) : c.toFun p ∈ interior N := by
    apply interior_maximal (t := c.toFun '' ((univ : Set B) ×ˢ Iio (0 : ℝ)))
    · rintro x ⟨q, hq, rfl⟩
      exact (hside q).mpr hq.2.le
    · exact c.isOpenEmbedding_toFun.isOpenMap _ (isOpen_univ.prod isOpen_Iio)
    · exact ⟨p, ⟨mem_univ _, hp⟩, rfl⟩
  refine ⟨H, ?_, ?_, fun x hx => hHfix x (fun h => hx (hWc h))⟩
  · intro x hx
    rw [← H.image_interior]
    refine ⟨H.symm x, ?_, H.apply_symm_apply x⟩
    by_cases hy : H.symm x ∈ W
    · obtain ⟨q, hq⟩ := hy
      have hxeq : x = c.toFun (q.1, intervalExpansion q.2) := by
        rw [← hHf, hq, H.apply_symm_apply]
      have ht := (hside (q.1, (intervalExpansion q.2 : ℝ))).mp (hxeq ▸ hx)
      rw [← hq]
      exact hneg (q.1, q.2) (intervalExpansion_neg_of_nonpos q.2 ht)
    · have heq : H.symm x = x := by
        have h := hHfix (H.symm x) hy
        rw [H.apply_symm_apply] at h
        exact h.symm
      rw [heq]
      by_contra hxi
      have hxf : x ∈ frontier N := ⟨subset_closure hx, hxi⟩
      obtain ⟨b, hb⟩ := hfront ▸ hxf
      apply hy
      rw [heq, ← hb]
      exact ⟨(b, ⟨0, by norm_num⟩), c.zero_eq b⟩
  · rintro x ⟨y, hyN, rfl⟩
    by_cases hyW : y ∈ W
    · right
      obtain ⟨q, rfl⟩ := hyW
      rw [hHf]
      exact ⟨(q.1, intervalExpansion q.2), rfl⟩
    · left
      rwa [hHfix y hyW]

end DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar

namespace DifferentialGeometry.Topology

variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem IsBicollared.exists_thickening_fixed_on_closed {N A U : Set X}
    (hbi : IsBicollared (frontier N))
    (hregular : closure (interior N) = N) (hconn : IsConnected (frontier N))
    (hcompact : IsCompact (frontier N)) (hA : IsClosed A) (hAN : A ⊆ interior N)
    (hU : IsOpen U) (hNU : N ⊆ U) :
    ∃ P : Set X, P ⊆ U ∧ N ⊆ interior P ∧
      ∃ e : N ≃ₜ P, ∀ x : N, (x : X) ∈ A → (e x : X) = (x : X) := by
  let _ : CompactSpace (frontier N) := isCompact_iff_compactSpace.mp hcompact
  let _ : ConnectedSpace (frontier N) := isConnected_iff_connectedSpace.mp hconn
  obtain ⟨c⟩ := hbi
  have hclosed : IsClosed N := hregular ▸ isClosed_closure
  have hfrontU : Set.range (Subtype.val : frontier N → X) ⊆ U \ A := by
    rw [Subtype.range_coe]
    intro x hx
    exact ⟨hNU (hclosed.frontier_subset hx),
      fun hxA => disjoint_left.mp disjoint_interior_frontier (hAN hxA) hx⟩
  obtain ⟨d, hdU, -⟩ := c.exists_subcollar_subset_open (hU.sdiff hA) hfrontU
  have hdfront (p : frontier N × ℝ) : d.toFun p ∈ frontier N ↔ p.2 = 0 := by
    apply d.frontier_zero_of_disjoint_rest (R := ∅)
    · simp only [Subtype.range_coe, union_empty]
    · exact disjoint_empty _
  obtain ⟨g, hgd, hgside⟩ := d.exists_outward_collar_of_frontier_zero hregular hdfront
  obtain ⟨H, hHN, hHsub, hHfix⟩ := ThreeManifold.TwoSidedCollar.exists_homeomorph_outward g
    (by rw [Subtype.range_coe]) hgside
  refine ⟨H '' N, hHsub.trans (union_subset hNU ((hgd.trans hdU).trans sdiff_subset)),
    hHN, H.image N, ?_⟩
  intro x hx
  exact hHfix x (fun hxg => (hdU (hgd hxg)).2 hx)

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Collar/Thickening.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SolidTorusThickening.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem isConnected_of_isPLTorus {S : Set E3} (hS : IsPLTorus S) : IsConnected S := by
  obtain ⟨-, ⟨e⟩⟩ := hS
  have hcircle : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    apply isConnected_sphere _ _ zero_le_one
    rw [← Module.finrank_eq_rank]
    norm_num
  let _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isConnected_iff_connectedSpace.mp hcircle
  let _ : ConnectedSpace S := e.symm.surjective.connectedSpace e.symm.continuous
  exact isConnected_iff_connectedSpace.mpr inferInstance

private theorem isPolyhedralManifold_of_isPLTorus {S : Set E3} (hS : IsPLTorus S) :
    IsPolyhedralManifold (n := 3) 2 S := by
  classical
  obtain ⟨hpoly, ⟨e⟩⟩ := hS
  obtain ⟨K, hKfin, hKS⟩ := hpoly.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK := isCombinatorialManifold_two_of_homeomorph_sphere_prod K
    ((Homeomorph.setCongr hKS).trans e)
  let ec := chartAt E3 (0 : E3)
  have htarget : K.space ⊆ ec.target := by
    simp only [ec, chartAt_self_eq, OpenPartialHomeomorph.refl_target]
    exact subset_univ _
  have h := isPolyhedralManifold_of_pieceIn
    (chartPieceOfComplex ec (chart_mem_atlas E3 (0 : E3)) K htarget) hK
  simpa only [ec, chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
    OpenPartialHomeomorph.refl_apply, image_id, hKS] using h

theorem IsCombinatorialSolidTorus.exists_thickening_fixed_on_compact {N A U : Set E3}
    (hN : IsCombinatorialSolidTorus N) (hA : IsCompact A) (hAN : A ⊆ interior N)
    (hU : IsOpen U) (hNU : N ⊆ U) :
    ∃ P : Set E3, P ⊆ U ∧ N ⊆ interior P ∧
      ∃ e : N ≃ₜ P, ∀ x : N, (x : E3) ∈ A → (e x : E3) = (x : E3) := by
  have hregular : closure (interior N) = N := by
    apply Subset.antisymm (closure_minimal interior_subset hN.isPolyhedron.isClosed)
    obtain ⟨-, n, -, C, -, hcover, hball, -⟩ := hN
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm ▸ hx)
    have hsub : (C i).space ⊆ N := (subset_iUnion (fun j => (C j).space) i).trans
      hcover.subset
    exact closure_mono (interior_mono hsub) ((hball i).closure_interior.symm ▸ hi)
  have hfront := hN.isPLTorus_frontier
  have hpoly := isPolyhedralManifold_of_isPLTorus hfront
  have hconn := isConnected_of_isPLTorus hfront
  exact (hpoly.isBicollared (hpoly.isTwoSided hconn)).exists_thickening_fixed_on_closed
    hregular hconn hfront.1.isCompact hA.isClosed hAN hU hNU

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SolidTorusThickening.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CylindricalManifold.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

open Classical in
theorem IsCylindricalDiagram.isCombinatorialManifoldWithBoundary
    {f : E × ℝ → F} {P : Set E} (M : Geometry.SimplicialComplex ℝ F) [Finite M.faces]
    (h : IsCylindricalDiagram f P M.space) (hP : IsPLBall 2 P) :
    IsCombinatorialManifoldWithBoundary 3 M := by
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
  have hunion : C₀.space ∪ C₁.space ∪ C₂.space = M.space := by
    rw [hC₀sp, hC₁sp, hC₂sp, ← image_union, ← image_union, ← prod_union, ← prod_union,
      Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3),
      Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) ≤ 1),
      h.image_eq]
  have hseam : IsPLBall 3 (C₀.space ∪ C₂.space) :=
    isPLBall_union_of_boundary_disk C₀ C₂ hC₀ hC₂ (h02 ▸ hD₀) (h02 ▸ hC₀lo) (h02 ▸ hC₂top)
  have hprod := isPLBall_three_prod hP (isPLBall_Icc (by norm_num : (1 / 4 : ℝ) < 3 / 4))
  have hmid : IsPLBall 3 (f '' (P ×ˢ Icc (1 / 4) (3 / 4))) :=
    hprod.of_isPLHomeomorphOn (h.isPLHomeomorphOn_strip hP.isPolyhedron (by norm_num)
      (by norm_num) (Or.inl (by norm_num)))
  refine isCombinatorialManifoldWithBoundary_of_isPLBall_neighborhoods (n := 2) M ?_
  intro p hp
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

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CylindricalManifold.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CylindricalPointedUntwisting.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

theorem IsCylindricalDiagram.isPLPseudoIsotopicToId_endMap_of_finrank_eq_three
    {f : E × ℝ → F} {P : Set E} {S : Set F}
    (hf : IsCylindricalDiagram f P S) (hP : IsPLBall 2 P)
    (hdim : Module.finrank ℝ F = 3) {u : E → E}
    (hu : IsPLHomeomorphOn u P P) (hfu : ∀ x ∈ P, f (x, 0) = f (u x, 1)) :
    IsPLPseudoIsotopicToId u P := by
  classical
  have hS : IsPolyhedron S := by
    rw [← hf.image_eq]
    exact hf.isPiecewiseAffineOn.isPolyhedron_image
      (hP.isPolyhedron.prod isHPolytope_Icc.isPolyhedron)
  obtain ⟨M, hMfin, hMsp⟩ := hS.exists_simplicialComplex
  let _ : Finite M.faces := hMfin.to_subtype
  have hfM : IsCylindricalDiagram f P M.space := hMsp.symm ▸ hf
  have hM := hfM.isCombinatorialManifoldWithBoundary M hP
  obtain ⟨T, -, hTcard, hMT⟩ := exists_affineIndependent_openSimplex_superset 3 hdim
    (isPolyhedron_space M).isCompact.isBounded
  have hor : IsOrientable 3 M := isOrientable_of_space_subset_convexHull M hM T hTcard
    (hMT.trans (openSimplex_subset_convexHull T))
  exact hfM.isPLPseudoIsotopicToId_endMap hP M hM hor hu hfu

theorem IsCylindricalDiagram.exists_endMap_id_preserving_stdCenter
    {S : Set F} {f : (Fin 3 → ℝ) × ℝ → F}
    (hf : IsCylindricalDiagram f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) S)
    (hdim : Module.finrank ℝ F = 3)
    (hclosed : f (stdCenter 1, 0) = f (stdCenter 1, 1)) :
    ∃ g : (Fin 3 → ℝ) × ℝ → F,
      IsCylindricalDiagram g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) S ∧
      (∀ x ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3), g (x, 0) = g (x, 1)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, g (stdCenter 1, t) = f (stdCenter 1, t) := by
  have hP := (isPLBall_stdSimplex 2).isPolyhedron
  obtain ⟨u, hu, hfu⟩ := hf.exists_isPLHomeomorphOn_endMap hP
  have hp : stdCenter 1 ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) := by
    constructor
    · intro i
      norm_num [stdCenter]
    · norm_num [stdCenter, Fin.sum_univ_three]
  have hup : u (stdCenter 1) = stdCenter 1 :=
    hf.eq_of_eq_top (hu.bijOn.mapsTo hp) hp ((hfu _ hp).symm.trans hclosed)
  have hiso := hf.isPLPseudoIsotopicToId_endMap_of_finrank_eq_three
    (isPLBall_stdSimplex 2) hdim hu hfu
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1, hΨp⟩ := hiso.exists_isPLHomeomorphOn_fixed_stdCenter hup
  refine ⟨f ∘ Ψ, hf.comp_of_ends hP.isPLHomeomorphOn_id hu hΨ hΨ0 hΨ1,
    fun x hx => ?_, fun t ht => ?_⟩
  · change f (Ψ (x, 0)) = f (Ψ (x, 1))
    rw [hΨ0 x hx, hΨ1 x hx]
    exact hfu x hx
  · change f (Ψ (stdCenter 1, t)) = f (stdCenter 1, t)
    rw [hΨp t ht]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CylindricalPointedUntwisting.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CylindricalMarkedProduct.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Convexity.StdSimplex.coordinateSet ℝ (Fin 3)
local notation "Disk" => Metric.closedBall (0 : E2) 1
local notation "Circle" => Metric.sphere (0 : E2) 1

theorem IsCylindricalDiagram.exists_homeomorph_closedBall_prod_sphere_of_eq_ends
    {S : Set F} {f : (Fin 3 → ℝ) × ℝ → F}
    (hf : IsCylindricalDiagram f Δ S)
    (hends : ∀ x ∈ Δ, f (x, 0) = f (x, 1)) :
    ∃ e : (Disk × Circle) ≃ₜ S,
      Subtype.val '' (e '' {z | (z.1 : E2) = 0}) =
        f '' ({stdCenter 1} ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨q, hq⟩ := hf.exists_homeomorph_prod_circle_of_eq_ends
    (isPLBall_stdSimplex 2).isPolyhedron.isCompact hends
  obtain ⟨g, hgc, hgi, hgD, -, hg0⟩ :=
    exists_continuous_injective_image_closedBall_eq_stdSimplex
  let d : Disk → Δ := fun x => ⟨g x, hgD ▸ mem_image_of_mem g x.property⟩
  have hdc : Continuous d :=
    (hgc.comp continuous_subtype_val).subtype_mk _
  have hdb : Function.Bijective d := by
    constructor
    · intro x y hxy
      exact Subtype.ext (hgi (congrArg Subtype.val hxy))
    · intro y
      have hy : y.val ∈ g '' Disk := by rw [hgD]; exact y.property
      obtain ⟨x, hx, hxy⟩ := hy
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let D : Disk ≃ₜ Δ :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective d hdb) hdc
  let c := Complex.orthonormalBasisOneI.repr
  have hc : Metric.sphere (0 : ℂ) 1 = c.toHomeomorph ⁻¹' Circle := by
    change _ = c ⁻¹' _
    rw [c.preimage_sphere, map_zero]
  let circle : loopCircle ≃ₜ Circle :=
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).trans
      (c.toHomeomorph.sets hc)
  let e : (Disk × Circle) ≃ₜ S :=
    (Homeomorph.prodCongr D circle.symm).trans q.symm
  refine ⟨e, ?_⟩
  ext y
  constructor
  · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨t, ht, htw⟩ := exists_lift_mem_Ico (circle.symm w.2)
    have hdw : (D w.1).val = stdCenter 1 := by
      change g (w.1 : E2) = stdCenter 1
      rw [hw, hg0]
    refine ⟨(stdCenter 1, t), ⟨rfl, ht.1, ht.2.le⟩, ?_⟩
    change f (stdCenter 1, t) = (q.symm (D w.1, circle.symm w.2) : F)
    rw [← htw, hq (D w.1) ⟨t, ht.1, ht.2.le⟩]
    exact congrArg (fun x : Fin 3 → ℝ => f (x, t)) hdw.symm
  · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    change x = stdCenter 1 at hx
    subst x
    let z : Disk := ⟨0, by simp⟩
    have hDz : (D z).val = stdCenter 1 := hg0
    refine ⟨e (z, circle (t : loopCircle)), ?_, ?_⟩
    · exact ⟨(z, circle (t : loopCircle)), rfl, rfl⟩
    · change (q.symm (D z, circle.symm (circle (t : loopCircle))) : F) =
        f (stdCenter 1, t)
      rw [Homeomorph.symm_apply_apply, hq (D z) ⟨t, ht⟩]
      exact congrArg (fun x : Fin 3 → ℝ => f (x, t)) hDz

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CylindricalMarkedProduct.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/MarkedCylindricalBuffer.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Convexity.StdSimplex.coordinateSet ℝ (Fin 3)
local notation "Disk" => Metric.closedBall (0 : E2) 1
local notation "Circle" => Metric.sphere (0 : E2) 1

theorem IsCylindricalDiagram.exists_thickening_marked_stdCenter
    {S U : Set E3} {f : (Fin 3 → ℝ) × ℝ → E3}
    (hf : IsCylindricalDiagram f Δ S)
    (hclosed : f (stdCenter 1, 0) = f (stdCenter 1, 1))
    (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ P : Set E3, P ⊆ U ∧ S ⊆ interior P ∧
      ∃ Φ : (Disk × Circle) ≃ₜ P,
        f '' ({stdCenter 1} ×ˢ Icc (0 : ℝ) 1) =
          Subtype.val '' (Φ '' {z | (z.1 : E2) = 0}) := by
  obtain ⟨g, hg, hends, haxis⟩ :=
    hf.exists_endMap_id_preserving_stdCenter (by simp) hclosed
  obtain ⟨Ψ, hΨ⟩ := hg.exists_homeomorph_closedBall_prod_sphere_of_eq_ends hends
  have haxisimage : g '' ({stdCenter 1} ×ˢ Icc (0 : ℝ) 1) =
      f '' ({stdCenter 1} ×ˢ Icc (0 : ℝ) 1) := by
    apply image_congr
    rintro ⟨x, t⟩ ⟨rfl, ht⟩
    exact haxis t ht
  have hcore : Subtype.val '' (Ψ '' {z | (z.1 : E2) = 0}) =
      f '' ({stdCenter 1} ×ˢ Icc (0 : ℝ) 1) := hΨ.trans haxisimage
  let A := f '' ({stdCenter 1} ×ˢ Icc (0 : ℝ) 1)
  have hp : stdCenter 1 ∈ Δ := by
    rw [← convexHull_stdVertices 1]
    exact openSimplex_subset_convexHull _ (stdCenter_mem_openSimplex 1)
  have hA : IsCompact A :=
    (isCompact_singleton.prod isCompact_Icc).image_of_continuousOn
      (hf.isPiecewiseAffineOn.continuousOn.mono
        (prod_mono (singleton_subset_iff.mpr hp) subset_rfl))
  have hAS : A ⊆ interior S := by
    rw [show A = Subtype.val '' (Ψ '' {z | (z.1 : E2) = 0}) from hcore.symm]
    rintro x ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact mem_interior_of_homeomorph_closedBall_prod_sphere Ψ.symm z.1 z.2
      (by rw [hz]; simp)
  have hsolid := hf.isCombinatorialSolidTorus (isPLBall_stdSimplex 2) (by simp)
  obtain ⟨P, hPU, hSP, e, he⟩ :=
    hsolid.exists_thickening_fixed_on_compact hA hAS hU hSU
  refine ⟨P, hPU, hSP, Ψ.trans e, ?_⟩
  rw [← hcore]
  ext x
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨e (Ψ z), ⟨z, hz, rfl⟩, ?_⟩
    exact he (Ψ z) (hcore.subset ⟨Ψ z, ⟨z, hz, rfl⟩, rfl⟩)
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨Ψ z, ⟨z, hz, rfl⟩, ?_⟩
    exact (he (Ψ z) (hcore.subset ⟨Ψ z, ⟨z, hz, rfl⟩, rfl⟩)).symm

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/MarkedCylindricalBuffer.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/MarkedPrismGluing.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

private theorem exists_prism_cap_transition
    {P : Set E} (hP : IsPolyhedron P) {A B : Set F} {f g : E × ℝ → F}
    (hf : IsPLHomeomorphOn f (P ×ˢ Icc (0 : ℝ) 1) A)
    (hg : IsPLHomeomorphOn g (P ×ˢ Icc (0 : ℝ) 1) B)
    (hcap : f '' (P ×ˢ {(1 : ℝ)}) = g '' (P ×ˢ {(0 : ℝ)}))
    {p : E} (hp : p ∈ P) (hmark : f (p, 1) = g (p, 0)) :
    ∃ τ : E → E, IsPLHomeomorphOn τ P P ∧ τ p = p ∧
      ∀ x ∈ P, g (τ x, 0) = f (x, 1) := by
  have hprod (t : ℝ) : IsPolyhedron (P ×ˢ {t}) := by
    rw [← Icc_self]
    exact hP.prod isHPolytope_Icc.isPolyhedron
  have hf₁ : IsPLHomeomorphOn (fun x => f (x, 1)) P (f '' (P ×ˢ {(1 : ℝ)})) :=
    (hP.isPLHomeomorphOn_prod_const 1).trans
      (hf.restrict (hprod 1) (by rintro ⟨x, t⟩ ⟨hx, rfl⟩; exact ⟨hx, by norm_num⟩))
  have hg₀ : IsPLHomeomorphOn (fun x => g (x, 0)) P (f '' (P ×ˢ {(1 : ℝ)})) := by
    rw [hcap]
    exact (hP.isPLHomeomorphOn_prod_const 0).trans
      (hg.restrict (hprod 0) (by rintro ⟨x, t⟩ ⟨hx, rfl⟩; exact ⟨hx, by norm_num⟩))
  let τ := Function.invFunOn (fun x => g (x, 0)) P ∘ fun x => f (x, 1)
  have hτ : IsPLHomeomorphOn τ P P := hf₁.trans hg₀.symm
  have hseam (x : E) (hx : x ∈ P) : g (τ x, 0) = f (x, 1) :=
    hg₀.bijOn.invOn_invFunOn.2 (hf₁.bijOn.mapsTo hx)
  refine ⟨τ, hτ, ?_, hseam⟩
  exact hg₀.bijOn.injOn (hτ.bijOn.mapsTo hp) hp ((hseam p hp).trans hmark)

private theorem exists_marked_half_prisms
    {P : Set E} (hP : IsPolyhedron P) {A B : Set F} {f g : E × ℝ → F}
    (hf : IsPLHomeomorphOn f (P ×ˢ Icc (0 : ℝ) 1) A)
    (hg : IsPLHomeomorphOn g (P ×ˢ Icc (0 : ℝ) 1) B)
    (hcap : f '' (P ×ˢ {(1 : ℝ)}) = g '' (P ×ˢ {(0 : ℝ)}))
    {p : E} (hp : p ∈ P) (hmark : f (p, 1) = g (p, 0)) :
    ∃ f' g' : E × ℝ → F,
      IsPLHomeomorphOn f' (P ×ˢ Icc (0 : ℝ) (1 / 2)) A ∧
      IsPLHomeomorphOn g' (P ×ˢ Icc (1 / 2 : ℝ) 1) B ∧
      (∀ x ∈ P, f' (x, 0) = f (x, 0)) ∧
      g' '' (P ×ˢ {(1 : ℝ)}) = g '' (P ×ˢ {(1 : ℝ)}) ∧
      (∀ x ∈ P, f' (x, 1 / 2) = f (x, 1)) ∧
      EqOn f' g' (P ×ˢ {(1 / 2 : ℝ)}) ∧
      g' (p, 1) = g (p, 1) ∧
      f' '' ({p} ×ˢ Icc (0 : ℝ) (1 / 2)) = f '' ({p} ×ˢ Icc (0 : ℝ) 1) ∧
      g' '' ({p} ×ˢ Icc (1 / 2 : ℝ) 1) = g '' ({p} ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨τ, hτ, hτp, hseam⟩ := exists_prism_cap_transition hP hf hg hcap hp hmark
  obtain ⟨α, hα, hα₀, hα₁⟩ := exists_isPLHomeomorphOn_Icc_map_endpoints
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1)
  obtain ⟨β, hβ, hβ₀, hβ₁⟩ := exists_isPLHomeomorphOn_Icc_map_endpoints
    (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
  let f' : E × ℝ → F := f ∘ Prod.map id α
  let g' : E × ℝ → F := g ∘ Prod.map τ β
  refine ⟨f', g', (hP.isPLHomeomorphOn_id.prodMap hα).trans hf,
    (hτ.prodMap hβ).trans hg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [f', Function.comp_apply, Prod.map_apply, id_eq, hα₀]
  · ext y
    constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, rfl⟩, rfl⟩
      exact ⟨(τ x, 1), ⟨hτ.bijOn.mapsTo hx, rfl⟩,
        by simp only [g', Function.comp_apply, Prod.map_apply, hβ₁]⟩
    · rintro ⟨⟨x, t⟩, ⟨hx, rfl⟩, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hτ.bijOn.surjOn hx
      exact ⟨(z, 1), ⟨hz, rfl⟩,
        by simp only [g', Function.comp_apply, Prod.map_apply, hβ₁]⟩
  · intro x hx
    simp only [f', Function.comp_apply, Prod.map_apply, id_eq, hα₁]
  · rintro ⟨x, t⟩ ⟨hx, rfl⟩
    simpa only [f', g', Function.comp_apply, Prod.map_apply, id_eq, hα₁, hβ₀] using
      (hseam x hx).symm
  · simp only [g', Function.comp_apply, Prod.map_apply, hτp, hβ₁]
  · change (f ∘ Prod.map id α) '' _ = _
    rw [image_comp, prodMap_image_prod, image_id, hα.image_eq]
  · change (g ∘ Prod.map τ β) '' _ = _
    rw [image_comp, prodMap_image_prod, image_singleton, hτp, hβ.image_eq]

theorem exists_isPLHomeomorphOn_prism_union_of_marked_cap
    {P : Set E} (hP : IsPolyhedron P) {A B : Set F} {f g : E × ℝ → F}
    (hf : IsPLHomeomorphOn f (P ×ˢ Icc (0 : ℝ) 1) A)
    (hg : IsPLHomeomorphOn g (P ×ˢ Icc (0 : ℝ) 1) B)
    (hcap : f '' (P ×ˢ {(1 : ℝ)}) = g '' (P ×ˢ {(0 : ℝ)}))
    (hinter : A ∩ B = f '' (P ×ˢ {(1 : ℝ)}))
    {p : E} (hp : p ∈ P) (hmark : f (p, 1) = g (p, 0)) :
    ∃ ρ : E × ℝ → F, IsPLHomeomorphOn ρ (P ×ˢ Icc (0 : ℝ) 1) (A ∪ B) ∧
      (∀ x ∈ P, ρ (x, 0) = f (x, 0)) ∧
      ρ '' (P ×ˢ {(1 : ℝ)}) = g '' (P ×ˢ {(1 : ℝ)}) ∧
      ρ (p, 1) = g (p, 1) ∧
      ρ '' ({p} ×ˢ Icc (0 : ℝ) 1) =
        f '' ({p} ×ˢ Icc (0 : ℝ) 1) ∪ g '' ({p} ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨f', g', hf', hg', hzero, hone, hmid, hseam, hg'p, haxisf, haxisg⟩ :=
    exists_marked_half_prisms hP hf hg hcap hp hmark
  have hagree : EqOn f' g'
      ((P ×ˢ Icc (0 : ℝ) (1 / 2)) ∩ (P ×ˢ Icc (1 / 2 : ℝ) 1)) := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact hseam ⟨hx.1, le_antisymm hx.2.2 ht.2.1⟩
  have hsurj : SurjOn f'
      ((P ×ˢ Icc (0 : ℝ) (1 / 2)) ∩ (P ×ˢ Icc (1 / 2 : ℝ) 1)) (A ∩ B) := by
    intro y hy
    obtain ⟨⟨x, t⟩, ⟨hx, rfl⟩, hxy⟩ := hinter ▸ hy
    exact ⟨(x, 1 / 2), ⟨⟨hx, by norm_num⟩, ⟨hx, by norm_num⟩⟩,
      (hmid x hx).trans hxy⟩
  obtain ⟨ρ, hρ, hleft, hright⟩ := exists_isPLHomeomorphOn_union
    (hP.prod isHPolytope_Icc.isPolyhedron) (hP.prod isHPolytope_Icc.isPolyhedron)
    hf' hg' hagree hsurj
  have hunion (Q : Set E) : (Q ×ˢ Icc (0 : ℝ) (1 / 2)) ∪
      (Q ×ˢ Icc (1 / 2 : ℝ) 1) = Q ×ˢ Icc (0 : ℝ) 1 := by
    rw [← prod_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  refine ⟨ρ, hunion P ▸ hρ, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (hleft ⟨hx, by norm_num⟩).trans (hzero x hx)
  · have htop : P ×ˢ {(1 : ℝ)} ⊆ P ×ˢ Icc (1 / 2 : ℝ) 1 := by
      rintro ⟨x, t⟩ ⟨hx, rfl⟩
      exact ⟨hx, by norm_num⟩
    exact (hright.mono htop).image_eq.trans hone
  · exact (hright ⟨hp, by norm_num⟩).trans hg'p
  · conv_lhs => rw [← hunion {p}, image_union]
    have hleft' := hleft.mono (prod_mono (singleton_subset_iff.mpr hp) Subset.rfl)
    have hright' := hright.mono (prod_mono (singleton_subset_iff.mpr hp) Subset.rfl)
    rw [hleft'.image_eq, hright'.image_eq, haxisf, haxisg]

theorem exists_cylindricalDiagram_of_marked_prism_pair
    {P : Set E} (hP : IsPolyhedron P) {A B : Set F} {f g : E × ℝ → F}
    (hf : IsPLHomeomorphOn f (P ×ˢ Icc (0 : ℝ) 1) A)
    (hg : IsPLHomeomorphOn g (P ×ˢ Icc (0 : ℝ) 1) B)
    (hcap : f '' (P ×ˢ {(1 : ℝ)}) = g '' (P ×ˢ {(0 : ℝ)}))
    (hclose : g '' (P ×ˢ {(1 : ℝ)}) = f '' (P ×ˢ {(0 : ℝ)}))
    (hinter : A ∩ B = f '' (P ×ˢ {(0 : ℝ)}) ∪ f '' (P ×ˢ {(1 : ℝ)}))
    {p : E} (hp : p ∈ P) (hmark : f (p, 1) = g (p, 0))
    (hclosed : g (p, 1) = f (p, 0)) :
    ∃ ρ : E × ℝ → F, IsCylindricalDiagram ρ P (A ∪ B) ∧
      ρ (p, 0) = ρ (p, 1) ∧
      ρ '' ({p} ×ˢ Icc (0 : ℝ) 1) =
        f '' ({p} ×ˢ Icc (0 : ℝ) 1) ∪ g '' ({p} ×ˢ Icc (0 : ℝ) 1) := by
  classical
  obtain ⟨f', g', hf', hg', hzero, hone, hmid, hseam, hg'p, haxisf, haxisg⟩ :=
    exists_marked_half_prisms hP hf hg hcap hp hmark
  have hzero' : f' '' (P ×ˢ {(0 : ℝ)}) = f '' (P ×ˢ {(0 : ℝ)}) := by
    apply image_congr
    rintro ⟨x, t⟩ ⟨hx, rfl⟩
    exact hzero x hx
  have hmid' : f' '' (P ×ˢ {(1 / 2 : ℝ)}) = f '' (P ×ˢ {(1 : ℝ)}) := by
    have h₁ : (fun x : E => (x, (1 / 2 : ℝ))) '' P = P ×ˢ {(1 / 2 : ℝ)} :=
      (hP.isPLHomeomorphOn_prod_const (1 / 2)).image_eq
    have h₂ : (fun x : E => (x, (1 : ℝ))) '' P = P ×ˢ {(1 : ℝ)} :=
      (hP.isPLHomeomorphOn_prod_const 1).image_eq
    rw [← h₁, ← h₂, image_image, image_image]
    exact (show EqOn (fun x => f' (x, 1 / 2)) (fun x => f (x, 1)) P from hmid).image_eq
  let ρ := (P ×ˢ Icc (0 : ℝ) (1 / 2)).piecewise f' g'
  have hleft : EqOn ρ f' (P ×ˢ Icc (0 : ℝ) (1 / 2)) :=
    (P ×ˢ Icc (0 : ℝ) (1 / 2)).piecewise_eqOn f' g'
  have hright : EqOn ρ g' (P ×ˢ Icc (1 / 2 : ℝ) 1) := by
    intro x hx
    by_cases hx' : x ∈ P ×ˢ Icc (0 : ℝ) (1 / 2)
    · exact (hleft hx').trans (hseam ⟨hx.1, le_antisymm hx'.2.2 hx.2.1⟩)
    · exact (P ×ˢ Icc (0 : ℝ) (1 / 2)).piecewise_eq_of_notMem f' g' hx'
  refine ⟨ρ, isCylindricalDiagram_piecewise hP hf' hg' hzero'
    (hone.trans hclose) hmid' hseam hinter, ?_, ?_⟩
  · exact ((hleft ⟨hp, by norm_num⟩).trans (hzero p hp)).trans
      (((hright ⟨hp, by norm_num⟩).trans hg'p).trans hclosed).symm
  · have hunion : ({p} ×ˢ Icc (0 : ℝ) (1 / 2)) ∪
        ({p} ×ˢ Icc (1 / 2 : ℝ) 1) = {p} ×ˢ Icc (0 : ℝ) 1 := by
      rw [← prod_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    conv_lhs => rw [← hunion, image_union]
    have hleft' := hleft.mono (prod_mono (singleton_subset_iff.mpr hp) Subset.rfl)
    have hright' := hright.mono (prod_mono (singleton_subset_iff.mpr hp) Subset.rfl)
    rw [hleft'.image_eq, hright'.image_eq, haxisf, haxisg]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/MarkedPrismGluing.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CyclicMarkedPrisms.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

theorem exists_isPLHomeomorphOn_prism_biUnion_of_marked_chain
    {P : Set E} (hP : IsPolyhedron P) {p : E} (hp : p ∈ P)
    {C : ℕ → Set F} {ρ : ℕ → E × ℝ → F} (n : ℕ)
    (hρ : ∀ i ≤ n, IsPLHomeomorphOn (ρ i) (P ×ˢ Icc (0 : ℝ) 1) (C i))
    (hcap : ∀ i < n, ρ i '' (P ×ˢ {(1 : ℝ)}) = ρ (i + 1) '' (P ×ˢ {(0 : ℝ)}))
    (hmeet : ∀ i < n, C i ∩ C (i + 1) = ρ i '' (P ×ˢ {(1 : ℝ)}))
    (hfar : ∀ i j, j ≤ n → i + 1 < j → Disjoint (C i) (C j))
    (hmark : ∀ i < n, ρ i (p, 1) = ρ (i + 1) (p, 0)) :
    ∃ f : E × ℝ → F,
      IsPLHomeomorphOn f (P ×ˢ Icc (0 : ℝ) 1) (⋃ i ∈ Finset.range (n + 1), C i) ∧
      (∀ x ∈ P, f (x, 0) = ρ 0 (x, 0)) ∧
      f '' (P ×ˢ {(1 : ℝ)}) = ρ n '' (P ×ˢ {(1 : ℝ)}) ∧
      f (p, 1) = ρ n (p, 1) ∧
      f '' ({p} ×ˢ Icc (0 : ℝ) 1) =
        ⋃ i ∈ Finset.range (n + 1), ρ i '' ({p} ×ˢ Icc (0 : ℝ) 1) := by
  induction n with
  | zero =>
    refine ⟨ρ 0, ?_, fun _ _ => rfl, rfl, rfl, ?_⟩
    · simpa using hρ 0 le_rfl
    · simp
  | succ n ih =>
    obtain ⟨f, hf, hf₀, hf₁, hfp, hfaxis⟩ := ih (fun i hi => hρ i (by omega))
      (fun i hi => hcap i (by omega)) (fun i hi => hmeet i (by omega))
      (fun i j hj hij => hfar i j (by omega) hij) (fun i hi => hmark i (by omega))
    have hinter : (⋃ i ∈ Finset.range (n + 1), C i) ∩ C (n + 1) =
        f '' (P ×ˢ {(1 : ℝ)}) := by
      rw [hf₁, iUnion₂_inter]
      apply Subset.antisymm
      · refine iUnion₂_subset fun i hi => ?_
        have hi' : i < n + 1 := Finset.mem_range.mp hi
        by_cases hin : i = n
        · rw [hin, hmeet n (by omega)]
        · rw [(hfar i (n + 1) le_rfl (by omega)).inter_eq]
          exact empty_subset _
      · intro y hy
        exact mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (by omega),
          (hmeet n (by omega)).symm ▸ hy⟩
    obtain ⟨g, hg, hg₀, hg₁, hgp, hgaxis⟩ :=
      exists_isPLHomeomorphOn_prism_union_of_marked_cap hP hf (hρ (n + 1) le_rfl)
        (hf₁.trans (hcap n (by omega))) hinter hp (hfp.trans (hmark n (by omega)))
    refine ⟨g, ?_, fun x hx => (hg₀ x hx).trans (hf₀ x hx), hg₁, hgp, ?_⟩
    · rw [Finset.range_add_one, Finset.set_biUnion_insert, union_comm]
      exact hg
    · rw [Finset.range_add_one, Finset.set_biUnion_insert, union_comm, hgaxis, hfaxis]

theorem exists_cylindricalDiagram_biUnion_of_marked_cycle
    {P : Set E} (hP : IsPolyhedron P) {p : E} (hp : p ∈ P)
    {C : ℕ → Set F} {ρ : ℕ → E × ℝ → F} (n : ℕ)
    (hρ : ∀ i ≤ n + 2, IsPLHomeomorphOn (ρ i) (P ×ˢ Icc (0 : ℝ) 1) (C i))
    (hcap : ∀ i < n + 2,
      ρ i '' (P ×ˢ {(1 : ℝ)}) = ρ (i + 1) '' (P ×ˢ {(0 : ℝ)}))
    (hmeet : ∀ i < n + 2, C i ∩ C (i + 1) = ρ i '' (P ×ˢ {(1 : ℝ)}))
    (hclose : ρ (n + 2) '' (P ×ˢ {(1 : ℝ)}) = ρ 0 '' (P ×ˢ {(0 : ℝ)}))
    (hlast : C 0 ∩ C (n + 2) = ρ 0 '' (P ×ˢ {(0 : ℝ)}))
    (hfar : ∀ i j, j ≤ n + 2 → i + 1 < j →
      (i, j) ≠ (0, n + 2) → Disjoint (C i) (C j))
    (hmark : ∀ i < n + 2, ρ i (p, 1) = ρ (i + 1) (p, 0))
    (hclosed : ρ (n + 2) (p, 1) = ρ 0 (p, 0)) :
    ∃ f : E × ℝ → F, IsCylindricalDiagram f P (⋃ i ∈ Finset.range (n + 3), C i) ∧
      f (p, 0) = f (p, 1) ∧ f '' ({p} ×ˢ Icc (0 : ℝ) 1) =
        ⋃ i ∈ Finset.range (n + 3), ρ i '' ({p} ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨f, hf, hf₀, hf₁, hfp, hfaxis⟩ :=
    exists_isPLHomeomorphOn_prism_biUnion_of_marked_chain hP hp (n + 1)
      (fun i hi => hρ i (by omega)) (fun i hi => hcap i (by omega))
      (fun i hi => hmeet i (by omega))
      (fun i j hj hij => hfar i j (by omega) hij
        (fun h => by simp only [Prod.mk.injEq] at h; omega))
      (fun i hi => hmark i (by omega))
  have hf₀' : f '' (P ×ˢ {(0 : ℝ)}) = ρ 0 '' (P ×ˢ {(0 : ℝ)}) := by
    apply image_congr
    rintro ⟨x, t⟩ ⟨hx, rfl⟩
    exact hf₀ x hx
  have hinter : (⋃ i ∈ Finset.range (n + 2), C i) ∩ C (n + 2) =
      f '' (P ×ˢ {(0 : ℝ)}) ∪ f '' (P ×ˢ {(1 : ℝ)}) := by
    rw [hf₀', hf₁, iUnion₂_inter]
    apply Subset.antisymm
    · refine iUnion₂_subset fun i hi => ?_
      have hi' : i < n + 2 := Finset.mem_range.mp hi
      by_cases hi0 : i = 0
      · rw [hi0, hlast]
        exact subset_union_left
      by_cases hin : i = n + 1
      · rw [hin, hmeet (n + 1) (by omega)]
        exact subset_union_right
      · rw [(hfar i (n + 2) le_rfl (by omega)
          (fun h => by simp only [Prod.mk.injEq] at h; omega)).inter_eq]
        exact empty_subset _
    · intro y hy
      rcases hy with hy | hy
      · exact mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (by omega), hlast.symm ▸ hy⟩
      · exact mem_iUnion₂.mpr ⟨n + 1, Finset.mem_range.mpr (by omega),
          (hmeet (n + 1) (by omega)).symm ▸ hy⟩
  obtain ⟨g, hg, hgclosed, hgaxis⟩ := exists_cylindricalDiagram_of_marked_prism_pair hP hf
    (hρ (n + 2) le_rfl) (hf₁.trans (hcap (n + 1) (by omega)))
    (hclose.trans hf₀'.symm) hinter hp (hfp.trans (hmark (n + 1) (by omega)))
    (hclosed.trans (hf₀ p hp).symm)
  refine ⟨g, ?_, hgclosed, ?_⟩
  · rw [show n + 3 = (n + 2) + 1 by omega,
      Finset.range_add_one, Finset.set_biUnion_insert, union_comm]
    exact hg
  · rw [show n + 3 = (n + 2) + 1 by omega,
      Finset.range_add_one, Finset.set_biUnion_insert, union_comm, hgaxis, hfaxis]

open Fin.NatCast in
theorem exists_cylindricalDiagram_iUnion_of_marked_cycle
    {P : Set E} (hP : IsPolyhedron P) {p : E} (hp : p ∈ P)
    (n : ℕ) (C : Fin (n + 3) → Set F) (ρ : Fin (n + 3) → E × ℝ → F)
    (hρ : ∀ i, IsPLHomeomorphOn (ρ i) (P ×ˢ Icc (0 : ℝ) 1) (C i))
    (hmeet : ∀ i, C i ∩ C (i + 1) = ρ i '' (P ×ˢ {(1 : ℝ)}))
    (hcap : ∀ i, ρ i '' (P ×ˢ {(1 : ℝ)}) = ρ (i + 1) '' (P ×ˢ {(0 : ℝ)}))
    (hfar : ∀ i j, i ≠ j → j ≠ i + 1 → i ≠ j + 1 → Disjoint (C i) (C j))
    (hmark : ∀ i, ρ i (p, 1) = ρ (i + 1) (p, 0)) :
    ∃ f : E × ℝ → F, IsCylindricalDiagram f P (⋃ i, C i) ∧
      f (p, 0) = f (p, 1) ∧
      f '' ({p} ×ˢ Icc (0 : ℝ) 1) = ⋃ i, ρ i '' ({p} ×ˢ Icc (0 : ℝ) 1) := by
  let e : ℕ → Fin (n + 3) := fun i => (i : Fin (n + 3))
  have he (i : ℕ) (hi : i < n + 3) : (e i).val = i := Nat.mod_eq_of_lt hi
  have hsucc (i : ℕ) : e (i + 1) = e i + 1 := by simp only [e, Nat.cast_add, Nat.cast_one]
  have hend : e (n + 2) + 1 = e 0 := by
    calc
      e (n + 2) + 1 = e (n + 2 + 1) := (hsucc _).symm
      _ = e (n + 3) := congrArg e (by omega)
      _ = e 0 := by simp only [e, Fin.natCast_self, Nat.cast_zero]
  have hfar' (i j : ℕ) (hj : j ≤ n + 2) (hij : i + 1 < j)
      (hnot : (i, j) ≠ (0, n + 2)) : Disjoint (C (e i)) (C (e j)) := by
    have hi : i < n + 3 := by omega
    have hj' : j < n + 3 := by omega
    apply hfar
    · intro h
      have hv := congrArg Fin.val h
      rw [he i hi, he j hj'] at hv
      omega
    · intro h
      have hv := congrArg Fin.val h
      rw [← hsucc, he j hj', he (i + 1) (by omega)] at hv
      omega
    · intro h
      by_cases hjlast : j = n + 2
      · subst j
        rw [hend] at h
        have hv := congrArg Fin.val h
        rw [he i hi, he 0 (by omega)] at hv
        exact hnot (Prod.ext hv rfl)
      · have hv := congrArg Fin.val h
        rw [← hsucc, he i hi, he (j + 1) (by omega)] at hv
        omega
  obtain ⟨f, hf, hfclosed, hfaxis⟩ := exists_cylindricalDiagram_biUnion_of_marked_cycle
    hP hp (C := fun i => C (e i)) (ρ := fun i => ρ (e i)) n
    (fun i _ => hρ (e i))
    (fun i _ => by simpa only [hsucc] using hcap (e i))
    (fun i _ => by simpa only [hsucc] using hmeet (e i))
    (by simpa only [hend] using hcap (e (n + 2)))
    (by rw [inter_comm]; simpa only [hend] using
      (hmeet (e (n + 2))).trans (hcap (e (n + 2))))
    hfar' (fun i _ => by simpa only [hsucc] using hmark (e i))
    (by simpa only [hend] using hmark (e (n + 2)))
  have hcover (A : Fin (n + 3) → Set F) :
      (⋃ i ∈ Finset.range (n + 3), A (e i)) = ⋃ i, A i := by
    apply Subset.antisymm
    · exact iUnion₂_subset fun i _ => subset_iUnion A (e i)
    · refine iUnion_subset fun i x hx => ?_
      have hei : e i.val = i := Fin.ext (he i.val i.isLt)
      exact mem_iUnion₂.mpr ⟨i.val, Finset.mem_range.mpr i.isLt, hei.symm ▸ hx⟩
  exact ⟨f, hcover C ▸ hf, hfclosed,
    hfaxis.trans (hcover (fun i => ρ i '' ({p} ×ˢ Icc (0 : ℝ) 1)))⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CyclicMarkedPrisms.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/MarkedPrismCycleBuffer.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Convexity.StdSimplex.coordinateSet ℝ (Fin 3)
local notation "p" => (stdCenter 1 : Fin 3 → ℝ)

theorem exists_thickening_marked_cycle
    (n : ℕ) (C : Fin (n + 3) → Set E3)
    (ρ : Fin (n + 3) → (Fin 3 → ℝ) × ℝ → E3)
    (hρ : ∀ i, IsPLHomeomorphOn (ρ i) (Δ ×ˢ Icc (0 : ℝ) 1) (C i))
    (hmeet : ∀ i, C i ∩ C (i + 1) = ρ i '' (Δ ×ˢ {(1 : ℝ)}))
    (hcap : ∀ i, ρ i '' (Δ ×ˢ {(1 : ℝ)}) = ρ (i + 1) '' (Δ ×ˢ {(0 : ℝ)}))
    (hfar : ∀ i j, i ≠ j → j ≠ i + 1 → i ≠ j + 1 → Disjoint (C i) (C j))
    (hmark : ∀ i, ρ i (p, 1) = ρ (i + 1) (p, 0))
    {U : Set E3} (hU : IsOpen U) (hCU : ∀ i, C i ⊆ U) :
    ∃ P : Set E3, P ⊆ U ∧ (⋃ i, C i) ⊆ interior P ∧
      ∃ Φ : (Metric.closedBall (0 : E2) 1 × Metric.sphere (0 : E2) 1) ≃ₜ P,
        (⋃ i, ρ i '' ({p} ×ˢ Icc (0 : ℝ) 1)) =
          Subtype.val '' (Φ '' {z | (z.1 : E2) = 0}) := by
  have hp : p ∈ Δ :=
    openSimplex_stdVertices_subset_stdSimplex (stdCenter_mem_openSimplex 1)
  obtain ⟨f, hf, hclosed, haxis⟩ := exists_cylindricalDiagram_iUnion_of_marked_cycle
    (isPLBall_stdSimplex 2).isPolyhedron hp n C ρ hρ hmeet hcap hfar hmark
  obtain ⟨P, hPU, hCP, Φ, hΦ⟩ :=
    hf.exists_thickening_marked_stdCenter hclosed hU (iUnion_subset hCU)
  exact ⟨P, hPU, hCP, Φ, haxis.symm.trans hΦ⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/MarkedPrismCycleBuffer.lean ======
