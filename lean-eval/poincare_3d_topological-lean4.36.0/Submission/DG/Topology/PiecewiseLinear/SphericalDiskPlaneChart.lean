-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/SimplexHalfspaceCoordinates.lean, DifferentialGeometry/Topology/PiecewiseLinear/SphericalDiskStraightening.lean, DifferentialGeometry/Topology/PiecewiseLinear/SphericalDiskNeighborhood.lean, DifferentialGeometry/Topology/PiecewiseLinear/SphericalDiskChart.lean, DifferentialGeometry/Topology/PiecewiseLinear/SphericalDiskPlaneChart.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Submission.DG.Topology.PiecewiseLinear.PLSchoenflies
import Submission.DG.Topology.PiecewiseLinear.SimplexDiskStraightening
import Submission.DG.Topology.PiecewiseLinear.PlanarBoundaryCollars
import Submission.DG.Topology.PiecewiseLinear.SphericalDiskComplement
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Submission.DG.Topology.PiecewiseLinear.PLHomeomorphOpen
import Submission.DG.Topology.PiecewiseLinear.VertexChartTransport

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SimplexHalfspaceCoordinates.lean ======
section


namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem exists_affineEquiv_prod_coord_zero {E : Type*}
    [AddCommGroup E] [Module ℝ E] (b : AffineBasis (Fin 4) ℝ E) :
    ∃ g : E ≃ᵃ[ℝ] (ℝ × ℝ × ℝ), ∀ x, (g x).2.2 = b.coord 0 x := by
  let f : E →ᵃ[ℝ] (ℝ × ℝ × ℝ) := (b.coord 1).prod ((b.coord 2).prod (b.coord 0))
  have hinj : Function.Injective f := by
    intro x y hxy
    have h0 : b.coord 0 x = b.coord 0 y := congrArg (fun p => p.2.2) hxy
    have h1 : b.coord 1 x = b.coord 1 y := congrArg Prod.fst hxy
    have h2 : b.coord 2 x = b.coord 2 y := congrArg (fun p => p.2.1) hxy
    have h3 : b.coord 3 x = b.coord 3 y := by
      have hx := b.sum_coord_apply_eq_one x
      have hy := b.sum_coord_apply_eq_one y
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hx hy
      change b.coord 0 x + (b.coord 1 x + (b.coord 2 x + b.coord 3 x)) = 1 at hx
      change b.coord 0 y + (b.coord 1 y + (b.coord 2 y + b.coord 3 y)) = 1 at hy
      linarith
    apply b.ext_elem
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hsurj : Function.Surjective f := by
    intro p
    let w : Fin 4 → ℝ := ![p.2.2, p.1, p.2.1, 1 - p.2.2 - p.1 - p.2.1]
    have hw : Finset.univ.sum w = 1 := by
      simp [Fin.sum_univ_succ, w]
    refine ⟨Finset.univ.affineCombination ℝ b w, ?_⟩
    apply Prod.ext
    · exact b.coord_apply_combination_of_mem (Finset.mem_univ 1) hw
    · apply Prod.ext
      · exact b.coord_apply_combination_of_mem (Finset.mem_univ 2) hw
      · exact b.coord_apply_combination_of_mem (Finset.mem_univ 0) hw
  exact ⟨AffineEquiv.ofBijective ⟨hinj, hsurj⟩, fun _ => rfl⟩

theorem exists_affineEquiv_prod_coord_of_affineBasis {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] (b : AffineBasis ι ℝ E) (hcard : Fintype.card ι = 4)
    (i : ι) : ∃ g : E ≃ᵃ[ℝ] (ℝ × ℝ × ℝ), ∀ x, (g x).2.2 = b.coord i x := by
  classical
  let e₀ : ι ≃ Fin 4 := Fintype.equivFinOfCardEq hcard
  let e : ι ≃ Fin 4 := e₀.trans (Equiv.swap (e₀ i) 0)
  have hi : e i = 0 := by simp [e]
  obtain ⟨g, hg⟩ := exists_affineEquiv_prod_coord_zero (b.reindex e)
  refine ⟨g, fun x => ?_⟩
  rw [hg, AffineBasis.coord_reindex, ← hi, e.symm_apply_apply]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SimplexHalfspaceCoordinates.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SphericalDiskStraightening.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPLSphere.exists_ambient_isPLHomeomorphOn_disk_to_simplex
    {S D : Set E3} (hS : IsPLSphere 2 S) (hD : IsPLBall 2 D) (hDS : D ⊆ S) :
    ∃ (T : Finset E3) (a : E3) (f : E3 ≃ₜ E3),
      AffineIndependent ℝ ((↑) : T → E3) ∧ T.card = 4 ∧ a ∈ T ∧
      IsPLHomeomorphOn f univ univ ∧
      f '' S = frontier (convexHull ℝ (T : Set E3)) ∧
      f '' D = convexHull ℝ (T.erase a : Set E3) := by
  classical
  obtain ⟨T, g, hT, hcard, hg, hgS, -⟩ :=
    hS.isSimplyEmbedded.2 univ convex_univ isOpen_univ (subset_univ S)
  have hgD := hD.of_isPLHomeomorphOn (hg.restrict hD.isPolyhedron (subset_univ D))
  have hgDS : g '' D ⊆ frontier (convexHull ℝ (T : Set E3)) :=
    (image_mono hDS).trans hgS.le
  obtain ⟨a, ha, k, hk, hkT, hkD, -⟩ :=
    exists_isPLHomeomorphOn_straighten_disk_in_tetrahedron T hT hcard hgD hgDS
      isOpen_univ (subset_univ _)
  refine ⟨T, a, g.trans k, hT, hcard, ha, hg.trans hk, ?_, ?_⟩
  · change (k ∘ g) '' S = _
    rw [image_comp, hgS, k.image_frontier, hkT]
  · change (k ∘ g) '' D = _
    rw [image_comp, hkD]

theorem IsPLBall.exists_ambient_isPLHomeomorphOn_disk_to_simplex
    {B D : Set E3} (hB : IsPLBall 3 B) (hD : IsPLBall 2 D)
    (hDB : D ⊆ frontier B) :
    ∃ (T : Finset E3) (a : E3) (f : E3 ≃ₜ E3),
      AffineIndependent ℝ ((↑) : T → E3) ∧ T.card = 4 ∧ a ∈ T ∧
      IsPLHomeomorphOn f univ univ ∧ f '' B = convexHull ℝ (T : Set E3) ∧
      f '' D = convexHull ℝ (T.erase a : Set E3) := by
  obtain ⟨T, a, f, hT, hcard, ha, hf, hfS, hfD⟩ :=
    hB.isPLSphere_frontier.exists_ambient_isPLHomeomorphOn_disk_to_simplex hD hDB
  refine ⟨T, a, f, hT, hcard, ha, hf, ?_, hfD⟩
  have hfront : frontier (f '' B) = frontier (convexHull ℝ (T : Set E3)) := by
    rw [← f.image_frontier, hfS]
  have hint : (interior (f '' B)).Nonempty := by
    rw [← f.image_interior]
    exact hB.interior_nonempty.image f
  exact DifferentialGeometry.Analysis.IsCompact.eq_of_frontier_eq_convex_closed
    (hB.isPolyhedron.isCompact.image f.continuous) hint (convex_convexHull ℝ _)
    ((hasPushProperty_convexHull_simplex T hT hcard).1.isPolyhedron.isCompact.isClosed) hfront

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SphericalDiskStraightening.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SphericalDiskNeighborhood.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLSphere.exists_isPLBall_neighborhood {S D U : Set E}
    (hS : IsPLSphere 2 S) (hD : IsPLBall 2 D) (hDS : D ⊆ S) (hU : U ∈ 𝓝ˢ[S] D) :
    ∃ D' : Set E, IsPLBall 2 D' ∧ D' ⊆ S ∩ U ∧ D' ∈ 𝓝ˢ[S] D := by
  obtain ⟨O, hO, hDO, hOU⟩ := mem_nhdsSetWithin.mp hU
  let C := closure (S \ D)
  have hC : IsPLBall 2 C := hS.isPLBall_closure_sdiff hD hDS
  have hCS : C ⊆ S := closure_minimal sdiff_subset hS.isPolyhedron.isClosed
  obtain ⟨q, hq⟩ := id hC
  have hJ : q '' stdSimplexBoundary 2 = C ∩ D :=
    hS.image_stdSimplexBoundary_complement hD hDS hq
  have hOq : O ∈ 𝓝ˢ[C] (q '' stdSimplexBoundary 2) := by
    apply mem_nhdsSetWithin.mpr
    exact ⟨O, hO, fun x hx => hDO ((hJ ▸ hx).2), inter_subset_left⟩
  obtain ⟨A, B, ρ, hA, hB, hAO, hCAB, hρ, hρfix, hAB, -, -⟩ :=
    hq.exists_disk_boundary_collar hOq
  have hBC : B ⊆ C := fun x hx => hCAB.symm ▸ Or.inl hx
  have hBS : B ⊆ S := hBC.trans hCS
  have hJB : ∀ x ∈ q '' stdSimplexBoundary 2, x ∉ B := by
    intro x hxJ hxB
    have hxA : x ∈ A := by
      rw [← hρfix x hxJ]
      exact hρ.bijOn.mapsTo ⟨hxJ, by norm_num⟩
    obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, hyx⟩ := hAB.subset ⟨hxA, hxB⟩
    have ht0 : t = 0 := ht
    have heq : (y, t) = (x, (1 : ℝ)) := hρ.bijOn.injOn
      ⟨hy, by rw [ht0]; norm_num⟩ ⟨hxJ, by norm_num⟩
      (hyx.trans (hρfix x hxJ).symm)
    have ht1 : t = 1 := congrArg Prod.snd heq
    linarith
  have hDB : ∀ x ∈ D, x ∉ B := by
    intro x hxD hxB
    exact hJB x (hJ.symm ▸ ⟨hBC hxB, hxD⟩) hxB
  have hcover : closure (S \ B) ⊆ D ∪ A := by
    apply closure_minimal _ (hD.isPolyhedron.isClosed.union hA.isClosed)
    intro x hx
    by_cases hxD : x ∈ D
    · exact Or.inl hxD
    · have hxC : x ∈ C := subset_closure ⟨hx.1, hxD⟩
      exact Or.inr ((hCAB ▸ hxC).resolve_left hx.2)
  have hsubS : closure (S \ B) ⊆ S :=
    closure_minimal sdiff_subset hS.isPolyhedron.isClosed
  refine ⟨closure (S \ B), hS.isPLBall_closure_sdiff hB hBS, ?_, ?_⟩
  · intro x hx
    have hxO : x ∈ O := (hcover hx).elim (hDO ·) (hAO ·)
    exact ⟨hsubS hx, hOU ⟨hxO, hsubS hx⟩⟩
  · apply mem_nhdsSetWithin.mpr
    refine ⟨Bᶜ, hB.isPolyhedron.isClosed.isOpen_compl, hDB, ?_⟩
    rintro x ⟨hxB, hxS⟩
    exact subset_closure ⟨hxS, hxB⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SphericalDiskNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SphericalDiskChart.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPLBall.exists_openPartialHomeomorph_boundary_disk {Y D O : Set E3}
    (hY : IsPLBall 3 Y) (hD : IsPLBall 2 D) (hDY : D ⊆ frontier Y)
    (hO : IsOpen O) (hDO : D ⊆ O) :
    ∃ e : OpenPartialHomeomorph E3 (ℝ × ℝ × ℝ),
      D ⊆ e.source ∧ e.source ⊆ O ∧
      IsPiecewiseAffineOn e e.source ∧ IsPiecewiseAffineOn e.symm e.target ∧
      (∀ x ∈ e.source, x ∈ frontier Y ↔ (e x).2.2 = 0) ∧
      (∀ x ∈ e.source, x ∈ Y ↔ 0 ≤ (e x).2.2) := by
  classical
  have hOn : O ∈ 𝓝ˢ[frontier Y] D :=
    mem_nhdsSetWithin.mpr ⟨O, hO, hDO, inter_subset_left⟩
  obtain ⟨D', hD', hD'Y, hD'n⟩ :=
    hY.isPLSphere_frontier.exists_isPLBall_neighborhood hD hDY hOn
  obtain ⟨W, hW, hDW, hWD'⟩ := mem_nhdsSetWithin.mp hD'n
  have havoid : ∀ x ∈ D, x ∉ closure (frontier Y \ D') := by
    have hcl : closure (frontier Y \ D') ⊆ Wᶜ :=
      closure_minimal (fun x hx hxW => hx.2 (hWD' ⟨hxW, hx.1⟩)) hW.isClosed_compl
    exact fun x hx hxcl => hcl hxcl (hDW hx)
  obtain ⟨T, a, f, hT, hcard, ha, hf, hfY, hfD'⟩ :=
    hY.exists_ambient_isPLHomeomorphOn_disk_to_simplex hD' (hD'Y.trans inter_subset_left)
  have hspan : affineSpan ℝ (range ((↑) : T → E3)) = ⊤ :=
    hT.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by
      simpa only [Fintype.card_coe, finrank_euclideanSpace, Fintype.card_fin] using hcard)
  let b : AffineBasis T ℝ E3 := ⟨(↑), hT, hspan⟩
  let aT : T := ⟨a, ha⟩
  have hbr : range b = (T : Set E3) := Subtype.range_coe
  have hnonneg (x : E3) :
      x ∈ convexHull ℝ (T : Set E3) ↔ ∀ i, 0 ≤ b.coord i x := by
    rw [← hbr, b.convexHull_eq_nonneg_coord]
    rfl
  have hface (v : T) (x : E3) :
      x ∈ convexHull ℝ (T.erase v.1 : Set E3) ↔
        (∀ i, 0 ≤ b.coord i x) ∧ b.coord v x = 0 := by
    have himage : b '' ((Finset.univ.erase v : Finset T) : Set T) =
        (T.erase v.1 : Set E3) := by
      ext y
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact Finset.mem_erase.mpr
          ⟨fun h => (Finset.mem_erase.mp hi).1 (Subtype.ext h), i.2⟩
      · intro hy
        refine ⟨⟨y, (Finset.mem_erase.mp hy).2⟩, ?_, rfl⟩
        exact Finset.mem_erase.mpr
          ⟨fun h => (Finset.mem_erase.mp hy).1 (congrArg Subtype.val h), Finset.mem_univ _⟩
    rw [← himage, mem_convexHull_image_affineBasis_iff]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_not, forall_eq]
  have hfcl : f '' closure (frontier Y \ D') =
      closure (frontier (convexHull ℝ (T : Set E3)) \ convexHull ℝ (T.erase a : Set E3)) := by
    rw [f.image_closure, image_sdiff f.injective, f.image_frontier, hfY, hfD']
  have hposD : ∀ x ∈ D, ∀ i : T, i ≠ aT → 0 < b.coord i (f x) := by
    intro x hx i hia
    have hfx : f x ∈ convexHull ℝ (T : Set E3) := by
      rw [← hfY]
      exact mem_image_of_mem f (hY.isPolyhedron.isClosed.frontier_subset (hDY hx))
    have hn := (hnonneg (f x)).mp hfx
    by_contra hi
    have hzero : b.coord i (f x) = 0 := le_antisymm (not_lt.mp hi) (hn i)
    have hcl : f x ∈
        closure (frontier (convexHull ℝ (T : Set E3)) \
          convexHull ℝ (T.erase a : Set E3)) := by
      rw [closure_frontier_convexHull_sdiff_convexHull_erase T hT
        (by rw [← hbr]; exact hspan) ha,
        simplexAvoiding_singleton_space]
      exact mem_iUnion₂.mpr ⟨i.1,
        Finset.mem_erase.mpr ⟨fun h => hia (Subtype.ext h), i.2⟩,
        (hface i (f x)).mpr ⟨hn, hzero⟩⟩
    obtain ⟨y, hy, heq⟩ := hfcl.symm ▸ hcl
    exact havoid x hx (f.injective heq ▸ hy)
  obtain ⟨g, hg⟩ := exists_affineEquiv_prod_coord_of_affineBasis b
    (by simpa only [Fintype.card_coe] using hcard) aT
  let F : E3 ≃ₜ (ℝ × ℝ × ℝ) := f.trans g.toContinuousAffineEquiv.toHomeomorph
  have hgPL : IsPLHomeomorphOn g univ univ := by
    refine ⟨bijOn_univ.mpr g.bijective,
      isPiecewiseAffineOn_of_affine g.toAffineMap isOpen_univ, ?_⟩
    refine (isPiecewiseAffineOn_of_affine g.symm.toAffineMap isOpen_univ).congr ?_
    intro y _
    change Function.invFunOn (⇑g) univ y = g.symm y
    apply g.injective
    simpa only [g.apply_symm_apply] using
      (bijOn_univ.mpr g.bijective).invOn_invFunOn.2 (mem_univ y)
  have hF : IsPLHomeomorphOn F univ univ := hf.trans hgPL
  let V : Set E3 := {x | ∀ i : T, i ≠ aT → 0 < b.coord i x}
  have hV : IsOpen V := by
    simp only [V, ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro _
    exact isOpen_lt continuous_const (b.coord i).continuous_of_finiteDimensional
  let U : Set E3 := O ∩ f ⁻¹' V
  have hU : IsOpen U := hO.inter (hV.preimage f.continuous)
  have hDU : D ⊆ U := fun x hx => ⟨hDO hx, hposD x hx⟩
  have hFU : IsOpen (F '' U) := F.isOpenMap U hU
  have hFUpl := hF.restrict_isOpen hU (subset_univ U) hFU
  let e := hFUpl.toOpenPartialHomeomorph hU hFU
  have hYcoord : ∀ x ∈ U, x ∈ Y ↔ 0 ≤ (F x).2.2 := by
    intro x hx
    change x ∈ Y ↔ 0 ≤ (g (f x)).2.2
    rw [hg]
    have hmem : x ∈ Y ↔ f x ∈ convexHull ℝ (T : Set E3) := by
      rw [← hfY, f.injective.mem_set_image]
    rw [hmem, hnonneg]
    constructor
    · exact fun h => h aT
    · intro h i
      by_cases hi : i = aT
      · simpa only [hi] using h
      · exact (hx.2 i hi).le
  have hYimage : e.IsImage Y {z | 0 ≤ z.2.2} := by
    intro x hx
    exact (hYcoord x hx).symm
  have hfront : frontier {z : ℝ × ℝ × ℝ | 0 ≤ z.2.2} = {z | z.2.2 = 0} := by
    change frontier ((Prod.snd ∘ (Prod.snd : ℝ × ℝ × ℝ → ℝ × ℝ)) ⁻¹' Ici 0) = _
    rw [← (isOpenMap_snd.comp isOpenMap_snd).preimage_frontier_eq_frontier_preimage
      (continuous_snd.comp continuous_snd), frontier_Ici]
    rfl
  refine ⟨e, hDU, inter_subset_left, hFUpl.isPiecewiseAffineOn,
    hFUpl.isPiecewiseAffineOn_invFunOn, ?_, hYcoord⟩
  intro x hx
  have hb := hYimage.frontier hx
  rw [hfront] at hb
  exact hb.symm

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SphericalDiskChart.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SphericalDiskPlaneChart.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem IsPLBall.exists_openPartialHomeomorph_boundary_disk_plane {Y D O : Set E3}
    (hY : IsPLBall 3 Y) (hD : IsPLBall 2 D) (hDY : D ⊆ frontier Y)
    (hO : IsOpen O) (hDO : D ⊆ O) :
    ∃ e : OpenPartialHomeomorph E3 (Plane × ℝ),
      D ⊆ e.source ∧ e.source ⊆ O ∧
      IsPiecewiseAffineOn e e.source ∧ IsPiecewiseAffineOn e.symm e.target ∧
      (∀ x ∈ e.source, x ∈ frontier Y ↔ (e x).2 = 0) ∧
      (∀ x ∈ e.source, x ∈ Y ↔ 0 ≤ (e x).2) := by
  obtain ⟨e, hDe, heO, he, hei, heS, heY⟩ :=
    hY.exists_openPartialHomeomorph_boundary_disk hD hDY hO hDO
  let g : (ℝ × ℝ) ≃ₗ[ℝ] Plane :=
    (LinearEquiv.finTwoArrow ℝ ℝ).symm.trans (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm
  let L : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (Plane × ℝ) :=
    (LinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm.trans
      (g.prodCongr (LinearEquiv.refl ℝ ℝ))
  let l := L.toContinuousLinearEquiv.toHomeomorph.toOpenPartialHomeomorph
  let k := e.trans l
  have hks : k.source = e.source := by
    ext x
    simp only [k, OpenPartialHomeomorph.trans_source, l,
      Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
  have hki : IsPiecewiseAffineOn k.symm k.target := by
    have hli : IsPiecewiseAffineOn l.symm l.target :=
      isPiecewiseAffineOn_of_affine L.symm.toLinearMap.toAffineMap isOpen_univ
    exact hei.comp hli
  refine ⟨k, hks ▸ hDe, hks ▸ heO, ?_, hki, ?_, ?_⟩
  · have hl : IsPiecewiseAffineOn l l.source :=
      isPiecewiseAffineOn_of_affine L.toLinearMap.toAffineMap isOpen_univ
    exact hl.comp he
  · intro x hx
    exact heS x (hks ▸ hx)
  · intro x hx
    exact heY x (hks ▸ hx)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SphericalDiskPlaneChart.lean ======
