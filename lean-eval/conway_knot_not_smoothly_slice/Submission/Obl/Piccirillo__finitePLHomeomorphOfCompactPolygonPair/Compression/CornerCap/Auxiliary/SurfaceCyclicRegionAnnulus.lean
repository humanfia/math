-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Auxiliary/SurfaceCyclicRegionAnnulus.lean.
import Mathlib

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceCyclicRegionAnnulus
section

open Set Topology
variable {X : Type*} [TopologicalSpace X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_cyclic_region_annulus.regularClosed_two_sides, obligation o162, Submission/Obl/hs_surface_cyclic_region_annulus/RegionSides.lean:18-76, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from the same-tree o108 branch x0279, commit 3606401, RegionSides.lean.
--   where it stands there: namespace Submission.Obl.hs_surface_cyclic_region_annulus | open Set Topology | variable {X : Type*} [TopologicalSpace X]
/-- An open neighborhood split by the frontier into two preconnected
pieces has one piece inside and the other outside a regular closed region.
The frontier itself belongs to the region. -/
theorem regularClosed_two_sides
    {W U P Q : Set X} (hW : closure (interior W) = W) (hU : IsOpen U)
    (hP : IsPreconnected P) (hQ : IsPreconnected Q)
    (hcover : U \ frontier W = P ∪ Q)
    {x : X} (hxU : x ∈ U) (hxF : x ∈ frontier W) :
    (W ∩ U = U \ Q ∧ P ⊆ interior W ∧ Q ⊆ Wᶜ) ∨
    (W ∩ U = U \ P ∧ Q ⊆ interior W ∧ P ⊆ Wᶜ) := by
  have hWc : IsClosed W := hW ▸ isClosed_closure
  have hFW : frontier W ⊆ W := hWc.frontier_subset
  have hPsub : P ⊆ U \ frontier W := by rw [hcover]; exact subset_union_left
  have hQsub : Q ⊆ U \ frontier W := by rw [hcover]; exact subset_union_right
  have hside : U \ frontier W ⊆ interior W ∪ Wᶜ := by
    intro z hz
    by_cases hzW : z ∈ W
    · apply Or.inl
      by_contra hzi
      exact hz.2 ⟨subset_closure hzW, hzi⟩
    · exact Or.inr hzW
  have hdis : Disjoint (interior W) Wᶜ :=
    disjoint_left.mpr (fun z hzi hzo => hzo (interior_subset hzi))
  have hPi := hP.subset_or_subset isOpen_interior hWc.isOpen_compl hdis
    (hPsub.trans hside)
  have hQi := hQ.subset_or_subset isOpen_interior hWc.isOpen_compl hdis
    (hQsub.trans hside)
  have not_both_inside (hPi : P ⊆ interior W) (hQi : Q ⊆ interior W) : False := by
    have hUW : U ⊆ W := by
      intro z hzU
      by_cases hzF : z ∈ frontier W
      · exact hFW hzF
      · have hz : z ∈ P ∪ Q := hcover ▸ (show z ∈ U \ frontier W from ⟨hzU, hzF⟩)
        exact hz.elim (fun h => interior_subset (hPi h)) (fun h => interior_subset (hQi h))
    exact hxF.2 (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hU.mem_nhds hxU) hUW))
  have not_both_outside (hPo : P ⊆ Wᶜ) (hQo : Q ⊆ Wᶜ) : False := by
    have hxcl : x ∈ closure (interior W) := hW.symm ▸ hFW hxF
    obtain ⟨z, hzU, hzi⟩ := mem_closure_iff_nhds.mp hxcl U (hU.mem_nhds hxU)
    have hzF : z ∉ frontier W := fun h => h.2 hzi
    have hz : z ∈ P ∪ Q := hcover ▸ (show z ∈ U \ frontier W from ⟨hzU, hzF⟩)
    exact hz.elim (fun h => hPo h (interior_subset hzi))
      (fun h => hQo h (interior_subset hzi))
  have identify {A B : Set X} (hc : U \ frontier W = A ∪ B)
      (hAi : A ⊆ interior W) (hBo : B ⊆ Wᶜ) : W ∩ U = U \ B := by
    ext z
    constructor
    · rintro ⟨hzW, hzU⟩
      exact ⟨hzU, fun hzB => hBo hzB hzW⟩
    · rintro ⟨hzU, hzB⟩
      refine ⟨?_, hzU⟩
      by_cases hzF : z ∈ frontier W
      · exact hFW hzF
      · have hz : z ∈ A ∪ B := hc ▸ (show z ∈ U \ frontier W from ⟨hzU, hzF⟩)
        exact interior_subset (hAi (hz.resolve_right hzB))
  rcases hPi with hPi | hPo <;> rcases hQi with hQi | hQo
  · exact (not_both_inside hPi hQi).elim
  · exact Or.inl ⟨identify hcover hPi hQo, hPi, hQo⟩
  · exact Or.inr ⟨identify (hcover.trans (union_comm _ _)) hQi hPo, hQi, hPo⟩
  · exact (not_both_outside hPo hQo).elim

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_cyclic_region_annulus.flat_frontier_region_side, obligation o162, Submission/Obl/hs_surface_cyclic_region_annulus/FlatRegion.lean:17-103, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from the same-tree o108 branch x0279, commit 3606401, FlatRegion.lean.
--   where it stands there: namespace Submission.Obl.hs_surface_cyclic_region_annulus | open Set Topology | variable {X : Type*} [TopologicalSpace X]
theorem flat_frontier_region_side {W : Set X} (hW : closure (interior W) = W)
    (e : OpenPartialHomeomorph X (ℝ × ℝ))
    (hflat : ∀ y ∈ e.source, y ∈ frontier W ↔ (e y).2 = 0)
    {x : X} (hx : x ∈ e.source) (hxF : x ∈ frontier W) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
      ((∀ y ∈ U, y ∈ W ↔ 0 ≤ (e y).2) ∨
        (∀ y ∈ U, y ∈ W ↔ (e y).2 ≤ 0)) := by
  have hx0 : (e x).2 = 0 := (hflat x hx).mp hxF
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx)
  let R : Set (ℝ × ℝ) := Ioo ((e x).1 - r) ((e x).1 + r) ×ˢ Ioo (-r) r
  let P : Set (ℝ × ℝ) := Ioo ((e x).1 - r) ((e x).1 + r) ×ˢ Ioo 0 r
  let Q : Set (ℝ × ℝ) := Ioo ((e x).1 - r) ((e x).1 + r) ×ˢ Ioo (-r) 0
  have hRT : R ⊆ e.target := by
    apply subset_trans ?_ hrT
    rw [← ball_prod_same]
    simpa only [Real.ball_eq_Ioo, hx0, zero_sub, zero_add] using (Subset.rfl : R ⊆ R)
  have hPR : P ⊆ R := fun y hy => ⟨hy.1, by dsimp [P] at hy; exact ⟨by linarith [hy.2.1], hy.2.2⟩⟩
  have hQR : Q ⊆ R := fun y hy => ⟨hy.1, by dsimp [Q] at hy; exact ⟨hy.2.1, by linarith [hy.2.2]⟩⟩
  let U := e.symm '' R
  have hU : IsOpen U := e.isOpen_image_symm_of_subset_target (isOpen_Ioo.prod isOpen_Ioo) hRT
  have hUS : U ⊆ e.source := by
    rintro y ⟨z, hz, rfl⟩
    exact e.map_target (hRT hz)
  have hxU : x ∈ U := by
    refine ⟨e x, ⟨⟨by linarith, by linarith⟩, ?_⟩, e.left_inv hx⟩
    change -r < (e x).2 ∧ (e x).2 < r
    rw [hx0]
    constructor <;> linarith
  have hPc : IsPreconnected (e.symm '' P) :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (e.symm.continuousOn.mono (hPR.trans hRT))
  have hQc : IsPreconnected (e.symm '' Q) :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (e.symm.continuousOn.mono (hQR.trans hRT))
  have hcover : U \ frontier W = e.symm '' P ∪ e.symm '' Q := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hnot⟩
      have hzi : e (e.symm z) = z := e.right_inv (hRT hz)
      have hz0 : z.2 ≠ 0 := by
        intro hh
        apply hnot
        exact (hflat _ (e.map_target (hRT hz))).mpr (by rw [hzi]; exact hh)
      rcases lt_or_gt_of_ne hz0 with hneg | hpos
      · exact Or.inr ⟨z, ⟨hz.1, hz.2.1, hneg⟩, rfl⟩
      · exact Or.inl ⟨z, ⟨hz.1, hpos, hz.2.2⟩, rfl⟩
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · refine ⟨⟨z, hPR hz, rfl⟩, ?_⟩
        intro hh
        have hh0 := (hflat _ (e.map_target (hRT (hPR hz)))).mp hh
        rw [e.right_inv (hRT (hPR hz))] at hh0
        exact (ne_of_gt hz.2.1) hh0
      · refine ⟨⟨z, hQR hz, rfl⟩, ?_⟩
        intro hh
        have hh0 := (hflat _ (e.map_target (hRT (hQR hz)))).mp hh
        rw [e.right_inv (hRT (hQR hz))] at hh0
        exact (ne_of_lt hz.2.2) hh0
  have hPmem {y : X} (hy : y ∈ U) : y ∈ e.symm '' P ↔ 0 < (e y).2 := by
    obtain ⟨z, hz, rfl⟩ := hy
    rw [e.right_inv (hRT hz)]
    constructor
    · rintro ⟨w, hw, heq⟩
      have hwz : w = z := e.symm.injOn (hRT (hPR hw)) (hRT hz) heq
      exact hwz ▸ hw.2.1
    · intro hh
      exact ⟨z, ⟨hz.1, hh, hz.2.2⟩, rfl⟩
  have hQmem {y : X} (hy : y ∈ U) : y ∈ e.symm '' Q ↔ (e y).2 < 0 := by
    obtain ⟨z, hz, rfl⟩ := hy
    rw [e.right_inv (hRT hz)]
    constructor
    · rintro ⟨w, hw, heq⟩
      have hwz : w = z := e.symm.injOn (hRT (hQR hw)) (hRT hz) heq
      exact hwz ▸ hw.2.2
    · intro hh
      exact ⟨z, ⟨hz.1, hz.2.1, hh⟩, rfl⟩
  refine ⟨U, hU, hxU, hUS, ?_⟩
  rcases regularClosed_two_sides hW hU hPc hQc hcover hxU hxF with h | h
  · left
    intro y hy
    have hm : y ∈ W ↔ y ∉ e.symm '' Q := by
      have heq := Set.ext_iff.mp h.1 y
      simpa only [mem_inter_iff, mem_sdiff, hy, and_true, true_and] using heq
    rw [hm, hQmem hy, not_lt]
  · right
    intro y hy
    have hm : y ∈ W ↔ y ∉ e.symm '' P := by
      have heq := Set.ext_iff.mp h.1 y
      simpa only [mem_inter_iff, mem_sdiff, hy, and_true, true_and] using heq
    rw [hm, hPmem hy, not_lt]

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceCyclicRegionAnnulus
