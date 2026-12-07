
import LeanPool.Schoenflies.Curve
import Mathlib
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.CrosscutCells
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.ModelCurve
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O071.JordanDisk
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O071.Schoenflies
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O071.Theta

noncomputable section


section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_graph_isotopy_extension
open Set
open _root_.Schoenflies hiding Plane IsArc IsArcBetween IsLoop IsJordanCurve Piece
open _root_.Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.jordanRegion, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/CrosscutRegions.lean:11-12, lib 73afa41051ce.
/-- A Jordan curve together with its bounded complementary component. -/
def jordanRegion (C : Set Plane) : Set Plane := C ∪ inside C

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.jordanRegion_eq_closure, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/CrosscutRegions.lean:14-18, lib 73afa41051ce.
theorem jordanRegion_eq_closure {C : Set Plane} (hC : IsJordanCurve C) :
    jordanRegion C = closure (inside C) := by
  change C ∪ inside C = closure (inside C)
  rw [closure_eq_self_union_frontier, (jordan_curve_isSeparating hC).frontier_inside,
    union_comm]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.isCompact_jordanRegion, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/CrosscutRegions.lean:20-23, lib 73afa41051ce.
theorem isCompact_jordanRegion {C : Set Plane} (hC : IsJordanCurve C) :
    IsCompact (jordanRegion C) := by
  rw [jordanRegion_eq_closure hC]
  exact (jordan_curve_isSeparating hC).isBounded_inside.isCompact_closure

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.image_jordanRegion, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/CrosscutRegions.lean:25-27, lib 73afa41051ce.
theorem image_jordanRegion (F : Plane ≃ₜ Plane) (C : Set Plane) :
    F '' jordanRegion C = jordanRegion (F '' C) := by
  rw [jordanRegion, image_union, image_inside, jordanRegion]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.crosscut_closed_regions, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/CrosscutRegions.lean:29-105, lib 73afa41051ce.
/-- The two closed crosscut regions cover the closed Jordan disk and meet
exactly on the crosscut. -/
theorem crosscut_closed_regions {C A B P : Set Plane} {p q : Plane}
    (hC : IsJordanCurve C) (hcut : IsCutPair C p q A B)
    (hP : IsArcBetween P p q) (hPin : P \ {p, q} ⊆ inside C) :
    IsJordanCurve (A ∪ P) ∧ IsJordanCurve (B ∪ P) ∧
      jordanRegion (A ∪ P) ∪ jordanRegion (B ∪ P) = jordanRegion C ∧
      jordanRegion (A ∪ P) ∩ jordanRegion (B ∪ P) = P := by
  have hAC := hcut.fst_subset
  have hBC := hcut.snd_subset
  have hPC : ∀ z ∈ P, z ∈ C → z = p ∨ z = q := by
    intro z hz hzC
    by_contra hne
    have hin : z ∈ inside C := hPin ⟨hz, by simpa using hne⟩
    exact hin.1 hzC
  have hAP : IsJordanCurve (A ∪ P) :=
    IsJordanCurve.of_two_arcs hcut.fst hP.reverse
      (fun z hzA hzP => hPC z hzP (hAC hzA))
  have hBP : IsJordanCurve (B ∪ P) :=
    IsJordanCurve.of_two_arcs hcut.snd hP.reverse
      (fun z hzB hzP => hPC z hzP (hBC hzB))
  obtain ⟨hparts, hdis, -, -⟩ := topological_crosscut hC hP hPin hcut
  have hinA : inside (A ∪ P) ⊆ inside C \ P := by
    rw [hparts]
    exact subset_union_left
  have hinB : inside (B ∪ P) ⊆ inside C \ P := by
    rw [hparts]
    exact subset_union_right
  have hPreg : P ⊆ jordanRegion C := by
    intro z hz
    by_cases hzC : z ∈ C
    · exact Or.inl hzC
    · exact Or.inr (hPin ⟨hz, by
        intro he
        simp only [mem_insert_iff, mem_singleton_iff] at he
        rcases he with rfl | rfl
        · exact hzC (hAC hcut.fst.left_mem)
        · exact hzC (hAC hcut.fst.right_mem)⟩)
  refine ⟨hAP, hBP, ?_, ?_⟩
  · ext z
    constructor
    · rintro (((hzA | hzP) | hzI) | ((hzB | hzP) | hzI))
      · exact Or.inl (hAC hzA)
      · exact hPreg hzP
      · exact Or.inr (hinA hzI).1
      · exact Or.inl (hBC hzB)
      · exact hPreg hzP
      · exact Or.inr (hinB hzI).1
    · rintro (hzC | hzI)
      · rw [← hcut.union_eq] at hzC
        rcases hzC with hzA | hzB
        · exact Or.inl (Or.inl (Or.inl hzA))
        · exact Or.inr (Or.inl (Or.inl hzB))
      · by_cases hzP : z ∈ P
        · exact Or.inl (Or.inl (Or.inr hzP))
        · have hp : z ∈ inside (A ∪ P) ∪ inside (B ∪ P) := hparts ▸ ⟨hzI, hzP⟩
          rcases hp with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
  · ext z
    constructor
    · rintro ⟨(hzA | hzP) | hzI, (hzB | hzP') | hzI'⟩
      · have hz : z ∈ ({p, q} : Set Plane) := hcut.inter_eq ▸ ⟨hzA, hzB⟩
        simp only [mem_insert_iff, mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact hP.left_mem
        · exact hP.right_mem
      · exact hzP'
      · exact ((hinB hzI').1.1 (hAC hzA)).elim
      · exact hzP
      · exact hzP
      · exact hzP
      · exact ((hinA hzI).1.1 (hBC hzB)).elim
      · exact hzP'
      · exact (disjoint_left.mp hdis hzI hzI').elim
    · intro hz
      exact ⟨Or.inl (Or.inr hz), Or.inl (Or.inr hz)⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_graph_isotopy_extension
end

end
