import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O154.RegionNesting

noncomputable section

variable [planeFacts : Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry.JordanTheorems]
include planeFacts

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry


section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.Sources.hs_separator_core_disk_innermost_ball
open Set Topology Schoenflies
open Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.Sources.hs_surface_crossing_empty_bigon
open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_separator_core_disk_innermost_ball.jordanRegion_subset_inside, obligation o296, Submission/Obl/hs_separator_core_disk_innermost_ball/Innermost.lean:12-21, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from the same tree, o275 session x0495, commit 65b7223.
/-- A Jordan curve strictly inside another one has its whole closed disk
strictly inside the outer curve. -/
theorem jordanRegion_subset_inside {C D : Set Plane} (hC : IsJordanCurve C)
    (hD : IsJordanCurve D) (hDC : D ⊆ inside C) : jordanRegion D ⊆ inside C := by
  have hsub : D ⊆ jordanRegion C := hDC.trans subset_union_right
  intro x hx
  rcases jordanRegion_mono hC hsub hx with hxC | hxI
  · have hxD := jordanRegion_inter_curve_subset hC hD hsub ⟨hx, hxC⟩
    exact ((hDC hxD).1 hxC).elim
  · exact hxI

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_separator_core_disk_innermost_ball.jordanRegion_subset_unit_ball, obligation o296, Submission/Obl/hs_separator_core_disk_innermost_ball/Innermost.lean:23-27, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from the same tree, o275 session x0495, commit 65b7223.
theorem jordanRegion_subset_unit_ball {C : Set Plane} (hC : IsJordanCurve C)
    (hsub : C ⊆ Metric.ball (0 : Plane) 1) :
    jordanRegion C ⊆ Metric.ball (0 : Plane) 1 := by
  simpa only [inside_sphere] using
    jordanRegion_subset_inside isJordanCurve_sphere hC (by simpa only [inside_sphere] using hsub)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_separator_core_disk_innermost_ball.exists_innermost_jordan_curve, obligation o296, Submission/Obl/hs_separator_core_disk_innermost_ball/Innermost.lean:29-57, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from the same tree, o275 session x0495, commit 65b7223.
/-- A finite nonempty disjoint family of Jordan curves has a member whose
open disk misses every curve in the family. -/
theorem exists_innermost_jordan_curve {ι : Type*} [Finite ι] [Nonempty ι]
    (C : ι → Set Plane) (hC : ∀ i, IsJordanCurve (C i))
    (hdis : Pairwise fun i j => Disjoint (C i) (C j)) :
    ∃ i, ∀ j, Disjoint (inside (C i)) (C j) := by
  obtain ⟨i, hi⟩ := Set.Finite.exists_minimalFor (fun i => jordanRegion (C i))
    univ finite_univ univ_nonempty
  refine ⟨i, fun j => ?_⟩
  apply disjoint_left.mpr
  intro x hx hxj
  by_cases hji : j = i
  · subst j
    exact hx.1 hxj
  have hsep := jordan_curve_isSeparating (hC i)
  have hcover : C j ⊆ inside (C i) ∪ outside (C i) := by
    rw [inside_union_outside]
    intro z hz hz'
    exact disjoint_left.mp (hdis hji) hz hz'
  rcases (hC j).isConnected.isPreconnected.subset_or_subset
    hsep.isOpen_inside hsep.isOpen_outside disjoint_inside_outside hcover with hin | hout
  · have hsub : jordanRegion (C j) ⊆ jordanRegion (C i) :=
      jordanRegion_mono (hC i) (hin.trans subset_union_right)
    have hrev : jordanRegion (C i) ⊆ jordanRegion (C j) := hi.2 (mem_univ j) hsub
    obtain ⟨z, hz⟩ := (hC i).nonempty
    have hzj : z ∈ C j := jordanRegion_inter_curve_subset (hC i) (hC j)
      (hin.trans subset_union_right) ⟨hrev (Or.inl hz), hz⟩
    exact disjoint_left.mp (hdis hji) hzj hz
  · exact disjoint_left.mp disjoint_inside_outside hx (hout hxj)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.Sources.hs_separator_core_disk_innermost_ball
end
end
