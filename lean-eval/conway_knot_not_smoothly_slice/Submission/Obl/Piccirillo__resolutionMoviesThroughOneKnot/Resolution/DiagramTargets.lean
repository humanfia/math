-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Resolution/DiagramTargets.lean.
-- Adapted from this LOT tree, o011 at 29ec25a, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiagramTargets.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Resolution.SpatialCircuits
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.CircuitIndex
import Submission.Lib.ArtinMarkov.Components

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot

open Set Function LeanEval.KnotTheory Equiv Equiv.Perm
open Lib.RibbonPresentation Lib.OrientedBraidClosure Lib.BraidBands Lib.BraidCircuits Lib.BraidLee
open Piccirillo__orientedPolygonsOfValidBraid Piccirillo__polygonalClosureOfBoundaryClass

noncomputable section

private theorem component_edge {a : Diagram} (ha : a.Valid) (hw : a.word ≠ [])
    (i : Fin a.strands) (t : ℝ) :
    ∃ e ∈ circuitEdges a ha i, ∃ u ∈ Ico (0:ℝ) 1, component a i t = e.point a.word.length u := by
  let P := componentPolygon a i
  let s := t * P.vertices.length
  obtain ⟨e,he,eq⟩ := spatialPath_edge P a.word.length _ _ (circuitEdges_follow a ha i)
    (circuitEdges_vertices a ha hw i) ⌊s⌋
  refine ⟨e,he,Int.fract s,⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,?_⟩
  change plCurve P.vertices s = _
  simpa only [Int.floor_add_fract] using eq (Int.fract s) ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩

/-- A point common to two closed-braid strand circuits belongs to just one
cycle of the actual word permutation. -/
theorem sameCycle_of_component_meet {a : Diagram} (ha : a.Valid)
    {i j : Fin a.strands} {t u : ℝ} (hit : component a i t = component a j u) :
    (traversalPerm a ha).SameCycle i j := by
  by_cases empty : a.word = []
  · obtain ⟨n,w⟩ := a
    change w = [] at empty
    subst w
    have h := congrArg (fun v : R3 => v 0) hit
    simp only [Lib.ArtinMarkov.empty_component_x] at h
    exact (Fin.ext (Nat.succ.inj (Nat.cast_injective (R := ℝ) h))).sameCycle _
  · obtain ⟨e,he,x,hx,ex⟩ := component_edge ha empty i t
    obtain ⟨f,hf,y,hy,ey⟩ := component_edge ha empty j u
    have ef := (ClosureEdge.point_injective (List.length_pos_iff.mpr empty)
      (circuitEdges_valid a ha i _ he) (circuitEdges_valid a ha j _ hf) hx hy
      (ex.symm.trans (hit.trans ey))).1
    by_contra bad
    exact circuitEdges_disjoint a ha bad he (ef.symm ▸ hf)

/-- If one spatial carrier accounts for the entire oriented closure of a
valid diagram, it admits a zero-surgery normalization to a knot braid. -/
theorem knot_target_of_single_image {ι : Type*} {a : Diagram} (ha : a.Valid) (u : ι → ℝ → R3)
    (iso : Lib.RibbonBoundary.LinkIsotopic (component a) u)
    (single : ∀ x y, range (u x) = range (u y)) :
    ∃ j : KnotBraid, Movie a ⟨j.strands,j.word⟩ 0 := by
  apply knot_target a ha ((all_sameCycle_iff ha.1 a.word ha.2).mp ?_)
  intro i j
  obtain ⟨H,go,_⟩ := iso
  obtain ⟨x,hx⟩ := go i
  obtain ⟨y,hy⟩ := go j
  have he := (Lib.ArtinMarkov.image_range_of_carries hx).trans
    ((single x y).trans (Lib.ArtinMarkov.image_range_of_carries hy).symm)
  have eq := (Set.image_injective.mpr (LeftInverse.injective (H.inv_left 1))) he
  obtain ⟨t,ht⟩ := eq ▸ mem_range_self (f := component a i) 0
  exact (sameCycle_of_component_meet ha ht.symm).of_inv

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot
