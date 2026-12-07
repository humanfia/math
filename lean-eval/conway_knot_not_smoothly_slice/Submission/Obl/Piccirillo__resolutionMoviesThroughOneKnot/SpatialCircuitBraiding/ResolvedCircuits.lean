-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/ResolvedCircuits.lean.
-- Adapted from o004/x0003 ce9c957, Submission/Obl/Piccirillo__rankOneOfSliceBraid/ResolvedCircuits.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.PairedPages
import Submission.Lib.RelativeGraphBraiding

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge

open Set Function AffineMap LeanEval.KnotTheory
open Lib.DiskMeridians Lib.RelativeGraphBraiding Lib.OrientedPolygonMoves Lib.PolygonMotion
open Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass TubeCoords
open Submission.Obl.Piccirillo__matchSplitRims (polygon_simpleLoop)
open scoped unitInterval

noncomputable section

def EdgeClock (H : TopAmbientIsotopy) (x y : R3) : Prop :=
  (∀ t : I, planar (movedSegment H x y t) ≠ 0) ∧
    ∃ θ : C(I,ℝ), StrictMono θ ∧ ∀ t : I, phaseCircle (θ t) = longitude (planar (movedSegment H x y t))

theorem EdgeClock.restrict {H : TopAmbientIsotopy} {x y : R3} (clock : EdgeClock H x y) (s t : I) (inc : s < t) :
    EdgeClock H (lineMap x y (s:ℝ)) (lineMap x y (t:ℝ)) := by
  let f (r : I) : I := ⟨lineMap (s:ℝ) (t:ℝ) (r:ℝ),(convex_Icc (0:ℝ) 1).segment_subset s.property t.property
    (lineMap_mem_segment ℝ _ _ r.property)⟩
  have cf : Continuous f :=
    (((lineMap (s:ℝ) (t:ℝ) : ℝ →ᵃ[ℝ] ℝ).continuous_of_finiteDimensional).comp continuous_subtype_val).subtype_mk _
  have mono : StrictMono f := by
    intro u v uv
    change lineMap (s:ℝ) (t:ℝ) (u:ℝ) < lineMap (s:ℝ) (t:ℝ) (v:ℝ)
    simp only [lineMap_apply_ring']
    exact add_lt_add_left (mul_lt_mul_of_pos_right (show (u:ℝ) < v from uv) (sub_pos.mpr (show (s:ℝ) < t from inc))) _
  have eq (r : I) : movedSegment H (lineMap x y (s:ℝ)) (lineMap x y (t:ℝ)) r = movedSegment H x y (f r) :=
    congrArg (H.H 1) (((lineMap x y : ℝ →ᵃ[ℝ] R3).apply_lineMap (s:ℝ) (t:ℝ) (r:ℝ)).symm)
  obtain ⟨θ,hθ,ang⟩ := clock.2
  exact ⟨fun r => eq r ▸ clock.1 (f r),θ.comp ⟨f,cf⟩,hθ.comp mono,fun r => (ang (f r)).trans (congrArg (longitude ∘ planar) (eq r).symm)⟩

theorem EdgeClock.of_fixed {H : TopAmbientIsotopy} {x y : R3} (forward : ForwardEdge x y)
    (fix : EqOn (H.H 1) id (segment ℝ x y)) : EdgeClock H x y := by
  have eq (r : I) : movedSegment H x y r = lineMap x y (r:ℝ) := fix (lineMap_mem_segment ℝ _ _ r.property)
  obtain ⟨a,ha,ang⟩ := straight_angular_clock forward
  exact ⟨fun r => eq r ▸ forward_off_axis forward (lineMap_mem_segment ℝ _ _ r.property),a,ha,
    fun r => (ang r).trans (congrArg (longitude ∘ planar) (eq r).symm)⟩

/-- One positively traversed subedge of the common graph, or one local
resolution edge inside the unchanged window. -/
inductive ResolutionPiece {κ : Type*} (a b : κ → R3) (U : Set R3) : R3 → R3 → Prop
  | graph (i : κ) (s t : I) (inc : s < t) :
      ResolutionPiece a b U (lineMap (a i) (b i) (s:ℝ)) (lineMap (a i) (b i) (t:ℝ))
  | localEdge (x y : R3) (forward : ForwardEdge x y) (inside : segment ℝ x y ⊆ U) : ResolutionPiece a b U x y

theorem ResolutionPiece.whole {κ : Type*} (a b : κ → R3) (U : Set R3) (i : κ) :
    ResolutionPiece a b U (a i) (b i) := by
  simpa using ResolutionPiece.graph (a := a) (b := b) (U := U) i 0 1 zero_lt_one

theorem ResolutionPiece.clock {κ : Type*} {a b : κ → R3} {U : Set R3} {x y : R3}
    (piece : ResolutionPiece a b U x y) (H : TopAmbientIsotopy) (fix : EqOn (H.H 1) id U)
    (clocks : ∀ i, EdgeClock H (a i) (b i)) : EdgeClock H x y := by
  cases piece with
  | graph i s t inc => exact (clocks i).restrict s t inc
  | localEdge x y h sub => exact EdgeClock.of_fixed h (fix.mono sub)

/-- The common exterior and a resolution chosen inside its fixed window
may use independent subdivisions and numbers of components. -/
def resolved_clocked_link {κ ι : Type*} (a b : κ → R3) (U : Set R3)
    (H : TopAmbientIsotopy) (fix : EqOn (H.H 1) id U) (clocks : ∀ i, EdgeClock H (a i) (b i))
    (P : ι → PLKnot) (simple : ∀ i, (P i).IsSimple)
    (disjoint : Pairwise (fun i j => Disjoint (P i).image (P j).image))
    (pieces : ∀ i j, ResolutionPiece a b U (vertex (P i) j) (vertex (P i) (j+1))) : ClockedLink ι := by
  have sp (i : ι) := polygon_simpleLoop (P i) (simple i)
  let u (i : ι) : C(ℝ,R3) := ⟨H.H 1 ∘ loop (P i),(H.continuous.uncurry_left 1).comp (sp i).cont⟩
  have pos (i : ι) := polygon_clock (vertex (P i)) (fun j => vertex (P i) (j+1)) H
    (fun j => (pieces i j).clock H fix clocks) (P i) (fun j => ⟨j,rfl,rfl⟩)
  refine ⟨u,fun i => (sp i).per.comp _,?_,fun i => (pos i).1,fun i => (pos i).2⟩
  intro i j s t h
  have eq : loop (P i) s = loop (P j) t := LeftInverse.injective (H.inv_left 1) h
  rcases eq_or_ne i j with rfl|ne
  · exact ⟨rfl,equal_mod_period (sp i).per (sp i).inj eq⟩
  have mem (i : ι) (s : ℝ) : loop (P i) s ∈ (P i).image := by
    rw [Lib.PolygonPresentations.image_eq_range_curve]; exact mem_range_self _
  exact (Set.disjoint_left.mp (disjoint ne) (mem i s) (eq ▸ mem j t)).elim

/-- The intersection of a spatial carrier with one page, expressed in the
actual tube coordinates of that page. -/
def sectionFiber (S : Set R3) (t : ℝ) := fiber '' {x ∈ S | longitude (planar x) = phaseCircle t}

theorem sectionFiber_union (S T : Set R3) (t : ℝ) :
    sectionFiber (S ∪ T) t = sectionFiber S t ∪ sectionFiber T t := by
  rw [sectionFiber,sectionFiber,sectionFiber,← image_union]
  congr 1
  ext x; simp

theorem ClockedLink.points_carrier {ι : Type*} (L : ClockedLink ι) (t : ℝ) :
    L.points t = sectionFiber (⋃ i, range (L.curve i)) t := by
  ext z
  constructor
  · rintro ⟨i,s,lon,rfl⟩
    exact ⟨_,⟨mem_iUnion.mpr ⟨i,mem_range_self s⟩,lon⟩,rfl⟩
  · rintro ⟨x,⟨mem,lon⟩,rfl⟩
    obtain ⟨i,s,rfl⟩ := mem_iUnion.mp mem
    exact ⟨i,s,lon,rfl⟩

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge
