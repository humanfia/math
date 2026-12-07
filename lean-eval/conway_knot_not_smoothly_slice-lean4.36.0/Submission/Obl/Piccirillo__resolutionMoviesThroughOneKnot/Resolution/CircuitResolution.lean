-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Resolution/CircuitResolution.lean.
-- Adapted from this LOT tree, o011/x0019 at f299c70, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/CircuitResolution.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Resolution.CutHalves
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.PermutationSaddle
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.StarGraph

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands

open Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading

open Function Set LeanEval.KnotTheory
open Submission.Lib.BandedUnlink Submission.Lib.RelativeGraphBraiding
open SpatialCircuitBraiding.BraidingEdge SaddleGerm
open scoped unitInterval
noncomputable section

/-- Every link arc traverses a finite directed succession of edges of the
same spatial graph, with its own start and end parameters. -/
def FollowsGraph {κ : Type*} (a b : κ → R3) (f : ℝ → R3) : Prop :=
  DirectedPath (GraphEdge a b) (f 0) (f 1) (f '' Icc 0 1)

theorem graph_arc {κ : Type*} {a b : κ → R3} {p r : R3} {S : Set R3} (q : ℝ)
    (g : DirectedPath (GraphEdge a b) p r S) : ArcChain (SaddlePiece a b q) p r S := by
  induction g with
  | point p => exact .point p
  | step e =>
    obtain ⟨i,rfl,rfl,rfl⟩ := e
    refine .step ⟨?_,rfl⟩
    simpa using SaddlePiece.graph (q := q) (a := a) (b := b) i (0:I) (1:I) zero_lt_one
  | join _ _ hp hr => exact .join hp hr

theorem shoulders_are_arms (q : ℝ) : shoulders q inLimit outLimit ⊆ outerArms q := by
  rintro x (h|h)
  · obtain ⟨i,r,hr,rfl⟩ := mem_iUnion.mp h
    exact Or.inl ⟨i,r,hr.1,hr.2.trans (limit_range i).1.2.le,rfl⟩
  · obtain ⟨i,r,hr,rfl⟩ := mem_iUnion.mp h
    exact Or.inr ⟨i,r,hr.1,hr.2.trans (limit_range i).2.2.le,rfl⟩

theorem marked_shoulders {κ : Type*} {a b : κ → R3}
    (spokes : ∀ k : Fin 4, ∃ i : κ, a i = first k ∧ b i = last k)
    {q : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) :
    projectiveTurn.H 1 '' shoulders q inLimit outLimit ⊆ markedSegments a b (range tip) := by
  intro x hx
  obtain ⟨k,hk⟩ := mem_iUnion.mp (protected_shoulders hq hx)
  obtain ⟨i,ai,bi⟩ := spokes k
  have edge : ForwardEdge (a i) (b i) := ai ▸ bi ▸ oriented_tip k
  let ij : {i // ForwardEdge (a i) (b i) ∧ a i ∈ range tip ∧ b i ∈ range tip} :=
    ⟨i,edge,ai ▸ first_mem k,bi ▸ last_mem k⟩
  exact mem_iUnion_of_mem ij (show x ∈ segment ℝ (a i) (b i) from ai ▸ bi ▸ hk)

private theorem carrier_chords (q : ℝ) (sw : Bool) : chordPair q sw = chordCarrier q sw := by
  ext p
  simp only [chordPair,chordCarrier,chordSection,mem_iUnion,mem_range]
  exact ⟨fun ⟨i,t,h⟩ => ⟨t,i,h⟩,fun ⟨t,i,h⟩ => ⟨i,t,h⟩⟩

namespace CutPartial

variable {d : ℕ} {B : Presentation d} {T : Finset (Fin B.bands)} {j : Fin B.bands}
variable {A : TopAmbientIsotopy} {q : ℝ} (X : CutPartial B T j A q) (L : Listing B)
variable {κ : Type*} {a b : κ → R3}

/-- Build the two-half permutation resolution from the actual ambiently
cut surface. Only its directed edge chains require spatial subdivision. -/
def asResolution
    (side : ∀ e : Side B, ArcChain (SaddlePiece a b q) (X.sideCurve e 0) (X.sideCurve e 1)
      (X.sideCurve e '' Icc 0 1))
    (gap : ∀ e : Side B, FollowsGraph a b (exteriorPoint B A ∘ L.gapPath e)) :
    PermutationResolution a b (projectiveTurn.H 1 '' switchExterior B T j A)
      (shoulders q inLimit outLimit) q (decide (j ∈ T)) (Side B) where
  next := resolution L T
  arc := X.arc L
  join := X.arc_joint L
  continuous := fun e => (X.arc_cont L e).continuousOn
  unique := X.arc_unique L
  parts e r := by
    fin_cases r
    · change ArcChain _ (X.arc L e ((0:ℝ)/2)) (X.arc L e ((0+1)/2)) (X.arc L e '' Icc ((0:ℝ)/2) ((0+1)/2))
      norm_num only [zero_div,zero_add]
      rw [X.arc_first_image,X.arc_first L e 0 (by norm_num),X.arc_first L e (1/2) le_rfl]
      norm_num
      exact side e
    · change ArcChain _ (X.arc L e ((1:ℝ)/2)) (X.arc L e ((1+1)/2)) (X.arc L e '' Icc ((1:ℝ)/2) ((1+1)/2))
      rw [show ((1:ℝ)+1)/2=1 by norm_num,X.arc_second_image,X.arc_second L e (show (1/2:ℝ) ∈ Icc (1/2) 1 by norm_num),
        X.arc_second L e (show (1:ℝ) ∈ Icc (1/2) 1 by norm_num)]
      norm_num
      exact graph_arc q (gap (pairing T e))
  carrier := by
    rw [X.arc_carrier,SaddleGerm.resolution,image_union,image_union,carrier_chords]

end CutPartial
end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands
