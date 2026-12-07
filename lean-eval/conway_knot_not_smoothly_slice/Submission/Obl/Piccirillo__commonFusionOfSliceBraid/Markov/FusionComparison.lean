import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.SmoothComparison
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.MarkovAssembly
import Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid
import Submission.Lib.ArtinMarkov.Components

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function LeanEval.KnotTheory
open Lib.OrientedPolygonMoves Lib.OrientedBraidClosure Lib.ArtinMarkov Lib.RibbonPresentation Lib.BraidLee
open Lib.RibbonBoundary (carries_comp carries_id)
open Piccirillo__triangleMovesOfFinitePLLinkMap (carries_cancel)

theorem carries_representatives {a z : Diagram} {L M : Set PLKnot} {f : R3 → R3}
    (src : Represents a L) (tgt : Represents z M)
    (forward : ∀ i, ∃ j, Carries f (component a i) (component z j))
    (back : ∀ j, ∃ i, Carries f (component a i) (component z j)) : CarriesLink f L M := by
  have clock {d : Diagram} {p : PLKnot} {i : Fin d.strands} (eq : p.vertices = vertices d i) :
      loop p = component d i := by
    funext t
    change plCurve p.vertices (t*p.vertices.length) = plCurve (vertices d i) (t*(vertices d i).length)
    rw [eq]
  constructor
  · intro P hp
    obtain ⟨i,src_eq⟩ := src.1 P hp
    obtain ⟨j,move⟩ := forward i
    obtain ⟨Q,hQ,mark⟩ := tgt.2 j
    refine ⟨Q,hQ,?_⟩
    rw [clock src_eq]
    exact carries_comp (f := f) (g := id) move mark
  · intro Q hQ
    obtain ⟨j,tgt_eq⟩ := tgt.1 Q hQ
    obtain ⟨i,move⟩ := back j
    obtain ⟨P,hP,mark⟩ := src.2 i
    have inv := carries_cancel mark (carries_id _)
    refine ⟨P,hP,?_⟩
    rw [clock tgt_eq]
    exact carries_comp (f := id) (g := f) inv move

/-- The word-theoretic comparison required of a chain of oriented elementary
triangle moves, on diagram representatives with both endpoint words specified. -/
abbrev TriangleMarkov : Prop :=
  ∀ (a z : Diagram) (ha : a.Valid) (hz : z.Valid) (L M : Set PLKnot), (a.word ≠ [] ∨ z.word ≠ []) →
    IsLink L → IsLink M → Represents a L → Represents z M → Relation.EqvGen Step L M →
      Relation.EqvGen MarkovStep (toBraid a ha) (toBraid z hz)

theorem markov_of_link_comparison
    (compare : ∀ L M : Set PLKnot, IsLink L → IsLink M → ∀ H : TopAmbientIsotopy,
      CarriesLink (H.H 1) L M → ∃ g : R3 ≃ₜ R3, Lib.PolygonalMoves.FinitePL g ∧ CarriesLink g L M)
    (triangle : TriangleMarkov)
    (a z : Diagram) (ha : a.Valid) (hz : z.Valid) (iso : Isotopic a z) : Movie a z 0 := by
  by_cases nonempty : a.word ≠ [] ∨ z.word ≠ []
  · obtain ⟨L,hL,src⟩ := Piccirillo.orientedPolygonsOfValidBraid a ha
    obtain ⟨M,hM,tgt⟩ := Piccirillo.orientedPolygonsOfValidBraid z hz
    obtain ⟨H,f,b⟩ := iso
    obtain ⟨g,pl,carry⟩ := compare L M hL hM H
      (carries_representatives src tgt f b)
    exact movie_of_markovChain ha hz (triangle a z ha hz L M nonempty hL hM src tgt
      (Piccirillo.triangleMovesOfFinitePLLinkMap L M g hL hM pl carry))
  · push Not at nonempty
    obtain ⟨n,w⟩ := a
    obtain ⟨m,v⟩ := z
    obtain ⟨rfl,rfl⟩ := nonempty
    exact crossingless_movie ha.1 iso

theorem markov_of_smooth_and_triangles (compare : SmoothLinkComparison) (triangle : TriangleMarkov)
    (a z : Diagram) (ha : a.Valid) (hz : z.Valid) (iso : Isotopic a z) : Movie a z 0 :=
  markov_of_link_comparison (finitePL_of_smooth_link_comparison compare) triangle a z ha hz iso

theorem common_fusion_of_smooth_and_triangles (compare : SmoothLinkComparison)
    (triangle : TriangleMarkov) (b : KnotBraid) (hs : b.toPL.SmoothlySlice) :
    ∃ j : KnotBraid, Fusion (.braid b) j ∧ Fusion .unknot j :=
  common_fusion_from_markov (markov_of_smooth_and_triangles compare triangle) b hs

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
