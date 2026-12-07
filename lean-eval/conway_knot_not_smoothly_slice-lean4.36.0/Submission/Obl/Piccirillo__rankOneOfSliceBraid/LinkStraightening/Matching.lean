-- Adapted from this LOT tree, o031/x0093 at 9b31dea, Submission/Obl/Piccirillo__markovMovieOfClosureIsotopy/Matching.lean.
import Submission.Lib.OrientedPolygonMoves
import Submission.Lib.PolygonPresentations
import Submission.Lib.RibbonBoundary

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening

open LeanEval.KnotTheory Set
open Submission.Lib.OrientedBraidClosure Submission.Lib.OrientedPolygonMoves
open Submission.Lib.PolygonPresentations Submission.Lib.RibbonPresentation
open Submission.Lib.RibbonBoundary

private theorem isotopic_representatives {d : Diagram} {L : Set PLKnot} (h : Represents d L) :
    LinkIsotopic (component d) (fun P : L => loop P.val) := by
  refine ⟨Submission.Lib.PolygonRounding.identityIsotopy, ?_, ?_⟩
  · intro i
    obtain ⟨P, hP, hi⟩ := h.2 i
    exact ⟨⟨P, hP⟩, hi⟩
  · intro P
    obtain ⟨i, hi⟩ := h.1 P.val P.property
    have he : loop P.val = component d i := by
      delta loop component
      rw [hi]
    refine ⟨i, ?_⟩
    change Carries id (component d i) (loop P.val)
    rw [he]
    exact carries_id _

/-- The same ambient endpoint matches the chosen representatives on both sides. -/
theorem carries_representatives {a z : Diagram} {L M : Set PLKnot}
    (ha : Represents a L) (hz : Represents z M) (h : Isotopic a z) :
    ∃ H : TopAmbientIsotopy, CarriesLink (H.H 1) L M := by
  have hz' : LinkIsotopic (component a) (component z) := h
  obtain ⟨H, hf, hb⟩ := ((isotopic_representatives ha).symm.trans hz').trans
    (isotopic_representatives hz)
  refine ⟨H, ?_, ?_⟩
  · intro P hP
    obtain ⟨Q, hPQ⟩ := hf ⟨P, hP⟩
    exact ⟨Q.val, Q.property, hPQ⟩
  · intro Q hQ
    obtain ⟨P, hPQ⟩ := hb ⟨Q, hQ⟩
    exact ⟨P.val, P.property, hPQ⟩

/-- All parametrized points of a finite polygon family lie in a single compact set. -/
theorem compact_enclosure {L : Set PLKnot} (hL : L.Finite) :
    ∃ K : Set R3, IsCompact K ∧ ∀ P ∈ L, ∀ t, loop P t ∈ K := by
  let hull (P : PLKnot) := convexHull ℝ {x | x ∈ P.vertices}
  refine ⟨⋃ P ∈ L, hull P,
    hL.isCompact_biUnion (fun P _ => P.vertices.finite_toSet.isCompact_convexHull ℝ), ?_⟩
  intro P hP t
  refine mem_iUnion₂.mpr ⟨P, hP, polygon_subset_convexHull P ?_⟩
  rw [image_eq_range_curve]
  exact ⟨_, rfl⟩

theorem carriesLink_of_eqOn {f g : R3 → R3} {L M : Set PLKnot} {K : Set R3}
    (h : CarriesLink f L M) (he : EqOn g f K) (hK : ∀ P ∈ L, ∀ t, loop P t ∈ K) :
    CarriesLink g L M := by
  have replace {P Q : PLKnot} (hP : P ∈ L) (hPQ : Carries f (loop P) (loop Q)) :
      Carries g (loop P) (loop Q) := by
    obtain ⟨s, hs, ht⟩ := hPQ
    exact ⟨s, hs, fun t => (he (hK P hP t)).trans (ht t)⟩
  constructor
  · intro P hP
    obtain ⟨Q, hQ, hPQ⟩ := h.1 P hP
    exact ⟨Q, hQ, replace hP hPQ⟩
  · intro Q hQ
    obtain ⟨P, hP, hPQ⟩ := h.2 Q hQ
    exact ⟨P, hP, replace hP hPQ⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening
