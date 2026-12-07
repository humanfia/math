import Mathlib
import ChallengeDeps
import Submission.Lib.GridReturnMarks
import Submission.Lib.OrientedPolygonMoves
import Submission.Lib.RectangularDiagrams
import Submission.Obl.Piccirillo__carriesGridLinkOfReturnMarks.Components
import Submission.Obl.Piccirillo__carriesGridLinkOfReturnMarks.MarkedEdges

open Set LeanEval.KnotTheory
open Submission.Lib.RectangularDiagrams Submission.Lib.GridReturnMarks
open Submission.Lib.OrientedBraidClosure Submission.Lib.OrientedPolygonMoves
open Submission.Obl.Piccirillo__matchSplitRims Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap
open Submission.Obl.Piccirillo__carriesGridLinkOfReturnMarks

theorem Submission.Piccirillo.carriesGridLinkOfReturnMarks : ∀ (G : Submission.Lib.RectangularDiagrams.Grid) (L : Set LeanEval.KnotTheory.PLKnot) (h : LeanEval.KnotTheory.R3 ≃ₜ LeanEval.KnotTheory.R3), Submission.Lib.OrientedPolygonMoves.IsLink L → Submission.Lib.OrientedPolygonMoves.Represents (Submission.Lib.RectangularDiagrams.Grid.diagram G) L → Submission.Lib.OrientedPolygonMoves.IsLink (Submission.Lib.RectangularDiagrams.Grid.link G) → Submission.Lib.GridReturnMarks.Matches h (Submission.Lib.GridReturnMarks.reading G) (Submission.Lib.GridReturnMarks.spatial G) → Submission.Lib.OrientedPolygonMoves.CarriesLink h L (Submission.Lib.RectangularDiagrams.Grid.link G) := by
  intro G L h hL hrep hG hm
  have cover : h '' carrier L = carrier G.link := by
    rw [represented_carrier hrep]
    exact hm.1
  have forward (P : PLKnot) (hp : P ∈ L) :
      ∃ Q ∈ G.link, Carries h (loop P) (loop Q) := by
    obtain ⟨s, hs⟩ := hrep.1 P hp
    obtain ⟨i, a, ha, ha_mem, ha_mark⟩ := reading_visits G hs
    obtain ⟨Q, hq, b, hb, hb_mem, hb_mark⟩ := spatial_visits G i
    have eq_mark (k : Fin 3) : h (loop P (a k)) = (spatial G).mark (i,k) := by
      rw [ha_mark, hm.2]
    have hx : loop P (a 0) ∈ P.image := (loop_range P).le (mem_range_self _)
    have hy : h (loop P (a 0)) ∈ Q.image := by
      rw [← loop_range]
      exact ⟨b 0, (hb_mark 0).trans (eq_mark 0).symm⟩
    have he := image_eq_at h hL hG cover hp hq hx hy
    have hu : SimpleLoop (loop P) := polygon_simpleLoop P (hL.2.1 P hp)
    have hv : SimpleLoop (loop Q) := polygon_simpleLoop Q (hG.2.1 Q hq)
    have hmap := hu.map (subset_univ _) h.continuous.continuousOn h.injective.injOn
    have hr : range (h ∘ loop P) = range (loop Q) := by rw [range_comp, loop_range, loop_range, he]
    exact ⟨Q, hq, carries_of_ordered_marks hmap hv hr ⟨a, ha, ha_mem, eq_mark⟩
      ⟨b, hb, hb_mem, hb_mark⟩⟩
  refine ⟨forward, ?_⟩
  intro Q hq
  have hy : loop Q 0 ∈ Q.image := (loop_range Q).le (mem_range_self _)
  obtain ⟨x, hx, hxy⟩ := cover.ge (component_subset hq hy)
  obtain ⟨P, hp, hxP⟩ := mem_iUnion₂.mp hx
  obtain ⟨R, hR, hc⟩ := forward P hp
  have hyR : loop Q 0 ∈ R.image := (image_carries hc).le ⟨x, hxP, hxy⟩
  have eq : R = Q := by
    by_contra hne
    exact disjoint_left.mp (hG.2.2 hR hq hne) hyR hy
  exact ⟨P, hp, eq ▸ hc⟩
