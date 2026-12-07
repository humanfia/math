-- Adapted from: here:o017
import Submission.Lib.KirbyIsotopy.RationalTriangle
import Submission.Lib.KirbyIsotopy.RealEdges
import Submission.Lib.KirbyIsotopy.Triangle
import Submission.Lib.PolygonRounding.RoundFamily

/-! Relative ambient isotopies for elementary rational polygon moves in three-space. -/
namespace Submission.Lib.KirbyIsotopy

open Set Function LeanEval.KnotTheory
open Submission.Lib.KirbyBands Submission.Lib.MarkedHandles

private theorem real_triangle_clear {es : List Edge} {a b c : Point}
    (h : carrier es ∩ convexHull ℚ ({a,b,c} : Set Point) ⊆ {a,b}) :
    realCarrier es ∩ convexHull ℝ ({realPoint a,realPoint b,realPoint c} : Set R3) ⊆
      {realPoint a,realPoint b} := by
  classical
  rintro x ⟨⟨e,he,hx⟩,htri⟩
  by_contra hn
  have hn' : ∀ z ∈ ({a,b} : Finset Point), x ≠ realPoint z := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact fun eq => hn (Or.inl eq)
    · obtain rfl := Finset.mem_singleton.mp hz
      exact fun eq => hn (Or.inr eq)
  have hcast : realPoint '' ({a,b,c} : Set Point) = {realPoint a,realPoint b,realPoint c} := by
    simp
  obtain ⟨y, hy, hyt, hyz⟩ := rational_intersection hx (hcast ▸ htri) hn'
  rcases h (show y ∈ carrier es ∩ _ from ⟨⟨e,he,hy⟩,hyt⟩) with eq | eq
  · exact hyz a (by simp) eq
  · exact hyz b (by simp) eq

/-- A rational triangle expansion can be performed relative to every indicated obstacle edge
as well as the complementary polygonal arc. -/
theorem expands_ambient {p q : Loop} {es : List Edge} (h : Expands p q (carrier es)) :
    ∃ Φ : TopAmbientIsotopy, Φ.H 1 '' loopImage p = loopImage q ∧
      ∀ t, EqOn (Φ.H t) id (realCarrier es) := by
  obtain ⟨a,b,c,rest,hi,hd,hr,hp,hq⟩ := h
  obtain ⟨K,H,hk,hb,hc⟩ := triangle_coordinates hi
  have closedCarrier (l : List Edge) : IsClosed (realCarrier l) := by
    rw [← closure_cast_carrier]; exact isClosed_closure
  have hrest := real_triangle_clear hr
  have havoid := real_triangle_clear (a := a) (b := b) (c := c) (es := es)
    (fun _ hx => (Set.disjoint_left.mp hd hx.2 hx.1).elim)
  obtain ⟨Φ,hΦ,hfix⟩ := triangle_isotopy _ _ _ K H hk hb hc
    ((closedCarrier rest).union (closedCarrier es)) (by
      rintro x ⟨(hx | hx), ht⟩
      · exact hrest ⟨hx,ht⟩
      · exact havoid ⟨hx,ht⟩)
  refine ⟨Φ, ?_, fun t => (hfix t).mono subset_union_right⟩
  have hfix' : Φ.H 1 '' realCarrier rest = realCarrier rest :=
    ((hfix 1).mono subset_union_left).image_eq.trans (image_id _)
  rw [loopImage_closure, loopImage_closure, hp, hq]
  simp only [image_union, closure_union, closure_cast_segment, closure_cast_carrier,
    hfix', hΦ, union_assoc]

theorem isotopy_relative_edges {p q : Loop} {es : List Edge} (h : IsotopyStep p q (carrier es)) :
    ∃ Φ : TopAmbientIsotopy, Φ.H 1 '' loopImage p = loopImage q ∧
      ∀ t, EqOn (Φ.H t) id (realCarrier es) := by
  rcases h with eq | hp | hq
  · refine ⟨Lib.PolygonRounding.identityIsotopy, ?_, fun _ _ _ => rfl⟩
    change id '' loopImage p = loopImage q
    rw [image_id,loopImage_closure,eq,← loopImage_closure]
  · exact expands_ambient hp
  · obtain ⟨Φ,hΦ,hfix⟩ := expands_ambient hq
    refine ⟨invIsotopy Φ, invIsotopy_image Φ hΦ, ?_⟩
    intro t x hx
    show Φ.Hinv t x = x
    simpa only [show Φ.H t x = x from hfix t hx] using Φ.inv_left t x

/-- Relative ambient realization for each elementary polygonal isotopy in the Kirby movie.
The two other components stay fixed for every real time. -/
theorem isotopy_relative_loops (p q a b : Loop) (h : IsotopyStep p q (locus a ∪ locus b)) :
    ∃ Φ : TopAmbientIsotopy, Φ.H 1 '' loopImage p = loopImage q ∧
      ∀ t, EqOn (Φ.H t) id (loopImage a ∪ loopImage b) := by
  have hq : carrier (edges a ++ edges b) = locus a ∪ locus b := by
    ext x
    delta locus carrier
    simp [or_and_right,exists_or]
  have hr : realCarrier (edges a ++ edges b) = loopImage a ∪ loopImage b := by
    rw [← closure_cast_carrier,hq,image_union,closure_union,← loopImage_closure,← loopImage_closure]
  obtain ⟨Φ, hi, hf⟩ := isotopy_relative_edges (hq ▸ h)
  exact ⟨Φ,hi,hr ▸ hf⟩

end Submission.Lib.KirbyIsotopy
