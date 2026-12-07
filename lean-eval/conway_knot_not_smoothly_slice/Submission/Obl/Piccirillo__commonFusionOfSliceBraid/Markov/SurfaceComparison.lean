import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.SweepMesh
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.RelativeSkeleton

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function Filter LeanEval.KnotTheory
open Lib.OrientedPolygonMoves Lib.PolygonalMoves
open Piccirillo__triangleMovesOfFinitePLLinkMap (carrier)
open Piccirillo__rectangularLinkOfGridReading (finitePL_refl)
open scoped Topology
noncomputable section

/-- The segment and triangle operations are relative to the complete boundary.
They may change the ambient map on a compact subset of the given open set. -/
abbrev SegmentStraightening :=
  ∀ (a b : R3) (h : R3 ≃ₜ R3) (U : Set R3), a ≠ b → IsOpen U → openSegment ℝ a b ⊆ U →
    AffineGerm h a → AffineGerm h b → ∃ (g : R3 ≃ₜ R3) (K : Set R3),
      IsCompact K ∧ K ⊆ U ∧ EqOn g h Kᶜ ∧ ∀ x ∈ segment ℝ a b, AffineGerm g x

abbrev TriangleStraightening :=
  ∀ (s : Finset R3) (h : R3 ≃ₜ R3) (U : Set R3), s.card = 3 →
    AffineIndependent ℝ ((↑) : s → R3) → IsOpen U → faceHull s \ faceRim s ⊆ U →
    (∀ x ∈ faceRim s, AffineGerm h x) → ∃ (g : R3 ≃ₜ R3) (K : Set R3),
      IsCompact K ∧ K ⊆ U ∧ EqOn g h Kᶜ ∧ ∀ x ∈ faceHull s, AffineGerm g x

theorem edge_straightening (segments : SegmentStraightening) : FullBoundaryStraightening 2 := by
  classical
  intro s h U _ hs _ op sub reg
  obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp hs
  have hull : faceHull {a,b} = segment ℝ a b := by simp [faceHull,convexHull_pair]
  have rim : faceRim {a,b} = ({a,b} : Set R3) := by ext; simp [faceRim,faceHull,ne]
  rw [hull,rim] at sub
  rw [rim] at reg
  rw [hull]
  apply segments a b h U ne op _ (reg a (by simp)) (reg b (by simp))
  intro x hx
  refine sub ⟨openSegment_subset_segment ℝ a b hx,?_⟩
  rintro (rfl | hxb)
  · exact ne (left_mem_openSegment_iff.mp hx)
  · obtain rfl : x = b := hxb
    exact ne (right_mem_openSegment_iff.mp hx)

/-- Extend a piecewise affine germ along a marked finite polygonal link to a
compactly supported finite PL homeomorphism. Only relative straightening of
segments and triangles occurs. -/
theorem extend_link_germ (segments : SegmentStraightening) (triangles : TriangleStraightening)
    (L : Set PLKnot) (finite : L.Finite) (h : R3 ≃ₜ R3) (compact : CompactAmbient h)
    (near : ∀ x ∈ carrier L, AffineGerm h x) :
    ∃ g : R3 ≃ₜ R3, FinitePL g ∧ EqOn g h (carrier L) := by
  obtain ⟨K,hK,off⟩ := compact
  obtain ⟨r,away⟩ := translated_outside finite hK
  obtain ⟨v,big⟩ := NormedSpace.exists_lt_norm ℝ R3 r
  obtain ⟨M,B,finM,sub,ends,sweep,dim⟩ := mesh_of_translation_sweep L finite v
  have mark : ∀ x ∈ B.space, AffineGerm h x := by
    rw [ends]
    rintro x (hx | ⟨x,hx,rfl⟩)
    · exact near x hx
    · apply (germ_of_PL finitePL_refl _).congr
      exact Filter.mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds (away v big x hx)) (fun y hy => (off hy).symm)
  obtain ⟨k,keq,regular⟩ := straighten_marked_surface (edge_straightening segments)
    (fun s h U _ => triangles s h U) finM sub dim h ⟨K,hK,off⟩ mark
  have left (x) (hx : x ∈ carrier L) := keq (ends.symm ▸ (show x ∈ sweepEnds L v from Or.inl hx))
  have right (x) (hx : x ∈ carrier L) : k (x+v) = x+v :=
    (keq (ends.symm ▸ (show x+v ∈ sweepEnds L v from Or.inr (mem_image_of_mem _ hx)))).trans (off (away v big x hx))
  obtain ⟨g,pl,eq⟩ := realize_affine_sweep (carrier_isCompact finite) k v right
    (fun t x hx => regular _ (sweep (mem_swept hx v t)))
  exact ⟨g,pl,fun x hx => (eq hx).trans (left x hx)⟩

end
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
