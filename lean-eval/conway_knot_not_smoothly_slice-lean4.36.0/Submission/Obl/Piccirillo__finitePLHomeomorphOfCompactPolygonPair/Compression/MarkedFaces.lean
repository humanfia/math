-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/MarkedFaces.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.SurfaceTransport
import Submission.Obl.Piccirillo__localizeTopAmbientEndpoint

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open LeanEval.KnotTheory Set
open Submission.Lib.KnotMotion Submission.Lib.PolygonPresentations
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL

private theorem faceUnion_insert (D : Set R3) (F : Finset (Set R3)) :
    faceUnion (insert D F) = D ∪ faceUnion F := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨T,hT,hy⟩ := mem_iUnion₂.mp hx
    rcases Finset.mem_insert.mp hT with he|ht
    · exact Or.inl (he ▸ hy)
    · exact Or.inr (subset_faceUnion ht hy)
  · rintro (hx|hx)
    · exact subset_faceUnion (Finset.mem_insert_self ..) hx
    · exact faceUnion_mono (Finset.subset_insert ..) hx

private theorem walk_faces (l : List R3) (b : R3) :
    ∃ F : Finset (Set R3), TriangleFamily F ∧ trace l b = faceUnion F := by
  classical
  induction l with
  | nil =>
    refine ⟨{{b}},?_,?_⟩
    · intro D hD
      obtain rfl := Finset.mem_singleton.mp hD
      exact ⟨b,b,b,by simp [disk]⟩
    · ext x
      delta trace
      simp [walk,faceUnion,eq_comm]
  | cons a l ih =>
    obtain ⟨F,hF,htrace⟩ := ih
    let d := side a (l.headD b)
    refine ⟨insert d F,?_,?_⟩
    · intro D hD
      rcases Finset.mem_insert.mp hD with rfl|hD
      · exact ⟨a,l.headD b,l.headD b,by simp [disk,d,side,convexHull_pair]⟩
      · exact hF D hD
    · rw [show a::l = [a] ++ l from rfl,trace_append,trace_single,htrace,faceUnion_insert]

/-- Every polygonal mark can itself be included as a subfamily of faces. -/
theorem polygon_faces (P : PLKnot) : ∃ F : Finset (Set R3), TriangleFamily F ∧ P.image = faceUnion F :=
  image_eq_trace P ▸ walk_faces P.vertices (P.vertices.headD 0)

theorem TriangleFamily.compact {F : Finset (Set R3)} (h : TriangleFamily F) : IsCompact (faceUnion F) := by
  apply F.finite_toSet.isCompact_biUnion
  intro D hD
  obtain ⟨a,b,c,rfl⟩ := h D hD
  exact ((finite_singleton c).insert b |>.insert a).isCompact_convexHull ℝ

/-- A relative form of polyhedral realization in dimension two. Two disjoint
polygonal marks lie in a finite union of closed triangles. A compactly
supported ambient homeomorphism gives their required placement and fixes
one mark off its support. Only an embedding of the indicated union is sought. -/
def MarkedFaceRealization : Prop :=
  ∀ (F : Finset (Set R3)) (P Q R : PLKnot) (h : R3 ≃ₜ R3) (K : Set R3),
    TriangleFamily F → P.IsSimple → Q.IsSimple → R.IsSimple →
    P.image ∪ R.image ⊆ faceUnion F → P.image ⊆ K → IsCompact K → Disjoint R.image K →
    EqOn h id Kᶜ → h '' P.image = Q.image →
    ∃ f : R3 → R3, InjOn f (faceUnion F) ∧ AffineOnPolytopes f (faceUnion F) ∧
      f '' P.image = Q.image ∧ f '' R.image = R.image

/-- Relative polyhedral realization just on two-dimensional faces suffices
for the full unparametrized knot statement. -/
theorem vertexMoves_of_marked_faces (realize : MarkedFaceRealization) :
    ∀ P Q : PLKnot, P.IsSimple → Q.IsSimple →
      LeanEval.KnotTheory.Set.UnorientedTopAmbIsotopic P.image Q.image → Relation.EqvGen VertexStep P Q := by
  classical
  intro P Q hP hQ htop
  obtain ⟨F₁,h₁,e₁⟩ := polygon_faces P
  have hc : IsCompact P.image := e₁ ▸ h₁.compact
  obtain ⟨H,hH⟩ := htop
  obtain ⟨h,L,hL,hid,hag⟩ := Piccirillo.localizeTopAmbientEndpoint H P.image hc
  let K := L ∪ P.image
  have hK : IsCompact K := hL.union hc
  obtain ⟨v,F,disj,hF,run⟩ := displacement_faces P hP K hK
  let A := (AffineEquiv.constVAdd ℝ R3 v).toAffineMap
  let R := mapPolygon A P
  have hR : R.IsSimple := mapPolygon_simple (AffineEquiv.constVAdd ℝ R3 v).injective hP
  have re : R.image = (fun x : R3 => x+v) '' P.image := by
    simpa [R,A,add_comm] using mapPolygon_image A P
  obtain ⟨F₂,h₂,e₂⟩ := polygon_faces R
  let all := F ∪ (F₁ ∪ F₂)
  have inc : P.image ∪ R.image ⊆ faceUnion all := by
    rw [e₁,e₂]
    exact union_subset (faceUnion_mono (Finset.subset_union_left.trans Finset.subset_union_right))
      (faceUnion_mono (Finset.subset_union_right.trans Finset.subset_union_right))
  obtain ⟨f,hi,hf,im₁,im₂⟩ := realize all P Q R h K (hF.union (h₁.union h₂)) hP hQ hR
    inc subset_union_right hK (re ▸ disj) (hid.mono (compl_subset_compl.mpr subset_union_left))
    (hag.image_eq.trans hH)
  have keep : faceUnion F ⊆ faceUnion all := faceUnion_mono Finset.subset_union_left
  exact run Q hQ f (hi.mono keep) (hf.mono keep) im₁ (re ▸ im₂)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
