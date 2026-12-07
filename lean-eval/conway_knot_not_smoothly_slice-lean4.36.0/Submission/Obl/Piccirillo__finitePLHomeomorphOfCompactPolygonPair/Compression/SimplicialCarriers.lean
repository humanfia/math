-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/SimplicialCarriers.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.RelativeApproximation

/-! Simplicial approximation in a prescribed finite target triangulation.
The approximating point belongs to every target simplex containing the
original point. Thus the straight homotopy preserves every marked subcomplex. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Metric Geometry LeanEval.KnotTheory
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions

variable (T : SimplicialComplex ℝ R3)

/-- The complement of all closed target faces missing the chosen vertex. -/
def ambientVertexStar (v : R3) : Set R3 :=
  (⋃ s ∈ {s ∈ T.faces | v ∉ s}, convexHull ℝ (s : Set R3))ᶜ

theorem ambientVertexStar_open (fin : T.faces.Finite) (v : R3) : IsOpen (ambientVertexStar T v) := by
  have finite : {s ∈ T.faces | v ∉ s}.Finite := fin.subset (fun _ hs => hs.1)
  exact (finite.isClosed_biUnion (fun s _ => (s.finite_toSet.isCompact_convexHull ℝ).isClosed)).isOpen_compl

theorem mem_ambientVertexStar {v x : R3} : x ∈ ambientVertexStar T v ↔
    ∀ t ∈ T.faces, x ∈ convexHull ℝ (t : Set R3) → v ∈ t := by
  classical
  constructor
  · intro h t ht hx
    by_contra hv
    exact h (mem_iUnion₂.mpr ⟨t,⟨ht,hv⟩,hx⟩)
  · intro h bad
    obtain ⟨t,ht,hx⟩ := mem_iUnion₂.mp bad
    exact ht.2 (h t ht.1 hx)

/-- The face carrying a point is contained in every closed face through it. -/
theorem exists_minimal_carrier {x : R3} (hx : x ∈ T.space) :
    ∃ m ∈ T.faces, x ∈ convexHull ℝ (m : Set R3) ∧
      ∀ t ∈ T.faces, x ∈ convexHull ℝ (t : Set R3) → m ⊆ t := by
  classical
  let P (n : ℕ) := ∃ s ∈ T.faces, x ∈ convexHull ℝ (s : Set R3) ∧ s.card = n
  obtain ⟨s,hs,hxs⟩ := T.mem_space_iff.mp hx
  have ex : ∃ n, P n := ⟨s.card,s,hs,hxs,rfl⟩
  obtain ⟨m,hm,hxm,hcard⟩ := Nat.find_spec ex
  refine ⟨m,hm,hxm,?_⟩
  intro t ht hxt
  have inter : x ∈ convexHull ℝ ((m ∩ t : Finset R3) : Set R3) := by
    simpa only [Finset.coe_inter] using T.inter_subset_convexHull hm ht ⟨hxm,hxt⟩
  have ne : (m ∩ t).Nonempty := convexHull_nonempty_iff.mp ⟨x,inter⟩
  have face := T.down_closed hm Finset.inter_subset_left ne
  have le : m.card ≤ (m ∩ t).card := hcard ▸ Nat.find_min' ex ⟨_,face,inter,rfl⟩
  have eq := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := m) (s₂ := t)) le
  exact eq ▸ Finset.inter_subset_right

theorem exists_ambientVertexStar {x : R3} (hx : x ∈ T.space) :
    ∃ v, x ∈ ambientVertexStar T v := by
  obtain ⟨m,hm,_,least⟩ := exists_minimal_carrier T hx
  obtain ⟨v,hv⟩ := T.nonempty_of_mem_faces hm
  exact ⟨v,(mem_ambientVertexStar T).mpr fun t ht hxt => least t ht hxt hv⟩

theorem mesh_of_small_diameter {X : Set R3} (compact : IsCompact X) (cut : HasCutPlanes X)
    {δ : ℝ} (positive : 0 < δ) :
    ∃ K : SimplicialComplex ℝ R3, K.faces.Finite ∧ K.space = X ∧
      ∀ s ∈ K.faces, ∀ a ∈ convexHull ℝ (s : Set R3), ∀ b ∈ convexHull ℝ (s : Set R3), dist a b < δ := by
  classical
  obtain ⟨F,hF⟩ := cut
  obtain ⟨G,hG⟩ := cuts_for_small_images compact (continuous_id : Continuous (id : R3 → R3)) (half_pos positive)
  let A := ofForms (F ∪ G)
  have cells := hF A (fun _ hf => mem_ofForms (Finset.mem_union_left _ hf))
  have small := hG A (fun _ hg => mem_ofForms (Finset.mem_union_right _ hg))
  refine ⟨complex A X, faces_finite _ _, space_eq_of_cells compact.isBounded cells, ?_⟩
  intro s hs a ha b hb
  obtain ⟨p,hp,inc⟩ := hull_subset_cell_of_face hs
  obtain ⟨z,hz⟩ := small p hp
  have da : dist a z < δ/2 := mem_ball.mp (hz (inc ha))
  have db : dist b z < δ/2 := mem_ball.mp (hz (inc hb))
  exact (dist_triangle_right a b z).trans_lt (by linarith)

/-- All closed simplices containing the original value also contain its
approximation, including the lower-dimensional faces of a marked subcomplex. -/
theorem approximate_in_carriers (fin : T.faces.Finite) {X : Set R3} (compact : IsCompact X)
    (cut : HasCutPlanes X) (h : C(R3,R3)) (into : MapsTo h X T.space) :
    ∃ (K : SimplicialComplex ℝ R3) (f : C(R3,R3)), K.faces.Finite ∧ K.space = X ∧
      (∀ s ∈ K.faces, ∃ A : R3 →ᵃ[ℝ] R3, EqOn f A (convexHull ℝ (s : Set R3))) ∧
      ∀ x ∈ X, ∀ t ∈ T.faces, h x ∈ convexHull ℝ (t : Set R3) → f x ∈ convexHull ℝ (t : Set R3) := by
  classical
  let U (v : R3) := h ⁻¹' ambientVertexStar T v
  have cover : X ⊆ ⋃ v, U v := by
    intro x hx
    obtain ⟨v,hv⟩ := exists_ambientVertexStar T (into hx)
    exact mem_iUnion.mpr ⟨v,hv⟩
  obtain ⟨δ,hδ,choice⟩ := lebesgue_number_lemma_of_metric compact
    (fun v => (ambientVertexStar_open T fin v).preimage h.continuous) cover
  obtain ⟨K,finit,space,diam⟩ := mesh_of_small_diameter compact cut hδ
  let v (p : R3) := if hp : p ∈ X then (choice p hp).choose else p
  have star {x p : R3} (hp : p ∈ X) (close : dist x p < δ) : h x ∈ ambientVertexStar T (v p) := by
    rw [show v p = (choice p hp).choose from dite_eq_left hp]
    exact (choice p hp).choose_spec (mem_ball.mpr close)
  obtain ⟨g,form⟩ := interpolate_complex K v
  have aff := affineOnPolytopes_of_faces finit (fun s hs => (form s hs).imp (fun _ e => e.1))
  obtain ⟨f,fixed⟩ := extend_continuous_R3 (space.symm ▸ compact.isClosed) aff.continuousOn
  refine ⟨K,f,finit,space,fun s hs => (form s hs).imp
    (fun A eq => (fixed.mono (K.convexHull_subset_space hs)).trans eq.1), ?_⟩
  intro x hx t ht htX
  obtain ⟨s,hs,hsX⟩ := K.mem_space_iff.mp (space.symm ▸ hx)
  obtain ⟨A,gA,Av⟩ := form s hs
  rw [fixed (space.symm ▸ hx), gA hsX]
  have vertices : MapsTo A (s : Set R3) (t : Set R3) := by
    intro p hp
    rw [Av hp]
    exact (mem_ambientVertexStar T).mp (star (space ▸ K.subset_space hs hp)
      (diam s hs x hsX p (subset_convexHull ℝ _ hp))) t ht htX
  have mapped : A x ∈ convexHull ℝ (A '' (s : Set R3)) := by
    rw [← A.image_convexHull]
    exact mem_image_of_mem A hsX
  exact convexHull_mono vertices.image_subset mapped

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
