-- Adapted from this LOT tree, o053/x0123 at 01c702b, Submission/Obl/Piccirillo__finitePLOfOrientedLinkPair/Assembly.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.MarkedCarrier
import Submission.Lib.PolyhedralPairs

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening

open Geometry Set Function LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs Submission.Lib.OrientedPolygonMoves
open scoped Topology Function

/-- Restrict a finite family of disjoint neighborhoods to the interior of the ambient ball. -/
theorem separating_component_neighborhoods {L : Set PLKnot} (hL : IsLink L)
    {D : Set R3} (hLD : carrier L ⊆ interior D) :
    ∃ U : L → Set R3, (∀ P, IsOpen (U P) ∧ P.val.image ⊆ U P ∧ U P ⊆ interior D) ∧
      Pairwise (Disjoint on U) := by
  have : Finite L := hL.1.to_subtype
  have hd : Pairwise (Disjoint on fun P : L => 𝓝ˢ P.val.image) := by
    intro P Q hPQ
    exact disjoint_nhdsSet_nhdsSet (isCompact_polygon _).isClosed (isCompact_polygon _).isClosed
      (hL.2.2 P.property Q.property (fun H => hPQ (Subtype.ext H)))
  obtain ⟨V, hV, hdis⟩ := hd.exists_mem_filter_basis_of_disjoint
    (fun P : L => hasBasis_nhdsSet P.val.image)
  refine ⟨fun P => V P ∩ interior D, fun P => ⟨(hV P).1.inter isOpen_interior,
    subset_inter (hV P).2 ((subset_iUnion₂_of_subset P.val P.property Subset.rfl).trans hLD),
    inter_subset_right⟩, ?_⟩
  exact fun i j hij => (hdis hij).mono inter_subset_left inter_subset_left

/-- Assemble simultaneous local replacements using their disjoint supports. All the maps
are global homeomorphisms, so composition supplies the inverse without any pasting at frontiers. -/
theorem patch_homeomorphs {X I : Type*} [TopologicalSpace X] [Finite I] (h : X ≃ₜ X)
    (U : I → Set X) (hd : Pairwise (Disjoint on U)) (g : I → X ≃ₜ X)
    (hout : ∀ i, EqOn (g i) h (U i)ᶜ) :
    ∃ k : X ≃ₜ X, (∀ i, EqOn k (g i) (U i)) ∧ EqOn k h (⋃ i, U i)ᶜ := by
  classical
  let := Fintype.ofFinite I
  have aux (T : Finset I) : ∃ k : X ≃ₜ X, (∀ i ∈ T, EqOn k (g i) (U i)) ∧
      EqOn k h (⋃ i ∈ T, U i)ᶜ := by
    induction T using Finset.induction_on with
    | empty => exact ⟨h, by simp, fun _ _ => rfl⟩
    | @insert j T hj ih =>
      obtain ⟨k, hin, hoff⟩ := ih
      let u := (g j).trans h.symm
      have hu {x : X} (hx : x ∉ U j) : u x = x := h.symm_apply_eq.mpr (hout j hx)
      have hnot {x : X} (hx : x ∈ U j) : x ∉ ⋃ i ∈ T, U i := by
        rintro hx'
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx'
        exact disjoint_left.mp (hd (i := i) (j := j) (fun H => hj (H ▸ hi))) hxi hx
      refine ⟨u.trans k, ?_, ?_⟩
      · intro i hi x hx
        rcases Finset.mem_insert.mp hi with rfl | hi
        · have huj : u x ∈ U i := by
            by_contra hy
            exact hy ((u.injective (hu hy)).symm ▸ hx)
          change k (u x) = g i x
          rw [hoff (hnot huj)]
          exact h.apply_symm_apply _
        · change k (u x) = g i x
          rw [hu (disjoint_left.mp (hd (i := i) (j := j) (fun H => hj (H ▸ hi))) hx)]
          exact hin i hi hx
      · intro x hx
        have hm (i : I) (hi : i ∈ insert j T) : x ∉ U i :=
          fun H => hx (mem_iUnion₂.mpr ⟨i, hi, H⟩)
        change k (u x) = h x
        rw [hu (hm _ (Finset.mem_insert_self ..))]
        apply hoff
        rintro H
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp H
        exact hm i (Finset.mem_insert_of_mem hi) hxi
  simpa using aux Finset.univ

private def unionMesh {I : Type*} (T : I → SimplicialComplex ℝ R3)
    (hd : Pairwise (Disjoint on fun i => (T i).space)) : SimplicialComplex ℝ R3 where
  faces := ⋃ i, (T i).faces
  isRelLowerSet_faces := IsRelLowerSet.iUnion fun i => (T i).isRelLowerSet_faces
  indep := fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact (T i).indep hi
  inter_subset_convexHull := by
    rintro s t hs ht x ⟨hx, hy⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hs
    obtain ⟨j, hj⟩ := mem_iUnion.mp ht
    rcases eq_or_ne i j with rfl | hn
    · exact (T i).inter_subset_convexHull hi hj ⟨hx, hy⟩
    · exact (disjoint_left.mp (hd hn) (SimplicialComplex.convexHull_subset_space hi hx)
        (SimplicialComplex.convexHull_subset_space hj hy)).elim

/-- Disjoint finite meshes on the components together give a finite mesh on the link. -/
theorem plNear_iUnion {I : Type*} [Finite I] {D : Set R3} {k : D ≃ₜ D}
    (A : I → Set R3) (T : I → SimplicialComplex ℝ R3)
    (hd : Pairwise (Disjoint on fun i => (T i).space))
    (hfin : ∀ i, (T i).faces.Finite) (hc : ∀ i, A i ⊆ interior (T i).space)
    (hD : ∀ i, (T i).space ⊆ interior D)
    (ha : ∀ i, ∀ s ∈ (T i).faces, ∃ f : R3 →ᵃ[ℝ] R3,
      ∀ x : D, x.val ∈ convexHull ℝ (s : Set R3) → (k x).val = f x.val) :
    PLNear k (⋃ i, A i) := by
  let V := unionMesh T hd
  have hV : V.space = ⋃ i, (T i).space := by
    ext x
    simp only [SimplicialComplex.mem_space_iff, V, unionMesh, mem_iUnion]
    aesop
  refine ⟨V, finite_iUnion hfin, ?_, ?_, ?_⟩
  · rw [hV]
    exact iUnion_subset fun i => (hc i).trans (interior_mono (subset_iUnion (fun j => (T j).space) i))
  · rw [hV]
    exact iUnion_subset hD
  · intro s hs
    obtain ⟨i, hi⟩ := mem_iUnion.mp hs
    exact ha i s hi

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening
