import Mathlib

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_sphere_duality

open Set

/-- A closed-cover operation propagates a property from an
intersection-stable family to every finite union of its members. -/
lemma finite_union_of_intersection_closed {X α : Type*} [TopologicalSpace X]
    (P : Set X → Prop) (C : Set (Set X))
    (hclosed : ∀ A ∈ C, IsClosed A)
    (hinter : ∀ A ∈ C, ∀ B ∈ C, A ∩ B ∈ C)
    (hbase : ∀ A ∈ C, P A) (hzero : P ∅)
    (hunion : ∀ A B, IsClosed A → IsClosed B → P A → P B → P (A ∩ B) → P (A ∪ B))
    (s : Finset α) (A : α → Set X) (hA : ∀ i ∈ s, A i ∈ C) :
    P (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty => simpa using hzero
  | @insert i s hi ih =>
      have hAi := hA i (Finset.mem_insert_self _ _)
      have hs : ∀ j ∈ s, A j ∈ C := fun j hj => hA j (Finset.mem_insert_of_mem hj)
      have hAB : P (A i ∩ ⋃ j ∈ s, A j) := by
        simpa only [Set.inter_iUnion] using
          ih (fun j => A i ∩ A j) (fun j hj => hinter _ hAi _ (hs j hj))
      have hu := hunion (A i) (⋃ j ∈ s, A j) (hclosed _ hAi)
        (isClosed_biUnion_finset (fun j hj => hclosed _ (hs j hj)))
        (hbase _ hAi) (ih A hs) hAB
      simpa using hu

/-- The closed support of one face inside the original literal source. -/
def faceSupport {N : ℕ}
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (s : Finset (Fin N → ℝ)) : Set ↥K.space :=
  Subtype.val ⁻¹' convexHull ℝ (s : Set (Fin N → ℝ))

lemma faceSupport_closed {N : ℕ}
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (s : Finset (Fin N → ℝ)) : IsClosed (faceSupport K s) :=
  (s.finite_toSet.isCompact_convexHull ℝ).isClosed.preimage continuous_subtype_val

lemma faceSupport_inter {N : ℕ}
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    {s t : Finset (Fin N → ℝ)} (hs : s ∈ K.faces) (ht : t ∈ K.faces) :
    faceSupport K s ∩ faceSupport K t = faceSupport K (s ∩ t) := by
  change Subtype.val ⁻¹' convexHull ℝ (s : Set (Fin N → ℝ)) ∩
    Subtype.val ⁻¹' convexHull ℝ (t : Set (Fin N → ℝ)) = _
  rw [← Set.preimage_inter, K.convexHull_inter_convexHull hs ht]
  simp only [faceSupport, Finset.coe_inter]

lemma faceSupport_empty {N : ℕ}
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ)) :
    faceSupport K ∅ = ∅ := by
  simp [faceSupport]

/-- Closed-cover descent on the faces of a finite complex. No subdivision
or change of its literal source is involved. -/
theorem property_of_finite_faces {N : ℕ}
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (hK : K.faces.Finite)
    (P : Set ↥K.space → Prop) (hzero : P ∅)
    (hface : ∀ s ∈ K.faces, P (faceSupport K s))
    (hunion : ∀ A B, IsClosed A → IsClosed B → P A → P B → P (A ∩ B) → P (A ∪ B)) :
    P Set.univ := by
  classical
  let C : Set (Set ↥K.space) :=
    {A | A = ∅ ∨ ∃ s ∈ K.faces, A = faceSupport K s}
  have hc : ∀ A ∈ C, IsClosed A := by
    rintro A (rfl | ⟨s, hs, rfl⟩)
    · exact isClosed_empty
    · exact faceSupport_closed K s
  have hi : ∀ A ∈ C, ∀ B ∈ C, A ∩ B ∈ C := by
    rintro A (rfl | ⟨s, hs, rfl⟩) B (rfl | ⟨t, ht, rfl⟩)
    · exact Or.inl (Set.empty_inter _)
    · exact Or.inl (Set.empty_inter _)
    · exact Or.inl (Set.inter_empty _)
    · rw [faceSupport_inter K hs ht]
      by_cases hst : (s ∩ t).Nonempty
      · exact Or.inr ⟨s ∩ t, K.down_closed hs Finset.inter_subset_left hst, rfl⟩
      · exact Or.inl (by rw [Finset.not_nonempty_iff_eq_empty.mp hst, faceSupport_empty])
  have hb : ∀ A ∈ C, P A := by
    rintro A (rfl | ⟨s, hs, rfl⟩)
    · exact hzero
    · exact hface s hs
  have hcover : (⋃ s ∈ hK.toFinset, faceSupport K s) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Set.Finite.mem_toFinset]
    obtain ⟨s, hs, hx⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp x.property
    exact ⟨s, hs, hx⟩
  rw [← hcover]
  exact finite_union_of_intersection_closed P C hc hi hb hzero hunion hK.toFinset
    (faceSupport K) (fun s hs => Or.inr ⟨s, hK.mem_toFinset.mp hs, rfl⟩)

end Submission.Obl.hs304_semialgebraic_sphere_duality
