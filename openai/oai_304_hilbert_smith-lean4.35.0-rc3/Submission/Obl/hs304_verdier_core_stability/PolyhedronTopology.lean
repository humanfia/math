import Submission.Obl.hs304_verdier_core_stability.SimplexBalls
import Submission.Obl.hs304_verdier_core_stability.FiniteDescent

set_option autoImplicit false

namespace Submission.Obl.hs304_verdier_core_stability

open Set
open Submission.Lib.HS304SheafWitt

noncomputable section

/-- The closed simplex of a face as a subset of its whole polyhedron. -/
def faceSubset {N : ℕ} (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (s : Finset (Fin N → ℝ)) : Set ↥K.space :=
  Subtype.val ⁻¹' convexHull ℝ (s : Set (Fin N → ℝ))

theorem faceSubset_empty {N : ℕ} (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)) :
    faceSubset K ∅ = ∅ := by simp [faceSubset]

theorem faceSubset_inter {N : ℕ} (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (s t : Finset (Fin N → ℝ)) (hs : s ∈ K.faces) (ht : t ∈ K.faces) :
    faceSubset K s ∩ faceSubset K t = faceSubset K (s ∩ t) := by
  dsimp only [faceSubset]
  rw [← Set.preimage_inter, K.convexHull_inter_convexHull hs ht]
  rw [Finset.coe_inter]

def faceSubsetHomeomorph {N : ℕ} (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (s : Finset (Fin N → ℝ)) (hs : s ∈ K.faces) :
    faceSubset K s ≃ₜ convexHull ℝ (s : Set (Fin N → ℝ)) where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, K.convexHull_subset_space hs x.2⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem faceSubset_isCompact {N : ℕ} (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (s : Finset (Fin N → ℝ)) (hs : s ∈ K.faces) : IsCompact (faceSubset K s) := by
  haveI : CompactSpace (convexHull ℝ (s : Set (Fin N → ℝ))) :=
    isCompact_iff_compactSpace.mp (s.finite_toSet.isCompact_convexHull ℝ)
  exact isCompact_iff_compactSpace.mpr (faceSubsetHomeomorph K s hs).symm.compactSpace

/-- A nonempty finite intersection of closed simplices is empty or is itself a face. -/
theorem finite_face_intersection {N : ℕ}
    (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)) :
    ∀ t : Finset (Finset (Fin N → ℝ)),
      (∀ s ∈ t, s ∈ K.faces) → t.Nonempty →
      (⋂ s ∈ t, faceSubset K s) = ∅ ∨
      ∃ s ∈ K.faces, (⋂ a ∈ t, faceSubset K a) = faceSubset K s := by
  classical
  intro t
  induction t using Finset.induction_on with
  | empty => intro ht hne; exact (Finset.not_nonempty_empty hne).elim
  | @insert a t ha ih =>
      intro ht hne
      have haK : a ∈ K.faces := ht a (Finset.mem_insert_self _ _)
      by_cases hne' : t.Nonempty
      · have he : (⋂ s ∈ insert a t, faceSubset K s) =
            faceSubset K a ∩ (⋂ s ∈ t, faceSubset K s) := by ext x; simp
        rw [he]
        rcases ih (fun s hs => ht s (Finset.mem_insert_of_mem hs)) hne' with
          hzero | ⟨s, hs, he'⟩
        · exact Or.inl (by rw [hzero, Set.inter_empty])
        · rw [he', faceSubset_inter K a s haK hs]
          by_cases has : (a ∩ s).Nonempty
          · exact Or.inr ⟨a ∩ s, K.down_closed haK Finset.inter_subset_left has, rfl⟩
          · exact Or.inl (by rw [Finset.not_nonempty_iff_eq_empty.mp has, faceSubset_empty])
      · have htzero : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne'
        subst htzero
        exact Or.inr ⟨a, haK, by ext x; simp⟩

/-- Compact binary-cover descent and closed-ball base cases suffice for any
finite geometric polyhedron. This is purely topological. -/
theorem polyhedron_ball_induction {N : ℕ}
    (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (hK : K.faces.Finite)
    (P : Set ↥K.space → Prop) (h₀ : P ∅)
    (hunion : ∀ A B : Set ↥K.space, IsCompact A → IsCompact B →
      P A → P B → P (A ∩ B) → P (A ∪ B))
    (hball : ∀ A : Set ↥K.space, IsCompact A →
      (∃ n : ℕ, Nonempty (A ≃ₜ (TestSpace.closedBall n).top)) → P A) :
    P Set.univ := by
  classical
  have hface : ∀ s ∈ K.faces, P (faceSubset K s) := by
    intro s hs
    apply hball _ (faceSubset_isCompact K s hs)
    obtain ⟨n, ⟨e⟩⟩ := simplex_exists_closedBall K s hs
    exact ⟨n, ⟨(faceSubsetHomeomorph K s hs).trans e⟩⟩
  have h := finite_union_descent P h₀ hunion hK.toFinset (faceSubset K)
    (fun s hs => faceSubset_isCompact K s (hK.mem_toFinset.mp hs)) ?_
  · have hcover : (⋃ s ∈ hK.toFinset, faceSubset K s) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨s, hs, hx⟩ := K.mem_space_iff.mp x.property
      exact ⟨s, hK.mem_toFinset.mpr hs, hx⟩
    rwa [hcover] at h
  · intro t ht hts
    rcases finite_face_intersection K t
      (fun s hs => hK.mem_toFinset.mp (hts hs)) ht with hzero | ⟨s, hs, he⟩
    · rwa [hzero]
    · rw [he]
      exact hface s hs

end

end Submission.Obl.hs304_verdier_core_stability
