import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.FirstLanding

open Set Filter Topology Metric

namespace Submission.Obl.repelling_equator_orbit_meets_basin

/-- Separation from a connected basin excludes its closure as well, away from
the separating point. -/
lemma disjoint_closure_of_separation {X : Type*} [TopologicalSpace X] {K V C : Set X} {q z : X}
    (hV : IsConnected V) (hVK : V ⊆ K) (hzV : z ∉ V)
    (hC : IsPreconnected C) (hCK : C ⊆ K) (hzC : z ∉ C) (hqC : q ∈ C)
    (hsep : ∀ A : Set X, A ⊆ K → IsPreconnected A → q ∈ A →
      (∃ w ∈ A, w ∈ V) → z ∈ A) : Disjoint C (closure V) := by
  rw [disjoint_left]
  intro x hxC hxV
  have hT := preconnected_insert_closure hV.isPreconnected hxV
  have hA : IsPreconnected (C ∪ insert x V) := hC.union x hxC (mem_insert _ _) hT
  obtain ⟨v, hv⟩ := hV.nonempty
  have hz := hsep (C ∪ insert x V) (union_subset hCK (insert_subset (hCK hxC) hVK))
    hA (Or.inl hqC) ⟨v, Or.inr (Or.inr hv), hv⟩
  rcases hz with hz | hz | hz
  · exact hzC hz
  · exact hzC (hz ▸ hxC)
  · exact hzV hz

/-- A nonlanding segment with a bypass to the separated side stays outside the
closed basin. -/
lemma access_segment_avoids_basin_closure {X : Type*} [TopologicalSpace X]
    {K V D : Set X} {γ : ℝ → X} {a b : ℝ} {q z : X}
    (hV : IsConnected V) (hVK : V ⊆ K) (hzV : z ∉ V)
    (hγ : ContinuousOn γ (uIcc a b)) (hγK : ∀ s ∈ uIcc a b, γ s ∈ K)
    (ha : γ a = z) (hne : ∀ s ∈ uIcc a b, s ≠ a → γ s ≠ z)
    (hD : IsPreconnected D) (hDK : D ⊆ K) (hzD : z ∉ D) (hbD : γ b ∈ D) (hqD : q ∈ D)
    (hsep : ∀ A : Set X, A ⊆ K → IsPreconnected A → q ∈ A →
      (∃ w ∈ A, w ∈ V) → z ∈ A) :
    ∀ s ∈ uIcc a b, s ≠ a → γ s ∉ closure V := by
  intro s hs hsa
  have hab : a ≠ b := by
    intro he
    apply hzD
    rw [← ha, he]
    exact hbD
  have hsub : uIcc s b ⊆ uIcc a b := uIcc_subset_uIcc hs (right_mem_uIcc)
  have hskip : ∀ t ∈ uIcc s b, t ≠ a := by
    intro t ht
    rcases le_total a b with hab' | hba'
    · rw [uIcc_of_le hab'] at hs
      rw [uIcc_of_le hs.2] at ht
      exact ne_of_gt ((lt_of_le_of_ne hs.1 hsa.symm).trans_le ht.1)
    · rw [uIcc_of_ge hba'] at hs
      rw [uIcc_of_ge hs.1] at ht
      exact ne_of_lt (ht.2.trans_lt (lt_of_le_of_ne hs.2 hsa))
  let C := D ∪ γ '' uIcc s b
  have hC : IsPreconnected C := hD.union (γ b) hbD
    (mem_image_of_mem γ right_mem_uIcc)
    (isPreconnected_uIcc.image γ (hγ.mono hsub))
  have hCK : C ⊆ K := union_subset hDK (by
    rintro _ ⟨t, ht, rfl⟩
    exact hγK t (hsub ht))
  have hzC : z ∉ C := by
    rintro (hz | ⟨t, ht, heq⟩)
    · exact hzD hz
    · exact hne t (hsub ht) (hskip t ht) heq
  exact disjoint_left.mp (disjoint_closure_of_separation hV hVK hzV hC hCK hzC (Or.inl hqD) hsep)
    (Or.inr (mem_image_of_mem γ left_mem_uIcc))

end Submission.Obl.repelling_equator_orbit_meets_basin
