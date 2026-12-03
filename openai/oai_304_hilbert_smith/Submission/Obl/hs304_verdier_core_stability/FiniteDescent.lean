import Mathlib

set_option autoImplicit false

namespace Submission.Obl.hs304_verdier_core_stability

open Set

/-- Binary closed-cover descent extends to a finite compact cover when
all nonempty finite intersections satisfy the property. -/
theorem finite_union_descent {X ι : Type*} [TopologicalSpace X] [T2Space X]
    (P : Set X → Prop) (h₀ : P ∅)
    (hunion : ∀ A B : Set X, IsCompact A → IsCompact B →
      P A → P B → P (A ∩ B) → P (A ∪ B)) :
    ∀ (s : Finset ι) (U : ι → Set X),
      (∀ i ∈ s, IsCompact (U i)) →
      (∀ t : Finset ι, t.Nonempty → t ⊆ s → P (⋂ i ∈ t, U i)) →
      P (⋃ i ∈ s, U i) := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
      intro U hU hI
      simpa using h₀
  | @insert i s hi ih =>
      intro U hU hI
      have hUi : IsCompact (U i) := hU i (Finset.mem_insert_self _ _)
      have hUs : IsCompact (⋃ j ∈ s, U j) :=
        s.finite_toSet.isCompact_biUnion (fun j hj => hU j (Finset.mem_insert_of_mem hj))
      have hPi : P (U i) := by
        simpa using hI {i} (Finset.singleton_nonempty i) (by simp)
      have hPs : P (⋃ j ∈ s, U j) := ih U
        (fun j hj => hU j (Finset.mem_insert_of_mem hj))
        (fun t ht hts => hI t ht (fun j hj => Finset.mem_insert_of_mem (hts hj)))
      have hPint : P (U i ∩ (⋃ j ∈ s, U j)) := by
        have h := ih (fun j => U i ∩ U j)
          (fun j hj => hUi.inter_right (hU j (Finset.mem_insert_of_mem hj)).isClosed) ?_
        · simpa only [Set.inter_iUnion] using h
        · intro t ht hts
          have he : (⋂ j ∈ t, U i ∩ U j) = ⋂ j ∈ insert i t, U j := by
            ext x
            simp only [Set.mem_iInter, Finset.mem_insert]
            constructor
            · intro hx j hj
              rcases hj with rfl | hj
              · obtain ⟨a, ha⟩ := ht
                exact (hx a ha).1
              · exact (hx j hj).2
            · intro hx j hj
              exact ⟨hx i (Or.inl rfl), hx j (Or.inr hj)⟩
          rw [he]
          apply hI (insert i t) (Finset.insert_nonempty _ _)
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hts hj)
      convert hunion (U i) (⋃ j ∈ s, U j) hUi hUs hPi hPs hPint using 1
      ext x
      simp

end Submission.Obl.hs304_verdier_core_stability
