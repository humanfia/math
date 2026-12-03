import Mathlib

set_option linter.unusedVariables false

namespace Submission.Obl.br3_abc_uniform_bad_relations

open Finset

variable {α : Type*} [DecidableEq α]

/-- Repeated extraction leaves a small remainder and produces disjoint large pieces. -/
theorem exists_disjoint_extraction
    (A : Finset α) (P : Finset α → Prop) {r t : ℝ}
    (hr : 0 < r) (ht : 0 < t)
    (hex : ∀ U ⊆ A, t ≤ (U.card : ℝ) →
      ∃ X : Finset α, X ⊆ U ∧ X.Nonempty ∧ P X ∧ r * U.card ≤ (X.card : ℝ)) :
    ∃ Q : Finset (Finset α),
      (∀ X ∈ Q, X ⊆ A ∧ X.Nonempty ∧ P X ∧ r * t ≤ (X.card : ℝ)) ∧
      (↑Q : Set (Finset α)).PairwiseDisjoint id ∧ ((A \ Q.biUnion id).card : ℝ) < t := by
  classical
  have aux : ∀ (m : ℕ) (U : Finset α), U.card = m → U ⊆ A →
      ∃ Q : Finset (Finset α),
        (∀ X ∈ Q, X ⊆ U ∧ X.Nonempty ∧ P X ∧ r * t ≤ (X.card : ℝ)) ∧
        (↑Q : Set (Finset α)).PairwiseDisjoint id ∧ ((U \ Q.biUnion id).card : ℝ) < t := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro U hU hUA
      by_cases htU : t ≤ (U.card : ℝ)
      · obtain ⟨X, hXU, hXne, hXP, hXsize⟩ := hex U hUA htU
        have hlt : (U \ X).card < m := by
          rw [← hU]
          have hsum := Finset.card_sdiff_add_card_eq_card hXU
          have hpos := Finset.card_pos.mpr hXne
          omega
        obtain ⟨Q, hQ, hQdisj, hQrem⟩ :=
          ih (U \ X).card hlt (U \ X) rfl (Finset.sdiff_subset.trans hUA)
        have hXQ : ∀ Y ∈ Q, Disjoint X Y := by
          intro Y hY
          exact Finset.disjoint_left.mpr fun a haX haY =>
            (Finset.mem_sdiff.mp ((hQ Y hY).1 haY)).2 haX
        refine ⟨insert X Q, ?_, ?_, ?_⟩
        · intro Y hY
          rcases Finset.mem_insert.mp hY with rfl | hY
          · exact ⟨hXU, hXne, hXP,
              (mul_le_mul_of_nonneg_left htU hr.le).trans hXsize⟩
          · exact ⟨(hQ Y hY).1.trans Finset.sdiff_subset, (hQ Y hY).2⟩
        · simpa only [Finset.coe_insert] using
            hQdisj.insert (fun Y hY _ => hXQ Y hY)
        · have heq : U \ (insert X Q).biUnion id = (U \ X) \ Q.biUnion id := by
            ext a
            simp only [Finset.biUnion_insert, id_eq, Finset.mem_sdiff,
              Finset.mem_union, not_or]
            tauto
          simpa only [heq] using hQrem
      · exact ⟨∅, by simp, by simp, by simpa using lt_of_not_ge htU⟩
  exact aux A.card A rfl Finset.Subset.rfl

/-- A disjoint family of pieces of minimum size has bounded cardinality. -/
theorem extraction_card_bound
    (A : Finset α) (Q : Finset (Finset α)) {s : ℝ}
    (hQ : ∀ X ∈ Q, X ⊆ A ∧ s ≤ (X.card : ℝ))
    (hdisj : (↑Q : Set (Finset α)).PairwiseDisjoint id) : (Q.card : ℝ) * s ≤ (A.card : ℝ) := by
  classical
  calc
    (Q.card : ℝ) * s = ∑ X ∈ Q, s := by simp
    _ ≤ ∑ X ∈ Q, (X.card : ℝ) := Finset.sum_le_sum fun X hX => (hQ X hX).2
    _ = ((Q.biUnion id).card : ℝ) := by
      rw [Finset.card_biUnion hdisj]
      simp
    _ ≤ (A.card : ℝ) := by
      exact_mod_cast Finset.card_le_card
        (Finset.biUnion_subset.mpr fun X hX => (hQ X hX).1)

/-- A relative extraction principle yields a bounded nonempty menu of large pieces. -/
theorem exists_extraction_menu
    (A : Finset α) (P : Finset α → Prop) (hA : A.Nonempty)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (hε1 : ε < 1)
    (hex : ∀ U ⊆ A, U.Nonempty →
      ∃ X : Finset α, X ⊆ U ∧ X.Nonempty ∧ P X ∧ r * U.card ≤ (X.card : ℝ)) :
    ∃ Q : Finset (Finset α), Q.Nonempty ∧
      (∀ X ∈ Q, X ⊆ A ∧ X.Nonempty ∧ P X ∧ (r * ε) * A.card ≤ (X.card : ℝ)) ∧
      (↑Q : Set (Finset α)).PairwiseDisjoint id ∧
      ((A \ Q.biUnion id).card : ℝ) ≤ ε * A.card ∧
      (Q.card : ℝ) * (r * ε) ≤ 1 := by
  classical
  have hApos : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  have ht : 0 < ε * A.card := mul_pos hε hApos
  obtain ⟨Q, hQ, hdisj, hrem⟩ := exists_disjoint_extraction A P hr ht
    (fun U hUA hU => hex U hUA
      (Finset.card_pos.mp (by exact_mod_cast ht.trans_le hU)))
  have hQne : Q.Nonempty := by
    by_contra h
    have hQempty := Finset.not_nonempty_iff_eq_empty.mp h
    have hbad : (A.card : ℝ) < ε * A.card := by simpa [hQempty] using hrem
    nlinarith
  have hQ' : ∀ X ∈ Q, X ⊆ A ∧ X.Nonempty ∧ P X ∧
      (r * ε) * A.card ≤ (X.card : ℝ) := by
    intro X hX
    simpa only [mul_assoc] using hQ X hX
  have hbound := extraction_card_bound A Q
    (fun X hX => ⟨(hQ' X hX).1, (hQ' X hX).2.2.2⟩) hdisj
  refine ⟨Q, hQne, hQ', hdisj, hrem.le, ?_⟩
  apply (mul_le_mul_iff_of_pos_right hApos).mp
  simpa only [one_mul, mul_assoc] using hbound

end Submission.Obl.br3_abc_uniform_bad_relations
