import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false

/-!
# `Submission.ub.coverage`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.ub__coverage`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/ub__coverage/`
belong to this obligation.
-/

namespace Submission.Obl.ub__coverage

open Finset

variable {B : Finset (Imo2025P6.Point 2025)}

/-- The set of board cells lying in the rectangle of a tile. -/
def cellSet (m : Imo2025P6.Matilda 2025 B) : Finset (Imo2025P6.Point 2025) :=
  (Finset.Icc (⟨m.x_min, lt_of_le_of_lt m.h_x_le m.h_x_bound⟩ : Fin 2025)
      ⟨m.x_max, m.h_x_bound⟩) ×ˢ
    (Finset.Icc (⟨m.y_min, lt_of_le_of_lt m.h_y_le m.h_y_bound⟩ : Fin 2025)
      ⟨m.y_max, m.h_y_bound⟩)

lemma mem_cellSet (m : Imo2025P6.Matilda 2025 B) (p : Imo2025P6.Point 2025) :
    p ∈ cellSet m ↔ m.mem p := by
  simp only [cellSet, Finset.mem_product, Finset.mem_Icc, Fin.le_def,
    Imo2025P6.Matilda.mem, Imo2025P6.px, Imo2025P6.py, and_assoc]

lemma card_cellSet (m : Imo2025P6.Matilda 2025 B) :
    (cellSet m).card = (m.x_max - m.x_min + 1) * (m.y_max - m.y_min + 1) := by
  simp only [cellSet, Finset.card_product, Fin.card_Icc]
  have hx : m.x_max + 1 - m.x_min = m.x_max - m.x_min + 1 := by
    have := m.h_x_le
    omega
  have hy : m.y_max + 1 - m.y_min = m.y_max - m.y_min + 1 := by
    have := m.h_y_le
    omega
  rw [hx, hy]

end Submission.Obl.ub__coverage

theorem Submission.ub.coverage : ∀ (B : Finset (Imo2025P6.Point 2025)) (P : Finset (Imo2025P6.Matilda 2025 B)), B.card = 2025 → (∀ m ∈ P, ∀ p : Imo2025P6.Point 2025, m.mem p → p ∉ B) → (∀ m1 ∈ P, ∀ m2 ∈ P, m1 ≠ m2 → ∀ p : Imo2025P6.Point 2025, m1.mem p → m2.mem p → False) → (∑ m ∈ P, (m.x_max - m.x_min + 1) * (m.y_max - m.y_min + 1)) = 2025 * 2024 → ∀ p : Imo2025P6.Point 2025, p ∉ B → ∃! m ∈ P, m.mem p := by
  intro B P hB havoid hdisj harea p hpB
  have hpd : (↑P : Set (Imo2025P6.Matilda 2025 B)).PairwiseDisjoint
      (Submission.Obl.ub__coverage.cellSet (B := B)) := by
    intro m1 hm1 m2 hm2 hne
    change Disjoint (Submission.Obl.ub__coverage.cellSet (B := B) m1)
      (Submission.Obl.ub__coverage.cellSet (B := B) m2)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hdisj m1 hm1 m2 hm2 hne x
      ((Submission.Obl.ub__coverage.mem_cellSet m1 x).mp hx1)
      ((Submission.Obl.ub__coverage.mem_cellSet m2 x).mp hx2)
  have hcardU : (P.biUnion (Submission.Obl.ub__coverage.cellSet (B := B))).card
      = ∑ m ∈ P, (Submission.Obl.ub__coverage.cellSet (B := B) m).card :=
    Finset.card_biUnion hpd
  have hsum : ∑ m ∈ P, (Submission.Obl.ub__coverage.cellSet (B := B) m).card = 2025 * 2024 := by
    rw [Finset.sum_congr rfl (fun m _ => Submission.Obl.ub__coverage.card_cellSet m)]
    exact harea
  have hcomp : (Finset.univ \ B).card = 2025 * 2024 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, hB]
    simp [Imo2025P6.Point]
  have hsub : P.biUnion (Submission.Obl.ub__coverage.cellSet (B := B)) ⊆ Finset.univ \ B := by
    rw [Finset.biUnion_subset]
    intro m hmP x hx
    have hxB : x ∉ B := havoid m hmP x ((Submission.Obl.ub__coverage.mem_cellSet m x).mp hx)
    simp [hxB]
  have hUeq : P.biUnion (Submission.Obl.ub__coverage.cellSet (B := B)) = Finset.univ \ B := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [hcardU, hsum, hcomp]
  have hpU : p ∈ P.biUnion (Submission.Obl.ub__coverage.cellSet (B := B)) := by
    rw [hUeq]
    simp [hpB]
  obtain ⟨m, hmP, hmp⟩ := Finset.mem_biUnion.mp hpU
  refine ⟨m, ⟨hmP, (Submission.Obl.ub__coverage.mem_cellSet m p).mp hmp⟩, ?_⟩
  intro m2 hm2
  by_contra hne
  exact hdisj m2 hm2.1 m hmP hne p hm2.2
    ((Submission.Obl.ub__coverage.mem_cellSet m p).mp hmp)
