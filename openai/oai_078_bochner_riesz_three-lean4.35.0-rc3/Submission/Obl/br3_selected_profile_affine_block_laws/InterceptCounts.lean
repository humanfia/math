/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/InterceptCounts.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/InterceptCounts.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 498fcf6cac4ae18827cb8f6d7c6ad88edd726f24.
Source: Submission/Obl/br3_transport_of_cap_bounds/InterceptCounts.lean.
Relocated into o080; original provenance comments retained.
-/

import Mathlib

/-! Finite retained-fiber counts for Section 5 of the supplied paper. -/

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open scoped BigOperators

/-- Double counting witness incidences uses only point cells, independently of
how many exact particles supplied those witnesses. -/
lemma sum_card_witnesses {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Finset α) (B : Finset β) (W : β → Finset α)
    (hW : ∀ b ∈ B, W b ⊆ P) :
    (∑ b ∈ B, (W b).card) = ∑ x ∈ P, (B.filter (fun b => x ∈ W b)).card := by
  classical
  calc
    _ = ∑ b ∈ B, ∑ x ∈ P, if x ∈ W b then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro b hb
      have hfilter : P.filter (fun x => x ∈ W b) = W b := by
        ext x
        simp only [Finset.mem_filter]
        exact ⟨fun hx => hx.2, fun hx => ⟨hW b hb hx, hx⟩⟩
      calc
        (W b).card = (P.filter (fun x => x ∈ W b)).card := (congrArg Finset.card hfilter).symm
        _ = _ := by
          rw [← Finset.sum_filter]
          simp
    _ = ∑ x ∈ P, ∑ b ∈ B, if x ∈ W b then (1 : ℕ) else 0 := Finset.sum_comm
    _ = _ := by simp

lemma bounded_overlap_witness_count {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Finset α) (B : Finset β) (W : β → Finset α) {m C : ℝ}
    (hW : ∀ b ∈ B, W b ⊆ P) (hrich : ∀ b ∈ B, m ≤ ((W b).card : ℝ))
    (hoverlap : ∀ x ∈ P, ((B.filter (fun b => x ∈ W b)).card : ℝ) ≤ C) :
    m * (B.card : ℝ) ≤ C * (P.card : ℝ) := by
  have hcount : (∑ b ∈ B, ((W b).card : ℝ)) =
      ∑ x ∈ P, ((B.filter (fun b => x ∈ W b)).card : ℝ) := by
    exact_mod_cast sum_card_witnesses P B W hW
  calc
    _ = ∑ b ∈ B, m := by simp [mul_comm]
    _ ≤ ∑ b ∈ B, ((W b).card : ℝ) := Finset.sum_le_sum hrich
    _ = _ := hcount
    _ ≤ ∑ x ∈ P, C := Finset.sum_le_sum hoverlap
    _ = _ := by simp [mul_comm]

/-- The integer bins within a fixed coordinate radius of one bin. -/
def integerGridNeighbors {d : ℕ} (q : Fin d → ℤ) (N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun k => Finset.Icc (q k - (N : ℤ)) (q k + (N : ℤ))

lemma card_integerGridNeighbors {d : ℕ} (q : Fin d → ℤ) (N : ℕ) :
    (integerGridNeighbors q N).card = (2 * N + 1) ^ d := by
  rw [integerGridNeighbors, Fintype.card_piFinset]
  have hcard : ∀ k : Fin d,
      (Finset.Icc (q k - (N : ℤ)) (q k + (N : ℤ))).card = 2 * N + 1 := by
    intro k
    rw [Int.card_Icc]
    have heq : q k + (N : ℤ) + 1 - (q k - N) = ((2 * N + 1 : ℕ) : ℤ) := by omega
    rw [heq, Int.toNat_natCast]
  simp_rw [hcard]
  simp

lemma mem_integerGridNeighbors_of_abs_le {d : ℕ} {b q : Fin d → ℤ} {N : ℕ}
    (h : ∀ k, |b k - q k| ≤ (N : ℤ)) : b ∈ integerGridNeighbors q N := by
  apply Fintype.mem_piFinset.mpr
  intro k
  obtain ⟨h1, h2⟩ := abs_le.mp (h k)
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- Rich witnesses with intercepts in bounded enlargements give the exact
retained-intercept support estimate. -/
lemma retained_intercept_witness_count {α : Type*} [DecidableEq α] {d : ℕ}
    (P : Finset α) (B : Finset (Fin d → ℤ)) (W : (Fin d → ℤ) → Finset α)
    (intercept : α → Fin d → ℤ) (N : ℕ) {m : ℝ}
    (hW : ∀ b ∈ B, W b ⊆ P) (hrich : ∀ b ∈ B, m ≤ ((W b).card : ℝ))
    (hclose : ∀ b ∈ B, ∀ x ∈ W b, ∀ k, |b k - intercept x k| ≤ (N : ℤ)) :
    m * (B.card : ℝ) ≤ (((2 * N + 1) ^ d : ℕ) : ℝ) * (P.card : ℝ) := by
  apply bounded_overlap_witness_count P B W hW hrich
  intro x hx
  have hsub : B.filter (fun b => x ∈ W b) ⊆ integerGridNeighbors (intercept x) N := by
    intro b hb
    obtain ⟨hbB, hxW⟩ := Finset.mem_filter.mp hb
    exact mem_integerGridNeighbors_of_abs_le (hclose b hbB x hxW)
  have hh := Finset.card_le_card hsub
  rw [card_integerGridNeighbors] at hh
  exact_mod_cast hh

/-- Distinct retained time children can supply the rich witnesses. No entropy
or cardinality bound for their exact particle labels is required. -/
lemma retained_time_children_intercept_count {α τ : Type*} [DecidableEq α] {d : ℕ}
    (P : Finset α) (B : Finset (Fin d → ℤ))
    (children : (Fin d → ℤ) → Finset τ) (point : (Fin d → ℤ) → τ → α)
    (intercept : α → Fin d → ℤ) (N : ℕ) {m : ℝ}
    (hrich : ∀ b ∈ B, m ≤ ((children b).card : ℝ))
    (hinj : ∀ b ∈ B, Set.InjOn (point b) (children b))
    (hpoint : ∀ b ∈ B, ∀ k ∈ children b, point b k ∈ P)
    (hclose : ∀ b ∈ B, ∀ k ∈ children b, ∀ l,
      |b l - intercept (point b k) l| ≤ (N : ℤ)) :
    m * (B.card : ℝ) ≤ (((2 * N + 1) ^ d : ℕ) : ℝ) * (P.card : ℝ) := by
  classical
  apply retained_intercept_witness_count P B
    (fun b => (children b).image (point b)) intercept N
  · intro b hb x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact hpoint b hb k hk
  · intro b hb
    rw [Finset.card_image_of_injOn (hinj b hb)]
    exact hrich b hb
  · intro b hb x hx l
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact hclose b hb k hk l

end Submission.Obl.br3_selected_profile_affine_block_laws
