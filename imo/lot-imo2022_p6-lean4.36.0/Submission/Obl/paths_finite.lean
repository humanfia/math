import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.paths_finite`

The type of uphill paths of a Nordic square is finite.

An uphill path is a list of cells whose values strictly increase along the list.
Since the values all lie in `{1, …, n²}` and strictly increase, such a list is
determined by the finset of the values it takes: a strictly increasing list is
the increasing enumeration of its underlying finset. Mapping an uphill path to
the finset of cells it visits is therefore injective, and `Finset (Cell n)` is
finite, which gives `Finite (UphillPath ns)`.

The helper `eq_of_pairwise_toFinset_eq` below is the list statement behind the
injectivity: two lists that are pairwise related by a transitive, irreflexive
relation and that have the same underlying finset coincide.

Put helper declarations in `namespace Submission.Obl.paths_finite`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/paths_finite/`
belong to this obligation.
-/

namespace Submission.Obl.paths_finite

open Imo2022P6

/-- Two lists whose elements are pairwise related by a transitive, irreflexive
relation and which have the same underlying finset are equal: a list which is
`Pairwise r` for a transitive irreflexive `r` has no repetitions and its order
is forced by `r`. -/
lemma eq_of_pairwise_toFinset_eq {α : Type*} [DecidableEq α] {r : α → α → Prop}
    (htrans : ∀ a b c : α, r a b → r b c → r a c) (hirr : ∀ a : α, ¬ r a a) :
    ∀ (l₁ l₂ : List α), l₁.Pairwise r → l₂.Pairwise r →
      l₁.toFinset = l₂.toFinset → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ h
    simp only [List.toFinset_nil] at h
    exact ((List.toFinset_eq_empty_iff l₂).mp h.symm).symm
  | cons a t ih =>
    intro l₂ h₁ h₂ h
    cases l₂ with
    | nil =>
      simp only [List.toFinset_nil] at h
      rw [List.toFinset_eq_empty_iff] at h
      exact absurd h (List.cons_ne_nil a t)
    | cons b t' =>
      -- The head `a` of the first list belongs to the second list, and it must be
      -- its head as well: otherwise it would be `r`-greater than the head `b`,
      -- which itself belongs to the first list and is `r`-smaller than `a`.
      have ha_mem : a ∈ b :: t' := by
        have h1 : a ∈ (a :: t).toFinset := by simp
        rw [h] at h1
        simpa using h1
      have hab : a = b := by
        rcases List.mem_cons.mp ha_mem with hEq | ha_t'
        · exact hEq
        · exfalso
          have hba : r b a := List.rel_of_pairwise_cons h₂ ha_t'
          have hne : b ≠ a := by
            intro hEq
            subst hEq
            exact hirr _ hba
          have hb_mem : b ∈ t := by
            have h2 : b ∈ (a :: t).toFinset := by
              have hb' : b ∈ (b :: t').toFinset := by simp
              rwa [← h] at hb'
            rcases List.mem_cons.mp (List.mem_toFinset.mp h2) with hEq | hb
            · exact absurd hEq hne
            · exact hb
          have hab' : r a b := List.rel_of_pairwise_cons h₁ hb_mem
          exact hirr b (htrans b a b hba hab')
      subst hab
      -- Both lists now start with `a`, which occurs in neither tail; remove it.
      have ht : t = t' := by
        have ha_not_t : a ∉ t.toFinset := by
          intro hmem
          exact hirr a (List.rel_of_pairwise_cons h₁ (List.mem_toFinset.mp hmem))
        have ha_not_t' : a ∉ t'.toFinset := by
          intro hmem
          exact hirr a (List.rel_of_pairwise_cons h₂ (List.mem_toFinset.mp hmem))
        have hft : t.toFinset = t'.toFinset := by
          calc t.toFinset = ((a :: t).toFinset).erase a := by
                rw [List.toFinset_cons, Finset.erase_insert ha_not_t]
            _ = ((a :: t').toFinset).erase a := by rw [h]
            _ = t'.toFinset := by rw [List.toFinset_cons, Finset.erase_insert ha_not_t']
        exact ih t' h₁.tail h₂.tail hft
      rw [ht]

end Submission.Obl.paths_finite

theorem Submission.paths_finite : ∀ (n : ℕ+) (ns : Imo2022P6.NordicSquare ↑n), Finite (Imo2022P6.NordicSquare.UphillPath ns) := by
  intro n ns
  -- `ns`-values turn the cells into a transitive, irreflexive relation.
  haveI hT : Trans (fun a b : Imo2022P6.Cell (↑n) => (ns a : ℕ) < (ns b : ℕ))
      (fun a b : Imo2022P6.Cell (↑n) => (ns a : ℕ) < (ns b : ℕ))
      (fun a b : Imo2022P6.Cell (↑n) => (ns a : ℕ) < (ns b : ℕ)) :=
    ⟨fun hab hbc => Nat.lt_trans hab hbc⟩
  -- An uphill path is determined by the finset of its cells.
  refine Finite.of_injective (fun p : ns.UphillPath => p.cells.toFinset) ?_
  intro p q h
  have hcells : p.cells = q.cells := by
    refine Submission.Obl.paths_finite.eq_of_pairwise_toFinset_eq
      (r := fun a b : Imo2022P6.Cell (↑n) => (ns a : ℕ) < (ns b : ℕ))
      (fun a b c hab hbc => Nat.lt_trans hab hbc) (fun a => Nat.lt_irrefl _) p.cells q.cells ?_ ?_ h
    · rw [← List.isChain_iff_pairwise]; exact p.increasing
    · rw [← List.isChain_iff_pairwise]; exact q.increasing
  -- Two uphill paths with the same cells are equal (the other fields are proofs).
  cases p with
  | mk c1 n1 v1 a1 i1 =>
    cases q with
    | mk c2 n2 v2 a2 i2 =>
      simp only at hcells
      subst hcells
      simp
