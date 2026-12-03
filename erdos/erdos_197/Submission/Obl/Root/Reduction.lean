import Mathlib
import ChallengeDeps
import Submission.Lib.RankedDilation

namespace Submission.Obl.Root

open Set

private theorem hasMonotoneAP_of_midpoint {f : ℕ → ℕ} {i j k : ℕ}
    (hij : i < j) (hjk : j < k) (hmid : f i + f k = f j + f j) :
    HasMonotoneAP f 3 := by
  let a := min (f i) (f k)
  let d := f j - a
  refine ⟨[i, j, k], ⟨a, d, ?_⟩, by simp [List.pairwise_cons, hij, hjk, hij.trans hjk]⟩
  change [f i, f j, f k] = [a + (0 : ℕ) • d, a + (1 : ℕ) • d, a + (2 : ℕ) • d] ∨
    [f i, f j, f k] = [a + (2 : ℕ) • d, a + (1 : ℕ) • d, a + (0 : ℕ) • d]
  simp only [zero_nsmul, one_nsmul, two_nsmul, add_zero, List.cons.injEq, and_true, d, a]
  omega

/-- Shift a counterexample on the naturals by one to work with positive integer entries. -/
theorem exists_avoiding_partition_of_counterexample
    {left right : Set ℕ} (hc : IsCompl left right) (el : ℕ ≃ left) (er : ℕ ≃ right)
    (hl : ¬ HasMonotoneAP (Subtype.val ∘ el) 3)
    (hr : ¬ HasMonotoneAP (Subtype.val ∘ er) 3) :
    ∃ e : Bool → ℕ → ℕ, Lib.RankedDilation.AvoidingPartition e := by
  let f : Bool → ℕ → ℕ := fun c => cond c (Subtype.val ∘ er) (Subtype.val ∘ el)
  have hinj (c : Bool) : Function.Injective (f c) := by
    cases c
    · exact Subtype.val_injective.comp el.injective
    · exact Subtype.val_injective.comp er.injective
  have hav (c : Bool) : ¬ HasMonotoneAP (f c) 3 := by
    cases c
    · exact hl
    · exact hr
  let e : Bool → ℕ → ℕ := fun c i => (f c i).succ
  refine ⟨e, ⟨fun c => Nat.succ_injective.comp (hinj c), ?_, ?_⟩, ?_⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨i, rfl⟩ ⟨j, h⟩
    have heq : (er j : ℕ) = (el i : ℕ) := Nat.succ.inj h
    exact Set.disjoint_left.mp hc.disjoint (el i).property (heq ▸ (er j).property)
  · ext n
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> exact Nat.succ_pos _
    · intro hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      have hm : m ∈ left ∪ right := hc.sup_eq_top.ge (Set.mem_univ m)
      rcases hm with hm | hm
      · obtain ⟨i, hi⟩ := el.surjective ⟨m, hm⟩
        exact Or.inl ⟨i, congrArg (fun x : left => (x : ℕ).succ) hi⟩
      · obtain ⟨i, hi⟩ := er.surjective ⟨m, hm⟩
        exact Or.inr ⟨i, congrArg (fun x : right => (x : ℕ).succ) hi⟩
  · rintro c ⟨i, j, k, hij, hjk, -, hap⟩
    apply hav c
    apply hasMonotoneAP_of_midpoint hij hjk
    change (f c i).succ + (f c k).succ = (f c j).succ + (f c j).succ at hap
    omega

end Submission.Obl.Root
