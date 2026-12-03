import Mathlib

open Nat Filter Topology Set

abbrev putnam_1989_b4_solution : Prop := True
-- True

private noncomputable def putnam_1989_b4_branch (A : Set ℕ) : Set (List Bool) := by
  classical
  exact {w | ∃ n : ℕ, w = List.ofFn fun i : Fin n => decide (i.1 ∈ A)}

private lemma putnam_1989_b4_branch_injective :
    Function.Injective putnam_1989_b4_branch := by
  classical
  intro A B hAB
  ext n
  have hmem : List.ofFn (fun i : Fin (n + 1) => decide (i.1 ∈ A)) ∈
      putnam_1989_b4_branch B := by
    rw [← hAB]
    exact ⟨n + 1, rfl⟩
  rcases hmem with ⟨m, hm⟩
  have hm_eq : m = n + 1 := by
    simpa using (congrArg List.length hm).symm
  subst m
  have hfun :
      (fun i : Fin (n + 1) => decide (i.1 ∈ A)) =
        (fun i : Fin (n + 1) => decide (i.1 ∈ B)) := by
    simpa using (List.ofFn_inj.mp hm)
  have hdec : decide (n ∈ A) = decide (n ∈ B) := by
    simpa using congr_fun hfun ⟨n, Nat.lt_succ_self n⟩
  exact decide_eq_decide.mp hdec

private lemma putnam_1989_b4_not_countable_branch_range :
    ¬ Countable (Set.range putnam_1989_b4_branch) := by
  classical
  have hnot : ¬ Countable (Set ℕ) := by
    intro hcnt
    haveI : Countable (Set ℕ) := hcnt
    rcases Countable.exists_injective_nat (Set ℕ) with ⟨f, hf⟩
    exact Function.cantor_injective f hf
  intro hcnt
  haveI : Countable (Set.range putnam_1989_b4_branch) := hcnt
  have hrf : Function.Injective (Set.rangeFactorization putnam_1989_b4_branch) := by
    rw [Set.rangeFactorization_injective]
    exact putnam_1989_b4_branch_injective
  exact hnot hrf.countable

private lemma putnam_1989_b4_branch_inter_finite {A B : Set ℕ}
    (hAB : putnam_1989_b4_branch A ≠ putnam_1989_b4_branch B) :
    (putnam_1989_b4_branch A ∩ putnam_1989_b4_branch B).Finite := by
  classical
  have hAneB : A ≠ B := by
    intro h
    exact hAB (by simp [h])
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k ∈ A) ≠ (k ∈ B) := by
    by_contra h
    apply hAneB
    ext n
    have hn : ¬ (n ∈ A) ≠ (n ∈ B) := by
      intro hne
      exact h ⟨n, hne⟩
    have hEq : (n ∈ A) = (n ∈ B) := by
      by_contra hne
      exact hn hne
    simp [hEq]
  let T : Set (List Bool) :=
    Set.range fun n : Fin (k + 1) =>
      List.ofFn fun i : Fin n.1 => decide (i.1 ∈ A)
  have hTfin : T.Finite := by
    simpa [T] using Set.finite_range (fun n : Fin (k + 1) =>
      List.ofFn fun i : Fin n.1 => decide (i.1 ∈ A))
  refine hTfin.subset ?_
  intro w hw
  rcases hw.1 with ⟨n, hn⟩
  rcases hw.2 with ⟨m, hm⟩
  have hlist :
      List.ofFn (fun i : Fin n => decide (i.1 ∈ A)) =
        List.ofFn (fun i : Fin m => decide (i.1 ∈ B)) := hn.symm.trans hm
  have hm_eq : m = n := by
    simpa using (congrArg List.length hlist).symm
  subst m
  have hfun :
      (fun i : Fin n => decide (i.1 ∈ A)) =
        (fun i : Fin n => decide (i.1 ∈ B)) := by
    simpa using (List.ofFn_inj.mp hlist)
  have hn_le : n ≤ k := by
    by_contra hnle
    have hklt : k < n := Nat.lt_of_not_ge hnle
    have hdec : decide (k ∈ A) = decide (k ∈ B) := by
      simpa using congr_fun hfun ⟨k, hklt⟩
    have hEq : (k ∈ A) = (k ∈ B) := by
      exact propext (decide_eq_decide.mp hdec)
    exact hk hEq
  refine ⟨⟨n, Nat.lt_succ_of_le hn_le⟩, ?_⟩
  simpa [T] using hn.symm

/--
Can a countably infinite set have an uncountable collection of non-empty subsets such that the intersection of any two of them is finite?
-/
theorem putnam_1989_b4 :
  (∃ S : Type,
    Countable S ∧ Infinite S ∧
    ∃ C : Set (Set S),
      ¬Countable C ∧
      (∀ R ∈ C, R ≠ ∅) ∧
      (∀ A ∈ C, ∀ B ∈ C, A ≠ B → (A ∩ B).Finite)
  ) ↔ putnam_1989_b4_solution :=
by
  classical
  constructor
  · intro _
    trivial
  · intro _
    refine ⟨List Bool, ?_, ?_, ?_⟩
    · infer_instance
    · infer_instance
    · refine ⟨Set.range putnam_1989_b4_branch, ?_, ?_, ?_⟩
      · exact putnam_1989_b4_not_countable_branch_range
      · intro R hR
        rcases hR with ⟨A, rfl⟩
        intro hEmpty
        have hmem : ([] : List Bool) ∈ putnam_1989_b4_branch A := by
          exact ⟨0, by simp⟩
        rw [hEmpty] at hmem
        exact hmem
      · intro A hA B hB hne
        rcases hA with ⟨A', rfl⟩
        rcases hB with ⟨B', rfl⟩
        exact putnam_1989_b4_branch_inter_finite hne
