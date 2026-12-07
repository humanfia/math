import Mathlib

private def putnam_1980_b4_bound : ℕ → ℕ
| 0 => 0
| k + 1 => 2 * putnam_1980_b4_bound k + 2

private lemma putnam_1980_b4_majority_hit
{T : Type} [DecidableEq T]
(X : Finset T)
(A : Fin 1066 → Finset T)
(hA : ∀ i : Fin 1066, A i ⊆ X ∧ (A i).card > ((1 : ℚ)/2) * X.card)
(S : Finset (Fin 1066))
(hS : S.Nonempty)
: ∃ x ∈ X, S.card < 2 * (S.filter fun i => x ∈ A i).card := by
  classical
  by_contra hnone
  push_neg at hnone
  have hcardA : ∀ i ∈ S,
      (A i).card = ∑ x ∈ X, (if x ∈ A i then 1 else 0 : ℕ) := by
    intro i _
    have hfilter : (X.filter fun x => x ∈ A i) = A i := by
      ext x
      constructor
      · intro hx
        exact (Finset.mem_filter.mp hx).2
      · intro hx
        exact Finset.mem_filter.mpr ⟨(hA i).1 hx, hx⟩
    calc
      (A i).card = (X.filter fun x => x ∈ A i).card := by rw [hfilter]
      _ = ∑ x ∈ X, (if x ∈ A i then 1 else 0 : ℕ) := by
          exact Finset.card_filter (fun x => x ∈ A i) X
  have hdouble :
      ∑ x ∈ X, (S.filter fun i => x ∈ A i).card = ∑ i ∈ S, (A i).card := by
    calc
      ∑ x ∈ X, (S.filter fun i => x ∈ A i).card
          = ∑ x ∈ X, ∑ i ∈ S, (if x ∈ A i then 1 else 0 : ℕ) := by
              refine Finset.sum_congr rfl ?_
              intro x _
              exact Finset.card_filter (fun i => x ∈ A i) S
      _ = ∑ i ∈ S, ∑ x ∈ X, (if x ∈ A i then 1 else 0 : ℕ) := by
              exact Finset.sum_comm
      _ = ∑ i ∈ S, (A i).card := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              exact (hcardA i hi).symm
  have hterm : ∀ i ∈ S, X.card < 2 * (A i).card := by
    intro i _
    have hq : (X.card : ℚ) < 2 * ((A i).card : ℚ) := by
      have hAi := (hA i).2
      nlinarith
    exact_mod_cast hq
  have hlower : S.card * X.card < 2 * (∑ i ∈ S, (A i).card) := by
    have hsumlt : ∑ i ∈ S, X.card < ∑ i ∈ S, 2 * (A i).card := by
      exact Finset.sum_lt_sum_of_nonempty hS hterm
    simpa [Finset.sum_const, Finset.mul_sum] using hsumlt
  have hupper :
      2 * (∑ x ∈ X, (S.filter fun i => x ∈ A i).card) ≤ X.card * S.card := by
    calc
      2 * (∑ x ∈ X, (S.filter fun i => x ∈ A i).card)
          = ∑ x ∈ X, 2 * (S.filter fun i => x ∈ A i).card := by
              exact Finset.mul_sum X (fun x => (S.filter fun i => x ∈ A i).card) 2
      _ ≤ ∑ x ∈ X, S.card := by
              exact Finset.sum_le_sum (by
                intro x hx
                exact hnone x hx)
      _ = X.card * S.card := by
              simp [Finset.sum_const]
  have hlower2 : S.card * X.card <
      2 * (∑ x ∈ X, (S.filter fun i => x ∈ A i).card) := by
    simpa [hdouble] using hlower
  rw [Nat.mul_comm X.card S.card] at hupper
  omega

private lemma putnam_1980_b4_cover
{T : Type} [DecidableEq T]
(X : Finset T)
(A : Fin 1066 → Finset T)
(hA : ∀ i : Fin 1066, A i ⊆ X ∧ (A i).card > ((1 : ℚ)/2) * X.card)
: ∀ k : ℕ, ∀ S0 : Finset (Fin 1066), S0.card ≤ putnam_1980_b4_bound k →
    ∃ Y : Finset T, Y ⊆ X ∧ Y.card ≤ k ∧ ∀ i ∈ S0, ∃ y ∈ Y, y ∈ A i := by
  intro k
  induction k with
  | zero =>
      intro S0 hSle
      have hcard : S0.card = 0 :=
        Nat.eq_zero_of_le_zero (by simpa [putnam_1980_b4_bound] using hSle)
      have hSempty : S0 = ∅ := Finset.card_eq_zero.mp hcard
      refine ⟨∅, by simp, by simp, ?_⟩
      intro i hi
      simp [hSempty] at hi
  | succ k ih =>
      intro S0 hSle
      by_cases hSempty : S0 = ∅
      · refine ⟨∅, by simp, by simp, ?_⟩
        intro i hi
        simp [hSempty] at hi
      · obtain ⟨x, hxX, hxmaj⟩ :=
          putnam_1980_b4_majority_hit X A hA S0 (Finset.nonempty_iff_ne_empty.mpr hSempty)
        let R : Finset (Fin 1066) := S0.filter fun i => x ∉ A i
        have hsplit : (S0.filter fun i => x ∈ A i).card + R.card = S0.card := by
          simpa [R] using
            Finset.card_filter_add_card_filter_not (s := S0) (p := fun i => x ∈ A i)
        have hbound : S0.card ≤ 2 * putnam_1980_b4_bound k + 2 := by
          simpa [putnam_1980_b4_bound] using hSle
        have hRle : R.card ≤ putnam_1980_b4_bound k := by
          omega
        obtain ⟨Y, hYX, hYcard, hYhit⟩ := ih R hRle
        refine ⟨insert x Y, ?_, ?_, ?_⟩
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyY
          · exact hxX
          · exact hYX hyY
        · have hcard_insert := Finset.card_insert_le x Y
          omega
        · intro i hiS
          by_cases hxi : x ∈ A i
          · exact ⟨x, Finset.mem_insert_self x Y, hxi⟩
          · have hiR : i ∈ R := by
              simp [R, hiS, hxi]
            obtain ⟨y, hyY, hyAi⟩ := hYhit i hiR
            exact ⟨y, Finset.mem_insert_of_mem hyY, hyAi⟩

/--
Let $X$ be a finite set with at least $10$ elements; for each $i \in \{0, 1, ..., 1065\}$, let $A_i \subseteq X$ satisfy $|A_i| > \frac{1}{2}|X|$. Prove that there exist $10$ elements $x_1, x_2, \dots, x_{10} \in X$ such that each $A_i$ contains at least one of $x_1, x_2, \dots, x_{10}$.
-/
theorem putnam_1980_b4
{T : Type}
(X : Finset T)
(A : Fin 1066 → Finset T)
(hX : X.card ≥ 10)
(hA : ∀ i : Fin 1066, A i ⊆ X ∧ (A i).card > ((1 : ℚ)/2) * X.card)
: ∃ Y : Finset T, Y ⊆ X ∧ Y.card = 10 ∧ ∀ i : Fin 1066, ∃ y ∈ Y, y ∈ A i :=
by
  classical
  have huniv_le : (Finset.univ : Finset (Fin 1066)).card ≤ putnam_1980_b4_bound 10 := by
    norm_num [putnam_1980_b4_bound]
  obtain ⟨Y0, hY0X, hY0card, hY0hit⟩ :=
    putnam_1980_b4_cover X A hA 10 (Finset.univ : Finset (Fin 1066)) huniv_le
  have hneed : 10 - Y0.card ≤ (X \ Y0).card := by
    rw [Finset.card_sdiff_of_subset hY0X]
    exact Nat.sub_le_sub_right hX Y0.card
  obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hneed
  refine ⟨Y0 ∪ E, ?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_union.mp hy with hyY0 | hyE
    · exact hY0X hyY0
    · exact (Finset.mem_sdiff.mp (hEsub hyE)).1
  · have hdisj : Disjoint Y0 E := by
      rw [Finset.disjoint_left]
      intro y hyY0 hyE
      exact (Finset.mem_sdiff.mp (hEsub hyE)).2 hyY0
    rw [Finset.card_union_of_disjoint hdisj, hEcard]
    omega
  · intro i
    obtain ⟨y, hyY0, hyAi⟩ := hY0hit i (by simp)
    exact ⟨y, Finset.mem_union.mpr (Or.inl hyY0), hyAi⟩
