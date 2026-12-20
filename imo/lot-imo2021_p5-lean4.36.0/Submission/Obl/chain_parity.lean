import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.chain_parity`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.chain_parity`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/chain_parity/`
belong to this obligation.
-/

namespace Submission.Obl.chain_parity

open Finset

/-- `S e k` is the set of holes whose preimage under the bijection `e` is `< k`,
i.e. the holes containing the walnuts moved in the first `k` moves. -/
noncomputable def S (e : Fin 2021 ≃ Fin 2021) (k : ℕ) : Finset (Fin 2021) :=
  Finset.univ.filter (fun x => (e.symm x).val < k)

/-- `E e k` is the set of cycle edges (represented by their initial vertex `x`,
the edge being `{x, x + 1}`) with both endpoints in `S e k`. -/
noncomputable def E (e : Fin 2021 ≃ Fin 2021) (k : ℕ) : Finset (Fin 2021) :=
  (S e k).filter (fun x => x + 1 ∈ S e k)

lemma mem_S (e : Fin 2021 ≃ Fin 2021) (k : ℕ) (x : Fin 2021) :
    x ∈ S e k ↔ (e.symm x).val < k := by
  simp [S]

lemma mem_S_iff_exists (e : Fin 2021 ≃ Fin 2021) (k : ℕ) (x : Fin 2021) :
    x ∈ S e k ↔ ∃ s : Fin 2021, s.val < k ∧ e s = x := by
  rw [mem_S e k x]
  constructor
  · intro h
    exact ⟨e.symm x, h, e.apply_symm_apply x⟩
  · rintro ⟨s, hs, rfl⟩
    simpa using hs

lemma S_zero (e : Fin 2021 ≃ Fin 2021) : S e 0 = ∅ := by
  ext x
  simp [mem_S e 0 x]

lemma S_univ (e : Fin 2021 ≃ Fin 2021) : S e 2021 = univ := by
  ext x
  simp [mem_S e 2021 x]

lemma S_succ (e : Fin 2021 ≃ Fin 2021) (k : ℕ) (hk : k < 2021) :
    S e (k + 1) = insert (e ⟨k, hk⟩) (S e k) := by
  ext x
  rw [mem_S e (k + 1) x, Finset.mem_insert, mem_S e k x]
  constructor
  · intro h
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with hlt | heq
    · exact Or.inr hlt
    · left
      have hx : e.symm x = ⟨k, hk⟩ := Fin.ext (by simpa using heq)
      have hxe : e (e.symm x) = e ⟨k, hk⟩ := congrArg e hx
      simpa using hxe
  · rintro (rfl | h)
    · simp
    · exact Nat.lt_succ_of_lt h

lemma notMem_S_self (e : Fin 2021 ≃ Fin 2021) (k : ℕ) (hk : k < 2021) :
    e ⟨k, hk⟩ ∉ S e k := by
  rw [mem_S e k (e ⟨k, hk⟩)]
  simp

lemma add_one_ne_self (a : Fin 2021) : a + 1 ≠ a := by
  intro h
  have h2 : a + 1 = a + 0 := by simpa using h
  have h1 : (1 : Fin 2021) = 0 := add_left_cancel h2
  exact absurd h1 (by decide)

lemma sub_one_ne_self (a : Fin 2021) : a - 1 ≠ a := by
  intro h
  have h3 : (a - 1) + 1 = a + 1 := by rw [h]
  rw [sub_add_cancel] at h3
  have h2 : a + 1 = a + 0 := by rw [add_zero]; exact h3.symm
  have h1 : (1 : Fin 2021) = 0 := add_left_cancel h2
  exact absurd h1 (by decide)

/-- When the new vertex `e ⟨k, hk⟩` has both cycle neighbours already in `S e k`,
the edge set grows by exactly the two edges `{e ⟨k, hk⟩ - 1, e ⟨k, hk⟩}` and
`{e ⟨k, hk⟩, e ⟨k, hk⟩ + 1}`. -/
lemma edge_succ_of_mem (e : Fin 2021 ≃ Fin 2021) (k : ℕ) (hk : k < 2021)
    (h1 : e ⟨k, hk⟩ - 1 ∈ S e k) (h2 : e ⟨k, hk⟩ + 1 ∈ S e k) :
    E e (k + 1) = insert (e ⟨k, hk⟩ - 1) (insert (e ⟨k, hk⟩) (E e k)) := by
  ext x
  simp only [E, Finset.mem_filter, Finset.mem_insert]
  rw [S_succ e k hk]
  simp only [Finset.mem_insert]
  constructor
  · rintro ⟨hxS, hxS'⟩
    rcases hxS with rfl | hxSk
    · exact Or.inr (Or.inl rfl)
    · rcases hxS' with hx1 | hx1
      · exact Or.inl (eq_sub_iff_add_eq.mpr hx1)
      · exact Or.inr (Or.inr ⟨hxSk, hx1⟩)
  · rintro (hx | hx | ⟨hxS, hxS'⟩)
    · subst hx
      exact ⟨Or.inr h1, Or.inl (sub_add_cancel _ _)⟩
    · subst hx
      exact ⟨Or.inl rfl, Or.inr h2⟩
    · exact ⟨Or.inr hxS, Or.inr hxS'⟩

/-- When the new vertex `e ⟨k, hk⟩` has no cycle neighbour in `S e k`,
the edge set does not change. -/
lemma edge_succ_of_not_mem (e : Fin 2021 ≃ Fin 2021) (k : ℕ) (hk : k < 2021)
    (h1 : e ⟨k, hk⟩ - 1 ∉ S e k) (h2 : e ⟨k, hk⟩ + 1 ∉ S e k) :
    E e (k + 1) = E e k := by
  ext x
  simp only [E, Finset.mem_filter, Finset.mem_insert]
  rw [S_succ e k hk]
  simp only [Finset.mem_insert]
  constructor
  · rintro ⟨hxS, hxS'⟩
    rcases hxS with rfl | hxSk
    · rcases hxS' with hbad | hmem
      · exact absurd hbad (add_one_ne_self _)
      · exact absurd hmem h2
    · rcases hxS' with hx1 | hx1
      · exfalso
        have hxeq : x = e ⟨k, hk⟩ - 1 := eq_sub_iff_add_eq.mpr hx1
        rw [hxeq] at hxSk
        exact h1 hxSk
      · exact ⟨hxSk, hx1⟩
  · rintro ⟨hxS, hxS'⟩
    exact ⟨Or.inr hxS, Or.inr hxS'⟩

lemma card_E_succ_of_mem (e : Fin 2021 ≃ Fin 2021) (k : ℕ) (hk : k < 2021)
    (h1 : e ⟨k, hk⟩ - 1 ∈ S e k) (h2 : e ⟨k, hk⟩ + 1 ∈ S e k) :
    (E e (k + 1)).card = (E e k).card + 2 := by
  rw [edge_succ_of_mem e k hk h1 h2]
  have ha : e ⟨k, hk⟩ ∉ E e k := by
    intro hmem
    exact notMem_S_self e k hk (Finset.mem_filter.mp hmem).1
  have ha1 : e ⟨k, hk⟩ - 1 ∉ E e k := by
    intro hmem
    have hsucc : (e ⟨k, hk⟩ - 1) + 1 ∈ S e k := (Finset.mem_filter.mp hmem).2
    rw [sub_add_cancel] at hsucc
    exact notMem_S_self e k hk hsucc
  have hne : e ⟨k, hk⟩ - 1 ≠ e ⟨k, hk⟩ := sub_one_ne_self _
  rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hne, ha1⟩)]
  rw [Finset.card_insert_of_notMem ha]

lemma card_E_succ_of_not_mem (e : Fin 2021 ≃ Fin 2021) (k : ℕ) (hk : k < 2021)
    (h1 : e ⟨k, hk⟩ - 1 ∉ S e k) (h2 : e ⟨k, hk⟩ + 1 ∉ S e k) :
    (E e (k + 1)).card = (E e k).card := by
  rw [edge_succ_of_not_mem e k hk h1 h2]

/-- The hypothesis at time `k`: the walnut `e ⟨k, hk⟩` has either both or neither
of its two cycle neighbours among the walnuts moved before time `k`. -/
lemma dichotomy (e : Fin 2021 ≃ Fin 2021)
    (hcon : ∀ t : Fin 2021, 1 ≤ t.val → ((∃ s : Fin 2021, s.val < t.val ∧ e s = e t - 1) ∧
      (∃ s : Fin 2021, s.val < t.val ∧ e s = e t + 1)) ∨
      ((¬ ∃ s : Fin 2021, s.val < t.val ∧ e s = e t - 1) ∧
      (¬ ∃ s : Fin 2021, s.val < t.val ∧ e s = e t + 1)))
    (k : ℕ) (hk : k < 2021) (h1 : 1 ≤ k) :
    (e ⟨k, hk⟩ - 1 ∈ S e k ∧ e ⟨k, hk⟩ + 1 ∈ S e k) ∨
    (e ⟨k, hk⟩ - 1 ∉ S e k ∧ e ⟨k, hk⟩ + 1 ∉ S e k) := by
  have h := hcon ⟨k, hk⟩ h1
  have h1' := mem_S_iff_exists e k (e ⟨k, hk⟩ - 1)
  have h2' := mem_S_iff_exists e k (e ⟨k, hk⟩ + 1)
  simpa only [h1', h2'] using h

/-- `E e 1` is empty: the single vertex `e 0` has no self-loop. -/
lemma card_E_one (e : Fin 2021 ≃ Fin 2021) : (E e 1).card = 0 := by
  have hS1 : S e 1 = {e ⟨0, by norm_num⟩} := by
    rw [S_succ e 0 (by norm_num : 0 < 2021)]
    simp [S_zero e]
  rw [E, hS1, Finset.filter_false_of_mem]
  · simp
  · intro x hx
    simp only [Finset.mem_singleton] at hx
    subst hx
    simp [add_one_ne_self]

/-- The parity lemma: for a bijection of the `2021` holes of a cycle there is no
way for every new vertex to have `0` or `2` neighbours among the earlier ones. -/
theorem chain_parity_equiv (e : Fin 2021 ≃ Fin 2021)
    (hcon : ∀ t : Fin 2021, 1 ≤ t.val → ((∃ s : Fin 2021, s.val < t.val ∧ e s = e t - 1) ∧
      (∃ s : Fin 2021, s.val < t.val ∧ e s = e t + 1)) ∨
      ((¬ ∃ s : Fin 2021, s.val < t.val ∧ e s = e t - 1) ∧
      (¬ ∃ s : Fin 2021, s.val < t.val ∧ e s = e t + 1))) : False := by
  have key : ∀ k (hk : k < 2021) (h1 : 1 ≤ k),
      (e ⟨k, hk⟩ - 1 ∈ S e k ∧ e ⟨k, hk⟩ + 1 ∈ S e k) ∨
      (e ⟨k, hk⟩ - 1 ∉ S e k ∧ e ⟨k, hk⟩ + 1 ∉ S e k) :=
    fun k hk h1 => dichotomy e hcon k hk h1
  have hbase : Even ((E e (0 + 1)).card) ∨ 2021 < 0 + 1 := by
    left
    rw [card_E_one e]
    exact ⟨0, rfl⟩
  have hstep : ∀ j, (Even ((E e (j + 1)).card) ∨ 2021 < j + 1) →
      (Even ((E e (j + 1 + 1)).card) ∨ 2021 < j + 1 + 1) := by
    intro j hj
    by_cases hgt : 2021 < j + 1 + 1
    · exact Or.inr hgt
    · left
      have hk : j + 1 < 2021 := by omega
      have hk1 : 1 ≤ j + 1 := by omega
      rcases hj with hev | hbig
      · rcases key (j + 1) hk hk1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [card_E_succ_of_mem e (j + 1) hk h1 h2]
          exact hev.add even_two
        · rw [card_E_succ_of_not_mem e (j + 1) hk h1 h2]
          exact hev
      · omega
  have hfinal : Even ((E e 2021).card) := by
    have hmain : ∀ n, Even ((E e (n + 1)).card) ∨ 2021 < n + 1 := by
      intro n
      induction n with
      | zero => exact hbase
      | succ n ih => exact hstep n ih
    simpa using (hmain 2020).resolve_right (by omega)
  have hE : E e 2021 = univ := by
    rw [E, S_univ e]
    simp
  have hcard : (E e 2021).card = 2021 := by
    rw [hE, Finset.card_univ, Fintype.card_fin]
  rw [hcard] at hfinal
  obtain ⟨r, hr⟩ := hfinal
  omega

end Submission.Obl.chain_parity

theorem Submission.chain_parity : ∀ v : Fin 2021 → Fin 2021, Function.Bijective v → ¬ (∀ t : Fin 2021, 1 ≤ t.val → ((∃ s : Fin 2021, s.val < t.val ∧ v s = v t - 1) ∧ (∃ s : Fin 2021, s.val < t.val ∧ v s = v t + 1)) ∨ ((¬ ∃ s : Fin 2021, s.val < t.val ∧ v s = v t - 1) ∧ (¬ ∃ s : Fin 2021, s.val < t.val ∧ v s = v t + 1))) := by
  intro v hv hcon
  exact Submission.Obl.chain_parity.chain_parity_equiv (Equiv.ofBijective v hv) (by
    simpa only [Equiv.ofBijective_apply] using hcon)
