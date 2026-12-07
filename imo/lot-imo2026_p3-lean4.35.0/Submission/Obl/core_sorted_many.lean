import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.core_sorted_many`

A decreasing list of positive reals that contains the `n` dyadic values `2^j c`
(`j < n`) and has at most `2n-1` entries has alternating sum at least `c`.

Proof: pair the list as `(y₀,y₁), (y₂,y₃), …`, leaving the last entry unpaired
when the length is odd.

* If the length is odd and the last entry is one of the dyadic values, then it
  is at least `c`, and the alternating sum is at least the last entry because
  every pair difference is nonnegative.
* Otherwise every occurrence of a dyadic value sits at a paired index.  For
  each `j` choose an occurrence and map it to its pair.  If two distinct
  values land in the same pair, that pair contributes at least `c`.  If no two
  do, the map is injective from `Fin n` into `Fin ⌊N/2⌋`, so
  `n ≤ N/2 ≤ (2n-1)/2 = n-1`, a contradiction.

Helper declarations live in the namespace `Submission.Obl.core_sorted_many`.
-/

namespace Submission.Obl.core_sorted_many

/-- The alternating sum of a decreasing list of positive reals is nonnegative. -/
lemma alt_nonneg : ∀ (l : List ℝ), l.SortedGE → (∀ x ∈ l, 0 < x) → 0 ≤ l.alternatingSum
  | [], _, _ => by simp
  | [a], _, hp => by
      have ha : 0 < a := hp a (by simp)
      simpa using ha.le
  | a :: b :: t, hs, hp => by
      have hpair : (a :: b :: t).Pairwise (· ≥ ·) := List.sortedGE_iff_pairwise.mp hs
      have hab : b ≤ a := (List.pairwise_cons.mp hpair).1 b (by simp)
      have ht_sorted : t.SortedGE := by
        have h2 : (b :: t).Pairwise (· ≥ ·) := (List.pairwise_cons.mp hpair).2
        exact List.sortedGE_iff_pairwise.mpr (List.pairwise_cons.mp h2).2
      have ht_pos : ∀ x ∈ t, 0 < x := fun x hx => hp x (by simp [hx])
      have ih := alt_nonneg t ht_sorted ht_pos
      rw [List.alternatingSum_cons_cons]
      linarith

/-- In a decreasing list of odd length, the last entry is at most the
alternating sum. -/
lemma last_le_alt : ∀ (l : List ℝ), l.SortedGE → l.length % 2 = 1 →
    ∀ (x : ℝ), l.getLast? = some x → x ≤ l.alternatingSum
  | [], _, hodd, x, hx => by simp at hodd
  | [a], _, _, x, hx => by
      simp at hx ⊢
      linarith
  | a :: b :: t, hs, hodd, x, hx => by
      have hpair : (a :: b :: t).Pairwise (· ≥ ·) := List.sortedGE_iff_pairwise.mp hs
      have hab : b ≤ a := (List.pairwise_cons.mp hpair).1 b (by simp)
      have ht_sorted : t.SortedGE := by
        have h2 : (b :: t).Pairwise (· ≥ ·) := (List.pairwise_cons.mp hpair).2
        exact List.sortedGE_iff_pairwise.mpr (List.pairwise_cons.mp h2).2
      have ht_odd : t.length % 2 = 1 := by
        simp only [List.length_cons] at hodd
        omega
      have ht_ne : t ≠ [] := by rintro rfl; simp at ht_odd
      have hx1 : (b :: t).getLast? = some x := by simpa using hx
      have hx' : t.getLast? = some x := by
        rwa [List.getLast?_cons_of_ne_nil ht_ne] at hx1
      have ih := last_le_alt t ht_sorted ht_odd x hx'
      rw [List.alternatingSum_cons_cons]
      linarith

/-- In a decreasing list, an even/odd pair difference is at most the
alternating sum (stated with `getElem?` to keep the induction simple). -/
lemma pair_diff_le_alt_aux : ∀ (l : List ℝ), l.SortedGE → (∀ x ∈ l, 0 < x) →
    ∀ (t : ℕ) (a b : ℝ), l[2 * t]? = some a → l[2 * t + 1]? = some b →
      a - b ≤ l.alternatingSum
  | [], _, _, t, a, b, ha, hb => by simp at ha
  | [x], _, _, t, a, b, ha, hb => by simp at hb
  | a :: b :: t, hs, hp, u, x, y, ha, hb => by
      have hpair : (a :: b :: t).Pairwise (· ≥ ·) := List.sortedGE_iff_pairwise.mp hs
      have hab : b ≤ a := (List.pairwise_cons.mp hpair).1 b (by simp)
      have ht_sorted : t.SortedGE := by
        have h2 : (b :: t).Pairwise (· ≥ ·) := (List.pairwise_cons.mp hpair).2
        exact List.sortedGE_iff_pairwise.mpr (List.pairwise_cons.mp h2).2
      have ht_pos : ∀ z ∈ t, 0 < z := fun z hz => hp z (by simp [hz])
      rcases Nat.eq_zero_or_pos u with hu | hu
      · subst hu
        have htn : 0 ≤ t.alternatingSum := alt_nonneg t ht_sorted ht_pos
        have hx : x = a := by
          have h1 : (a :: b :: t)[2 * 0]? = some a := by simp
          rw [h1] at ha
          exact (Option.some_inj.mp ha).symm
        have hy : y = b := by
          have h1 : (a :: b :: t)[2 * 0 + 1]? = some b := by simp
          rw [h1] at hb
          exact (Option.some_inj.mp hb).symm
        rw [hx, hy, List.alternatingSum_cons_cons]
        linarith
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
        have ha' : t[2 * k]? = some x := by
          have e : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
          rw [e] at ha
          simpa using ha
        have hb' : t[2 * k + 1]? = some y := by
          have e : 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 := by omega
          rw [e] at hb
          simpa using hb
        have ih := pair_diff_le_alt_aux t ht_sorted ht_pos k x y ha' hb'
        rw [List.alternatingSum_cons_cons]
        linarith

/-- In a decreasing list, an even/odd pair difference is at most the
alternating sum. -/
lemma pair_diff_le_alt (l : List ℝ) (hs : l.SortedGE) (hp : ∀ x ∈ l, 0 < x)
    (t : ℕ) (h : 2 * t + 1 < l.length) :
    l[2 * t]'(by omega) - l[2 * t + 1]'h ≤ l.alternatingSum := by
  have ha : l[2 * t]? = some (l[2 * t]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have hb : l[2 * t + 1]? = some (l[2 * t + 1]'h) := List.getElem?_eq_getElem h
  exact pair_diff_le_alt_aux l hs hp t _ _ ha hb

/-- For distinct natural numbers the two powers of two differ by at least
one. -/
lemma one_le_abs_pow_sub_of_lt {j j' : ℕ} (h : j < j') :
    (1 : ℝ) ≤ |(2 : ℝ) ^ j - (2 : ℝ) ^ j'| := by
  have hlt : (2 : ℝ) ^ j < (2 : ℝ) ^ j' := pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) h
  rw [abs_of_neg (by linarith)]
  obtain ⟨k, hk⟩ : ∃ k, j' = j + k := ⟨j' - j, by omega⟩
  have hk1 : 1 ≤ k := by omega
  rw [hk, pow_add]
  have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk1
  have hpj : 0 < (2 : ℝ) ^ j := pow_pos (by norm_num) j
  have hj1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  nlinarith [mul_le_mul_of_nonneg_left h2k (le_of_lt hpj)]

lemma one_le_abs_pow_sub (j j' : ℕ) (h : j ≠ j') :
    (1 : ℝ) ≤ |(2 : ℝ) ^ j - (2 : ℝ) ^ j'| := by
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact one_le_abs_pow_sub_of_lt hlt
  · have h1 := one_le_abs_pow_sub_of_lt hlt
    have e : (2 : ℝ) ^ j - (2 : ℝ) ^ j' = -((2 : ℝ) ^ j' - (2 : ℝ) ^ j) := by ring
    rw [e, abs_neg]
    exact h1

/-- If one pair of a decreasing positive list holds two distinct dyadic values
`2^j c` and `2^j' c`, the alternating sum is at least `c`. -/
lemma pair_two_dyadic (l : List ℝ) (c : ℝ) (hc : 0 < c) (hs : l.SortedGE)
    (hp : ∀ x ∈ l, 0 < x) {t j j' : ℕ} (ht : 2 * t + 1 < l.length) (hne : j ≠ j')
    (ha : l[2 * t]? = some ((2 : ℝ) ^ j * c))
    (hb : l[2 * t + 1]? = some ((2 : ℝ) ^ j' * c)) :
    c ≤ l.alternatingSum := by
  obtain ⟨h1, ha'⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨h2, hb'⟩ := List.getElem?_eq_some_iff.mp hb
  have hpd := pair_diff_le_alt l hs hp t ht
  have hle' : (2 : ℝ) ^ j' * c ≤ (2 : ℝ) ^ j * c := by
    rw [← ha', ← hb']
    exact List.SortedGE.getElem_ge_getElem_of_le hs (i := 2 * t + 1) (j := 2 * t) (by omega)
  have hval_le : (2 : ℝ) ^ j' ≤ (2 : ℝ) ^ j := le_of_mul_le_mul_right hle' hc
  have hdist : (2 : ℝ) ^ j' ≠ (2 : ℝ) ^ j := by
    intro h
    exact hne (pow_right_injective₀ (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1) h).symm
  have hlt : (2 : ℝ) ^ j' < (2 : ℝ) ^ j := lt_of_le_of_ne hval_le hdist
  have hdiff : c ≤ l[2 * t]'(by omega) - l[2 * t + 1]'ht := by
    have e : l[2 * t]'(by omega) - l[2 * t + 1]'ht = ((2 : ℝ) ^ j - (2 : ℝ) ^ j') * c := by
      rw [ha', hb', sub_mul]
    rw [e]
    have hone := one_le_abs_pow_sub j j' hne
    have habs : |(2 : ℝ) ^ j - (2 : ℝ) ^ j'| = (2 : ℝ) ^ j - (2 : ℝ) ^ j' :=
      abs_of_pos (by linarith)
    rw [habs] at hone
    simpa using mul_le_mul_of_nonneg_right hone (le_of_lt hc)
  linarith

/-- If two distinct dyadic values sit in the same pair of a decreasing positive
list, the alternating sum is at least `c`. -/
lemma pair_same_half (l : List ℝ) (c : ℝ) (hc : 0 < c) (hs : l.SortedGE)
    (hp : ∀ x ∈ l, 0 < x) {j j' : ℕ} (hne : j ≠ j')
    {i i' : ℕ} (hi : i < l.length) (hi' : i' < l.length) (hidx : i ≠ i')
    (heq : i / 2 = i' / 2)
    (hv : l[i]? = some ((2 : ℝ) ^ j * c)) (hv' : l[i']? = some ((2 : ℝ) ^ j' * c)) :
    c ≤ l.alternatingSum := by
  have hcases : (i = 2 * (i / 2) ∧ i' = 2 * (i / 2) + 1) ∨
      (i = 2 * (i / 2) + 1 ∧ i' = 2 * (i / 2)) := by omega
  rcases hcases with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have ht : 2 * (i / 2) + 1 < l.length := by rw [← e2]; exact hi'
    have ha : l[2 * (i / 2)]? = some ((2 : ℝ) ^ j * c) := by rw [← e1]; exact hv
    have hb : l[2 * (i / 2) + 1]? = some ((2 : ℝ) ^ j' * c) := by rw [← e2]; exact hv'
    exact pair_two_dyadic l c hc hs hp ht hne ha hb
  · have ht : 2 * (i / 2) + 1 < l.length := by rw [← e1]; exact hi
    have ha : l[2 * (i / 2)]? = some ((2 : ℝ) ^ j' * c) := by rw [← e2]; exact hv'
    have hb : l[2 * (i / 2) + 1]? = some ((2 : ℝ) ^ j * c) := by rw [← e1]; exact hv
    exact pair_two_dyadic l c hc hs hp ht (fun h => hne h.symm) ha hb

/-- The pigeonhole core: if every occurrence of every dyadic value is at a
paired index, and the list has at most `2n-1` entries, then some pair holds two
of them and the alternating sum is at least `c`. -/
lemma core_aux (n : ℕ) (y : List ℝ) (c : ℝ) (hn : 1 ≤ n) (hc : 0 < c)
    (hs : y.SortedGE) (hpos : ∀ x ∈ y, 0 < x)
    (hdy : ∀ j : Fin n, ∃ i, i < y.length ∧ y[i]? = some ((2 : ℝ) ^ (j : ℕ) * c))
    (hpaired : ∀ (j : Fin n) (i : ℕ) (_ : i < y.length),
      y[i] = (2 : ℝ) ^ (j : ℕ) * c → i < 2 * (y.length / 2))
    (hlen : y.length ≤ 2 * n - 1) :
    c ≤ y.alternatingSum := by
  classical
  let idx : Fin n → ℕ := fun j => Classical.choose (hdy j)
  have hidx : ∀ j : Fin n, idx j < y.length := fun j => (Classical.choose_spec (hdy j)).1
  have hvalq : ∀ j : Fin n, y[idx j]? = some ((2 : ℝ) ^ (j : ℕ) * c) :=
    fun j => (Classical.choose_spec (hdy j)).2
  have hval : ∀ j : Fin n, y[idx j]'(hidx j) = (2 : ℝ) ^ (j : ℕ) * c := fun j =>
    (List.getElem?_eq_some_iff.mp (hvalq j)).2
  have hpar : ∀ j : Fin n, idx j < 2 * (y.length / 2) := fun j => hpaired j (idx j) (hidx j) (hval j)
  by_cases hinj : Function.Injective (fun j : Fin n => idx j / 2)
  · have hfin : Function.Injective
        (fun j : Fin n => (⟨idx j / 2, Nat.div_lt_of_lt_mul (hpar j)⟩ : Fin (y.length / 2))) := by
      intro j j' h
      exact hinj (congrArg Fin.val h)
    have hcard := Fintype.card_le_of_injective
      (fun j : Fin n => (⟨idx j / 2, Nat.div_lt_of_lt_mul (hpar j)⟩ : Fin (y.length / 2))) hfin
    simp only [Fintype.card_fin] at hcard
    exfalso
    omega
  · obtain ⟨j, j', heq, hne⟩ := Function.not_injective_iff.mp hinj
    have hjan : (j : ℕ) ≠ (j' : ℕ) := fun h => hne (Fin.ext h)
    have hidx_ne : idx j ≠ idx j' := by
      intro h
      apply hne
      have hv : (2 : ℝ) ^ (j : ℕ) * c = (2 : ℝ) ^ (j' : ℕ) * c := by
        have hvq : y[idx j]? = y[idx j']? := by rw [h]
        rw [hvalq j, hvalq j'] at hvq
        exact Option.some_inj.mp hvq
      have hpoweq : (2 : ℝ) ^ (j : ℕ) = (2 : ℝ) ^ (j' : ℕ) := mul_right_cancel₀ hc.ne' hv
      exact Fin.ext (pow_right_injective₀ (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (2 : ℝ) ≠ 1) hpoweq)
    exact pair_same_half y c hc hs hpos hjan (hidx j) (hidx j') hidx_ne heq (hvalq j) (hvalq j')

end Submission.Obl.core_sorted_many

theorem Submission.core_sorted_many : ∀ (n : ℕ) (y : List ℝ) (c : ℝ), 1 ≤ n → 0 < c → (∀ x ∈ y, 0 < x) → y.SortedGE → (∀ j : Fin n, (2 : ℝ) ^ (j : ℕ) * c ∈ y) → y.length ≤ 2 * n - 1 → c ≤ List.alternatingSum y := by
  intro n y c hn hc hpos hs hdy hlen
  have hdy' : ∀ j : Fin n, ∃ i, i < y.length ∧ y[i]? = some ((2 : ℝ) ^ (j : ℕ) * c) := by
    intro j
    obtain ⟨i, hi, hval⟩ := List.exists_mem_iff_getElem.mp ⟨(2 : ℝ) ^ (j : ℕ) * c, hdy j, rfl⟩
    exact ⟨i, hi, by rw [List.getElem?_eq_getElem hi, hval]⟩
  by_cases hodd : y.length % 2 = 1
  · by_cases hlast : ∃ j : Fin n, y.getLast? = some ((2 : ℝ) ^ (j : ℕ) * c)
    · obtain ⟨j, hj⟩ := hlast
      have hle := Submission.Obl.core_sorted_many.last_le_alt y hs hodd ((2 : ℝ) ^ (j : ℕ) * c) hj
      have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (j : ℕ) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have h4 : c ≤ (2 : ℝ) ^ (j : ℕ) * c := by nlinarith [h3, hc]
      linarith
    · have hpaired : ∀ (j : Fin n) (i : ℕ) (_ : i < y.length),
          y[i] = (2 : ℝ) ^ (j : ℕ) * c → i < 2 * (y.length / 2) := by
        intro j i hi hval
        by_contra hcon
        simp only [not_lt] at hcon
        have h2 : 2 * (y.length / 2) = y.length - 1 := by omega
        have hiN : i = y.length - 1 := by omega
        have hvalq : y[i]? = some ((2 : ℝ) ^ (j : ℕ) * c) := by
          rw [List.getElem?_eq_getElem hi, hval]
        have hlastq : y.getLast? = some ((2 : ℝ) ^ (j : ℕ) * c) := by
          rw [List.getLast?_eq_getElem?, ← hiN]
          exact hvalq
        exact hlast ⟨j, hlastq⟩
      exact Submission.Obl.core_sorted_many.core_aux n y c hn hc hs hpos hdy' hpaired hlen
  · have hpaired : ∀ (j : Fin n) (i : ℕ) (_ : i < y.length),
        y[i] = (2 : ℝ) ^ (j : ℕ) * c → i < 2 * (y.length / 2) := by
      intro j i hi hval
      have h2 : 2 * (y.length / 2) = y.length := by omega
      omega
    exact Submission.Obl.core_sorted_many.core_aux n y c hn hc hs hpos hdy' hpaired hlen
