import Mathlib

private def putnam_1973_b1_good (n : ℕ) {ι : Type*} [DecidableEq ι] (a : ι → ℤ) : Prop :=
  ∀ S : Finset ι, S.card = 2 * n →
    ∃ T, T ⊆ S ∧ T.card = n ∧ ∑ i ∈ T, a i = ∑ i ∈ (S \ T), a i

private lemma putnam_1973_b1_good_sub_const {ι : Type*} [DecidableEq ι] {n : ℕ}
    {a : ι → ℤ} (hgood : putnam_1973_b1_good n a) (c : ℤ) :
    putnam_1973_b1_good n (fun x => a x - c) := by
  intro S hS
  rcases hgood S hS with ⟨T, hTsub, hTcard, hEq⟩
  refine ⟨T, hTsub, hTcard, ?_⟩
  have hcompcard : (S \ T).card = n := by
    rw [Finset.card_sdiff_of_subset hTsub, hS, hTcard]
    omega
  calc
    ∑ i ∈ T, (a i - c) = (∑ i ∈ T, a i) - T.card * c := by
      simp [Finset.sum_sub_distrib, Finset.sum_const]
    _ = (∑ i ∈ S \ T, a i) - (S \ T).card * c := by
      rw [hEq, hTcard, hcompcard]
    _ = ∑ i ∈ S \ T, (a i - c) := by
      simp [Finset.sum_sub_distrib, Finset.sum_const]

private lemma putnam_1973_b1_even_diff
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (a : ι → ℤ)
    (hcard : Fintype.card ι = 2 * n + 1)
    (hgood : putnam_1973_b1_good n a) :
    ∀ i j, Even (a i - a j) := by
  classical
  let total : ℤ := ∑ x, a x
  have hremoved_even : ∀ x : ι, Even (total - a x) := by
    intro x
    let S : Finset ι := Finset.univ.erase x
    have hS : S.card = 2 * n := by
      simp [S, Finset.card_erase_of_mem, hcard]
    rcases hgood S hS with ⟨T, hTsub, hTcard, hEq⟩
    have hsumS : ∑ i ∈ S, a i = 2 * (∑ i ∈ T, a i) := by
      have hsdiff : ∑ i ∈ S \ T, a i + ∑ i ∈ T, a i = ∑ i ∈ S, a i :=
        Finset.sum_sdiff hTsub
      calc
        ∑ i ∈ S, a i = ∑ i ∈ S \ T, a i + ∑ i ∈ T, a i := hsdiff.symm
        _ = ∑ i ∈ T, a i + ∑ i ∈ T, a i := by rw [← hEq]
        _ = 2 * (∑ i ∈ T, a i) := by ring
    have htotal : total - a x = ∑ i ∈ S, a i := by
      have herase : ∑ i ∈ S, a i + a x = total := by
        dsimp [S, total]
        exact Finset.sum_erase_add (s := (Finset.univ : Finset ι)) (f := a) (a := x)
          (Finset.mem_univ x)
      rw [← herase]
      ring
    rw [htotal, hsumS]
    exact even_two_mul _
  intro i j
  have h : Even ((total - a j) - (total - a i)) :=
    Even.sub (hremoved_even j) (hremoved_even i)
  convert h using 1
  ring

private lemma putnam_1973_b1_good_div_two {ι : Type*} [DecidableEq ι] {n : ℕ}
    {b : ι → ℤ} (hgood : putnam_1973_b1_good n b) (heven : ∀ x, Even (b x)) :
    putnam_1973_b1_good n (fun x => b x / 2) := by
  intro S hS
  rcases hgood S hS with ⟨T, hTsub, hTcard, hEq⟩
  refine ⟨T, hTsub, hTcard, ?_⟩
  have hleft : 2 * (∑ i ∈ T, b i / 2) = ∑ i ∈ T, b i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Int.two_mul_ediv_two_of_even (heven i))
  have hright : 2 * (∑ i ∈ S \ T, b i / 2) = ∑ i ∈ S \ T, b i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Int.two_mul_ediv_two_of_even (heven i))
  apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
  rw [hleft, hright]
  exact hEq

private def putnam_1973_b1_halves {ι : Type*} (a : ι → ℤ) (base : ι) : ℕ → ι → ℤ
  | 0 => fun x => a x - a base
  | k + 1 => fun x => putnam_1973_b1_halves a base k x / 2

private lemma putnam_1973_b1_halves_invariant
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (a : ι → ℤ) (base : ι)
    (hcard : Fintype.card ι = 2 * n + 1)
    (hgood : putnam_1973_b1_good n a) :
    ∀ k, putnam_1973_b1_good n (putnam_1973_b1_halves a base k) ∧
      putnam_1973_b1_halves a base k base = 0 ∧
      ∀ x, a x - a base = (2 : ℤ)^k * putnam_1973_b1_halves a base k x := by
  intro k
  induction k with
  | zero =>
      constructor
      · simpa [putnam_1973_b1_halves] using putnam_1973_b1_good_sub_const (a := a) hgood (a base)
      constructor
      · simp [putnam_1973_b1_halves]
      · intro x
        simp [putnam_1973_b1_halves]
  | succ k ih =>
      rcases ih with ⟨hgoodk, hbasek, hscalek⟩
      have heven : ∀ x, Even (putnam_1973_b1_halves a base k x) := by
        intro x
        have hdiff := putnam_1973_b1_even_diff (putnam_1973_b1_halves a base k)
          hcard hgoodk x base
        simpa [hbasek] using hdiff
      constructor
      · simpa [putnam_1973_b1_halves] using putnam_1973_b1_good_div_two (n := n) hgoodk heven
      constructor
      · simp [putnam_1973_b1_halves, hbasek]
      · intro x
        calc
          a x - a base = (2 : ℤ)^k * putnam_1973_b1_halves a base k x := hscalek x
          _ = (2 : ℤ)^k * (2 * (putnam_1973_b1_halves a base k x / 2)) := by
            rw [Int.two_mul_ediv_two_of_even (heven x)]
          _ = (2 : ℤ)^(k + 1) * putnam_1973_b1_halves a base (k + 1) x := by
            simp [putnam_1973_b1_halves, pow_succ]
            ring

private lemma putnam_1973_b1_eq_zero_of_forall_two_pow_dvd (d : ℤ)
    (hdiv : ∀ k : ℕ, (2 : ℤ)^k ∣ d) : d = 0 := by
  by_contra hd
  let k : ℕ := d.natAbs + 1
  have hle := Int.natAbs_le_of_dvd_ne_zero (hdiv k) hd
  have hle' : 2 ^ k ≤ d.natAbs := by
    simpa [k, Int.natAbs_pow] using hle
  have hlt : d.natAbs < 2 ^ k := by
    dsimp [k]
    exact (Nat.lt_pow_self (by norm_num : 1 < 2) (n := d.natAbs)).trans_le
      (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_succ d.natAbs))
  exact (not_lt_of_ge hle') hlt

/--
Let $a_1, \dots, a_{2n + 1}$ be a set of integers such that, if any one of them is removed, the remaining ones can be divided into two sets of $n$ integers with equal sums. Prove $a_1 = a_2 = \dots = a_{2n+1}$.
-/
theorem putnam_1973_b1
(n : ℕ)
(a : Finset.Icc 1 (2 * n + 1) → ℤ)
(h_remove : ∀ S : Finset (Finset.Icc 1 (2 * n + 1)), S.card = 2*n → ∃ T, T ⊆ S ∧ T.card = n ∧ ∑ i ∈ T, a i = ∑ i ∈ (S \ T), a i)
: ∀ i j : Finset.Icc 1 (2 * n + 1), a i = a j :=
by
  classical
  have hcard : Fintype.card (Finset.Icc 1 (2 * n + 1)) = 2 * n + 1 := by
    rw [Fintype.card_coe]
    simp [Nat.card_Icc]
  intro i j
  have hdiff : a j - a i = 0 := by
    apply putnam_1973_b1_eq_zero_of_forall_two_pow_dvd
    intro k
    exact ⟨putnam_1973_b1_halves a i k j,
      (putnam_1973_b1_halves_invariant a i hcard h_remove k).2.2 j⟩
  exact (sub_eq_zero.mp hdiff).symm
