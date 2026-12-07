import Mathlib

open Topology Filter Nat Function

private lemma putnam_1992_a5_count_ofFn_get_eq_card {n : ℕ} (f : Fin n → ℕ) :
    (List.ofFn f).count 1 = ((Finset.univ : Finset (Fin n)).filter (fun i => f i = 1)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.ofFn_succ]
      rw [Fin.card_filter_univ_succ]
      rw [List.count_cons]
      rw [ih]
      by_cases h : f 0 = 1 <;> simp [h, add_comm]

private lemma putnam_1992_a5_ncard_ones_eq_count (l : List ℕ) :
    {i | l.get i = 1}.ncard = l.count 1 := by
  calc
    {i | l.get i = 1}.ncard =
        ((Finset.univ : Finset (Fin l.length)).filter (fun i => l.get i = 1)).card := by
      rw [Set.ncard_eq_toFinset_card]
      simp
    _ = (List.ofFn l.get).count 1 := (putnam_1992_a5_count_ofFn_get_eq_card l.get).symm
    _ = l.count 1 := by rw [List.ofFn_get]

private def putnam_1992_a5_tm (n : ℕ) : ℕ :=
  ite (Even ((digits 2 n).count 1)) 0 1

private lemma putnam_1992_a5_tm_even (n : ℕ) :
    putnam_1992_a5_tm (2 * n) = putnam_1992_a5_tm n := by
  cases n with
  | zero => simp [putnam_1992_a5_tm]
  | succ n =>
      unfold putnam_1992_a5_tm
      rw [Nat.digits_base_mul (by norm_num : 1 < 2) (Nat.succ_pos n)]
      simp [List.count_cons]

private lemma putnam_1992_a5_tm_odd (n : ℕ) :
    putnam_1992_a5_tm (2 * n + 1) = 1 - putnam_1992_a5_tm n := by
  unfold putnam_1992_a5_tm
  have hd : digits 2 (2 * n + 1) = 1 :: digits 2 n := by
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, mul_comm, two_mul]
      using Nat.digits_add 2 (by norm_num : 1 < 2) 1 n (by norm_num)
        (Or.inl (by norm_num : (1 : ℕ) ≠ 0))
  rw [hd]
  simp [Nat.even_add_one]
  by_cases h : Even ((digits 2 n).count 1) <;> simp [h]

private lemma putnam_1992_a5_tm_zero_or_one (n : ℕ) :
    putnam_1992_a5_tm n = 0 ∨ putnam_1992_a5_tm n = 1 := by
  unfold putnam_1992_a5_tm
  split <;> simp

private def putnam_1992_a5_tb (n : ℕ) : Bool :=
  decide (putnam_1992_a5_tm n = 1)

private lemma putnam_1992_a5_tb_even (n : ℕ) :
    putnam_1992_a5_tb (2 * n) = putnam_1992_a5_tb n := by
  simp [putnam_1992_a5_tb, putnam_1992_a5_tm_even]

private lemma putnam_1992_a5_tb_odd (n : ℕ) :
    putnam_1992_a5_tb (2 * n + 1) = ! putnam_1992_a5_tb n := by
  unfold putnam_1992_a5_tb
  rw [putnam_1992_a5_tm_odd]
  rcases putnam_1992_a5_tm_zero_or_one n with h | h <;> simp [h]

private lemma putnam_1992_a5_tb_adjacent_even_ne (n : ℕ) :
    putnam_1992_a5_tb (2 * n) ≠ putnam_1992_a5_tb (2 * n + 1) := by
  rw [putnam_1992_a5_tb_even, putnam_1992_a5_tb_odd]
  cases putnam_1992_a5_tb n <;> simp

private lemma putnam_1992_a5_tb_no_three_eq (n : ℕ) :
    ¬(putnam_1992_a5_tb n = putnam_1992_a5_tb (n + 1) ∧
      putnam_1992_a5_tb (n + 1) = putnam_1992_a5_tb (n + 2)) := by
  intro h
  rcases Nat.even_or_odd n with hn | hn
  · rcases hn with ⟨r, hr⟩
    have : putnam_1992_a5_tb (2 * r) = putnam_1992_a5_tb (2 * r + 1) := by
      simpa [hr, two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h.1
    exact putnam_1992_a5_tb_adjacent_even_ne r this
  · rcases hn with ⟨r, hr⟩
    have : putnam_1992_a5_tb (2 * (r + 1)) = putnam_1992_a5_tb (2 * (r + 1) + 1) := by
      simpa [hr, two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h.2
    exact putnam_1992_a5_tb_adjacent_even_ne (r + 1) this

private lemma putnam_1992_a5_bool_not_cycle {a b c : Bool}
    (h0 : a = !b) (h1 : a = !c) (h2 : b = !c) : False := by
  cases a <;> cases b <;> cases c <;> simp at h0 h1 h2

private lemma putnam_1992_a5_bool_not_cycle₂ {b c d : Bool}
    (hcd : c = !d) (hbc : b = !c) (hbd : b = !d) : False := by
  cases b <;> cases c <;> cases d <;> simp at hcd hbc hbd

private lemma putnam_1992_a5_bool_eq_of_eq_not_eq_not {a b c : Bool}
    (h1 : a = !b) (h2 : c = !b) : a = c := by
  cases a <;> cases b <;> cases c <;> simp at h1 h2 ⊢

private def putnam_1992_a5_bad (k m : ℕ) : Prop :=
  ∀ j ≤ m - 1,
    putnam_1992_a5_tb (k + j) = putnam_1992_a5_tb (k + m + j) ∧
    putnam_1992_a5_tb (k + m + j) = putnam_1992_a5_tb (k + 2 * m + j)

private lemma putnam_1992_a5_bad_even_period {k q : ℕ} (hk : 0 < k) (hq : 0 < q)
    (hbad : putnam_1992_a5_bad k (2 * q)) :
    ∃ k' > 0, putnam_1992_a5_bad k' q := by
  rcases Nat.even_or_odd k with hkpar | hkpar
  · rcases hkpar with ⟨r, hr⟩
    have hrpos : 0 < r := by omega
    refine ⟨r, hrpos, ?_⟩
    intro j hj
    have hJ : 2 * j ≤ 2 * q - 1 := by omega
    have h := hbad (2 * j) hJ
    constructor
    · have h1 : putnam_1992_a5_tb (2 * (r + j)) = putnam_1992_a5_tb (2 * (r + q + j)) := by
        convert h.1 using 1 <;> rw [hr] <;> ring_nf
      simpa [putnam_1992_a5_tb_even] using h1
    · have h2 : putnam_1992_a5_tb (2 * (r + q + j)) =
          putnam_1992_a5_tb (2 * (r + 2 * q + j)) := by
        convert h.2 using 1 <;> rw [hr] <;> ring_nf
      simpa [putnam_1992_a5_tb_even] using h2
  · rcases hkpar with ⟨r, hr⟩
    refine ⟨r + 1, by omega, ?_⟩
    intro j hj
    have hJ : 2 * j + 1 ≤ 2 * q - 1 := by omega
    have h := hbad (2 * j + 1) hJ
    constructor
    · have h1 : putnam_1992_a5_tb (2 * (r + 1 + j)) =
          putnam_1992_a5_tb (2 * (r + 1 + q + j)) := by
        convert h.1 using 1 <;> rw [hr] <;> ring_nf
      simpa [putnam_1992_a5_tb_even, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1
    · have h2 : putnam_1992_a5_tb (2 * (r + 1 + q + j)) =
          putnam_1992_a5_tb (2 * (r + 1 + 2 * q + j)) := by
        convert h.2 using 1 <;> rw [hr] <;> ring_nf
      simpa [putnam_1992_a5_tb_even, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2

private lemma putnam_1992_a5_bad_odd_period {k q : ℕ} (_hk : 0 < k)
    (hbad : putnam_1992_a5_bad k (2 * q + 1)) : False := by
  rcases q with _ | q1
  · have h := hbad 0 (by omega)
    exact putnam_1992_a5_tb_no_three_eq k (by simpa [putnam_1992_a5_bad] using h)
  · rcases q1 with _ | q2
    · rcases Nat.even_or_odd k with hkpar | hkpar
      · rcases hkpar with ⟨r, hr⟩
        have h0 := hbad 0 (by norm_num)
        have h1 := hbad 1 (by norm_num)
        have h2 := hbad 2 (by norm_num)
        have e0 : putnam_1992_a5_tb r = ! putnam_1992_a5_tb (r + 1) := by
          have hx : putnam_1992_a5_tb (2 * r) = putnam_1992_a5_tb (2 * (r + 1) + 1) := by
            convert h0.1 using 1 <;> rw [hr] <;> ring_nf
          simpa [putnam_1992_a5_tb_even, putnam_1992_a5_tb_odd] using hx
        have e1 : putnam_1992_a5_tb r = ! putnam_1992_a5_tb (r + 2) := by
          have hx : putnam_1992_a5_tb (2 * r + 1) = putnam_1992_a5_tb (2 * (r + 2)) := by
            convert h1.1 using 1 <;> rw [hr] <;> ring_nf
          simpa [putnam_1992_a5_tb_even, putnam_1992_a5_tb_odd] using hx
        have e2 : putnam_1992_a5_tb (r + 1) = ! putnam_1992_a5_tb (r + 2) := by
          have hx : putnam_1992_a5_tb (2 * (r + 1)) = putnam_1992_a5_tb (2 * (r + 2) + 1) := by
            convert h2.1 using 1 <;> rw [hr] <;> ring_nf
          simpa [putnam_1992_a5_tb_even, putnam_1992_a5_tb_odd] using hx
        exact putnam_1992_a5_bool_not_cycle e0 e1 e2
      · rcases hkpar with ⟨r, hr⟩
        have h0 := hbad 0 (by norm_num)
        have h1 := hbad 1 (by norm_num)
        have h2 := hbad 2 (by norm_num)
        have e0b : putnam_1992_a5_tb (r + 2) = ! putnam_1992_a5_tb (r + 3) := by
          have hx : putnam_1992_a5_tb (2 * (r + 2)) = putnam_1992_a5_tb (2 * (r + 3) + 1) := by
            convert h0.2 using 1 <;> rw [hr] <;> ring_nf
          simpa [putnam_1992_a5_tb_even, putnam_1992_a5_tb_odd] using hx
        have e1 : putnam_1992_a5_tb (r + 1) = ! putnam_1992_a5_tb (r + 2) := by
          have hx : putnam_1992_a5_tb (2 * (r + 1)) = putnam_1992_a5_tb (2 * (r + 2) + 1) := by
            convert h1.1 using 1 <;> rw [hr] <;> ring_nf
          simpa [putnam_1992_a5_tb_even, putnam_1992_a5_tb_odd] using hx
        have e2 : putnam_1992_a5_tb (r + 1) = ! putnam_1992_a5_tb (r + 3) := by
          have hx : putnam_1992_a5_tb (2 * (r + 1) + 1) = putnam_1992_a5_tb (2 * (r + 3)) := by
            convert h2.1 using 1 <;> rw [hr] <;> ring_nf
          simpa [putnam_1992_a5_tb_even, putnam_1992_a5_tb_odd] using hx
        exact putnam_1992_a5_bool_not_cycle₂ e0b e1 e2
    · change putnam_1992_a5_bad k (2 * (q2 + 2) + 1) at hbad
      rcases Nat.even_or_odd k with hkpar | hkpar
      · rcases hkpar with ⟨r, hr⟩
        have h1 := hbad 1 (by omega)
        have h2 := hbad 2 (by omega)
        have h3 := hbad 3 (by omega)
        have h4 := hbad 4 (by omega)
        have e1 : putnam_1992_a5_tb r = ! putnam_1992_a5_tb (r + (q2 + 2) + 1) := by
          have hx : putnam_1992_a5_tb (2 * r + 1) =
              putnam_1992_a5_tb (2 * (r + (q2 + 2) + 1)) := by
            convert h1.1 using 1 <;> rw [hr] <;> ring_nf
          simpa [putnam_1992_a5_tb_even, putnam_1992_a5_tb_odd] using hx
        have e2 : putnam_1992_a5_tb (r + 1) = ! putnam_1992_a5_tb (r + (q2 + 2) + 1) := by
          have hx : putnam_1992_a5_tb (2 * (r + 1)) =
              putnam_1992_a5_tb (2 * (r + (q2 + 2) + 1) + 1) := by
            convert h2.1 using 1 <;> rw [hr] <;> ring_nf
          simpa [putnam_1992_a5_tb_even, putnam_1992_a5_tb_odd] using hx
        have e3 : putnam_1992_a5_tb (r + 1) = ! putnam_1992_a5_tb (r + (q2 + 2) + 2) := by
          have hx : putnam_1992_a5_tb (2 * (r + 1) + 1) =
              putnam_1992_a5_tb (2 * (r + (q2 + 2) + 2)) := by
            convert h3.1 using 1 <;> rw [hr] <;> ring_nf
          simpa [putnam_1992_a5_tb_even, putnam_1992_a5_tb_odd] using hx
        have e4 : putnam_1992_a5_tb (r + 2) = ! putnam_1992_a5_tb (r + (q2 + 2) + 2) := by
          have hx : putnam_1992_a5_tb (2 * (r + 2)) =
              putnam_1992_a5_tb (2 * (r + (q2 + 2) + 2) + 1) := by
            convert h4.1 using 1 <;> rw [hr] <;> ring_nf
          simpa [putnam_1992_a5_tb_even, putnam_1992_a5_tb_odd] using hx
        exact putnam_1992_a5_tb_no_three_eq r
          ⟨putnam_1992_a5_bool_eq_of_eq_not_eq_not e1 e2,
            by simpa [Nat.add_assoc] using putnam_1992_a5_bool_eq_of_eq_not_eq_not e3 e4⟩
      · rcases hkpar with ⟨r, hr⟩
        have h0 := hbad 0 (by omega)
        have h1 := hbad 1 (by omega)
        have h2 := hbad 2 (by omega)
        have h3 := hbad 3 (by omega)
        have e0 : putnam_1992_a5_tb r = ! putnam_1992_a5_tb (r + (q2 + 2) + 1) := by
          have hx : putnam_1992_a5_tb (2 * r + 1) =
              putnam_1992_a5_tb (2 * (r + (q2 + 2) + 1)) := by
            convert h0.1 using 1
            all_goals rw [hr]
            any_goals ring_nf
          simpa [putnam_1992_a5_tb_even, putnam_1992_a5_tb_odd] using hx
        have e1 : putnam_1992_a5_tb (r + 1) = ! putnam_1992_a5_tb (r + (q2 + 2) + 1) := by
          have hx : putnam_1992_a5_tb (2 * (r + 1)) =
              putnam_1992_a5_tb (2 * (r + (q2 + 2) + 1) + 1) := by
            convert h1.1 using 1 <;> rw [hr] <;> ring_nf
          simpa [putnam_1992_a5_tb_even, putnam_1992_a5_tb_odd] using hx
        have e2 : putnam_1992_a5_tb (r + 1) = ! putnam_1992_a5_tb (r + (q2 + 2) + 2) := by
          have hx : putnam_1992_a5_tb (2 * (r + 1) + 1) =
              putnam_1992_a5_tb (2 * (r + (q2 + 2) + 2)) := by
            convert h2.1 using 1 <;> rw [hr] <;> ring_nf
          simpa [putnam_1992_a5_tb_even, putnam_1992_a5_tb_odd] using hx
        have e3 : putnam_1992_a5_tb (r + 2) = ! putnam_1992_a5_tb (r + (q2 + 2) + 2) := by
          have hx : putnam_1992_a5_tb (2 * (r + 2)) =
              putnam_1992_a5_tb (2 * (r + (q2 + 2) + 2) + 1) := by
            convert h3.1 using 1 <;> rw [hr] <;> ring_nf
          simpa [putnam_1992_a5_tb_even, putnam_1992_a5_tb_odd] using hx
        exact putnam_1992_a5_tb_no_three_eq r
          ⟨putnam_1992_a5_bool_eq_of_eq_not_eq_not e0 e1,
            by simpa [Nat.add_assoc] using putnam_1992_a5_bool_eq_of_eq_not_eq_not e2 e3⟩

private theorem putnam_1992_a5_tb_no_bad :
    ∀ m, 0 < m → ∀ k, 0 < k → ¬ putnam_1992_a5_bad k m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro hm k hk hbad
      rcases Nat.even_or_odd m with hmEven | hmOdd
      · rcases hmEven with ⟨q, hq⟩
        have hm2 : m = 2 * q := by omega
        have hqpos : 0 < q := by omega
        have hq_lt : q < m := by omega
        have hbade : putnam_1992_a5_bad k (2 * q) := by simpa [hm2] using hbad
        rcases putnam_1992_a5_bad_even_period hk hqpos hbade with ⟨k', hk', hbad'⟩
        exact ih q hq_lt hqpos k' hk' hbad'
      · rcases hmOdd with ⟨q, hq⟩
        have hbadodd : putnam_1992_a5_bad k (2 * q + 1) := by simpa [hq] using hbad
        exact putnam_1992_a5_bad_odd_period hk hbadodd

private theorem putnam_1992_a5_tb_no_cube :
    ¬∃ k > 0, ∃ m > 0, putnam_1992_a5_bad k m := by
  rintro ⟨k, hk, m, hm, hbad⟩
  exact putnam_1992_a5_tb_no_bad m hm k hk hbad

/--
For each positive integer $n$, let $a_n = 0$ (or $1$) if the number of $1$'s in the binary representation of $n$ is even (or odd), respectively. Show that there do not exist positive integers $k$ and $m$ such that
\[
a_{k+j} = a_{k+m+j} = a_{k+2m+j},
\]
for $0 \leq j \leq m-1$.
-/
theorem putnam_1992_a5
  (a : ℕ → ℕ)
  (ha : a = fun n ↦ ite (Even {i | (digits 2 n).get i = 1}.ncard) 0 1) :
  ¬∃ k > 0, ∃ m > 0, ∀ j ≤ m - 1,
    a (k + j) = a (k + m + j) ∧ a (k + m + j) = a (k + 2 * m + j) :=
by
  intro h
  rcases h with ⟨k, hk, m, hm, hcube⟩
  have ha_tm : ∀ n, a n = putnam_1992_a5_tm n := by
    intro n
    rw [ha]
    unfold putnam_1992_a5_tm
    change (if Even {i | (digits 2 n).get i = 1}.ncard then 0 else 1) =
      if Even (List.count 1 (digits 2 n)) then 0 else 1
    rw [putnam_1992_a5_ncard_ones_eq_count (digits 2 n)]
  have hbad : putnam_1992_a5_bad k m := by
    intro j hj
    have h := hcube j hj
    constructor
    · have htm : putnam_1992_a5_tm (k + j) = putnam_1992_a5_tm (k + m + j) := by
        rw [← ha_tm (k + j), ← ha_tm (k + m + j)]
        exact h.1
      simp [putnam_1992_a5_tb, htm]
    · have htm : putnam_1992_a5_tm (k + m + j) = putnam_1992_a5_tm (k + 2 * m + j) := by
        rw [← ha_tm (k + m + j), ← ha_tm (k + 2 * m + j)]
        exact h.2
      simp [putnam_1992_a5_tb, htm]
  exact putnam_1992_a5_tb_no_cube ⟨k, hk, m, hm, hbad⟩
