import Mathlib

private lemma putnam_1987_a2_digits_len_eq_of_pow_le_lt {m n : ℕ}
    (hlo : 10 ^ m ≤ n) (hhi : n < 10 ^ (m + 1)) :
    (Nat.digits 10 n).length = m + 1 := by
  have hb : 1 < 10 := by norm_num
  have hle : (Nat.digits 10 n).length ≤ m + 1 :=
    (Nat.digits_length_le_iff hb n).2 hhi
  have hlt : m < (Nat.digits 10 n).length :=
    (Nat.lt_digits_length_iff hb n).2 hlo
  omega

private lemma putnam_1987_a2_seqind_le_bound
    (seqind : ℕ → ℕ)
    (hseqind1 : seqind 1 = 1)
    (hseqind_rec : ∀ i ≥ 2,
      seqind i = seqind (i - 1) + (Nat.digits 10 (i - 1)).length)
    {N D : ℕ}
    (hN : 1 ≤ N)
    (hlen : ∀ i, 1 ≤ i → i < N → (Nat.digits 10 i).length ≤ D) :
    seqind N ≤ 1 + (N - 1) * D := by
  induction N with
  | zero => omega
  | succ N ih =>
      cases N with
      | zero =>
          simp [hseqind1]
      | succ n =>
          have hrec := hseqind_rec (n + 2) (by omega)
          have hpred : n + 2 - 1 = n + 1 := by omega
          have hprev : seqind (n + 1) ≤ 1 + ((n + 1) - 1) * D := by
            apply ih
            · omega
            · intro i hi hlt
              exact hlen i hi (by omega)
          have hlen_prev : (Nat.digits 10 (n + 1)).length ≤ D :=
            hlen (n + 1) (by omega) (by omega)
          calc
            seqind (Nat.succ (Nat.succ n))
                = seqind (n + 1) + (Nat.digits 10 (n + 1)).length := by
                    simpa [hpred, Nat.succ_eq_add_one, add_assoc, add_comm, add_left_comm]
                      using hrec
            _ ≤ (1 + ((n + 1) - 1) * D) + D :=
                    Nat.add_le_add hprev hlen_prev
            _ = 1 + ((Nat.succ (Nat.succ n)) - 1) * D := by
                    simp [Nat.succ_eq_add_one]
                    ring

private lemma putnam_1987_a2_seqind_add_in_block
    (seqind : ℕ → ℕ)
    (hseqind_rec : ∀ i ≥ 2,
      seqind i = seqind (i - 1) + (Nat.digits 10 (i - 1)).length)
    {a d t : ℕ}
    (ha : 1 ≤ a)
    (hlen : ∀ s, s < t → (Nat.digits 10 (a + s)).length = d) :
    seqind (a + t) = seqind a + t * d := by
  induction t with
  | zero => simp
  | succ t ih =>
      have hrec := hseqind_rec (a + Nat.succ t) (by omega)
      have hpred : a + Nat.succ t - 1 = a + t := by omega
      have hlen_t : (Nat.digits 10 (a + t)).length = d := hlen t (by omega)
      have ih' : seqind (a + t) = seqind a + t * d := by
        apply ih
        intro s hs
        exact hlen s (by omega)
      calc
        seqind (a + Nat.succ t)
            = seqind (a + t) + (Nat.digits 10 (a + t)).length := by
            simpa [hpred] using hrec
        _ = seqind a + Nat.succ t * d := by
            rw [ih', hlen_t]
            simp [Nat.succ_eq_add_one]
            ring

abbrev putnam_1987_a2_solution : ℕ := 1984
-- 1984
/--
The sequence of digits $123456789101112131415161718192021 \dots$ is obtained by writing the positive integers in order. If the $10^n$-th digit in this sequence occurs in the part of the sequence in which the $m$-digit numbers are placed, define $f(n)$ to be $m$. For example, $f(2)=2$ because the $100$th digit enters the sequence in the placement of the two-digit integer $55$. Find, with proof, $f(1987)$.
-/
theorem putnam_1987_a2
    (seqind seqsize f : ℕ → ℕ)
    (hseqind : seqind 1 = 1 ∧ ∀ i ≥ 2, seqind i = seqind (i - 1) + (Nat.digits 10 (i - 1)).length)
    (hseqsize : ∀ i ≥ 1, ∀ j : Fin ((Nat.digits 10 i).length), seqsize (seqind i + j) = (Nat.digits 10 i).length)
    (hf : ∀ n : ℕ, f n = seqsize (10 ^ n)) :
    f 1987 = putnam_1987_a2_solution :=
  by
  rcases hseqind with ⟨hseqind1, hseqind_rec⟩
  let a : ℕ := 10 ^ 1983
  let target : ℕ := 10 ^ 1987
  let start : ℕ := seqind a
  let D : ℕ := target - start
  let q : ℕ := D / 1984
  let r : ℕ := D % 1984
  let i : ℕ := a + q
  have ha : 1 ≤ a := by
    change 1 ≤ 10 ^ 1983
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 1983 (by norm_num : (10 : ℕ) ≠ 0))
  have htarget_eq : target = 10000 * a := by
    change 10 ^ 1987 = 10000 * 10 ^ 1983
    calc
      10 ^ 1987 = 10 ^ (1983 + 4) := by norm_num
      _ = 10 ^ 1983 * 10 ^ 4 := by rw [pow_add]
      _ = 10000 * 10 ^ 1983 := by norm_num [mul_comm]
  have hpow_next : 10 ^ (1983 + 1) = 10 * a := by
    change 10 ^ (1983 + 1) = 10 * 10 ^ 1983
    calc
      10 ^ (1983 + 1) = 10 ^ 1983 * 10 ^ 1 := by rw [pow_add]
      _ = 10 * 10 ^ 1983 := by norm_num [mul_comm]
  have hstart_bound : start ≤ 1 + (a - 1) * 1983 := by
    dsimp [start]
    apply putnam_1987_a2_seqind_le_bound seqind hseqind1 hseqind_rec ha
    intro k _ hklt
    change k < 10 ^ 1983 at hklt
    exact (Nat.digits_length_le_iff (by norm_num : 1 < 10) k).2 hklt
  have hstart_le_target : start ≤ target := by
    calc
      start ≤ 1 + (a - 1) * 1983 := hstart_bound
      _ ≤ 10000 * a := by nlinarith [Nat.sub_le a 1]
      _ = target := htarget_eq.symm
  have hD_lt_block : D < (9 * a) * 1984 := by
    have hD_le : D ≤ target := by
      dsimp [D]
      exact Nat.sub_le target start
    have htarget_lt : target < (9 * a) * 1984 := by
      rw [htarget_eq]
      nlinarith
    exact lt_of_le_of_lt hD_le htarget_lt
  have hq_lt : q < 9 * a := by
    dsimp [q]
    exact (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 1984)).2 hD_lt_block
  have hlen_block : ∀ s, s < q → (Nat.digits 10 (a + s)).length = 1984 := by
    intro s hs
    have hlo : 10 ^ 1983 ≤ a + s := by
      change 10 ^ 1983 ≤ 10 ^ 1983 + s
      omega
    have hs_lt : s < 9 * a := lt_trans hs hq_lt
    have hhi : a + s < 10 ^ (1983 + 1) := by
      rw [hpow_next]
      nlinarith
    exact
      (putnam_1987_a2_digits_len_eq_of_pow_le_lt (m := 1983) (n := a + s) hlo hhi).trans
        (by norm_num)
  have hseqind_i : seqind i = seqind a + q * 1984 := by
    dsimp [i]
    exact putnam_1987_a2_seqind_add_in_block seqind hseqind_rec ha hlen_block
  have hi_len : (Nat.digits 10 i).length = 1984 := by
    have hlo : 10 ^ 1983 ≤ i := by
      change 10 ^ 1983 ≤ 10 ^ 1983 + q
      omega
    have hhi : i < 10 ^ (1983 + 1) := by
      change a + q < 10 ^ (1983 + 1)
      rw [hpow_next]
      nlinarith
    exact (putnam_1987_a2_digits_len_eq_of_pow_le_lt (m := 1983) (n := i) hlo hhi).trans
      (by norm_num)
  have hi_ge_one : i ≥ 1 := by
    dsimp [i]
    omega
  have hr_lt : r < 1984 := by
    dsimp [r]
    exact Nat.mod_lt D (by norm_num : 0 < 1984)
  have htarget_pos : target = seqind i + r := by
    have hstart_add_D : start + D = target := by
      rw [add_comm]
      dsimp [D, start]
      exact Nat.sub_add_cancel hstart_le_target
    have hdivmod : q * 1984 + r = D := by
      dsimp [q, r]
      exact Nat.div_add_mod' D 1984
    calc
      target = seqind a + D := by
        change target = start + D
        exact hstart_add_D.symm
      _ = seqind a + (q * 1984 + r) := by rw [hdivmod]
      _ = seqind a + q * 1984 + r := by ring
      _ = seqind i + r := by rw [hseqind_i]
  let j : Fin ((Nat.digits 10 i).length) := ⟨r, by simpa [hi_len] using hr_lt⟩
  have htarget_j : 10 ^ 1987 = seqind i + (j : ℕ) := by
    change target = seqind i + r
    exact htarget_pos
  have hsize : seqsize (seqind i + (j : ℕ)) = 1984 := by
    simpa [hi_len] using hseqsize i hi_ge_one j
  calc
    f 1987 = seqsize (10 ^ 1987) := hf 1987
    _ = seqsize (seqind i + (j : ℕ)) := by rw [htarget_j]
    _ = 1984 := hsize
    _ = putnam_1987_a2_solution := rfl
