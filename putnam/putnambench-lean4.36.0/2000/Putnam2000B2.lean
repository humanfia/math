import Mathlib

open Topology Filter Nat

/--
Prove that the expression
\[
\frac{gcd(m,n)}{n}\binom{n}{m}
\]
is an integer for all pairs of integers $n\geq m\geq 1$.
-/
theorem putnam_2000_b2
: (∀ m n : ℕ, m ≥ 1 → n ≥ m → n ∣ Nat.gcd m n * Nat.choose n m) :=
by
  intro m n hm hn
  let g := Nat.gcd m n
  let q := n / g
  let r := m / g
  have hn_one : 1 ≤ n := le_trans hm hn
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn_one
  have hg_pos : 0 < g := by
    simpa [g] using Nat.gcd_pos_of_pos_right m hn_pos
  have hchoose :
      n * Nat.choose (n - 1) (m - 1) = Nat.choose n m * m := by
    have hn_sub : n - 1 + 1 = n := Nat.sub_add_cancel hn_one
    have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm
    simpa [hn_sub, hm_sub] using Nat.add_one_mul_choose_eq (n - 1) (m - 1)
  have hn_dvd : n ∣ Nat.choose n m * m :=
    ⟨Nat.choose (n - 1) (m - 1), hchoose.symm⟩
  have hn_eq : n = g * q := by
    simpa [g, q, mul_comm] using (Nat.div_mul_cancel (Nat.gcd_dvd_right m n)).symm
  have hm_eq : m = g * r := by
    simpa [g, r, mul_comm] using (Nat.div_mul_cancel (Nat.gcd_dvd_left m n)).symm
  have hq_dvd :
      q ∣ Nat.choose n m * r := by
    apply Nat.dvd_of_mul_dvd_mul_left hg_pos
    simpa [hn_eq, hm_eq, mul_assoc, mul_left_comm, mul_comm] using hn_dvd
  have hcop : q.Coprime r := by
    simpa [g, q, r] using (Nat.coprime_div_gcd_div_gcd (m := m) (n := n) hg_pos).symm
  have hq_choose : q ∣ Nat.choose n m :=
    (hcop.dvd_mul_right).1 hq_dvd
  conv_lhs => rw [hn_eq]
  simpa [g] using Nat.mul_dvd_mul_left g hq_choose
