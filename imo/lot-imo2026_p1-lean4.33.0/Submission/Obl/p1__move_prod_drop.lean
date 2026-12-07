import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.p1.move_prod_drop`

In a single move the product of the old board equals the product of the new
board times the gcd of the two chosen entries.  A move replaces two entries
`m, n > 1` by `g = gcd m n` and `q = lcm m n / g`, leaving the tail `s`
untouched, so `B = m + n + s` and `B' = g + q + s` (multiset `+`).  Hence

```
B.prod = m * n * s.prod,     B'.prod = g * q * s.prod,
```

and the statement reduces to the number fact `m * n = g * (g * q)`, which
follows from `g * lcm m n = m * n` (`Nat.gcd_mul_lcm`) and `g * q = lcm m n`
(exactness of the quotient, since `g ∣ lcm m n`).
-/

namespace Submission.Obl.p1__move_prod_drop

/-- The second new entry of a move is the exact quotient of the lcm by the
    gcd: `g * (lcm m n / g) = lcm m n`, since `g = gcd m n` divides `lcm m n`
    (via `g ∣ m ∣ lcm m n`). -/
theorem gcd_mul_lcm_div_gcd (m n : ℕ) :
    Nat.gcd m n * (Nat.lcm m n / Nat.gcd m n) = Nat.lcm m n :=
  Nat.mul_div_cancel' (Nat.dvd_trans (Nat.gcd_dvd_left m n) (Nat.dvd_lcm_left m n))

end Submission.Obl.p1__move_prod_drop

theorem Submission.p1.move_prod_drop : ∀ (B B' : IMO2026P1.Board) (m n : ℕ) (s : IMO2026P1.Board), 1 < m → 1 < n → B = m ::ₘ n ::ₘ s → B' = Nat.gcd m n ::ₘ (Nat.lcm m n / Nat.gcd m n) ::ₘ s → B.prod = B'.prod * Nat.gcd m n := by
  intro B B' m n s hm hn hB hB'
  rw [hB, hB']
  -- Both products are the product of the tail `s` times the two entries the
  -- move replaced: `m * n * s.prod` and `g * q * s.prod`.
  rw [Multiset.prod_cons, Multiset.prod_cons, Multiset.prod_cons, Multiset.prod_cons]
  -- The two number facts: `g * lcm m n = m * n` (`Nat.gcd_mul_lcm`) and
  -- `g * q = lcm m n` (exactness of the quotient).
  have hml : Nat.gcd m n * Nat.lcm m n = m * n := Nat.gcd_mul_lcm m n
  have hgq : Nat.gcd m n * (Nat.lcm m n / Nat.gcd m n) = Nat.lcm m n :=
    Submission.Obl.p1__move_prod_drop.gcd_mul_lcm_div_gcd m n
  calc m * (n * s.prod)
      _ = (m * n) * s.prod := by rw [← Nat.mul_assoc]
      _ = (Nat.gcd m n * Nat.lcm m n) * s.prod := by rw [← hml]
      _ = (Nat.lcm m n * s.prod) * Nat.gcd m n := by ring
      _ = ((Nat.gcd m n * (Nat.lcm m n / Nat.gcd m n)) * s.prod) * Nat.gcd m n := by
        rw [hgq]
      _ = (Nat.gcd m n * ((Nat.lcm m n / Nat.gcd m n) * s.prod)) * Nat.gcd m n := by
        rw [Nat.mul_assoc (n := Nat.gcd m n) (m := Nat.lcm m n / Nat.gcd m n) (k := s.prod)]
