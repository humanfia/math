import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.p1.exp_gcd_invariant`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.p1__exp_gcd_invariant`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/p1__exp_gcd_invariant/`
belong to this obligation.

Idea (the local invariant (I) of the parent's Hole 3 proof).  A move replaces the
chosen pair `m, n` (both `> 1`) by `g = gcd m n` and `q = lcm m n / g`, leaving
the tail `s` untouched.  For a fixed `p`, write `α = m.factorization p`,
`β = n.factorization p` and `T` for the `gcd` of the `p`-exponents of the tail.
The `gcd` of the whole multiset of exponents is

```
gcd (m,n,s) :  α.gcd (β.gcd T)
gcd (g,q,s) :  (v_p g).gcd ((v_p q).gcd T)
```

and the factorization of a `gcd`/`lcm`/exact quotient is the pointwise
inf/sup/difference of the factorizations, so

```
v_p g = min α β,        v_p q = max α β - min α β,
```

while the Euclidean step gives `gcd (min α β) (max α β - min α β) = gcd α β`,
and associativity/commutativity of `gcd` does the rest.
-/

namespace Submission.Obl.p1__exp_gcd_invariant

/-- Euclidean step in the two exponents: replacing the pair of exponents
    `{a, b}` by `{min a b, max a b - min a b}` (what a move does to a pair of
    entries, pointwise in every prime) does not change their `gcd`. -/
theorem gcd_min_sub_max (a b : ℕ) : (min a b).gcd (max a b - min a b) = a.gcd b := by
  -- `gcd a (b - a) = gcd a b` for `a ≤ b`, by antisymmetry of mutual divisibility:
  -- each of the two `gcd`s divides both `a` and `b`, hence the other.
  have gcd_sub_self (a b : ℕ) (hab : a ≤ b) : a.gcd (b - a) = a.gcd b := by
    apply Nat.dvd_antisymm
    · -- `a.gcd (b - a)` divides `a` and `b - a`, hence `a + (b - a) = b`.
      have h₁ : a.gcd (b - a) ∣ a := Nat.gcd_dvd_left _ _
      have h₂ : a.gcd (b - a) ∣ b - a := Nat.gcd_dvd_right _ _
      have h₃ : a.gcd (b - a) ∣ b := by
        conv =>
          rhs
          rw [← Nat.add_sub_of_le hab]
        exact Nat.dvd_add h₁ h₂
      exact Nat.dvd_gcd h₁ h₃
    · -- `a.gcd b` divides `a` and `b`, hence `b - a`.
      have h₁ : a.gcd b ∣ a := Nat.gcd_dvd_left _ _
      have h₂ : a.gcd b ∣ b := Nat.gcd_dvd_right _ _
      have h₃ : a.gcd b ∣ b - a := Nat.dvd_sub h₂ h₁
      exact Nat.dvd_gcd h₁ h₃
  cases le_total a b with
  | inl hab => -- `a ≤ b`: `min a b = a`, `max a b = b`.
    rw [min_eq_left hab, max_eq_right hab]
    exact gcd_sub_self a b hab
  | inr hab => -- `b ≤ a`: `min a b = b`, `max a b = a`.
    rw [min_eq_right hab, max_eq_left hab]
    rw [gcd_sub_self b a hab, Nat.gcd_comm]
end Submission.Obl.p1__exp_gcd_invariant

theorem Submission.p1.exp_gcd_invariant : ∀ (p : ℕ) (B B' : IMO2026P1.Board), IMO2026P1.Move B B' → (B.map (fun a => a.factorization p)).gcd = (B'.map (fun a => a.factorization p)).gcd := by
  intro p B B' hMove
  obtain ⟨m, n, s, hm, hn, hB, hB'⟩ := hMove
  let g := Nat.gcd m n
  let q := Nat.lcm m n / g
  have hb' : B' = g ::ₘ q ::ₘ s := by simpa [g, q] using hB'
  rw [hB, hb']
  -- `(a ::ₘ b ::ₘ t).map f .gcd = (f a).gcd ((f b).gcd (t.map f).gcd)`, for both sides.
  -- `GCDMonoid.gcd` on `ℕ` is `Nat.gcd`, by which name we reason from now on.
  simp only [Multiset.map_cons, Multiset.gcd_cons, gcd_eq_nat_gcd]
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  -- The `p`-exponent of the new entries, in terms of `α = m.factorization p`,
  -- `β = n.factorization p`: the factorization of a gcd is the pointwise inf,
  -- of a lcm the pointwise sup, of an exact quotient the pointwise difference.
  have hgf : g.factorization p = min (m.factorization p) (n.factorization p) := by
    have hgfac : g.factorization = m.factorization ⊓ n.factorization :=
      by simpa [g] using Nat.factorization_gcd hm0 hn0
    rw [hgfac, Finsupp.inf_apply]
  have hlcm_dvd : g ∣ Nat.lcm m n :=
    Nat.dvd_trans (Nat.gcd_dvd_left m n) (Nat.dvd_lcm_left m n)
  have hqf : q.factorization p =
      max (m.factorization p) (n.factorization p) - min (m.factorization p) (n.factorization p) := by
    have hqfac : q.factorization = (Nat.lcm m n).factorization - g.factorization :=
      by simpa [q, g] using Nat.factorization_div hlcm_dvd
    have hlcmfac : (Nat.lcm m n).factorization = m.factorization ⊔ n.factorization :=
      by simpa using Nat.factorization_lcm hm0 hn0
    rw [hqfac, Finsupp.tsub_apply, hlcmfac, Finsupp.sup_apply, hgf]
  -- Both sides reorganise by associativity to `gcd (gcd α β) T`: the left one
  -- with `α, β`, the right one with `min α β, max α β - min α β`, and the
  -- Euclidean step identifies the two inner gcds.
  rw [hgf, hqf, ← Nat.gcd_assoc, ← Nat.gcd_assoc, Submission.Obl.p1__exp_gcd_invariant.gcd_min_sub_max]
