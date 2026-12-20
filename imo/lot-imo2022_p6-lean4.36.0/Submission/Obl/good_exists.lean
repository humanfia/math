import Mathlib
import ChallengeDeps
import Submission.Obl.good_of_cert
import Submission.Obl.base_certs
import Submission.Obl.step_first_half
import Submission.Obl.step_second_half
set_option linter.unusedVariables false

/-!
# `Submission.good_exists`

The glue of the split: `base_certs` gives the certified boards of orders 1 to 10 (with
the canonical state at order 10), the two step children extend a certified board of
order `n >= 10` with the canonical state to one of order `n+1`, and `good_of_cert`
turns a certified board into the required Nordic square.  The helper definitions below
spell out the certificate and the canonical state used by the children's statements.
-/

namespace Submission.Obl.good_exists

/-- The canonical side patterns are period-3 words with a corrected last three bits.
The data for each residue `r = n % 12` is packed into five bits of a `Nat` at position
`5*r`: the low two bits are the phase, the next three the last three bits. -/
def RowOK (n : ℕ) (S : Finset (Imo2022P6.Cell n)) : Prop :=
  (∀ i j : Fin (n), (i : ℕ) = (n) - 1 → ((i, j) ∈ S ↔ ((j : ℕ) + 3 < n ∧ (j : ℕ) % 3 = ((299637269399378450 >>> (5 * ((n) % 12))) &&& 3)) ∨ ((j : ℕ) + 3 = n ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 2) = true) ∨ ((j : ℕ) + 2 = n ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 3) = true) ∨ ((j : ℕ) + 1 = n ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 4) = true)))

/-- The last column of `S` is the canonical pattern (data packed in `TC`). -/
def ColOK (n : ℕ) (S : Finset (Imo2022P6.Cell n)) : Prop :=
  (∀ i j : Fin (n), (j : ℕ) = (n) - 1 → ((i, j) ∈ S ↔ ((i : ℕ) + 3 < n ∧ (i : ℕ) % 3 = ((216525349815715412 >>> (5 * ((n) % 12))) &&& 3)) ∨ ((i : ℕ) + 3 = n ∧ Nat.testBit 216525349815715412 (5 * ((n) % 12) + 2) = true) ∨ ((i : ℕ) + 2 = n ∧ Nat.testBit 216525349815715412 (5 * ((n) % 12) + 3) = true) ∨ ((i : ℕ) + 1 = n ∧ Nat.testBit 216525349815715412 (5 * ((n) % 12) + 4) = true)))

/-- The canonical state at square order `n`. -/
abbrev HasState (n : ℕ) (S : Finset (Imo2022P6.Cell n)) : Prop :=
  RowOK n S ∧ ColOK n S

/-- A certificate: `S` is independent and `ord` lists the complement so that every cell
after the first has exactly one neighbour earlier in `ord`. -/
def Cert (n : ℕ) (S : Finset (Imo2022P6.Cell n)) (ord : List (Imo2022P6.Cell n)) : Prop :=
  (∀ c, c ∈ S → ∀ c', c' ∈ S → ¬ Imo2022P6.Adjacent c c') ∧ ord.Nodup ∧ (∀ c, c ∈ ord ↔ c ∉ S) ∧ ord ≠ [] ∧ (∀ (pre post : List (Imo2022P6.Cell (n))) (c : Imo2022P6.Cell (n)), ord = pre ++ c :: post → pre = [] ∨ ∃! p, p ∈ pre ∧ Imo2022P6.Adjacent c p)

end Submission.Obl.good_exists

theorem Submission.good_exists : ∀ (n : ℕ+), ∃ ns : Imo2022P6.NordicSquare ↑n, (∀ c : Imo2022P6.Cell ↑n, Imo2022P6.NordicSquare.Valley ns c → (ns c : ℕ) = 1) ∧ (∀ c : Imo2022P6.Cell ↑n, (∃ c' : Imo2022P6.Cell ↑n, Imo2022P6.Adjacent c c' ∧ (ns c : ℕ) < (ns c' : ℕ)) → (∃ c' : Imo2022P6.Cell ↑n, Imo2022P6.Adjacent c c' ∧ (ns c' : ℕ) < (ns c : ℕ)) → ∃! c' : Imo2022P6.Cell ↑n, Imo2022P6.Adjacent c c' ∧ (ns c' : ℕ) < (ns c : ℕ)) := by
  have hstate : ∀ n : ℕ, 10 ≤ n → ∃ S : Finset (Imo2022P6.Cell n), ∃ ord : List (Imo2022P6.Cell n),
      Submission.Obl.good_exists.Cert n S ord ∧ Submission.Obl.good_exists.HasState n S := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      match n with
      | 0 => omega
      | k + 1 =>
        by_cases hk : k + 1 ≤ 10
        · have hk9 : k = 9 := by omega
          subst hk9
          apply Exists.elim (Submission.base_certs 10 (by norm_num) (by norm_num))
          intro S h1
          apply Exists.elim h1
          intro ord hcert
          exact ⟨S, ord, And.left hcert, And.right hcert rfl⟩
        · have hk10 : 10 ≤ k := by omega
          apply Exists.elim (ih k (by omega) hk10)
          intro S h1
          apply Exists.elim h1
          intro ord hcert
          have hcases : k % 12 = 0 ∨ k % 12 = 1 ∨ k % 12 = 2 ∨ k % 12 = 3 ∨ k % 12 = 4 ∨
              k % 12 = 5 ∨ k % 12 = 6 ∨ k % 12 = 7 ∨ k % 12 = 8 ∨ k % 12 = 9 ∨
              k % 12 = 10 ∨ k % 12 = 11 := by omega
          rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h
          · apply Exists.elim (Submission.step_first_half k hk10 (by omega) S ord (And.left hcert) (And.right hcert))
            intro S' h1'
            apply Exists.elim h1'
            intro ord' hcert'
            exact ⟨S', ord', And.left hcert', And.right hcert'⟩
          · apply Exists.elim (Submission.step_first_half k hk10 (by omega) S ord (And.left hcert) (And.right hcert))
            intro S' h1'
            apply Exists.elim h1'
            intro ord' hcert'
            exact ⟨S', ord', And.left hcert', And.right hcert'⟩
          · apply Exists.elim (Submission.step_first_half k hk10 (by omega) S ord (And.left hcert) (And.right hcert))
            intro S' h1'
            apply Exists.elim h1'
            intro ord' hcert'
            exact ⟨S', ord', And.left hcert', And.right hcert'⟩
          · apply Exists.elim (Submission.step_first_half k hk10 (by omega) S ord (And.left hcert) (And.right hcert))
            intro S' h1'
            apply Exists.elim h1'
            intro ord' hcert'
            exact ⟨S', ord', And.left hcert', And.right hcert'⟩
          · apply Exists.elim (Submission.step_second_half k hk10 (by omega) S ord (And.left hcert) (And.right hcert))
            intro S' h1'
            apply Exists.elim h1'
            intro ord' hcert'
            exact ⟨S', ord', And.left hcert', And.right hcert'⟩
          · apply Exists.elim (Submission.step_second_half k hk10 (by omega) S ord (And.left hcert) (And.right hcert))
            intro S' h1'
            apply Exists.elim h1'
            intro ord' hcert'
            exact ⟨S', ord', And.left hcert', And.right hcert'⟩
          · apply Exists.elim (Submission.step_second_half k hk10 (by omega) S ord (And.left hcert) (And.right hcert))
            intro S' h1'
            apply Exists.elim h1'
            intro ord' hcert'
            exact ⟨S', ord', And.left hcert', And.right hcert'⟩
          · apply Exists.elim (Submission.step_second_half k hk10 (by omega) S ord (And.left hcert) (And.right hcert))
            intro S' h1'
            apply Exists.elim h1'
            intro ord' hcert'
            exact ⟨S', ord', And.left hcert', And.right hcert'⟩
          · apply Exists.elim (Submission.step_second_half k hk10 (by omega) S ord (And.left hcert) (And.right hcert))
            intro S' h1'
            apply Exists.elim h1'
            intro ord' hcert'
            exact ⟨S', ord', And.left hcert', And.right hcert'⟩
          · apply Exists.elim (Submission.step_second_half k hk10 (by omega) S ord (And.left hcert) (And.right hcert))
            intro S' h1'
            apply Exists.elim h1'
            intro ord' hcert'
            exact ⟨S', ord', And.left hcert', And.right hcert'⟩
          · apply Exists.elim (Submission.step_first_half k hk10 (by omega) S ord (And.left hcert) (And.right hcert))
            intro S' h1'
            apply Exists.elim h1'
            intro ord' hcert'
            exact ⟨S', ord', And.left hcert', And.right hcert'⟩
          · apply Exists.elim (Submission.step_first_half k hk10 (by omega) S ord (And.left hcert) (And.right hcert))
            intro S' h1'
            apply Exists.elim h1'
            intro ord' hcert'
            exact ⟨S', ord', And.left hcert', And.right hcert'⟩
  intro n
  by_cases h : 10 ≤ (n : ℕ)
  · apply Exists.elim (hstate (n : ℕ) h)
    intro S h1
    apply Exists.elim h1
    intro ord hcert
    exact Submission.good_of_cert n S ord (And.left hcert)
  · apply Exists.elim (Submission.base_certs (n : ℕ) n.pos (by omega))
    intro S h1
    apply Exists.elim h1
    intro ord hcert
    exact Submission.good_of_cert n S ord (And.left hcert)
