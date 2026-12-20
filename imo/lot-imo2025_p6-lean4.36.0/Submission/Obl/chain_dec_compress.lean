import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.chain_dec_compress`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.chain_dec_compress`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/chain_dec_compress/`
belong to this obligation.
-/

namespace Submission.Obl.chain_dec_compress

/-- In a black set with unique rows, a cell of the set whose row is `r` equals `(r, c)`,
whenever `(r, c)` belongs to the set. -/
private lemma eq_of_fst_eq {n : ℕ} {B : Finset (Imo2025P6.Point n)} {r c : Fin n}
    (hrB : (r, c) ∈ B)
    (hrow : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    {p : Imo2025P6.Point n} (hp : p ∈ B) (h : p.1 = r) : p = (r, c) :=
  hrow p hp (r, c) hrB (by simpa using congrArg Fin.val h)

/-- In a black set with unique columns, a cell of the set whose column is `c` equals `(r, c)`,
whenever `(r, c)` belongs to the set. -/
private lemma eq_of_snd_eq {n : ℕ} {B : Finset (Imo2025P6.Point n)} {r c : Fin n}
    (hrB : (r, c) ∈ B)
    (hcol : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q)
    {p : Imo2025P6.Point n} (hp : p ∈ B) (h : p.2 = c) : p = (r, c) :=
  hcol p hp (r, c) hrB (by simpa using congrArg Fin.val h)

/-- A decreasing chain of `B` that avoids the deleted cell `(r, c)` compresses, through
`(rho, gam)`, to a decreasing chain of `B'` of the same length; hence its length is at
most any upper bound `D'` for the decreasing chains of `B'`. -/
private lemma length_le_of_avoid {n : ℕ}
    {B : Finset (Imo2025P6.Point n)} {B' : Finset (Imo2025P6.Point (n - 1))}
    {rho gam : Fin n → Fin (n - 1)} {r c : Fin n}
    (hrB : (r, c) ∈ B)
    (hrow : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    (hcol : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q)
    (hrho : ∀ i i' : Fin n, i ≠ r → i' ≠ r → (rho i < rho i' ↔ i < i'))
    (hgam : ∀ j j' : Fin n, j ≠ c → j' ≠ c → (gam j < gam j' ↔ j < j'))
    (hcorr : ∀ i j : Fin n, i ≠ r → j ≠ c → ((i, j) ∈ B ↔ (rho i, gam j) ∈ B'))
    {D D' : ℕ} {row col : Fin D → Fin n}
    (hmem : ∀ i : Fin D, (row i, col i) ∈ B)
    (hmono : ∀ i j : Fin D, i < j → row i < row j)
    (hanti : ∀ i j : Fin D, i < j → col j < col i)
    (havoid : ∀ i : Fin D, ¬ (row i = r ∧ col i = c))
    (hD' : ∀ (D2 : ℕ) (row col : Fin D2 → Fin (n - 1)),
      (∀ i : Fin D2, (row i, col i) ∈ B') → (∀ i j : Fin D2, i < j → row i < row j) →
      (∀ i j : Fin D2, i < j → col j < col i) → D2 ≤ D') :
    D ≤ D' := by
  -- A chain avoiding `(r, c)` has no element at all in row `r` (uniqueness of rows),
  -- and none in column `c` (uniqueness of columns).
  have hri : ∀ i : Fin D, row i ≠ r := by
    intro i h
    refine havoid i ⟨h, ?_⟩
    have hp := eq_of_fst_eq hrB hrow (hmem i) h
    have := congrArg Prod.snd hp
    simpa using this
  have hci : ∀ i : Fin D, col i ≠ c := by
    intro i h
    refine havoid i ⟨?_, h⟩
    have hp := eq_of_snd_eq hrB hcol (hmem i) h
    have := congrArg Prod.fst hp
    simpa using this
  apply hD' D (fun i => rho (row i)) (fun i => gam (col i))
  · intro i
    exact (hcorr (row i) (col i) (hri i) (hci i)).mp (hmem i)
  · intro i j hij
    exact (hrho (row i) (row j) (hri i) (hri j)).mpr (hmono i j hij)
  · intro i j hij
    exact (hgam (col j) (col i) (hci j) (hci i)).mpr (hanti i j hij)

end Submission.Obl.chain_dec_compress

theorem Submission.chain_dec_compress : ∀ (n : ℕ) [NeZero n] [NeZero (n - 1)], 2 ≤ n → ∀ (B : Finset (Imo2025P6.Point n)) (B' : Finset (Imo2025P6.Point (n - 1))) (rho : Fin n → Fin (n - 1)) (gam : Fin n → Fin (n - 1)) (r c : Fin n), (r, c) ∈ B → (∀ (p : Imo2025P6.Point n), p ∈ B → ∀ (q : Imo2025P6.Point n), q ∈ B → p.1.val = q.1.val → p = q) → (∀ (p : Imo2025P6.Point n), p ∈ B → ∀ (q : Imo2025P6.Point n), q ∈ B → p.2.val = q.2.val → p = q) → (∀ (i i' : Fin n), i ≠ r → i' ≠ r → (rho i < rho i' ↔ i < i')) → (∀ (j j' : Fin n), j ≠ c → j' ≠ c → (gam j < gam j' ↔ j < j')) → (∀ (i j : Fin n), i ≠ r → j ≠ c → ((i, j) ∈ B ↔ (rho i, gam j) ∈ B')) → ∀ (D : ℕ), (∃ (row col : Fin D → Fin n), (∀ i : Fin D, (row i, col i) ∈ B) ∧ (∀ i j : Fin D, i < j → row i < row j) ∧ (∀ i j : Fin D, i < j → col j < col i)) → ∀ (D' : ℕ), (∀ (D2 : ℕ) (row col : Fin D2 → Fin (n - 1)), (∀ i : Fin D2, (row i, col i) ∈ B') → (∀ i j : Fin D2, i < j → row i < row j) → (∀ i j : Fin D2, i < j → col j < col i) → D2 ≤ D') → D ≤ D' + 1 ∧ (¬ (∀ (row col : Fin D → Fin n), (∀ i : Fin D, (row i, col i) ∈ B) → (∀ i j : Fin D, i < j → row i < row j) → (∀ i j : Fin D, i < j → col j < col i) → ∃ i : Fin D, row i = r ∧ col i = c) → D ≤ D') := by
  intro n _instn _instn1 hn B B' rho gam r c hrB hrow hcol hrho hgam hcorr D hD D' hD'
  constructor
  · -- `D ≤ D' + 1`: a chain of length `D` either avoids `(r, c)` (and compresses to
    -- length `D` in `B'`), or contains it, and dropping that one element leaves a chain
    -- of length `D - 1` that avoids `(r, c)`.
    cases D with
    | zero => omega
    | succ D0 =>
      obtain ⟨row, col, hmem, hmono, hanti⟩ := hD
      by_cases hx : ∃ i : Fin (D0 + 1), row i = r ∧ col i = c
      · obtain ⟨k, hk1, hk2⟩ := hx
        -- Delete the `k`-th element.
        let row' : Fin D0 → Fin n := fun i => row (k.succAbove i)
        let col' : Fin D0 → Fin n := fun i => col (k.succAbove i)
        have hmem' : ∀ i : Fin D0, (row' i, col' i) ∈ B := fun i => hmem _
        have hmono' : ∀ i j : Fin D0, i < j → row' i < row' j := by
          intro i j hij
          exact hmono _ _ (Fin.strictMono_succAbove k hij)
        have hanti' : ∀ i j : Fin D0, i < j → col' j < col' i := by
          intro i j hij
          exact hanti _ _ (Fin.strictMono_succAbove k hij)
        have havoid' : ∀ i : Fin D0, ¬ (row' i = r ∧ col' i = c) := by
          intro i h
          have hrow_inj : Function.Injective row := StrictMono.injective hmono
          have heq : k.succAbove i = k := hrow_inj (h.1.trans hk1.symm)
          exact Fin.succAbove_ne k i heq
        have hbound := Submission.Obl.chain_dec_compress.length_le_of_avoid
          hrB hrow hcol hrho hgam hcorr hmem' hmono' hanti' havoid' hD'
        omega
      · have havoid : ∀ i : Fin (D0 + 1), ¬ (row i = r ∧ col i = c) := fun i h => hx ⟨i, h⟩
        have hbound := Submission.Obl.chain_dec_compress.length_le_of_avoid
          hrB hrow hcol hrho hgam hcorr hmem hmono hanti havoid hD'
        omega
  · -- If some chain of length `D` avoids `(r, c)`, it compresses with the same length.
    intro hnotall
    have hex : ∃ (row col : Fin D → Fin n),
        (∀ i : Fin D, (row i, col i) ∈ B) ∧ (∀ i j : Fin D, i < j → row i < row j) ∧
        (∀ i j : Fin D, i < j → col j < col i) ∧ (∀ i : Fin D, ¬ (row i = r ∧ col i = c)) := by
      by_contra hcon
      apply hnotall
      intro row col hmem hmono hanti
      by_contra hcont
      exact hcon ⟨row, col, hmem, hmono, hanti, fun i h => hcont ⟨i, h⟩⟩
    obtain ⟨row, col, hmem, hmono, hanti, havoid⟩ := hex
    exact Submission.Obl.chain_dec_compress.length_le_of_avoid
      hrB hrow hcol hrho hgam hcorr hmem hmono hanti havoid hD'
