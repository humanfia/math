import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.gt_block_move`

Moving the last block `b^t` of the four-block row `a^p b^q a^s b^t` (of length `2n`,
`p + q + s + t = 2n`) to the front yields the four-block row `b^t a^p b^q a^s`.

`Row.move c a' b'` sends the segment from `a'` through `b'` to the front by rotating the
first `b' + 1` entries.  Here `a' = 2n - t` and `b' = 2n - 1`, so it rotates the whole row
left by `2n - t = p + q + s`.  For an index `i < t` the new entry at `i` is the old entry at
`i + p + q + s`, which lies in the final `b`-block; for `i ≥ t` it is the old entry at
`i - t`, and the piecewise definition of the row gives `a`, `b`, `a` according to whether
`i < t + p`, `i < t + p + q`, or otherwise.
-/

namespace Submission.Obl.gt_block_move

/-- The value of the block-row function at a natural index, as supplied by the hypothesis of
`Submission.gt_block_move`. -/
theorem blockRow_apply {n p q s : ℕ} {a b : Imo2022P1.Coin} {c : Imo2022P1.Row n}
    (hc : ∀ i : Fin (2 * n),
      c i = if (i : ℕ) < p then a else if (i : ℕ) < p + q then b
        else if (i : ℕ) < p + q + s then a else b)
    (k : ℕ) (hk : k < 2 * n) :
    c ⟨k, hk⟩ = if k < p then a else if k < p + q then b
      else if k < p + q + s then a else b := by
  simpa using hc ⟨k, hk⟩

end Submission.Obl.gt_block_move

theorem Submission.gt_block_move : ∀ (n p q s t : ℕ) (a b : Imo2022P1.Coin) (c : Imo2022P1.Row n) (a' b' : Fin (2 * n)), p + q + s + t = 2 * n → 0 < t → (∀ i : Fin (2 * n), c i = if (i : ℕ) < p then a else if (i : ℕ) < p + q then b else if (i : ℕ) < p + q + s then a else b) → (a' : ℕ) = 2 * n - t → (b' : ℕ) = 2 * n - 1 → Imo2022P1.Row.move c a' b' = fun i : Fin (2 * n) => if (i : ℕ) < t then b else if (i : ℕ) < t + p then a else if (i : ℕ) < t + p + q then b else a := by
  intro n p q s t a b c a' b' hsum ht hc ha' hb'
  -- Work pointwise.
  funext i
  have hi : (i : ℕ) < 2 * n := i.isLt
  -- The hypothesis on `c`, usable at an arbitrary natural index.
  have hc' := Submission.Obl.gt_block_move.blockRow_apply hc
  -- `b'` is the last index, so the `b' < i` branch of `Row.move` never fires.
  have hb1 : (b' : ℕ) + 1 = 2 * n := by omega
  have hnot : ¬ b' < i := by
    rw [Fin.lt_def]
    omega
  unfold Imo2022P1.Row.move
  rw [ite_eq_right hnot]
  -- Split on whether the new index `i` comes from the moved last block.
  by_cases hit : (i : ℕ) < t
  · -- Case `i < t`: the old index is `i + (2n - t) = i + (p + q + s)`, in the last block.
    have hV : ((i : ℕ) + (a' : ℕ)) % ((b' : ℕ) + 1) = (i : ℕ) + (p + q + s) := by
      rw [ha', hb1, Nat.mod_eq_of_lt (by omega)]
      omega
    have hfin : (⟨((i : ℕ) + (a' : ℕ)) % ((b' : ℕ) + 1),
        (Nat.mod_lt ((i : ℕ) + (a' : ℕ)) (by omega)).trans_le (by omega)⟩ : Fin (2 * n))
        = ⟨(i : ℕ) + (p + q + s), by omega⟩ := Fin.ext hV
    rw [hfin, ite_eq_left hit, hc' ((i : ℕ) + (p + q + s)) (by omega)]
    rw [ite_eq_right (by omega : ¬ ((i : ℕ) + (p + q + s) < p)),
        ite_eq_right (by omega : ¬ ((i : ℕ) + (p + q + s) < p + q)),
        ite_eq_right (by omega : ¬ ((i : ℕ) + (p + q + s) < p + q + s))]
  · -- Case `t ≤ i`: the old index is `i - t`, and the block structure gives the formula.
    have hit' : t ≤ (i : ℕ) := by omega
    have hV : ((i : ℕ) + (a' : ℕ)) % ((b' : ℕ) + 1) = (i : ℕ) - t := by
      rw [ha', hb1]
      have h1 : (i : ℕ) + (2 * n - t) = ((i : ℕ) - t) + 2 * n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hfin : (⟨((i : ℕ) + (a' : ℕ)) % ((b' : ℕ) + 1),
        (Nat.mod_lt ((i : ℕ) + (a' : ℕ)) (by omega)).trans_le (by omega)⟩ : Fin (2 * n))
        = ⟨(i : ℕ) - t, by omega⟩ := Fin.ext hV
    rw [hfin, ite_eq_right hit, hc' ((i : ℕ) - t) (by omega)]
    by_cases j1 : (i : ℕ) < t + p
    · have h1 : (i : ℕ) - t < p := by omega
      rw [ite_eq_left h1, ite_eq_left j1]
    · have h1 : ¬ ((i : ℕ) - t < p) := by omega
      rw [ite_eq_right h1, ite_eq_right j1]
      by_cases j2 : (i : ℕ) < t + p + q
      · have h2 : (i : ℕ) - t < p + q := by omega
        rw [ite_eq_left h2, ite_eq_left j2]
      · have h2 : ¬ ((i : ℕ) - t < p + q) := by omega
        have h3 : (i : ℕ) - t < p + q + s := by omega
        rw [ite_eq_right h2, ite_eq_left h3, ite_eq_right j2]
