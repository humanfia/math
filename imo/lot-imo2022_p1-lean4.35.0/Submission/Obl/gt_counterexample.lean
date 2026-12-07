import Mathlib
import ChallengeDeps
import Submission.Obl.gt_block_chain
import Submission.Obl.gt_block_move
import Submission.Obl.gt_rotations
set_option linter.unusedVariables false

/-!
# `Submission.gt_counterexample`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.gt_counterexample`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/gt_counterexample/`
belong to this obligation.
-/

namespace Submission.Obl.gt_counterexample

open Imo2022P1
open scoped Finset

/-- The base counterexample row `A^p B^p A^s B^s`: a `p`-block of `A`, a `p`-block of `B`,
an `s`-block of `A` and an `s`-block of `B`. -/
private def r0 (n p s : ℕ) : Row n :=
  fun i => if (i : ℕ) < p then Coin.A
    else if (i : ℕ) < p + p then Coin.B
    else if (i : ℕ) < p + p + s then Coin.A
    else Coin.B

/-- The first rotation `B^s A^p B^p A^s`. -/
private def r1 (n p s : ℕ) : Row n :=
  fun i => if (i : ℕ) < s then Coin.B
    else if (i : ℕ) < s + p then Coin.A
    else if (i : ℕ) < s + p + p then Coin.B
    else Coin.A

/-- The second rotation `A^s B^s A^p B^p`. -/
private def r2 (n p s : ℕ) : Row n :=
  fun i => if (i : ℕ) < s then Coin.A
    else if (i : ℕ) < s + s then Coin.B
    else if (i : ℕ) < s + s + p then Coin.A
    else Coin.B

/-- The third rotation `B^p A^s B^s A^p`. -/
private def r3 (n p s : ℕ) : Row n :=
  fun i => if (i : ℕ) < p then Coin.B
    else if (i : ℕ) < p + s then Coin.A
    else if (i : ℕ) < p + s + s then Coin.B
    else Coin.A

/-- One step of the process on a four-block row `a^p b^q a^s b^t` when the `k`-th coin lies
in the last block: the last block moves to the front. -/
private lemma step {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ 2 * n)
    (p q s t : ℕ) (a b : Coin) (c : Row n)
    (hsum : p + q + s + t = 2 * n) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (ht : 0 < t)
    (hne : a ≠ b) (hk : 2 * n - t < k)
    (hshape : ∀ i : Fin (2 * n), c i = if (i : ℕ) < p then a
        else if (i : ℕ) < p + q then b
        else if (i : ℕ) < p + q + s then a
        else b) :
    Row.operationOneBased hk1 hkn c =
      fun i : Fin (2 * n) => if (i : ℕ) < t then b
        else if (i : ℕ) < t + p then a
        else if (i : ℕ) < t + p + q then b
        else a := by
  have hchain := Submission.gt_block_chain n k hk1 hkn p q s t a b c hsum hp hq hs ht hne hk hshape
  have hmove := Submission.gt_block_move n p q s t a b c
    (Row.chainLeft c ⟨k - 1, by omega⟩) (Row.chainRight c ⟨k - 1, by omega⟩)
    hsum ht hshape hchain.1 hchain.2
  rw [Row.operationOneBased, Row.operation]
  exact hmove

end Submission.Obl.gt_counterexample

open Imo2022P1
open Submission.Obl.gt_counterexample

theorem Submission.gt_counterexample : ∀ (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ 2 * n), 3 * n ⌈/⌉ 2 < k → ∃ c : Imo2022P1.Row n, Imo2022P1.Row.valid c ∧ ∀ i : ℕ, ¬ (((Imo2022P1.Row.operationOneBased hk1 hkn)^[i]) c).leftmostNSame := by
  intro n k hk1 hkn h
  -- From `⌈3n/2⌉ < k ≤ 2n` we get `3n + 2 ≤ 2k`.
  have h2k : 3 * n + 2 ≤ 2 * k := by
    have hle : 3 * n ⌈/⌉ 2 ≤ k - 1 := by omega
    have hmul : 3 * n ≤ 2 * (k - 1) :=
      (ceilDiv_le_iff_le_mul (a := 2) (b := 3 * n) (c := k - 1) (by norm_num)).mp hle
    omega
  have hn2 : 2 ≤ n := by omega
  have hkn2 : n + 2 ≤ k := by omega
  have h3n1 : 3 * n + 1 < 2 * k := by omega
  -- The block lengths of the counterexample.
  obtain ⟨p, s, hp_def, hs_def⟩ : ∃ p s : ℕ, p = 2 * n - k + 1 ∧ s = k - n - 1 :=
    ⟨_, _, rfl, rfl⟩
  have hp : 0 < p := by omega
  have hs : 0 < s := by omega
  have hps : p + s = n := by omega
  have hks : 2 * n - s < k := by omega
  have hkp : 2 * n - p < k := by omega
  have hsum0 : p + p + s + s = 2 * n := by omega
  have hsum1 : s + p + p + s = 2 * n := by omega
  have hsum2 : s + s + p + p = 2 * n := by omega
  have hsum3 : p + s + s + p = 2 * n := by omega
  -- The four rotations form a cycle under the operation.
  have e0 : Row.operationOneBased hk1 hkn (r0 n p s) = r1 n p s := by
    exact step (n := n) (k := k) hk1 hkn p p s s Coin.A Coin.B (r0 n p s)
      hsum0 hp hp hs hs (by decide) hks (by intro i; rfl)
  have e1 : Row.operationOneBased hk1 hkn (r1 n p s) = r2 n p s := by
    exact step (n := n) (k := k) hk1 hkn s p p s Coin.B Coin.A (r1 n p s)
      hsum1 hs hp hp hs (by decide) hks (by intro i; rfl)
  have e2 : Row.operationOneBased hk1 hkn (r2 n p s) = r3 n p s := by
    exact step (n := n) (k := k) hk1 hkn s s p p Coin.A Coin.B (r2 n p s)
      hsum2 hs hs hp hp (by decide) hkp (by intro i; rfl)
  have e3 : Row.operationOneBased hk1 hkn (r3 n p s) = r0 n p s := by
    exact step (n := n) (k := k) hk1 hkn p s s p Coin.B Coin.A (r3 n p s)
      hsum3 hp hs hs hp (by decide) hkp (by intro i; rfl)
  -- Validity and the failure of `leftmostNSame` at the four rotations.
  have hC := Submission.gt_rotations n p s hps hp hs
  refine ⟨r0 n p s, hC.1, ?_⟩
  intro i
  have key : ((Row.operationOneBased hk1 hkn)^[i]) (r0 n p s) = r0 n p s ∨
      ((Row.operationOneBased hk1 hkn)^[i]) (r0 n p s) = r1 n p s ∨
      ((Row.operationOneBased hk1 hkn)^[i]) (r0 n p s) = r2 n p s ∨
      ((Row.operationOneBased hk1 hkn)^[i]) (r0 n p s) = r3 n p s := by
    induction i with
    | zero => exact Or.inl (by simp)
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h | h | h
      · rw [h]; exact Or.inr (Or.inl e0)
      · rw [h]; exact Or.inr (Or.inr (Or.inl e1))
      · rw [h]; exact Or.inr (Or.inr (Or.inr e2))
      · rw [h]; exact Or.inl e3
  rcases key with h | h | h | h
  · rw [h]; exact hC.2.1
  · rw [h]; exact hC.2.2.1
  · rw [h]; exact hC.2.2.2.1
  · rw [h]; exact hC.2.2.2.2
