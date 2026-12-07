import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.p1.move_large_count`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.p1__move_large_count`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/p1__move_large_count/`
belong to this obligation.
-/

namespace Submission.Obl.p1__move_large_count

/-- The number of entries of a multiset whose first two elements are `a`, `b`
  that satisfy `p`: the number in the tail `s`, plus one for each of `a`, `b`
  that satisfies `p`. -/
theorem card_filter_cons2 {α} (p : α → Prop) [DecidablePred p] (a b : α) (s : Multiset α) :
    ((a ::ₘ b ::ₘ s).filter p).card =
      (s.filter p).card + (if p b then 1 else 0) + (if p a then 1 else 0) := by
  by_cases ha : p a
  · rw [Multiset.filter_cons_of_pos (b ::ₘ s) ha, Multiset.card_cons]
    by_cases hb : p b
    · rw [Multiset.filter_cons_of_pos s hb, Multiset.card_cons]
      simp [if_pos ha, if_pos hb]
    · rw [Multiset.filter_cons_of_neg s hb]
      simp [if_pos ha, if_neg hb]
  · by_cases hb : p b
    · rw [Multiset.filter_cons_of_neg (b ::ₘ s) ha, Multiset.filter_cons_of_pos s hb, Multiset.card_cons]
      simp [if_pos hb, if_neg ha]
    · rw [Multiset.filter_cons_of_neg (b ::ₘ s) ha, Multiset.filter_cons_of_neg s hb]
      simp [if_neg ha, if_neg hb]

end Submission.Obl.p1__move_large_count

/-! A move replaces two entries `m, n > 1` by `g = gcd m n` and
    `q = lcm m n / g`, leaving the rest of the board `s` untouched.
    Writing `L` for the number of entries `> 1`, the helper above gives
    `L(B) = L(s) + 2` and `L(B') = L(s) + εg + εq` with `εx ∈ {0, 1}`.
    At least one of `g`, `q` is `> 1`: if `g > 1` then `g`; else `g = 1`
    and `q = lcm m n ≥ m > 1`.  So `L(B') ≥ 1`; and at most two, so
    `L(B') ≤ L(B)`. -/
theorem Submission.p1.move_large_count : ∀ (B B' : IMO2026P1.Board), IMO2026P1.Move B B' → 1 ≤ (B'.filter (fun a => 1 < a)).card ∧ (B'.filter (fun a => 1 < a)).card ≤ (B.filter (fun a => 1 < a)).card := by
  intro B B' hMove
  obtain ⟨m, n, s, hm, hn, hB, hB'⟩ := hMove
  let g := Nat.gcd m n
  let q := Nat.lcm m n / g
  have hb' : B' = g ::ₘ q ::ₘ s := by simpa [g, q] using hB'
  rw [hb', hB]
  rw [Submission.Obl.p1__move_large_count.card_filter_cons2 (fun a => 1 < a) g q s,
      Submission.Obl.p1__move_large_count.card_filter_cons2 (fun a => 1 < a) m n s]
  rw [if_pos hn, if_pos hm]
  constructor
  · -- `L(B') ≥ 1`: at least one of the two new entries `g`, `q` is `> 1`.
    by_cases hlg : 1 < g
    · -- `g` itself is large.
      rw [if_pos hlg]
      exact Nat.le_add_left 1 _
    · -- Then `g = 1`, and `q = lcm m n ≥ m > 1`.
      have hg1 : g = 1 := by
        have h0g : 0 < g := Nat.gcd_pos_of_pos_left n (by omega)
        omega
      have hq : q = Nat.lcm m n := by
        dsimp [q]
        rw [hg1, Nat.div_one]
      have hq1 : 1 < q := by
        rw [hq]
        have hpos : 0 < Nat.lcm m n := Nat.lcm_pos (by omega) (by omega)
        have hdvd : m ∣ Nat.lcm m n := Nat.dvd_lcm_left m n
        have hle : m ≤ Nat.lcm m n := Nat.le_of_dvd hpos hdvd
        omega
      rw [if_neg hlg, if_pos hq1, Nat.add_zero]
      exact Nat.le_add_left 1 _
  · -- `L(B') ≤ L(B)`: the new pair contributes at most two large entries.
    have hεq : (if 1 < q then 1 else 0) ≤ 1 := by split_ifs <;> simp
    have hεg : (if 1 < g then 1 else 0) ≤ 1 := by split_ifs <;> simp
    calc ((s.filter (fun a => 1 < a)).card + (if 1 < q then 1 else 0)) + (if 1 < g then 1 else 0)
        = (s.filter (fun a => 1 < a)).card +
            ((if 1 < q then 1 else 0) + (if 1 < g then 1 else 0)) := by rw [Nat.add_assoc]
        _ ≤ (s.filter (fun a => 1 < a)).card + (1 + 1) :=
          Nat.add_le_add_left (Nat.add_le_add hεq hεg) _
        _ = ((s.filter (fun a => 1 < a)).card + 1) + 1 := by rw [← Nat.add_assoc]
