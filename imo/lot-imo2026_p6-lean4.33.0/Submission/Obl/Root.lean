import Mathlib
import ChallengeDeps
import Submission.Helpers
import Submission.Obl.p6__enum_lemma
import Submission.Obl.p6__greedy_enum
import Submission.Obl.p6__admissible_periodic

namespace Submission.IMO2026P6

open _root_.IMO2026P6

theorem result (a : ℕ → ℕ) (ha : IsValidSeq a) :
    ∃ T L : ℕ, 0 < T ∧ 0 < L ∧ ∀ n, a (n + T) = a n + L := by
  -- The set of "globally admissible" numbers (sharing a factor > 1 with every term)
  -- is a union of residue classes modulo L, with nonempty residue set R.
  obtain ⟨L, hL, R, hRsub, hRne, hAper⟩ := Submission.p6.admissible_periodic a ha
  -- range(a) (from a(0) on) is exactly the globally admissible numbers.
  obtain ⟨_, hrange⟩ := Submission.p6.greedy_enum a ha
  -- a is strictly increasing (each term exceeds the previous by the definition).
  have hmono : StrictMono a := by
    intro i j hij
    have succ : ∀ n, a n < a (n + 1) := fun n => (ha.2 n).1
    have hd : 0 < j - i := Nat.sub_pos_of_lt hij
    have hj : i + (j - i) = j := Nat.add_sub_of_le (hij.le)
    -- a i < a (i + (k + 1)) for every k (by k+1 successor-steps).
    have hinc : ∀ k, a i < a (i + (k + 1)) := by
      intro k
      induction' k with k ih
      · exact succ i
      · exact Nat.lt_trans ih (succ (i + (k + 1)))
    -- j - i > 0, so j - i = (j - i - 1) + 1.
    have hd_sub : j - i = (j - i - 1) + 1 := by omega
    have ha_ij : a i < a (i + (j - i)) := by
      rw [hd_sub]
      exact hinc (j - i - 1)
    simpa [hj] using ha_ij
  -- range(a) = { m >= a 0 : m % L in R }.
  have henum : ∀ m, a 0 ≤ m → (m ∈ Set.range a ↔ m % L ∈ R) := by
    intro m hm
    have h2 : 2 ≤ m := by
      have : 1 < a 0 := ha.1 0
      omega
    rw [hrange m hm]
    exact hAper m h2
  -- The increasing enumeration of a union of |R| residue classes mod L
  -- is periodic with drift L: a(n + |R|) = a(n) + L.
  have hres := Submission.p6.enum_lemma a hmono L hL R hRsub hRne henum
  -- Take T = |R| and L = L.
  refine ⟨R.card, L, ?_, hL, ?_⟩
  · exact Finset.card_pos.mpr hRne
  · exact hres

end Submission.IMO2026P6
