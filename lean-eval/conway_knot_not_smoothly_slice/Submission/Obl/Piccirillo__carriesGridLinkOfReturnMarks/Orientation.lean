import Submission.Obl.Piccirillo__matchSplitRims.Parameters

namespace Submission.Obl.Piccirillo__carriesGridLinkOfReturnMarks

open Function Set LeanEval.KnotTheory
open Submission.Lib.OrientedBraidClosure Submission.Obl.Piccirillo__matchSplitRims

/-- The three labelled points occur in order in the chosen unit traversal. -/
def VisitsInOrder (u : ℝ → R3) (m : Fin 3 → R3) : Prop :=
  ∃ a : Fin 3 → ℝ, StrictMono a ∧ (∀ k, a k ∈ Ico 0 1) ∧ ∀ k, u (a k) = m k

/-- A decreasing clock cannot match three points that both loops visit in order. -/
theorem carries_of_ordered_marks {u v : ℝ → R3} (hu : SimpleLoop u) (hv : SimpleLoop v)
    (he : range u = range v) {m : Fin 3 → R3} (hm : VisitsInOrder u m)
    (hn : VisitsInOrder v m) : Carries id u v := by
  obtain ⟨rev, h⟩ := carries_of_range_eq hu hv he
  cases rev with
  | false => exact h
  | true =>
    obtain ⟨s, hperiod, hrev⟩ := h
    obtain ⟨a, ha, ha_mem, hua⟩ := hm
    obtain ⟨b, hb, hb_mem, hvb⟩ := hn
    let t (k : Fin 3) := s (-(a k))
    have ht (k) : v (t k) = v (b k) := by
      have e := hrev (-(a k))
      simpa [t, hua, hvb] using e.symm
    have lift (k) : t k = b k + (⌊t k⌋ : ℤ) := by
      have e : v (Int.fract (t k)) = v (t k) := by
        simpa only [Int.fract, zsmul_eq_mul, mul_one] using hv.per.sub_zsmul_eq (x := t k) ⌊t k⌋
      have heq := hv.inj ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ (hb_mem k) (e.trans (ht k))
      change t k - ↑⌊t k⌋ = b k at heq
      linarith
    have fall {i j : Fin 3} (hij : i < j) : ⌊t j⌋ < ⌊t i⌋ := by
      have hji : t j < t i := s.strictMono (neg_lt_neg (ha hij))
      have hr : (⌊t j⌋ : ℝ) < ⌊t i⌋ := by linarith [lift i, lift j, hb hij]
      exact_mod_cast hr
    have h₁ := fall (show (0 : Fin 3) < 1 by decide)
    have h₂ := fall (show (1 : Fin 3) < 2 by decide)
    have hd : (⌊t 2⌋ : ℝ) + 2 ≤ ⌊t 0⌋ := by exact_mod_cast (show ⌊t 2⌋ + 2 ≤ ⌊t 0⌋ by omega)
    have ha' : -(a 0) < -(a 2) + 1 := by linarith [(ha_mem 0).1, (ha_mem 2).2]
    have ht' : t 0 < t 2 + 1 := (s.strictMono ha').trans_eq (hperiod _)
    exfalso
    linarith [lift 0, lift 2, (hb_mem 0).1, (hb_mem 2).2]

end Submission.Obl.Piccirillo__carriesGridLinkOfReturnMarks
