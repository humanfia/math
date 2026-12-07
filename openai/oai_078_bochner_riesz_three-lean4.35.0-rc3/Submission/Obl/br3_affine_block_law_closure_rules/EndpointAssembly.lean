import Submission.Obl.br3_affine_block_law_closure_rules.DistinctConversion
import Submission.Obl.br3_affine_block_law_closure_rules.MiddleTest

/-!
The exact remaining interface for o211, written by x0842 after auditing
proposal p003. `tiedRates_of_endpoint_tests` uses the existing scalar middle
test; `frozenRules_of_tied_endpoint_tests` handles the sorted clocks and the
entire distinct case. The two endpoint tests remain explicit hypotheses.
This module contains no unproved declarations.
-/

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Submission.Lib.BR3RateModel Submission.Lib.BR3RateClosure

/-- The existing middle test leaves exactly the two tied endpoints. -/
theorem tiedRates_of_endpoint_tests (H : ProjectionHypothesis)
    {x q z s σ : ℝ}
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hq : 0 ≤ q) (hq2 : q ≤ 2)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1)
    (family : TiedFamily x q z s σ)
    (hXZ : 0 < x → z < 1 → x + s ≤ z)
    (hZQ : z < 1 → q ≤ 2 - s) : TiedRates s x q z where
  x_nonneg := hx
  x_le_one := hx1
  q_nonneg := hq
  q_le_two := hq2
  z_nonneg := hz
  z_le_one := hz1
  xq := fun hx0 => middle_rate_ge H hx0 hx1 hq hq2 hs hs1 family
  xz := hXZ
  zq := hZQ

/-- Uniform X/Z and middle/Z tests on canonical tied laws suffice for the
frozen rules on every sorted clock structure. -/
theorem frozenRules_of_tied_endpoint_tests (H : ProjectionHypothesis)
    (hXZ : ∀ x q z s σ : ℝ,
      0 ≤ x → x ≤ 1 → 0 ≤ q → q ≤ 2 → 0 ≤ z → z ≤ 1 →
      0 < s → s ≤ 1 → 0 < σ → σ ≤ 1 → TiedFamily x q z s σ →
      0 < x → z < 1 → x + s ≤ z)
    (hZQ : ∀ x q z s σ : ℝ,
      0 ≤ x → x ≤ 1 → 0 ≤ q → q ≤ 2 → 0 ≤ z → z ≤ 1 →
      0 < s → s ≤ 1 → 0 < σ → σ ≤ 1 → TiedFamily x q z s σ →
      z < 1 → q ≤ 2 - s)
    {m : ℝ} {n : ℕ} {v : Fin n → ℝ} {r : Fin 4 → Fin n}
    {A : Fin n → ℝ} {s σ : ℝ}
    (hm : 0 < m) (hv : StrictMono v)
    (hc : ∀ j, v (r j) = ![0, 1, m, 1 + m] j)
    (hr : ∀ i, ∃ j, r j = i)
    (hA : ∀ i, 0 ≤ A i ∧ A i ≤ ∑ j : Fin 4, if r j = i then (1 : ℝ) else 0)
    (hs : 0 < s) (hs1 : s ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (family : BlockLawFamily r A s σ) :
    FrozenRules m s (A (r 0)) (A (r 3)) ((∑ i, A i) - 2)
      ((∑ i, v i * A i) - m) := by
  by_cases hm1 : m = 1
  · subst m
    obtain ⟨⟨hx, hx1⟩, ⟨hz, hz1⟩⟩ := endpoint_bounds hm hv hc A hA
    obtain ⟨hq, hq2⟩ := tied_middle_bounds hv hc A hA
    have tied := tiedFamily_of_sorted hv hc hr A family
    apply rules_of_sorted_tied hv hc hr A
    exact tiedRates_of_endpoint_tests H hx hx1 hq hq2 hz hz1 hs hs1 tied
      (hXZ _ _ _ _ _ hx hx1 hq hq2 hz hz1 hs hs1 hσ hσ1 tied)
      (hZQ _ _ _ _ _ hx hx1 hq hq2 hz hz1 hs hs1 hσ hσ1 tied)
  · exact frozenRules_distinct H hm hm1 hv hc hr hA hs hs1 hσ hσ1 family

/-- Restore the frozen conclusion's five named scalar quantities. -/
theorem frozenClosure_of_tied_endpoint_tests (H : ProjectionHypothesis)
    (hXZ : ∀ x q z s σ : ℝ,
      0 ≤ x → x ≤ 1 → 0 ≤ q → q ≤ 2 → 0 ≤ z → z ≤ 1 →
      0 < s → s ≤ 1 → 0 < σ → σ ≤ 1 → TiedFamily x q z s σ →
      0 < x → z < 1 → x + s ≤ z)
    (hZQ : ∀ x q z s σ : ℝ,
      0 ≤ x → x ≤ 1 → 0 ≤ q → q ≤ 2 → 0 ≤ z → z ≤ 1 →
      0 < s → s ≤ 1 → 0 < σ → σ ≤ 1 → TiedFamily x q z s σ →
      z < 1 → q ≤ 2 - s)
    {m : ℝ} {n : ℕ} {v : Fin n → ℝ} {r : Fin 4 → Fin n}
    {A : Fin n → ℝ} {s σ : ℝ}
    (hm : 0 < m) (hv : StrictMono v)
    (hc : ∀ j, v (r j) = ![0, 1, m, 1 + m] j)
    (hr : ∀ i, ∃ j, r j = i)
    (hA : ∀ i, 0 ≤ A i ∧ A i ≤ ∑ j : Fin 4, if r j = i then (1 : ℝ) else 0)
    (hs : 0 < s) (hs1 : s ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (family : BlockLawFamily r A s σ)
    (L x z B F : ℝ) (hL : L = 1 + m) (hx : x = A (r 0)) (hz : z = A (r 3))
    (hB : B = (∑ i, A i) - 2) (hF : F = (∑ i, v i * A i) - m) :
    (0 < x → z < 1 → 1 + s ≤ F - L / 2 * B) ∧
    (0 < x → 1 + s ≤ F + L * (1 - z)) ∧
    (z < 1 → 1 + s ≤ F - L * B + L * x) ∧
    (0 < x → z < 1 → ∀ t : ℝ, 0 ≤ t → t ≤ L / 2 →
      1 + s ≤ F - t * B + (L - t) * (1 - z)) := by
  subst L x z B F
  exact frozenRules_of_tied_endpoint_tests H hXZ hZQ hm hv hc hr hA hs hs1 hσ hσ1 family

end Submission.Obl.br3_affine_block_law_closure_rules
