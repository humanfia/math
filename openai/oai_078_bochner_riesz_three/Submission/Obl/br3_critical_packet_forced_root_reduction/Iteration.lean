/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Iteration.lean.
Earlier source attribution, where present, is preserved below.
-/

/-
Adapted from this LOT tree, obligation o111, session x0400, branch x0400
at 681a76dccef51c90264f9c2c0e1edfd7169cc3b9, file Submission/Obl/br3_critical_packet_repayment_chains/Iteration.lean.
The earlier provenance in the source is preserved below.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.Growth

/-!
The finite error schedule for successive physical cuts. A one-step constructor
must accept a sufficiently accurate incoming state and return a state with
the next requested accuracy. The incoming threshold is chosen before the
incoming state. The proof below plans these thresholds backwards, then
constructs the actual chain forwards.

This module does not assert the physical one-step constructor; its uniform
quantifiers are explicit hypotheses of the iteration theorem.
-/

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators

/-- Iterate uniformly controlled cuts with a fixed positive error allowance.
The final state is retained, so its actual capacity estimate can be applied. -/
theorem iterate_cuts_with_prescribed_accuracy
    {State : Type*} (good : ℕ → ℝ → State → Prop) (credit : State → ℝ)
    (q : ℕ) (gain ε : ℝ) (hε : 0 < ε)
    (hstep : ∀ i < q, ∀ outTol : ℝ, 0 < outTol →
      ∃ inTol : ℝ, 0 < inTol ∧ ∀ s : State, good i inTol s →
        ∃ s' : State, good (i + 1) outTol s' ∧
          credit s + gain - ε ≤ credit s') :
    ∀ n i : ℕ, i + n ≤ q → ∀ outTol : ℝ, 0 < outTol →
      ∃ inTol : ℝ, 0 < inTol ∧ ∀ s : State, good i inTol s →
        ∃ k : ℕ → ℝ, k 0 = credit s ∧
          (∀ j < n, k j + gain - ε ≤ k (j + 1)) ∧
          ∃ sf : State, good (i + n) outTol sf ∧ k n = credit sf := by
  intro n
  induction n with
  | zero =>
    intro i hi outTol hout
    refine ⟨outTol, hout, fun s hs => ⟨fun _ => credit s, rfl, ?_, s, ?_, rfl⟩⟩
    · intro j hj
      omega
    · simpa only [Nat.add_zero] using hs
  | succ n ih =>
    intro i hi outTol hout
    obtain ⟨middleTol, hmiddle, htail⟩ := ih (i + 1) (by omega) outTol hout
    obtain ⟨inTol, hin, hfirst⟩ := hstep i (by omega) middleTol hmiddle
    refine ⟨inTol, hin, ?_⟩
    intro s hs
    obtain ⟨s', hs', hgain⟩ := hfirst s hs
    obtain ⟨k, hk0, hkstep, sf, hsf, hkfinal⟩ := htail s' hs'
    let k' : ℕ → ℝ := fun j => Nat.casesOn j (credit s) k
    refine ⟨k', rfl, ?_, sf, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero =>
        change credit s + gain - ε ≤ k 0
        rw [hk0]
        exact hgain
      | succ j =>
        change k j + gain - ε ≤ k (j + 1)
        exact hkstep j (by omega)
    · convert hsf using 1 <;> omega
    · exact hkfinal

/-- The uniform one-step construction and arbitrarily accurate initial
states give the exact finite error budget requested by the frozen theorem.
Every step uses error `h/(q+1)`, and the last capacity allowance has the same
size. Their complete sum is `h`. -/
theorem finite_repayment_chain_of_uniform_cuts
    {State : Type*} (good : ℕ → ℝ → State → Prop) (credit : State → ℝ)
    (q : ℕ) (β γ h : ℝ) (hh : 0 < h)
    (hinitial : ∀ η : ℝ, 0 < η →
      ∃ s : State, good 0 η s ∧ credit s = 0)
    (hstep : ∀ ε : ℝ, 0 < ε → ∀ i < q, ∀ outTol : ℝ, 0 < outTol →
      ∃ inTol : ℝ, 0 < inTol ∧ ∀ s : State, good i inTol s →
        ∃ s' : State, good (i + 1) outTol s' ∧
          credit s + (4 * β - 2 * γ) * h - ε ≤ credit s')
    (hcapacity : ∀ η : ℝ, 0 < η → ∀ s : State,
      good q η s → credit s ≤ 2 * h + η) :
    ∃ k err : ℕ → ℝ, ∃ E : ℝ,
      k 0 = 0 ∧
      (∀ i < q, k i + (4 * β - 2 * γ) * h - err i ≤ k (i + 1)) ∧
      k q ≤ 2 * h + E ∧ (∑ i ∈ Finset.range q, err i) + E ≤ h := by
  let ε : ℝ := h / ((q : ℝ) + 1)
  have hden : 0 < (q : ℝ) + 1 := by positivity
  have hε : 0 < ε := div_pos hh hden
  obtain ⟨inTol, hin, hchain⟩ :=
    iterate_cuts_with_prescribed_accuracy good credit q ((4 * β - 2 * γ) * h) ε hε
      (hstep ε hε) q 0 (by omega) ε hε
  obtain ⟨s, hs, hs0⟩ := hinitial inTol hin
  obtain ⟨k, hk0, hkstep, sf, hsf, hkfinal⟩ := hchain s hs
  refine ⟨k, fun _ => ε, ε, hk0.trans hs0, hkstep, ?_, ?_⟩
  · rw [hkfinal]
    exact hcapacity ε hε sf (by simpa only [Nat.zero_add] using hsf)
  · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp only [ε]
    apply le_of_eq
    field_simp

end Submission.Obl.br3_critical_packet_forced_root_reduction
