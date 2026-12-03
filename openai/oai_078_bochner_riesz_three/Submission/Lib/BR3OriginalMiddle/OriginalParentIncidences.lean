/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/OriginalParentIncidences.lean,
branch x0145 through f1e1d91f (OriginalFrameProducts from the same session).
Earlier attributions are retained below.
-/

import Submission.Lib.BR3OriginalMiddle.NormalizedFiniteCore

namespace Submission.Lib.BR3OriginalMiddle

open Finset Submission.Lib.BR3FiniteCore
open scoped Classical

/-- A reference-heavy whole parent keeps positive projection graph
mass against the ORIGINAL point column conditioned on that parent
and the SAME pre-slice label comparison. -/
theorem original_parent_incidence_mass {P Θ : Type*} [Fintype P] [Fintype Θ]
    (p : P → ℝ) (lam : Θ → ℝ) (joint : P → Θ → ℝ)
    (hjoint : ∀ x θ, 0 ≤ joint x θ) {L : ℝ} (hL : 0 < L)
    (hcomp : ∀ x θ, joint x θ ≤ L * p x * lam θ)
    (E : Finset P) (hM : 0 < setMass p E)
    (hheavy : setMass p E ≤ 2 * setMass (fun x => ∑ θ, joint x θ) E) :
    1 / (2 * L) ≤ ∑ x, ∑ θ,
      if x ∈ E ∧ 0 < joint x θ then finiteCoreNormalizedLaw p E x * lam θ else 0 := by
  let I := ∑ x, ∑ θ,
    if x ∈ E ∧ 0 < joint x θ then finiteCoreNormalizedLaw p E x * lam θ else 0
  have hpt (x : P) (θ : Θ) :
      (if x ∈ E then joint x θ else 0) / setMass p E ≤
        L * (if x ∈ E ∧ 0 < joint x θ then finiteCoreNormalizedLaw p E x * lam θ else 0) := by
    by_cases hx : x ∈ E
    · by_cases hpos : 0 < joint x θ
      · simp only [hx, hpos, and_self, ite_true, finiteCoreNormalizedLaw]
        calc
          _ ≤ (L * p x * lam θ) / setMass p E := div_le_div_of_nonneg_right (hcomp x θ) hM.le
          _ = _ := by ring
      · have hz : joint x θ = 0 := le_antisymm (not_lt.mp hpos) (hjoint x θ)
        simp [hx, hz]
    · simp only [hx, false_and, ite_false, zero_div, mul_zero, le_refl]
  have hrow (x : P) : (∑ θ, if x ∈ E then joint x θ else 0) =
      if x ∈ E then ∑ θ, joint x θ else 0 := by
    by_cases hx : x ∈ E <;> simp only [hx, ite_true, ite_false, sum_const_zero]
  have hsum : (∑ x, ∑ θ, (if x ∈ E then joint x θ else 0) / setMass p E) =
      setMass (fun x => ∑ θ, joint x θ) E / setMass p E := by
    simp_rw [← sum_div, hrow]
    rw [← finiteCore_setMass_eq_indicator]
  have htotal := sum_le_sum (s := univ) (fun x _ => sum_le_sum (s := univ) (fun θ _ => hpt x θ))
  simp only [← mul_sum] at htotal
  rw [hsum] at htotal
  change setMass (fun x => ∑ θ, joint x θ) E / setMass p E ≤ L * I at htotal
  have hhalf : 1 / 2 ≤ setMass (fun x => ∑ θ, joint x θ) E / setMass p E := by
    apply (le_div_iff₀ hM).mpr
    linarith only [hheavy]
  change 1 / (2 * L) ≤ I
  apply (div_le_iff₀ (show 0 < 2 * L by positivity)).mpr
  nlinarith only [hhalf.trans htotal]

end Submission.Lib.BR3OriginalMiddle
