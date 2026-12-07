import Mathlib
import ChallengeDeps
import Submission.Obl.Quartic__coherent_algorithm_mixture.Preparation
import Submission.Obl.Quartic__execute_samplers.Padding
import Submission.Obl.Quartic__execute_samplers.Bind
set_option linter.unusedVariables false

/-!
# `Submission.Quartic.coherent_algorithm_mixture`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Quartic__coherent_algorithm_mixture`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Quartic__coherent_algorithm_mixture/`
belong to this obligation.
-/

theorem Submission.Quartic.coherent_algorithm_mixture : ∃ K : ℕ, 1 ≤ K ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (n w cap : ℕ), 1 ≤ n → ∀ (q : ι → ℕ) (A : ∀ j : ι, QueryComplexity.QuantumAlgorithm n w (q j)) (weight : ι → ℝ), (∀ j : ι, 0 ≤ weight j) → (∑ j : ι, weight j) = 1 → (∀ j : ι, q j ≤ cap) → ∃ (W r : ℕ) (B : QueryComplexity.QuantumAlgorithm n W r) (read : QueryComplexity.QBasis n W → ι × QueryComplexity.QBasis n w), r ≤ K * (cap + 1) ∧ ∀ (x : Fin n → Bool) (j : ι) (s : QueryComplexity.QBasis n w), (∑ u : QueryComplexity.QBasis n W, if read u = (j, s) then Complex.normSq (B.finalState x u) else 0) = weight j * Complex.normSq ((A j).finalState x s) := by
  classical
  refine ⟨2, by decide, ?_⟩
  intro ι _ _ n w cap hn q A weight hw hsum hq
  have hpad (j : ι) :=
    Submission.Obl.Quartic__execute_samplers.padding cap (A j) (hq j)
  choose v D decode hD using hpad
  obtain ⟨v₀, P, label, hP⟩ :=
    Submission.Obl.Quartic__coherent_algorithm_mixture.prepare_distribution
      n hn weight hw hsum
  obtain ⟨W, B, decodeB, hB⟩ :=
    Submission.Obl.Quartic__execute_samplers.dependent_bind P
      (fun u => v (label u)) (fun u => D (label u))
  let read : QueryComplexity.QBasis n W → ι × QueryComplexity.QBasis n w :=
    fun u => (label (decodeB u).1, decode (label (decodeB u).1) (decodeB u).2)
  have hexpect (x : Fin n → Bool) (f : ι × QueryComplexity.QBasis n w → ℝ) :
      Submission.Obl.Quartic__execute_samplers.massExpect B x (fun u => f (read u)) =
        ∑ j, weight j * Submission.Obl.Quartic__execute_samplers.massExpect
          (A j) x (fun s => f (j, s)) := by
    change Submission.Obl.Quartic__execute_samplers.massExpect B x
      (fun u => (fun z : Σ s : QueryComplexity.QBasis n v₀,
        QueryComplexity.QBasis n (v (label s)) =>
          f (label z.1, decode (label z.1) z.2)) (decodeB u)) = _
    rw [hB x (fun z => f (label z.1, decode (label z.1) z.2))]
    trans Submission.Obl.Quartic__execute_samplers.massExpect P x
      (fun u => Submission.Obl.Quartic__execute_samplers.massExpect
        (A (label u)) x (fun s => f (label u, s)))
    · apply congrArg (Submission.Obl.Quartic__execute_samplers.massExpect P x)
      funext u
      exact hD (label u) x (fun s => f (label u, s))
    exact hP x (fun j => Submission.Obl.Quartic__execute_samplers.massExpect
      (A j) x (fun s => f (j, s)))
  refine ⟨W, 0 + 2 * (cap + 1), B, read, by omega, ?_⟩
  intro x j s
  simpa [Submission.Obl.Quartic__execute_samplers.massExpect,
    Prod.mk.injEq, ite_and, mul_ite, ite_mul] using
    hexpect x (fun z => if z = (j, s) then (1 : ℝ) else 0)
