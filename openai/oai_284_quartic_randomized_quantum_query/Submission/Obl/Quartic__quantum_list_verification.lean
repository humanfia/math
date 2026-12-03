import Submission.Obl.Quartic__quantum_list_verification.Probability
import Submission.Obl.Quartic__quantum_list_verification.Slots
set_option linter.unusedVariables false

open Submission.Obl.Quartic__quantum_list_verification
open Submission.Obl.Quartic__randomized_totalization

/-!
# `Submission.Quartic.quantum_list_verification`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Quartic__quantum_list_verification`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Quartic__quantum_list_verification/`
belong to this obligation.
-/

theorem Submission.Quartic.quantum_list_verification : ∀ (n m r w q v p : ℕ) (F : QueryComplexity.BoolFun n) (A : QueryComplexity.QuantumAlgorithm n w q) (output : QueryComplexity.QBasis n w → Finset (Fin m)) (ver : Fin m → QueryComplexity.QuantumAlgorithm n v p) (delta eta : ℝ), 1 ≤ n → 1 ≤ m → 1 ≤ r → 0 ≤ delta → 0 ≤ eta → delta + (r + 1 : ℝ) * eta ≤ 1 / 3 → (∀ s, (output s).card ≤ r) → (∀ x : Fin n → Bool, F x = false → ∀ i, (ver i).acceptProb x ≤ eta) → (∀ x : Fin n → Bool, F x = true → ∃ i : Fin m, 1 - delta ≤ (∑ s, if i ∈ output s then Complex.normSq (A.finalState x s) else 0) ∧ 1 - eta ≤ (ver i).acceptProb x) → ∃ (W T : ℕ) (B : QueryComplexity.QuantumAlgorithm n W T), T ≤ q + 2 * r * (p + 1) ∧ B.Computes F := by
  classical
  intro n m r w q v p F A output ver delta eta hn hm hr hdelta heta herr hcard hs hc
  obtain ⟨slots, hslots⟩ := exists_slots output hm hcard
  obtain ⟨W, B, hB⟩ := realize_or A (fun s j => ver (slots s j))
  have hre : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have heta1 : eta ≤ 1 := by
    nlinarith [mul_nonneg hre heta]
  refine ⟨W, q + r * p, B, ?_, ?_⟩
  · nlinarith
  · intro x
    cases hfx : F x with
    | false =>
      simp only [Bool.false_eq_true, if_false]
      rw [hB]
      calc
        _ ≤ (r : ℝ) * eta := (measurement A x).expect_le_const (fun s => by
          calc
            orProb (fun j => ver (slots s j)) x ≤ ∑ j, (ver (slots s j)).acceptProb x :=
              orProb_le_sum _ _
            _ ≤ ∑ _ : Fin r, eta := Finset.sum_le_sum (fun j _ => hs x hfx (slots s j))
            _ = (r : ℝ) * eta := by simp)
        _ ≤ 1 / 3 := by nlinarith
    | true =>
      simp only [if_true]
      obtain ⟨i, hcover, hver⟩ := hc x hfx
      have hmass : 1 - delta ≤
          (measurement A x).expect (fun s => indicator (i ∈ output s)) := by
        simpa [Law.expect, measurement, indicator, mul_ite] using hcover
      have hpoint (s : QueryComplexity.QBasis n w) :
          (1 - eta) * indicator (i ∈ output s) ≤
            orProb (fun j => ver (slots s j)) x := by
        by_cases hi : i ∈ output s
        · obtain ⟨j, hj⟩ := hslots s i hi
          simp only [indicator, hi, if_true, mul_one]
          calc
            1 - eta ≤ (ver i).acceptProb x := hver
            _ = (ver (slots s j)).acceptProb x := by rw [hj]
            _ ≤ orProb (fun j => ver (slots s j)) x :=
              acceptProb_le_orProb (fun k => ver (slots s k)) x j
        · simp only [indicator, hi, if_false, mul_zero]
          exact orProb_nonneg _ _
      have hprod := (measurement A x).expect_mono hpoint
      rw [Law.expect_mul] at hprod
      have hlower := mul_le_mul_of_nonneg_left hmass (sub_nonneg.mpr heta1)
      rw [hB]
      nlinarith [mul_nonneg hdelta heta, mul_nonneg hre heta]
