import Mathlib
import ChallengeDeps
import Submission.Obl.Forrelation__gaussian_chain_signal.GaussianSignal
import Submission.Obl.Forrelation__gaussian_chain_signal.Walsh
set_option linter.unusedVariables false

open MeasureTheory
open Submission.Obl.Forrelation__gaussian_chain_signal

/-!
# `Submission.Forrelation.gaussian_chain_signal`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Forrelation__gaussian_chain_signal`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Forrelation__gaussian_chain_signal/`
belong to this obligation.
-/

theorem Submission.Forrelation.gaussian_chain_signal : ∀ (k t : ℕ), (fun (H : Fin (4 ^ t) → Fin (4 ^ t) → ℝ) => (fun (g : ℝ → ℝ) => (fun (b : (Fin (k + 1) × Fin (4 ^ t) → ℝ) → Fin (k + 2) × Fin (4 ^ t) → ℝ) => (fun (Φ : (Fin (k + 2) × Fin (4 ^ t) → ℝ) → ℝ) => (fun (F : (Fin (k + 1) × Fin (4 ^ t) → ℝ) → ℝ) => (fun (γ : MeasureTheory.Measure (Fin (k + 1) × Fin (4 ^ t) → ℝ)) => (1 / (32 : ℝ) ^ (k + 1)) ≤ ∫ G, F G ∂γ) (MeasureTheory.Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) => ProbabilityTheory.gaussianReal 0 1))) ((fun G : Fin (k + 1) × Fin (4 ^ t) → ℝ => Φ (b G)))) ((fun z : Fin (k + 2) × Fin (4 ^ t) → ℝ => (∑ p : Fin (k + 2) → Fin (4 ^ t), (∏ h : Fin (k + 2), z (h, p h)) * (∏ h : Fin (k + 1), ∏ b : Fin (2 * t), if (p h.castSucc).val.testBit b.val && (p h.succ).val.testBit b.val then (-1 : ℝ) else 1)) / ((4 : ℝ) ^ t * (2 : ℝ) ^ (t * (k + 1)))))) ((fun (G : Fin (k + 1) × Fin (4 ^ t) → ℝ) (hj : Fin (k + 2) × Fin (4 ^ t)) => (if hj.1.val = k + 1 then 1 else g (G (Fin.ofNat (k + 1) hj.1.val, hj.2))) * (if hj.1.val = 0 then 1 else g (∑ i : Fin (4 ^ t), H i hj.2 * G (Fin.ofNat (k + 1) (hj.1.val - 1), i)))))) ((fun x : ℝ => ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x - 1 / 2))) ((fun (i j : Fin (4 ^ t)) => (∏ b : Fin (2 * t), if i.val.testBit b.val && j.val.testBit b.val then (-1 : ℝ) else 1) / (2 : ℝ) ^ t)) := by
  classical
  intro k t
  change (1 / (32 : ℝ) ^ (k + 1)) ≤
    ∫ G, frozenPolynomial k t (chainMeans k (hadamard t) centeredCDF G)
      ∂gaussian (Fin (k + 1) × Fin (4 ^ t))
  simp_rw [frozenPolynomial_eq]
  have hlink (i j : Fin (4 ^ t)) :
      1 / ((32 : ℝ) * (4 : ℝ) ^ t) ≤
        hadamard t i j * linkMoment (hadamard t) centeredCDF i j := by
    have h := gaussian_linear_cdf_signal (fun l => hadamard t l j)
      (hadamard_column_unit t j) i
    change (hadamard t i j) ^ 2 / 32 ≤
      hadamard t i j * linkMoment (hadamard t) centeredCDF i j at h
    rw [hadamard_sq] at h
    convert h using 1 <;> ring
  have hsignal := pathStatistic_signal_lower (by positivity : 0 < 4 ^ t) k
    (hadamard t) centeredCDF measurable_centeredCDF abs_centeredCDF_le_one
    (1 / ((32 : ℝ) * (4 : ℝ) ^ t)) (by positivity) hlink
  have hnorm : ((4 ^ t : ℕ) : ℝ) ^ (k + 1) *
      (1 / ((32 : ℝ) * (4 : ℝ) ^ t)) ^ (k + 1) = 1 / (32 : ℝ) ^ (k + 1) := by
    rw [← mul_pow]
    have heq : ((4 ^ t : ℕ) : ℝ) * (1 / ((32 : ℝ) * (4 : ℝ) ^ t)) = 1 / 32 := by
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      field_simp
    rw [heq, div_pow, one_pow]
  simpa only [hnorm] using hsignal
