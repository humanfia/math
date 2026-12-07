import Submission.Obl.k4_original_observation_atlas_encoding.Source
import Submission.Lib.K4ChartLifting.Sizes

/-!
Formatted ORIGINAL assigned priors under the actual affine frame change.
There is no division by an assigned mass or intercept-class mass. The exact
coefficient Jacobian and polynomial pullback formats are imported from the
accepted chart-lifting library.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open Submission.Lib.K4ChartLifting
open Submission.Obl.k4_original_observation_atlas_encoding

noncomputable section

/-- An affine normalization of the FULL assigned original prior retains
a fixed polynomial format. The frame size and Jacobian enter only its format
exponent, never a posterior or selected class normalization. -/
theorem formatted_normalized_original_prior
    {N : ℝ} (hN : 2 ≤ N) {Mν Dν MA DA MF : ℕ}
    (F : Frame) (hq : F.q ≠ 0) (hD : IsUnit F.D.det)
    (ν : Measure Trajectory) (hν : PriorFormat N Mν Dν ν)
    (A₀ : Set Trajectory) (hA₀ : MeasurableSet A₀)
    (hAfmt : ∀ i : ℕ, Fmt (N ^ MA) DA {x : Fin 6 → ℝ | (i, x) ∈ A₀})
    (hframe : F.normBound ≤ N ^ MF) (hjac : |F.normMatrix.det|⁻¹ ≤ N ^ MF) :
    PriorFormat N (Mν + MA + MF + 2) (max Dν DA)
      ((ν.restrict A₀).map F.normTraj) := by
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 ≤ N := by linarith
  obtain ⟨n, hn, c, copy, S, hj, hνeq⟩ := hν
  let M := Mν + MA + MF + 2
  let pieces : Fin n → Set (Fin 6 → ℝ) := fun j =>
    F.denormCoeff ⁻¹' (S j ∩ {x : Fin 6 → ℝ | (copy j, x) ∈ A₀})
  have hνpow : N ^ Mν ≤ N ^ M := pow_le_pow_right₀ hN1 (by dsimp [M]; omega)
  have hsum : N ^ Mν + N ^ MA ≤ N ^ M := by
    have hp : N ^ Mν ≤ N ^ (Mν + MA) := pow_le_pow_right₀ hN1 (by omega)
    have hq : N ^ MA ≤ N ^ (Mν + MA) := pow_le_pow_right₀ hN1 (by omega)
    calc
      N ^ Mν + N ^ MA ≤ 2 * N ^ (Mν + MA) := by linarith
      _ ≤ N * N ^ (Mν + MA) := mul_le_mul_of_nonneg_right hN (by positivity)
      _ = N ^ (Mν + MA + 1) := by rw [pow_succ]; ring
      _ ≤ N ^ M := pow_le_pow_right₀ hN1 (by dsimp [M]; omega)
  have hprod : N ^ Mν * N ^ MF ≤ N ^ M := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hN1 (by dsimp [M]; omega)
  refine ⟨n, hn.trans hνpow, fun j => c j * |F.normMatrix.det|⁻¹, copy, pieces, ?_, ?_⟩
  · intro j
    obtain ⟨hc0, hc, hi, hfmt, hs⟩ := hj j
    have hfmt' : Fmt (N ^ Mν) Dν (S j) := hfmt
    have hpieces : Fmt (N ^ M) (max Dν DA) (pieces j) :=
      (F.fmt_denorm_piece (hfmt'.inter (hAfmt (copy j)))).mono hsum le_rfl
    refine ⟨mul_nonneg hc0 (inv_nonneg.mpr (abs_nonneg _)),
      (mul_le_mul hc hjac (inv_nonneg.mpr (abs_nonneg _)) (by positivity)).trans hprod,
      hi.trans hνpow, hpieces, ?_⟩
    intro x hx i
    have hxold : F.denormCoeff x ∈ S j := hx.1
    have hbound := F.abs_normCoeff_le (F.denormCoeff x) (N ^ Mν)
      (one_le_pow₀ hN1) (hs _ hxold) i
    rw [F.normCoeff_denormCoeff hq hD] at hbound
    exact hbound.trans ((mul_le_mul_of_nonneg_right hframe (by positivity)).trans
      (by simpa only [mul_comm] using hprod))
  · rw [hνeq, F.map_normTraj_prior hq hD c copy S A₀ hA₀]
    apply Finset.sum_congr rfl
    intro j _
    rw [ENNReal.ofReal_mul (hj j).1]

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
