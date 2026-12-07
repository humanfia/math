module

public import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ProgressionSpectra
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.WeightedGeometricSum
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.PhasePolynomial

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/Fourier/PhaseModeEstimate.lean`. -/

public section

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open Finset
open Set
open scoped BigOperators

namespace Erdos197

theorem four_mul_norm_add_normalizedDft_phaseFourierTest_le {modulus : ℕ} [NeZero modulus]
    (scale drift : ℝ) (frequency : PhaseProduct) (character : ℕ →₀ ℤ) (mode : ZMod modulus) :
    4 * ‖ZMod.toAddCircle mode + phaseCharacter character frequency +
      ((drift / scale : ℝ) : AddCircle (1 : ℝ))‖ *
      ‖ZMod.normalizedDft (fun entry : ZMod modulus ↦ phaseFourierTest character drift
        (phaseSample scale frequency (entry.val : ℤ))) mode‖ ≤ 2 / (modulus : ℝ) := by
  let phase := ZMod.toAddCircle mode + phaseCharacter character frequency +
    ((drift / scale : ℝ) : AddCircle (1 : ℝ))
  let ratio := ((-phase).toCircle : ℂ)
  have hratio : ‖ratio‖ = 1 := Circle.norm_coe _
  have hentry (entry : ZMod modulus) : ZMod.stdAddChar (-(entry * mode)) *
      phaseFourierTest character drift (phaseSample scale frequency (entry.val : ℤ)) =
      ratio ^ entry.val := by
    have hcast : entry * mode = entry.val • mode := by
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
    rw [ZMod.stdAddChar_apply, hcast]
    change ((ZMod.toAddCircle (-(entry.val • mode))).toCircle : ℂ) *
      phaseFourierTest character drift (phaseSample scale frequency (entry.val : ℤ)) = _
    rw [map_neg, map_nsmul, phaseFourierTest, phaseSample, phaseCharacter_zsmul,
      Nat.cast_smul_eq_nsmul]
    change ((-(entry.val • ZMod.toAddCircle mode)).toCircle : ℂ) *
      ((-(entry.val • phaseCharacter character frequency +
        ((drift * ((entry.val : ℝ) / scale) : ℝ) : AddCircle (1 : ℝ)))).toCircle : ℂ) = _
    rw [show drift * ((entry.val : ℝ) / scale) = entry.val • (drift / scale) by
      rw [nsmul_eq_mul]; ring]
    rw [AddCircle.coe_nsmul, ← nsmul_add, ← Circle.coe_mul, ← AddCircle.toCircle_add,
      ← neg_add, ← nsmul_add, ← add_assoc, ← smul_neg, AddCircle.toCircle_nsmul,
      Circle.coe_pow]
  have hsum : (∑ entry : ZMod modulus, ratio ^ entry.val) =
      ∑ index ∈ range modulus, ratio ^ index := by
    cases modulus with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ modulus => exact Fin.sum_univ_eq_sum_range _ _
  have hdf : ZMod.normalizedDft (fun entry : ZMod modulus ↦ phaseFourierTest character drift
        (phaseSample scale frequency (entry.val : ℤ))) mode =
      (modulus : ℂ)⁻¹ * ∑ index ∈ range modulus, ratio ^ index := by
    rw [← hsum, ZMod.normalizedDft, ZMod.dft_apply]
    congr 1
    exact sum_congr rfl fun entry _ ↦ hentry entry
  rw [hdf, norm_mul, norm_inv, Complex.norm_natCast, mul_left_comm (4 * ‖phase‖),
    ← div_eq_inv_mul]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg modulus)
  have hgeom : ‖1 - ratio‖ * ‖∑ index ∈ range modulus, ratio ^ index‖ ≤ 2 := by
    simpa [one_add_one_eq_two] using
      norm_one_sub_mul_norm_sum_range_mul_pow_le (fun _ ↦ (1 : ℂ)) hratio modulus
  refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans hgeom
  simpa only [norm_neg, ratio] using AddCircle.four_mul_norm_le_norm_one_sub_toCircle (-phase)

theorem exists_near_phaseCharacter_of_le_norm_normalizedDft {bound threshold : ℝ}
    (hbound : 0 < bound) (hthreshold : 0 < threshold)
    {test : ℝ × PhaseProduct → ℂ} (htest : Continuous test) :
    ∃ modes : Finset ((ℕ →₀ ℤ) × ℝ), ∃ radius : ℝ, 0 < radius ∧
      ∀ (modulus : ℕ) [NeZero modulus] (scale : ℝ), 0 < scale →
        (modulus : ℝ) / scale ≤ bound → (1 : ℝ) ≤ (modulus : ℝ) / scale →
        ∀ (frequency : PhaseProduct) (mode : ZMod modulus),
          threshold ≤ ‖ZMod.normalizedDft (fun entry : ZMod modulus ↦
            test (phaseSample scale frequency (entry.val : ℤ))) mode‖ →
          ∃ phaseMode ∈ modes, scale * ‖ZMod.toAddCircle mode +
            phaseCharacter phaseMode.1 frequency +
            ((phaseMode.2 / scale : ℝ) : AddCircle (1 : ℝ))‖ ≤ radius := by
  classical
  obtain ⟨coeffs, hcoeffs⟩ := exists_phaseFourierTest_sum_uniform hbound
    (half_pos hthreshold) htest
  let mass := ∑ phaseMode ∈ coeffs.support, ‖coeffs phaseMode‖
  let radius := (mass + 1) / threshold
  have hmass : 0 ≤ mass := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hradius : 0 < radius := div_pos (by positivity) hthreshold
  refine ⟨coeffs.support, radius, hradius, ?_⟩
  intro modulus inst scale hscale hmodulus hmodulusLower frequency mode hlarge
  let sample (entry : ZMod modulus) := phaseSample scale frequency (entry.val : ℤ)
  let polynomial (entry : ZMod modulus) := ∑ phaseMode ∈ coeffs.support,
    coeffs phaseMode * phaseFourierTest phaseMode.1 phaseMode.2 (sample entry)
  have herr (entry : ZMod modulus) : ‖test (sample entry) - polynomial entry‖ ≤ threshold / 2 :=
    (hcoeffs (sample entry) ⟨by dsimp [sample, phaseSample]; positivity,
      (div_le_div_of_nonneg_right (by exact_mod_cast (ZMod.val_lt entry).le) hscale.le).trans
        hmodulus⟩).le
  have hdferr : ‖ZMod.normalizedDft (test ∘ sample) mode -
      ZMod.normalizedDft polynomial mode‖ ≤ threshold / 2 := by
    simp only [ZMod.normalizedDft_apply, ← sum_sub_distrib, ← mul_sub]
    calc
      _ ≤ ∑ entry : ZMod modulus, (modulus : ℝ)⁻¹ * (threshold / 2) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun entry _ ↦ ?_)
        rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
        have hunit : ‖ZMod.stdAddChar (-(entry * mode))‖ = 1 := Circle.norm_coe _
        rw [hunit, one_mul]
        exact mul_le_mul_of_nonneg_left (herr entry) (by positivity)
      _ = _ := by
        rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ (by exact_mod_cast (NeZero.ne modulus)), one_mul]
  have hdfpoly : ZMod.normalizedDft polynomial mode = ∑ phaseMode ∈ coeffs.support,
      coeffs phaseMode * ZMod.normalizedDft (fun entry ↦
        phaseFourierTest phaseMode.1 phaseMode.2 (sample entry)) mode := by
    simp only [ZMod.normalizedDft_apply, polynomial, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun phaseMode _ ↦ sum_congr rfl fun entry _ ↦ by ring
  by_contra! hfar
  have hpoly : ‖ZMod.normalizedDft polynomial mode‖ ≤ mass / (2 * radius) := by
    rw [hdfpoly, div_eq_mul_inv, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun phaseMode hmode ↦ ?_)
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    let distance := ‖ZMod.toAddCircle mode + phaseCharacter phaseMode.1 frequency +
      ((phaseMode.2 / scale : ℝ) : AddCircle (1 : ℝ))‖
    let value := ‖ZMod.normalizedDft (fun entry ↦
      phaseFourierTest phaseMode.1 phaseMode.2 (sample entry)) mode‖
    have hnear : radius ≤ scale * distance := (hfar phaseMode hmode).le
    have hgeom : 4 * distance * value ≤ 2 / (modulus : ℝ) :=
      four_mul_norm_add_normalizedDft_phaseFourierTest_le scale phaseMode.2
        frequency phaseMode.1 mode
    have hscale' : scale ≤ (modulus : ℝ) := by
      simpa only [one_mul] using (le_div_iff₀ hscale).mp hmodulusLower
    have hmul : 2 * radius * value ≤ 1 := calc
      2 * radius * value ≤ 2 * (scale * distance) * value := by gcongr
      _ = (scale / 2) * (4 * distance * value) := by ring
      _ ≤ (scale / 2) * (2 / (modulus : ℝ)) := by gcongr
      _ = scale / (modulus : ℝ) := by ring
      _ ≤ 1 := (div_le_one (hscale.trans_le hscale')).mpr hscale'
    rw [← one_div]
    apply (le_div_iff₀ (by positivity : 0 < 2 * radius)).mpr
    change value * (2 * radius) ≤ 1
    rwa [mul_comm]
  have hlt : mass / (2 * radius) < threshold / 2 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    have hmul : threshold * radius = mass + 1 := by
      change threshold * ((mass + 1) / threshold) = mass + 1
      rw [mul_comm threshold, div_mul_cancel₀ _ hthreshold.ne']
    nlinarith
  have htriangle := norm_sub_le (ZMod.normalizedDft (test ∘ sample) mode -
    ZMod.normalizedDft polynomial mode) (-ZMod.normalizedDft polynomial mode)
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at htriangle
  change threshold ≤ ‖ZMod.normalizedDft (test ∘ sample) mode‖ at hlarge
  linarith

end Erdos197

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
