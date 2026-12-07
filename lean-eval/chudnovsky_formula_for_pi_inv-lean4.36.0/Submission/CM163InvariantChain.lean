import Submission.CM163AnalyticDerivatives

set_option warningAsError false

noncomputable section

open Complex Function UpperHalfPlane
open scoped Manifold

namespace CM163Certificate

open Degree41Analytic WeberSystemCertificate

local notation "D" => Derivative.normalizedDerivOfComplex

def weberInvariantPrime (x : ℂ) : ℂ :=
  24 * (x ^ 12 - 16) ^ 2 * (x ^ 12 + 8) / x ^ 13

def weberInvariantSecond (x : ℂ) : ℂ :=
  24 * (23 * x ^ 36 - 264 * x ^ 24 - 26624) / x ^ 14

theorem stateValue_ne_zero (s : WeberState) (z : ℍ) :
    stateValue s z ≠ 0 := by
  unfold stateValue
  apply mul_ne_zero (pow_ne_zero _ weberPhase_ne_zero)
  rcases s with ⟨kind, phase⟩
  cases kind with
  | f => exact weberF_ne_zero z
  | f1 => exact weberF1_ne_zero z
  | f2 => exact weberF2_ne_zero z

theorem rootValue_ne_zero (s : WeberState) (r : RootRep) (z : ℍ) :
    rootValue s r z ≠ 0 := by
  exact stateValue_ne_zero (scaledState s) (repPoint r z)

theorem cmU_ne_zero (z : ℍ) : cmU z ≠ 0 :=
  pow_ne_zero 2 (rootValue_ne_zero guilleraState guilleraRoot z)

theorem cmV_ne_zero (z : ℍ) : cmV z ≠ 0 :=
  pow_ne_zero 2 (stateValue_ne_zero guilleraState z)

theorem weberInvariant_comp_mdifferentiable (F : ℍ → ℂ)
    (hF : MDiff F) (hF0 : ∀ z, F z ≠ 0) :
    MDiff (fun z => weberInvariant (F z)) := by
  unfold weberInvariant
  exact (((hF.pow 12).sub mdifferentiable_const).pow 3).div
    (hF.pow 12) (fun z => pow_ne_zero 12 (hF0 z))

theorem weberInvariantPrime_comp_mdifferentiable (F : ℍ → ℂ)
    (hF : MDiff F) (hF0 : ∀ z, F z ≠ 0) :
    MDiff (fun z => weberInvariantPrime (F z)) := by
  unfold weberInvariantPrime
  exact (((mdifferentiable_const.mul
      (((hF.pow 12).sub mdifferentiable_const).pow 2)).mul
        ((hF.pow 12).add mdifferentiable_const)).div
      (hF.pow 13) (fun z => pow_ne_zero 13 (hF0 z)))

theorem weberInvariant_comp_D (F : ℍ → ℂ)
    (hF : MDiff F) (hF0 : ∀ z, F z ≠ 0) :
    D (fun z => weberInvariant (F z)) =
      fun z => weberInvariantPrime (F z) * D F z := by
  let A : ℍ → ℂ := fun z => (F z ^ 12 - 16) ^ 3
  let B : ℍ → ℂ := fun z => F z ^ 12
  have hA : MDiff A := ((hF.pow 12).sub mdifferentiable_const).pow 3
  have hB : MDiff B := hF.pow 12
  have hB0 : ∀ z, B z ≠ 0 := fun z => pow_ne_zero 12 (hF0 z)
  have hquot := normalizedDerivOfComplex_div A B hA hB hB0
  rw [show (fun z => weberInvariant (F z)) = A / B by
    funext z
    rfl]
  rw [hquot]
  funext z
  have hDA : D A z =
      3 * (F z ^ 12 - 16) ^ 2 * (12 * F z ^ 11 * D F z) := by
    rw [show A = ((F ^ 12) - (fun _ : ℍ => (16 : ℂ))) ^ 3 by
      funext w
      simp only [A, Pi.pow_apply, Pi.sub_apply]]
    rw [Derivative.normalizedDerivOfComplex_pow _ 3
        ((hF.pow 12).sub mdifferentiable_const),
      Derivative.normalizedDerivOfComplex_sub _ _
        (hF.pow 12) mdifferentiable_const,
      Derivative.normalizedDerivOfComplex_pow F 12 hF,
      Derivative.normalizedDerivOfComplex_const]
    simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply, sub_zero]
    norm_num
  have hDB : D B z = 12 * F z ^ 11 * D F z := by
    rw [show B = F ^ 12 by
      funext w
      simp only [B, Pi.pow_apply],
      Derivative.normalizedDerivOfComplex_pow F 12 hF]
    norm_num [Pi.mul_apply, Pi.pow_apply]
  rw [hDA, hDB]
  unfold A B weberInvariantPrime
  have h := hF0 z
  field_simp [h]
  ring

theorem weberInvariantPrime_comp_D (F : ℍ → ℂ)
    (hF : MDiff F) (hF0 : ∀ z, F z ≠ 0) :
    D (fun z => weberInvariantPrime (F z)) =
      fun z => weberInvariantSecond (F z) * D F z := by
  let A : ℍ → ℂ := fun z =>
    24 * (F z ^ 12 - 16) ^ 2 * (F z ^ 12 + 8)
  let B : ℍ → ℂ := fun z => F z ^ 13
  have hA : MDiff A :=
    (mdifferentiable_const.mul
      (((hF.pow 12).sub mdifferentiable_const).pow 2)).mul
        ((hF.pow 12).add mdifferentiable_const)
  have hB : MDiff B := hF.pow 13
  have hB0 : ∀ z, B z ≠ 0 := fun z => pow_ne_zero 13 (hF0 z)
  have hquot := normalizedDerivOfComplex_div A B hA hB hB0
  rw [show (fun z => weberInvariantPrime (F z)) = A / B by
    funext z
    rfl]
  rw [hquot]
  funext z
  have hD12 : D (F ^ 12) z = 12 * F z ^ 11 * D F z := by
    rw [Derivative.normalizedDerivOfComplex_pow F 12 hF]
    rfl
  have hDsub :
      D ((F ^ 12) - (fun _ : ℍ => (16 : ℂ))) z =
        12 * F z ^ 11 * D F z := by
    rw [Derivative.normalizedDerivOfComplex_sub _ _
        (hF.pow 12) mdifferentiable_const,
      Derivative.normalizedDerivOfComplex_const]
    simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, hD12]
  have hDadd :
      D ((F ^ 12) + (fun _ : ℍ => (8 : ℂ))) z =
        12 * F z ^ 11 * D F z := by
    rw [Derivative.normalizedDerivOfComplex_add _ _
        (hF.pow 12) mdifferentiable_const,
      Derivative.normalizedDerivOfComplex_const]
    simp only [Pi.add_apply, Pi.zero_apply, add_zero, hD12]
  have hDA : D A z =
      24 * (2 * (F z ^ 12 - 16) *
          (12 * F z ^ 11 * D F z)) * (F z ^ 12 + 8) +
        (24 * (F z ^ 12 - 16) ^ 2) *
          (12 * F z ^ 11 * D F z) := by
    rw [show A = ((fun _ : ℍ => (24 : ℂ)) *
      (((F ^ 12) - (fun _ : ℍ => (16 : ℂ))) ^ 2)) *
        ((F ^ 12) + (fun _ : ℍ => (8 : ℂ))) by
      funext w
      simp only [A, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Pi.add_apply]]
    rw [Derivative.normalizedDerivOfComplex_mul _ _
        (mdifferentiable_const.mul
          (((hF.pow 12).sub mdifferentiable_const).pow 2))
        ((hF.pow 12).add mdifferentiable_const),
      Derivative.normalizedDerivOfComplex_mul _ _
        mdifferentiable_const
        (((hF.pow 12).sub mdifferentiable_const).pow 2),
      Derivative.normalizedDerivOfComplex_const,
      Derivative.normalizedDerivOfComplex_pow _ 2
        ((hF.pow 12).sub mdifferentiable_const)]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply,
      zero_mul, zero_add, hDsub, hDadd]
    norm_num
  have hDB : D B z = 13 * F z ^ 12 * D F z := by
    rw [show B = F ^ 13 by
      funext w
      simp only [B, Pi.pow_apply],
      Derivative.normalizedDerivOfComplex_pow F 13 hF]
    norm_num [Pi.mul_apply, Pi.pow_apply]
  rw [hDA, hDB]
  unfold A B weberInvariantSecond
  have h := hF0 z
  field_simp [h]
  ring

theorem weberInvariant_comp_D2 (F : ℍ → ℂ)
    (hF : MDiff F) (hF0 : ∀ z, F z ≠ 0) :
    D (D (fun z => weberInvariant (F z))) = fun z =>
      weberInvariantSecond (F z) * (D F z) ^ 2 +
        weberInvariantPrime (F z) * D (D F) z := by
  rw [weberInvariant_comp_D F hF hF0]
  change D ((fun z => weberInvariantPrime (F z)) * D F) = _
  rw [Derivative.normalizedDerivOfComplex_mul
    (fun z => weberInvariantPrime (F z)) (D F)
    (weberInvariantPrime_comp_mdifferentiable F hF hF0)
    (Derivative.normalizedDerivOfComplex_mdifferentiable hF),
    weberInvariantPrime_comp_D F hF hF0]
  funext z
  change weberInvariantSecond (F z) * D F z * D F z +
      weberInvariantPrime (F z) * D (D F) z = _
  ring

end CM163Certificate
