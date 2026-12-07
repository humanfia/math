import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.MultiLevelLightness
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.IsotropicFrameBounds
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.WindowNumerics

/-! Actual multi-level lightness caps the current class law using the FULL
original reference. The linear profile then expresses this at the finer
class query, with no normalization by a class's own prior mass. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal

noncomputable section

section Original

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν E B f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {ρ Ξ d₁ τ α e : ℝ} {H : Fin W → Set Incidence}
    (hlight : a.multiLevelLight N L ρ Ξ d₁ τ α e ν H)

include hlight

/-- Every dominated portion of the actual local group satisfies the
original lightness bound with the original full reference unchanged. -/
theorem AtlasData.multiLevelLight.local_class_mass_le
    (hN0 : 0 < N) (v : Fin a.n) (b : Fin p.C) (hw : p.world (a.original v) = p.world b)
    (hlev : a.level ≤ p.lev b) {ag width : ℝ} (code : ℤ)
    (hgain : Ξ ≤ ag) (hag : ag ≤ 1 / 8)
    (hroom : p.r (p.lev b) + 2 * ag * L ≤ L) (hwidth : 0 < width) (hwidth1 : width ≤ 1)
    (hdepth : p.r a.level ≤ p.r (p.lev b) + ag * L)
    (hprecision : N ^ α * delta N (p.r a.level + e *
      (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log N)) + width / 2 ≤
        N ^ (ρ * Ξ * L + τ) * delta N (p.r (p.lev b) + ag * L))
    (μ : Measure Incidence)
    (hμ : μ ≤ ENNReal.ofReal (ω (p.world b)) • ((ν (p.world b)).prod volume))
    (hsupport : ∀ᵐ z ∂μ, z ∈ a.localGroupEvent H v b width code) :
    μ univ ≤ ENNReal.ofReal (N ^ (-((d₁ * ag + ρ * Ξ) * L) - τ)) *
      originalReference p ω ν b := by
  have hh := (hlight v b hw hlev ag width code hgain hag hroom hwidth hwidth1 hdepth hprecision).le
  have hm : μ univ = μ (a.localGroupEvent H v b width code) := by
    apply measure_congr
    filter_upwards [hsupport] with z hz
    exact propext (iff_true_intro hz).symm
  calc
    _ = μ (a.localGroupEvent H v b width code) := hm
    _ ≤ ENNReal.ofReal (ω (p.world b)) *
        ((ν (p.world b)).prod volume) (a.localGroupEvent H v b width code) := hμ _
    _ ≤ ENNReal.ofReal (ω (p.world b)) *
        (ENNReal.ofReal (N ^ (-((d₁ * ag + ρ * Ξ) * L) - τ) /
          (2 : ℝ) ^ p.T (p.lev b)) * ν (p.world b) (p.assigned b)) :=
      mul_le_mul' le_rfl hh
    _ = _ := by
      rw [originalReference_eq, div_eq_mul_inv, ENNReal.ofReal_mul (Real.rpow_nonneg hN0.le _)]
      ac_rfl

include hp in
/-- Express the actual light-group cap at the SAME finer class query
used by the slab route. Only the frozen linear-profile tolerance is lost. -/
theorem AtlasData.multiLevelLight.local_class_profile_mass_le
    (hN : 1 ≤ N) (hlinear : ∀ t, 0 ≤ t → t ≤ L → |f t - f 0 - d₁ * t| ≤ δ₀ * L)
    (v : Fin a.n) (b : Fin p.C) (hw : p.world (a.original v) = p.world b)
    (hlev : a.level ≤ p.lev b) {ag width : ℝ} (code : ℤ)
    (hgain : Ξ ≤ ag) (hag : ag ≤ 1 / 8)
    (hroom : p.r (p.lev b) + 2 * ag * L ≤ L) (hwidth : 0 < width) (hwidth1 : width ≤ 1)
    (hdepth : p.r a.level ≤ p.r (p.lev b) + ag * L)
    (hrjL : p.r (p.lev b) ≤ L)
    (hrclass : 0 ≤ p.r (p.lev b) + ag * L) (hrclassL : p.r (p.lev b) + ag * L ≤ L)
    (hprecision : N ^ α * delta N (p.r a.level + e *
      (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log N)) + width / 2 ≤
        N ^ (ρ * Ξ * L + τ) * delta N (p.r (p.lev b) + ag * L))
    (μ : Measure Incidence)
    (hμ : μ ≤ ENNReal.ofReal (ω (p.world b)) • ((ν (p.world b)).prod volume))
    (hsupport : ∀ᵐ z ∂μ, z ∈ a.localGroupEvent H v b width code) :
    μ univ ≤ ENNReal.ofReal (ω (p.world b)) *
      ENNReal.ofReal (p.κ * (originalClockLength p b) ^ 3 *
        N ^ (-f (p.r (p.lev b) + ag * L) - ρ * Ξ * L - τ + 4 * δ₀ * L)) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hq : 0 < originalClockLength p b := originalClockLength_pos p b
  have hj := (hp.level_bounds (p.lev b) (hp.label_level b)).2.1.le
  have hdiff := profile_increment_le hlinear hj hrjL hrclass hrclassL
  have hpower : N ^ (-((d₁ * ag + ρ * Ξ) * L) - τ) *
      N ^ (-f (p.r (p.lev b)) + 2 * δ₀ * L) ≤
        N ^ (-f (p.r (p.lev b) + ag * L) - ρ * Ξ * L - τ + 4 * δ₀ * L) := by
    rw [← Real.rpow_add hN0]
    apply Real.rpow_le_rpow_of_exponent_le hN
    nlinarith
  calc
    _ ≤ ENNReal.ofReal (N ^ (-((d₁ * ag + ρ * Ξ) * L) - τ)) *
        originalReference p ω ν b :=
      hlight.local_class_mass_le hN0 v b hw hlev code hgain hag hroom hwidth hwidth1 hdepth
        hprecision μ hμ hsupport
    _ ≤ ENNReal.ofReal (N ^ (-((d₁ * ag + ρ * Ξ) * L) - τ)) *
        (ENNReal.ofReal (ω (p.world b)) * ENNReal.ofReal (p.κ *
          N ^ (-f (p.r (p.lev b)) + 2 * δ₀ * L) * (originalClockLength p b) ^ 3)) :=
      mul_le_mul' le_rfl (original_reference_isotropic_upper hp hN b)
    _ = ENNReal.ofReal (ω (p.world b)) * ENNReal.ofReal
        (p.κ * (originalClockLength p b) ^ 3 *
          (N ^ (-((d₁ * ag + ρ * Ξ) * L) - τ) *
            N ^ (-f (p.r (p.lev b)) + 2 * δ₀ * L))) := by
      rw [show p.κ * (originalClockLength p b) ^ 3 *
          (N ^ (-((d₁ * ag + ρ * Ξ) * L) - τ) * N ^ (-f (p.r (p.lev b)) + 2 * δ₀ * L)) =
        N ^ (-((d₁ * ag + ρ * Ξ) * L) - τ) *
          (p.κ * N ^ (-f (p.r (p.lev b)) + 2 * δ₀ * L) * (originalClockLength p b) ^ 3) by ring,
        ENNReal.ofReal_mul (Real.rpow_nonneg hN0.le _)]
      ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hpower (by positivity)))

end Original
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
