import Mathlib
import ChallengeDeps

/-!
# Seed library for `oai_078_bochner_riesz_three`: the multiplier and the Fourier bridges

Our own code (<team>), written for this seed package from the problem statement
(`ChallengeDeps.lean`) and the pinned Mathlib 5e0c4e5 API; no other formal code was read.

* `brMult δ ξ = (max (1 - ‖ξ‖ ^ 2) 0) ^ δ`, the Bochner–Riesz multiplier `(1 - |ξ|²)₊^δ`,
  spelled exactly as inside `bochnerRiesz` (so `bochnerRiesz_eq_brMult` is `rfl`);
* its sign, bound, support, continuity and integrability;
* the bridges to Mathlib's Fourier API (`Real.fourier_eq'`, `Real.fourierInv_eq'`):
  `fourierHatR3 f = 𝓕 f` and `bochnerRiesz δ f = 𝓕⁻ (fun ξ => brMult δ ξ * 𝓕 f ξ)`,
  so that Mathlib's inversion, Plancherel and Schwartz-space results apply directly.

PHASE-B DRAFT: this file has not been compiled yet. Phase B compiles it in docker against the
sealed deps (read-only); a lemma that does not go through is repaired or removed, never left
unproved (the seed contract forbids it).
-/

open MeasureTheory FourierTransform

namespace Submission.Seed.BR3

/-- The Bochner–Riesz multiplier `(1 - ‖ξ‖²)₊^δ` (real `rpow`), spelled as in `bochnerRiesz`. -/
noncomputable def brMult (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  max (1 - ‖ξ‖ ^ 2) 0 ^ δ

/-- `bochnerRiesz` with its multiplier named. -/
theorem bochnerRiesz_eq_brMult (δ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    bochnerRiesz δ f x =
      ∫ ξ, (brMult δ ξ : ℂ) * fourierHatR3 f ξ *
        Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℝ)) :=
  rfl

theorem brMult_nonneg (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) : 0 ≤ brMult δ ξ :=
  Real.rpow_nonneg (le_max_right _ _) δ

theorem brMult_le_one {δ : ℝ} (hδ : 0 ≤ δ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    brMult δ ξ ≤ 1 := by
  have h1 : max (1 - ‖ξ‖ ^ 2) 0 ≤ 1 := by
    have : 0 ≤ ‖ξ‖ ^ 2 := sq_nonneg _
    exact max_le (by linarith) zero_le_one
  exact Real.rpow_le_one (le_max_right _ _) h1 hδ

theorem brMult_eq_zero_of_one_le_norm {δ : ℝ} (hδ : 0 < δ) {ξ : EuclideanSpace ℝ (Fin 3)}
    (hξ : 1 ≤ ‖ξ‖) : brMult δ ξ = 0 := by
  have h1 : 1 - ‖ξ‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg ξ]
  rw [brMult, max_eq_right h1, Real.zero_rpow hδ.ne']

theorem brMult_pos_of_norm_lt_one (δ : ℝ) {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ‖ξ‖ < 1) :
    0 < brMult δ ξ := by
  have h1 : 0 < 1 - ‖ξ‖ ^ 2 := by nlinarith [norm_nonneg ξ]
  rw [brMult, max_eq_left h1.le]
  exact Real.rpow_pos_of_pos h1 δ

theorem brMult_of_norm_le_one (δ : ℝ) {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ‖ξ‖ ≤ 1) :
    brMult δ ξ = (1 - ‖ξ‖ ^ 2) ^ δ := by
  have h1 : 0 ≤ 1 - ‖ξ‖ ^ 2 := by nlinarith [norm_nonneg ξ]
  rw [brMult, max_eq_left h1]

theorem continuous_brMult {δ : ℝ} (hδ : 0 < δ) : Continuous (brMult δ) := by
  show Continuous fun ξ : EuclideanSpace ℝ (Fin 3) => max (1 - ‖ξ‖ ^ 2) 0 ^ δ
  exact ((continuous_const.sub (continuous_norm.pow 2)).max continuous_const).rpow_const
    fun _ => Or.inr hδ.le

theorem support_brMult_subset {δ : ℝ} (hδ : 0 < δ) :
    Function.support (brMult δ) ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  intro ξ hξ
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  exact (Function.mem_support.mp hξ) (brMult_eq_zero_of_one_le_norm hδ (le_of_lt (not_le.mp h)))

/-- The multiplier, as a complex function, is integrable on `ℝ³` (bounded, compact support). -/
theorem integrable_brMult {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) => (brMult δ ξ : ℂ)) := by
  have hc : Continuous fun ξ : EuclideanSpace ℝ (Fin 3) => (brMult δ ξ : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_brMult hδ)
  have hsupp : Function.support (fun ξ : EuclideanSpace ℝ (Fin 3) => (brMult δ ξ : ℂ)) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    intro ξ hξ
    have hne : brMult δ ξ ≠ 0 := fun h0 =>
      (Function.mem_support.mp hξ) (by simp only [h0, Complex.ofReal_zero])
    exact support_brMult_subset hδ (Function.mem_support.mpr hne)
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _))

/-- The problem's Fourier transform is Mathlib's `𝓕` (`Real.fourier_eq'`). -/
theorem fourierHatR3_eq_fourier (f : EuclideanSpace ℝ (Fin 3) → ℂ) :
    fourierHatR3 f = 𝓕 f := by
  funext ξ
  rw [fourierHatR3, Real.fourier_eq']
  congr 1
  funext x
  try dsimp only
  rw [smul_eq_mul]
  congr 2
  push_cast
  ring

/-- The problem's operator is Mathlib's inverse transform of `brMult δ · 𝓕 f`
(`Real.fourierInv_eq'`, `real_inner_comm`). -/
theorem bochnerRiesz_eq_fourierInv (δ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℂ) :
    bochnerRiesz δ f = 𝓕⁻ (fun ξ => (brMult δ ξ : ℂ) * 𝓕 f ξ) := by
  funext x
  rw [bochnerRiesz_eq_brMult, Real.fourierInv_eq', fourierHatR3_eq_fourier]
  congr 1
  funext ξ
  try dsimp only
  rw [smul_eq_mul]
  have h : (↑(2 * Real.pi * inner ℝ ξ x) * Complex.I : ℂ) =
      2 * Real.pi * Complex.I * (inner ℝ x ξ : ℝ) := by
    rw [real_inner_comm x ξ]
    push_cast
    ring
  rw [h]
  ring

end Submission.Seed.BR3
