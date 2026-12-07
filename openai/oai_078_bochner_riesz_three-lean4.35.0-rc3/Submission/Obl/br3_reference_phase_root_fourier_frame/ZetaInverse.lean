import Mathlib
import Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.GramPhase

/-
Adapted from session x0099, root branch x0099, commit 4e24291,
Submission/Obl/Root/ZetaInverse.lean (developed in this LOT tree), renamed into this obligation's
namespace; it uses the accepted o043 module GramDecay.GramPhase in place of x0099's copy.
-/

/-!
# Global inverse of `p ↦ ζ (v, p)` for the frozen phase class

If `∂ₚζ` is definite, `a₀ |u|² ≤ σ ⟪∂ₚζ u, u⟫` with `σ = ±1`, and bounded by `A`, then for every
`v` the map `p ↦ ζ (v, p)` is a bijection of the plane, strongly monotone and bi-Lipschitz:
`a₀ |p - q| ≤ |ζ (v, p) - ζ (v, q)| ≤ A |p - q|`. The inverse is obtained as the fixed point of
the contraction `p ↦ p - t σ (ζ (v, p) - y)` with `t = a₀ / A²`. In the packet decomposition
(Lemma 9.3 of the supplied paper) it matches Fourier modes to packet positions.
-/

open Set
open scoped ContDiff RealInnerProductSpace

namespace Submission.Obl.br3_reference_phase_root_fourier_frame.ZetaInverse

open Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.GramPhase

variable {ζ : E2 → E2 → E2}

/-- Strong monotonicity of `ζ v`. -/
theorem inner_sub_ge (hζ : ContDiff ℝ ∞ (fun q : E2 × E2 => ζ q.1 q.2)) {a₀ σ : ℝ}
    (hdef : ∀ v p u : E2, a₀ * ‖u‖ ^ 2 ≤ σ * ⟪fderiv ℝ (ζ v) p u, u⟫) (v p q : E2) :
    a₀ * ‖p - q‖ ^ 2 ≤ σ * ⟪ζ v p - ζ v q, p - q⟫ := by
  have h := inner_gradDiff_ge hζ hdef 0 0 v p q 0
  simpa [gradDiff] using h

/-- Lipschitz bound for `ζ v`. -/
theorem norm_sub_le (hζ : ContDiff ℝ ∞ (fun q : E2 × E2 => ζ q.1 q.2)) {A : ℝ}
    (hA : ∀ q : E2 × E2, ‖pDeriv ζ q‖ ≤ A) (v p q : E2) :
    ‖ζ v p - ζ v q‖ ≤ A * ‖p - q‖ := by
  have h := gradDiff_eq_integral hζ 0 0 v p q 0
  simp only [gradDiff, zero_smul, add_zero, sub_zero] at h
  rw [h]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun s => diffIntegrand ζ 0 0 v p q (0, s)) (C := A * ‖p - q‖) (fun s _ => by
      simp only [diffIntegrand]
      exact ((pDeriv ζ _).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hA _) (norm_nonneg _)))
  simpa using hb

/-- The definiteness constant is at most the operator bound. -/
theorem a₀_le {a₀ σ A : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (hdef : ∀ v p u : E2, a₀ * ‖u‖ ^ 2 ≤ σ * ⟪fderiv ℝ (ζ v) p u, u⟫)
    (hA : ∀ q : E2 × E2, ‖pDeriv ζ q‖ ≤ A) : a₀ ≤ A := by
  set u : E2 := EuclideanSpace.single 0 1
  have hu : ‖u‖ = 1 := by simp [u]
  have h1 := hdef 0 0 u
  have h2 : σ * ⟪fderiv ℝ (ζ 0) 0 u, u⟫ ≤ A := by
    have hσ1 : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
    calc σ * ⟪fderiv ℝ (ζ 0) 0 u, u⟫ ≤ |σ * ⟪fderiv ℝ (ζ 0) 0 u, u⟫| := le_abs_self _
      _ = |⟪fderiv ℝ (ζ 0) 0 u, u⟫| := by rw [abs_mul, hσ1, one_mul]
      _ ≤ ‖fderiv ℝ (ζ 0) 0 u‖ * ‖u‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖fderiv ℝ (ζ 0) 0‖ * ‖u‖ * ‖u‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ A := by rw [hu, mul_one, mul_one]; exact hA (0, 0)
  rw [hu] at h1
  linarith

/-- Lower Lipschitz bound for `ζ v`. -/
theorem norm_sub_ge (hζ : ContDiff ℝ ∞ (fun q : E2 × E2 => ζ q.1 q.2)) {a₀ σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (hdef : ∀ v p u : E2, a₀ * ‖u‖ ^ 2 ≤ σ * ⟪fderiv ℝ (ζ v) p u, u⟫) (v p q : E2) :
    a₀ * ‖p - q‖ ≤ ‖ζ v p - ζ v q‖ := by
  have h := inner_sub_ge hζ hdef v p q
  have hσ1 : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  have h2 : σ * ⟪ζ v p - ζ v q, p - q⟫ ≤ ‖ζ v p - ζ v q‖ * ‖p - q‖ := by
    calc σ * ⟪ζ v p - ζ v q, p - q⟫ ≤ |σ * ⟪ζ v p - ζ v q, p - q⟫| := le_abs_self _
      _ = |⟪ζ v p - ζ v q, p - q⟫| := by rw [abs_mul, hσ1, one_mul]
      _ ≤ _ := abs_real_inner_le_norm _ _
  rcases eq_or_lt_of_le (norm_nonneg (p - q)) with h0 | hpos
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · have := h.trans h2
    rw [pow_two, ← mul_assoc] at this
    exact le_of_mul_le_mul_right this hpos

/-- The contraction whose fixed point solves `ζ (v, p) = y`. -/
noncomputable def solveMap (ζ : E2 → E2 → E2) (σ t : ℝ) (v y : E2) (p : E2) : E2 :=
  p - (t * σ) • (ζ v p - y)

theorem dist_solveMap_le (hζ : ContDiff ℝ ∞ (fun q : E2 × E2 => ζ q.1 q.2)) {a₀ σ A : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (ha₀ : 0 < a₀)
    (hdef : ∀ v p u : E2, a₀ * ‖u‖ ^ 2 ≤ σ * ⟪fderiv ℝ (ζ v) p u, u⟫)
    (hA : ∀ q : E2 × E2, ‖pDeriv ζ q‖ ≤ A) (v y p q : E2) :
    dist (solveMap ζ σ (a₀ / A ^ 2) v y p) (solveMap ζ σ (a₀ / A ^ 2) v y q) ≤
      Real.sqrt (1 - a₀ ^ 2 / A ^ 2) * dist p q := by
  have hAa : a₀ ≤ A := a₀_le hσ hdef hA
  have hApos : 0 < A := lt_of_lt_of_le ha₀ hAa
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> simp [h]
  set t := a₀ / A ^ 2 with ht
  set d := p - q
  set D := ζ v p - ζ v q
  have heq : solveMap ζ σ t v y p - solveMap ζ σ t v y q = d - (t * σ) • D := by
    simp only [solveMap, d, D, smul_sub]; abel
  rw [dist_eq_norm, dist_eq_norm, heq]
  have hmono : a₀ * ‖d‖ ^ 2 ≤ σ * ⟪D, d⟫ := inner_sub_ge hζ hdef v p q
  have hlip : ‖D‖ ≤ A * ‖d‖ := norm_sub_le hζ hA v p q
  have hsq : ‖d - (t * σ) • D‖ ^ 2 ≤ (1 - a₀ ^ 2 / A ^ 2) * ‖d‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_comm]
    have ht0 : 0 ≤ t := by positivity
    have h1 : (t * σ) ^ 2 = t ^ 2 := by rw [mul_pow, show σ ^ 2 = σ * σ by ring, hσ2, mul_one]
    rw [h1]
    have h2 : ‖D‖ ^ 2 ≤ A ^ 2 * ‖d‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hlip 2
    have h3 : 2 * (t * σ * ⟪D, d⟫) ≥ 2 * t * (a₀ * ‖d‖ ^ 2) := by
      have := mul_le_mul_of_nonneg_left hmono ht0
      nlinarith
    have h4 : t ^ 2 * ‖D‖ ^ 2 ≤ t ^ 2 * (A ^ 2 * ‖d‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have hkey : ‖d‖ ^ 2 - 2 * t * (a₀ * ‖d‖ ^ 2) + t ^ 2 * (A ^ 2 * ‖d‖ ^ 2) =
        (1 - a₀ ^ 2 / A ^ 2) * ‖d‖ ^ 2 := by
      rw [ht]; field_simp; ring
    linarith
  have hnn : 0 ≤ 1 - a₀ ^ 2 / A ^ 2 := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact pow_le_pow_left₀ ha₀.le hAa 2
  calc ‖d - (t * σ) • D‖ = Real.sqrt (‖d - (t * σ) • D‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((1 - a₀ ^ 2 / A ^ 2) * ‖d‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (1 - a₀ ^ 2 / A ^ 2) * ‖d‖ := by
        rw [Real.sqrt_mul hnn, Real.sqrt_sq (norm_nonneg _)]

/-- The contraction constant. -/
noncomputable def contrConst (a₀ A : ℝ) : NNReal := Real.toNNReal (Real.sqrt (1 - a₀ ^ 2 / A ^ 2))

theorem contractingWith_solveMap (hζ : ContDiff ℝ ∞ (fun q : E2 × E2 => ζ q.1 q.2))
    {a₀ σ A : ℝ} (hσ : σ = 1 ∨ σ = -1) (ha₀ : 0 < a₀)
    (hdef : ∀ v p u : E2, a₀ * ‖u‖ ^ 2 ≤ σ * ⟪fderiv ℝ (ζ v) p u, u⟫)
    (hA : ∀ q : E2 × E2, ‖pDeriv ζ q‖ ≤ A) (v y : E2) :
    ContractingWith (contrConst a₀ A) (solveMap ζ σ (a₀ / A ^ 2) v y) := by
  have hAa : a₀ ≤ A := a₀_le hσ hdef hA
  have hApos : 0 < A := lt_of_lt_of_le ha₀ hAa
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun p q => ?_⟩
  · rw [contrConst, Real.toNNReal_lt_one, Real.sqrt_lt' one_pos]
    have : 0 < a₀ ^ 2 / A ^ 2 := by positivity
    linarith
  · rw [contrConst, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact dist_solveMap_le hζ hσ ha₀ hdef hA v y p q

/-- The inverse of `ζ v`. -/
noncomputable def zetaInv (hζ : ContDiff ℝ ∞ (fun q : E2 × E2 => ζ q.1 q.2))
    {a₀ σ A : ℝ} (hσ : σ = 1 ∨ σ = -1) (ha₀ : 0 < a₀)
    (hdef : ∀ v p u : E2, a₀ * ‖u‖ ^ 2 ≤ σ * ⟪fderiv ℝ (ζ v) p u, u⟫)
    (hA : ∀ q : E2 × E2, ‖pDeriv ζ q‖ ≤ A) (v y : E2) : E2 :=
  ContractingWith.fixedPoint _ (contractingWith_solveMap hζ hσ ha₀ hdef hA v y)

theorem zeta_zetaInv (hζ : ContDiff ℝ ∞ (fun q : E2 × E2 => ζ q.1 q.2))
    {a₀ σ A : ℝ} (hσ : σ = 1 ∨ σ = -1) (ha₀ : 0 < a₀)
    (hdef : ∀ v p u : E2, a₀ * ‖u‖ ^ 2 ≤ σ * ⟪fderiv ℝ (ζ v) p u, u⟫)
    (hA : ∀ q : E2 × E2, ‖pDeriv ζ q‖ ≤ A) (v y : E2) :
    ζ v (zetaInv hζ hσ ha₀ hdef hA v y) = y := by
  have hAa : a₀ ≤ A := a₀_le hσ hdef hA
  have hApos : 0 < A := lt_of_lt_of_le ha₀ hAa
  have hfix := ContractingWith.fixedPoint_isFixedPt (contractingWith_solveMap hζ hσ ha₀ hdef hA v y)
  unfold Function.IsFixedPt at hfix
  set p := ContractingWith.fixedPoint _ (contractingWith_solveMap hζ hσ ha₀ hdef hA v y)
  have h : (a₀ / A ^ 2 * σ) • (ζ v p - y) = 0 := by
    have := congrArg (fun w => p - w) hfix
    simp only [solveMap, sub_sub_cancel, sub_self] at this
    exact this
  have hne : a₀ / A ^ 2 * σ ≠ 0 := by
    have : σ ≠ 0 := by rcases hσ with hs | hs <;> simp [hs]
    positivity
  rw [smul_eq_zero] at h
  rcases h with h | h
  · exact absurd h hne
  · exact sub_eq_zero.mp h

theorem zetaInv_zeta (hζ : ContDiff ℝ ∞ (fun q : E2 × E2 => ζ q.1 q.2))
    {a₀ σ A : ℝ} (hσ : σ = 1 ∨ σ = -1) (ha₀ : 0 < a₀)
    (hdef : ∀ v p u : E2, a₀ * ‖u‖ ^ 2 ≤ σ * ⟪fderiv ℝ (ζ v) p u, u⟫)
    (hA : ∀ q : E2 × E2, ‖pDeriv ζ q‖ ≤ A) (v p : E2) :
    zetaInv hζ hσ ha₀ hdef hA v (ζ v p) = p := by
  have h1 := zeta_zetaInv hζ hσ ha₀ hdef hA v (ζ v p)
  have h2 := norm_sub_ge hζ hσ hdef v (zetaInv hζ hσ ha₀ hdef hA v (ζ v p)) p
  rw [h1, sub_self, norm_zero] at h2
  have : ‖zetaInv hζ hσ ha₀ hdef hA v (ζ v p) - p‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (zetaInv hζ hσ ha₀ hdef hA v (ζ v p) - p)])
      (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

/-- The inverse is Lipschitz with constant `a₀⁻¹`. -/
theorem norm_zetaInv_sub_le (hζ : ContDiff ℝ ∞ (fun q : E2 × E2 => ζ q.1 q.2))
    {a₀ σ A : ℝ} (hσ : σ = 1 ∨ σ = -1) (ha₀ : 0 < a₀)
    (hdef : ∀ v p u : E2, a₀ * ‖u‖ ^ 2 ≤ σ * ⟪fderiv ℝ (ζ v) p u, u⟫)
    (hA : ∀ q : E2 × E2, ‖pDeriv ζ q‖ ≤ A) (v y y' : E2) :
    ‖zetaInv hζ hσ ha₀ hdef hA v y - zetaInv hζ hσ ha₀ hdef hA v y'‖ ≤ a₀⁻¹ * ‖y - y'‖ := by
  have h := norm_sub_ge hζ hσ hdef v (zetaInv hζ hσ ha₀ hdef hA v y)
    (zetaInv hζ hσ ha₀ hdef hA v y')
  rw [zeta_zetaInv hζ hσ ha₀ hdef hA v y, zeta_zetaInv hζ hσ ha₀ hdef hA v y'] at h
  rw [le_inv_mul_iff₀ ha₀]
  exact h

theorem zeta_bijective (hζ : ContDiff ℝ ∞ (fun q : E2 × E2 => ζ q.1 q.2))
    {a₀ σ A : ℝ} (hσ : σ = 1 ∨ σ = -1) (ha₀ : 0 < a₀)
    (hdef : ∀ v p u : E2, a₀ * ‖u‖ ^ 2 ≤ σ * ⟪fderiv ℝ (ζ v) p u, u⟫)
    (hA : ∀ q : E2 × E2, ‖pDeriv ζ q‖ ≤ A) (v : E2) : Function.Bijective (ζ v) :=
  ⟨fun p q h => by
    rw [← zetaInv_zeta hζ hσ ha₀ hdef hA v p, h, zetaInv_zeta hζ hσ ha₀ hdef hA v q],
   fun y => ⟨_, zeta_zetaInv hζ hσ ha₀ hdef hA v y⟩⟩

end Submission.Obl.br3_reference_phase_root_fourier_frame.ZetaInverse
