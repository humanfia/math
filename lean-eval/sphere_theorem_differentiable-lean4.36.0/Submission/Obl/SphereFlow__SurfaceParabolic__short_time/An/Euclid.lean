import Mathlib
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.Basic
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.EuclidAux
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.EuclidEst

/-!
# Euclidean lemmas (§2)

Proofs of the statements of `Assumed/Euclid.lean`, with the same names and statements: the 2D
Sobolev embedding, the standard mollifier and its properties, convolution with the mollifier
(`L²` bound, smoothness, derivatives, approximation of the identity with rate, bounds on all
derivatives), and the Friedrichs commutator lemma.

The mollifier at scale `ε` is `ε⁻² φ(ε⁻¹ z)` where `φ` is a fixed normalized smooth bump supported
in the closed unit ball (`EuclidAux.mollA`); the generic arguments are in `An/EuclidAux.lean` and
`An/EuclidEst.lean`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time

/-! ## §2 Euclidean lemmas -/

section Euclid

/-- 2D Sobolev embedding: a `C²` compactly supported function is bounded by the integral of its
mixed second derivative `∂₀∂₁`. -/
theorem sobolev2d (h : R2 → ℝ) (hh : ContDiff ℝ 2 h) (hc : HasCompactSupport h) (z : R2) :
    |h z| ≤ ∫ y, |iteratedFDeriv ℝ 2 h y (fun m => eb m)| :=
  EuclidAux.sobolev2d_aux h hh hc z

/-- The standard mollifier at scale `ε` (a normalized smooth bump, even, supported in the ball of
radius `ε`). -/
noncomputable def moll (ε : ℝ) (z : R2) : ℝ := EuclidAux.mollA ε z

theorem moll_nonneg (ε : ℝ) (z : R2) : 0 ≤ moll ε z := EuclidAux.mollA_nonneg ε z
theorem moll_even (ε : ℝ) (z : R2) : moll ε (-z) = moll ε z := EuclidAux.mollA_even ε z
set_option linter.unusedVariables false in
theorem moll_smooth {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (moll ε) := EuclidAux.mollA_smooth ε
theorem moll_support {ε : ℝ} (hε : 0 < ε) : tsupport (moll ε) ⊆ Metric.closedBall 0 ε :=
  EuclidAux.mollA_tsupport hε
theorem moll_integral {ε : ℝ} (hε : 0 < ε) : ∫ z, moll ε z = 1 := EuclidAux.mollA_integral hε

/-- Convolution with the mollifier. -/
noncomputable def conv (ε : ℝ) (g : R2 → ℝ) (z : R2) : ℝ := ∫ y, moll ε (z - y) * g y

private theorem conv_eq_kc (ε : ℝ) (g : R2 → ℝ) :
    conv ε g = EuclidAux.kc (EuclidAux.mollA ε) g := rfl

/-- Convolution does not increase the `L²` norm. -/
theorem conv_sq_integral_le {ε : ℝ} (hε : 0 < ε) (g : R2 → ℝ) (hg : Continuous g)
    (hc : HasCompactSupport g) :
    ∫ z, (conv ε g z) ^ 2 ≤ ∫ z, (g z) ^ 2 := by
  have h := EuclidAux.integral_kc_sq_le (EuclidAux.mollA_nonneg ε)
    (EuclidAux.mollA_smooth ε).continuous (EuclidAux.mollA_hcs hε) hg hc
  rw [EuclidAux.mollA_integral hε, one_pow, one_mul] at h
  rw [conv_eq_kc]
  exact h

set_option linter.unusedVariables false in
/-- Convolution with the mollifier of a continuous compactly supported function is smooth. -/
theorem conv_contDiff {ε : ℝ} (hε : 0 < ε) (g : R2 → ℝ) (hg : Continuous g)
    (hc : HasCompactSupport g) : ContDiff ℝ ∞ (conv ε g) := by
  rw [conv_eq_kc, EuclidAux.kc_eq]
  exact (EuclidAux.mollA_hcs hε).contDiff_convolution_left _ (EuclidAux.mollA_smooth ε)
    hg.locallyIntegrable

set_option linter.unusedVariables false in
/-- Derivatives commute with convolution. -/
theorem fderiv_conv {ε : ℝ} (hε : 0 < ε) (g : R2 → ℝ) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (z v : R2) :
    fderiv ℝ (conv ε g) z v = conv ε (fun y => fderiv ℝ g y v) z := by
  simp only [conv_eq_kc, EuclidAux.kc_eq]
  have hloc : LocallyIntegrable (EuclidAux.mollA ε) :=
    (EuclidAux.mollA_smooth ε).continuous.locallyIntegrable
  rw [(hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hloc hg z).fderiv]
  exact convolution_precompR_apply _ hloc (hc.fderiv ℝ) (hg.continuous_fderiv (by simp)) z v

/-- Approximation of the identity, with rate. -/
theorem conv_sub_sq_integral_le {ε : ℝ} (hε : 0 < ε) (g : R2 → ℝ) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) :
    ∫ z, (conv ε g z - g z) ^ 2 ≤ ε ^ 2 * ∫ z, ‖fderiv ℝ g z‖ ^ 2 := by
  rw [conv_eq_kc]
  exact EuclidAux.kc_sub_sq_integral_le hε g hg hc

/-- The Friedrichs commutator lemma: for `c` with globally bounded first derivatives,
`‖c (η_ε * ∂_v g) - η_ε * (c ∂_v g)‖_{L²} ≤ C ‖Dc‖_∞ ‖v‖ ‖g‖_{L²}`, uniformly in `ε`. -/
theorem friedrichs : ∃ C : ℝ, ∀ {ε : ℝ}, 0 < ε → ∀ (c : R2 → ℝ) (L : ℝ), ContDiff ℝ 1 c →
    (∀ z, ‖fderiv ℝ c z‖ ≤ L) → ∀ (g : R2 → ℝ), ContDiff ℝ 1 g → HasCompactSupport g →
    ∀ v : R2,
    ∫ z, (c z * conv ε (fun y => fderiv ℝ g y v) z -
        conv ε (fun y => c y * fderiv ℝ g y v) z) ^ 2 ≤
      C * L ^ 2 * ‖v‖ ^ 2 * ∫ z, (g z) ^ 2 := by
  refine ⟨(EuclidAux.Acst + 1) ^ 2, ?_⟩
  intro ε hε c L hc hL g hg hgc v
  simp only [conv_eq_kc]
  exact EuclidAux.friedrichs_aux hε c L hc hL g hg hgc v

/-- Uniform bounds on all derivatives of a mollified function, for a fixed scale. -/
theorem conv_iteratedFDeriv_le {ε : ℝ} (hε : 0 < ε) (m : ℕ) : ∃ C : ℝ, ∀ (g : R2 → ℝ),
    Continuous g → HasCompactSupport g → ∀ (B : ℝ), (∀ y, |g y| ≤ B) →
    ∀ (R : ℝ), tsupport g ⊆ Metric.closedBall 0 R → ∀ z,
    ‖iteratedFDeriv ℝ m (conv ε g) z‖ ≤ C * (R + 1) ^ 2 * B := by
  obtain ⟨C, hC⟩ := EuclidAux.kc_iteratedFDeriv_le hε m
  refine ⟨C, fun g hg hgc B hB R hR z => ?_⟩
  rw [conv_eq_kc]
  exact hC g hg hgc B hB R hR z

end Euclid

end Submission.Obl.SphereFlow__SurfaceParabolic__short_time
