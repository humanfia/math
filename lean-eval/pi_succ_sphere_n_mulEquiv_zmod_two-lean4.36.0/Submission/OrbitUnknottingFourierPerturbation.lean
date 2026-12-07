import Mathlib
import Submission.FiniteSmoothRangeAvoidance
import Submission.SOCartesianRadialExtension

/-!
# A finite-dimensional periodic perturbation family for orbit unknotting

For a Euclidean target `E`, a pair `(a,b) : E × E` determines the period-one
Fourier perturbation

`u ↦ cos(2πu) • a + sin(2πu) • b`.

This is the parameter family used in the high-codimension general-position
step.  The parameter evaluation map is onto whenever the corresponding
two-dimensional circle difference is nonzero; hence secant and tangent
failures can be expressed as lower-dimensional bad parameter ranges and
simultaneously avoided using `FiniteSmoothRangeAvoidance`.
-/

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Topology ContDiff RealInnerProductSpace

namespace Submission
namespace OrbitUnknottingFourier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The ordinary real lift of the unit additive circle. -/
def circleLift (u : ℝ) : ℝ × ℝ :=
  (Real.cos (2 * Real.pi * u), Real.sin (2 * Real.pi * u))

theorem contDiff_circleLift : ContDiff ℝ ∞ circleLift := by
  exact (Real.contDiff_cos.comp
    (contDiff_const.mul contDiff_id)).prodMk
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

theorem periodic_circleLift : Function.Periodic circleLift 1 := by
  intro u
  apply Prod.ext
  · change Real.cos (2 * Real.pi * (u + 1)) = Real.cos (2 * Real.pi * u)
    rw [show 2 * Real.pi * (u + 1) = 2 * Real.pi * u + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  · change Real.sin (2 * Real.pi * (u + 1)) = Real.sin (2 * Real.pi * u)
    rw [show 2 * Real.pi * (u + 1) = 2 * Real.pi * u + 2 * Real.pi by ring,
      Real.sin_add_two_pi]

/-- The real trigonometric lift agrees with the Cartesian coordinates already
used for `AddCircle 1` throughout the normalization pipeline. -/
theorem circleLift_eq_addCircleCartesian (u : ℝ) :
    circleLift u = addCircleCartesian (u : AddCircle (1 : ℝ)) := by
  apply Prod.ext
  · change Real.cos (2 * Real.pi * u) =
      ((AddCircle.homeomorphCircle one_ne_zero
        (u : AddCircle (1 : ℝ)) : Circle) : ℂ).re
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
      Circle.coe_exp]
    norm_num only [div_one]
    rw [Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.cos_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  · change Real.sin (2 * Real.pi * u) =
      ((AddCircle.homeomorphCircle one_ne_zero
        (u : AddCircle (1 : ℝ)) : Circle) : ℂ).im
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
      Circle.coe_exp]
    norm_num only [div_one]
    rw [Complex.exp_mul_I]
    simp only [Complex.add_im, Complex.mul_im, Complex.cos_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
      Complex.I_re, Complex.I_im]
    ring

/-- Cartesian coordinates retain the full additive-circle point. -/
theorem injective_addCircleCartesian :
    Function.Injective addCircleCartesian := by
  intro a b hab
  apply (AddCircle.homeomorphCircle one_ne_zero).injective
  apply Subtype.ext
  apply Complex.ext
  · simpa [addCircleCartesian] using congrArg Prod.fst hab
  · simpa [addCircleCartesian] using congrArg Prod.snd hab

/-- Distinct quotient-circle points have a nonzero Cartesian secant. -/
theorem addCircleCartesian_sub_ne_zero {a b : AddCircle (1 : ℝ)}
    (hab : a ≠ b) :
    addCircleCartesian a - addCircleCartesian b ≠ 0 := by
  rw [sub_ne_zero]
  exact fun h => hab (injective_addCircleCartesian h)

/-- Real representatives of distinct quotient-circle points likewise have a
nonzero trigonometric secant. -/
theorem circleLift_sub_ne_zero {u v : ℝ}
    (huv : (u : AddCircle (1 : ℝ)) ≠ (v : AddCircle (1 : ℝ))) :
    circleLift u - circleLift v ≠ 0 := by
  rw [circleLift_eq_addCircleCartesian, circleLift_eq_addCircleCartesian]
  exact addCircleCartesian_sub_ne_zero huv

/-- The unscaled tangent coefficient pair of the unit circle. -/
def circleTangent (u : ℝ) : ℝ × ℝ :=
  (-Real.sin (2 * Real.pi * u), Real.cos (2 * Real.pi * u))

theorem circleTangent_ne_zero (u : ℝ) : circleTangent u ≠ 0 := by
  intro h
  have h₁ : -Real.sin (2 * Real.pi * u) = 0 :=
    congrArg Prod.fst h
  have h₂ : Real.cos (2 * Real.pi * u) = 0 :=
    congrArg Prod.snd h
  have hs : Real.sin (2 * Real.pi * u) = 0 := by linarith
  have hunit := Real.sin_sq_add_cos_sq (2 * Real.pi * u)
  rw [hs, h₂] at hunit
  norm_num at hunit

/-- A pair of target vectors is the finite-dimensional perturbation
parameter. -/
abbrev Parameter (E : Type*) := E × E

/-- Evaluate a pair of target vectors against a scalar pair. -/
def pairCombination (d : ℝ × ℝ) (p : Parameter E) : E :=
  d.1 • p.1 + d.2 • p.2

/-- A nonzero scalar pair lets the two-vector parameter family move in every
target direction.  This is the elementary submersion calculation behind the
parametric avoidance argument. -/
theorem surjective_pairCombination {d : ℝ × ℝ} (hd : d ≠ 0) :
    Function.Surjective (pairCombination (E := E) d) := by
  intro y
  by_cases h₁ : d.1 = 0
  · have h₂ : d.2 ≠ 0 := by
      intro h
      apply hd
      exact Prod.ext h₁ h
    refine ⟨(0, d.2⁻¹ • y), ?_⟩
    simp [pairCombination, h₁, h₂]
  · refine ⟨(d.1⁻¹ • y, 0), ?_⟩
    simp [pairCombination, h₁]

/-- Surjectivity for the parameter variation along a genuine circle secant. -/
theorem surjective_secantCombination {u v : ℝ}
    (huv : (u : AddCircle (1 : ℝ)) ≠ (v : AddCircle (1 : ℝ))) :
    Function.Surjective
      (pairCombination (E := E) (circleLift u - circleLift v)) :=
  surjective_pairCombination (circleLift_sub_ne_zero huv)

/-- Surjectivity for the parameter variation of the tangent equation. -/
theorem surjective_tangentCombination (u : ℝ) :
    Function.Surjective
      (pairCombination (E := E) (circleTangent u)) :=
  surjective_pairCombination (circleTangent_ne_zero u)

/-- The period-one Fourier perturbation associated to a parameter pair. -/
def perturbation (p : Parameter E) (u : ℝ) : E :=
  pairCombination (circleLift u) p

/-- Exact phase derivative of the two-mode Fourier perturbation. -/
theorem hasDerivAt_perturbation (p : Parameter E) (u : ℝ) :
    HasDerivAt (perturbation p)
      ((2 * Real.pi) • pairCombination (circleTangent u) p) u := by
  have harg : HasDerivAt (fun z : ℝ => 2 * Real.pi * z)
      (2 * Real.pi) u := by
    simpa using (hasDerivAt_id u).const_mul (2 * Real.pi)
  have hcos := (Real.hasDerivAt_cos (2 * Real.pi * u)).scomp u harg
  have hsin := (Real.hasDerivAt_sin (2 * Real.pi * u)).scomp u harg
  have h := (hcos.smul_const p.1).add (hsin.smul_const p.2)
  have hder :
      ((2 * Real.pi) • -Real.sin (2 * Real.pi * u)) • p.1 +
          ((2 * Real.pi) • Real.cos (2 * Real.pi * u)) • p.2 =
        (2 * Real.pi) • pairCombination (circleTangent u) p := by
    unfold pairCombination circleTangent
    module
  rw [hder] at h
  change HasDerivAt
    (fun y : ℝ =>
      Real.cos (2 * Real.pi * y) • p.1 +
        Real.sin (2 * Real.pi * y) • p.2)
    ((2 * Real.pi) • pairCombination (circleTangent u) p) u
  apply h.congr_of_eventuallyEq
  filter_upwards with y
  rfl

theorem contDiff_perturbation (p : Parameter E) :
    ContDiff ℝ ∞ (perturbation p) := by
  exact ((Real.contDiff_cos.comp
    (contDiff_const.mul contDiff_id)).smul contDiff_const).add
      ((Real.contDiff_sin.comp
        (contDiff_const.mul contDiff_id)).smul contDiff_const)

theorem contDiff_joint_perturbation :
    ContDiff ℝ ∞ (fun q : Parameter E × ℝ => perturbation q.1 q.2) := by
  exact ((Real.contDiff_cos.comp
    (contDiff_const.mul contDiff_snd)).smul contDiff_fst.fst).add
      ((Real.contDiff_sin.comp
        (contDiff_const.mul contDiff_snd)).smul contDiff_fst.snd)

theorem periodic_perturbation (p : Parameter E) :
    Function.Periodic (perturbation p) 1 := by
  intro u
  rw [perturbation, perturbation, periodic_circleLift u]

/-- The same perturbation descended to the quotient circle. -/
def circlePerturbation (p : Parameter E) (a : AddCircle (1 : ℝ)) : E :=
  pairCombination (addCircleCartesian a) p

@[simp] theorem circlePerturbation_coe (p : Parameter E) (u : ℝ) :
    circlePerturbation p (u : AddCircle (1 : ℝ)) = perturbation p u := by
  rw [circlePerturbation, perturbation, circleLift_eq_addCircleCartesian]

theorem continuous_circlePerturbation (p : Parameter E) :
    Continuous (circlePerturbation p) := by
  exact ((continuous_addCircleCartesian.fst.smul continuous_const).add
    (continuous_addCircleCartesian.snd.smul continuous_const))

/-- Smooth endpoint-fixed scalar used to perturb a path of curves without
changing either endpoint. -/
def endpointWeight (s : ℝ) : ℝ := s * (1 - s)

theorem contDiff_endpointWeight : ContDiff ℝ ∞ endpointWeight :=
  contDiff_id.mul (contDiff_const.sub contDiff_id)

@[simp] theorem endpointWeight_zero : endpointWeight 0 = 0 := by
  simp [endpointWeight]

@[simp] theorem endpointWeight_one : endpointWeight 1 = 0 := by
  simp [endpointWeight]

/-- Add a Fourier perturbation to a path of periodic curves while fixing its
two endpoint curves. -/
def perturbedTrack (H : ℝ → ℝ → E) (p : Parameter E)
    (s u : ℝ) : E :=
  H s u + endpointWeight s • perturbation p u

@[simp] theorem perturbedTrack_zero (H : ℝ → ℝ → E)
    (p : Parameter E) (u : ℝ) :
    perturbedTrack H p 0 u = H 0 u := by
  simp [perturbedTrack]

@[simp] theorem perturbedTrack_one (H : ℝ → ℝ → E)
    (p : Parameter E) (u : ℝ) :
    perturbedTrack H p 1 u = H 1 u := by
  simp [perturbedTrack]

theorem periodic_perturbedTrack (H : ℝ → ℝ → E)
    (hH : ∀ s, Function.Periodic (H s) 1) (p : Parameter E) (s : ℝ) :
    Function.Periodic (perturbedTrack H p s) 1 := by
  intro u
  rw [perturbedTrack, perturbedTrack, hH s u, periodic_perturbation p u]

theorem contDiff_perturbedTrack
    (H : ℝ → ℝ → E)
    (hH : ContDiff ℝ ∞ (fun q : ℝ × ℝ => H q.1 q.2))
    (p : Parameter E) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => perturbedTrack H p q.1 q.2) := by
  have hp : ContDiff ℝ ∞
      (fun q : ℝ × ℝ => perturbation p q.2) :=
    (contDiff_perturbation p).comp contDiff_snd
  exact hH.add ((contDiff_endpointWeight.comp contDiff_fst).smul hp)

end OrbitUnknottingFourier
end Submission
