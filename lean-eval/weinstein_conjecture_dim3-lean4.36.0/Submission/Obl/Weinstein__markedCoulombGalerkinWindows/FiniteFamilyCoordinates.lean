-- Adapted from this LOT tree, o070/x0171 at deb4397, FiniteFamilyCoordinates.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, FiniteFamilyCoordinates.lean.
-- Adapted from this LOT tree, o060/x0156 at bc5c39d, FiniteFamilyCoordinates.lean.
import Submission.Lib.FiniteMorseApproximation.Family
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.FlowCoordinates

/-! # Finite Morse families in transported linear coordinates -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.FlowCoordinates

open Set Submission.Lib.IsolatedRampIndex.FiniteIsolation Submission.Lib.FiniteMorseApproximation
open scoped ContDiff

variable {V Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {b c : ℕ}
  (e : V ≃L[ℝ] State b c) (index₀ : ℕ) (sample : Q → unitInterval)
  (B : unitInterval → V → ℝ) (H : V → ℝ) (N : Set V)
  (φ : Parameter → Flow ℝ V) (R : RampFamily φ 1) (good : Set unitInterval)

def family : Family Q where
  realDim := b
  complexDim := c
  referenceIndex := index₀
  sample := sample
  base p y := B p (e.symm y)
  height y := H (e.symm y)
  block := e '' N
  flow p := flow e.toHomeomorph (φ p)
  ramps := ramps e.toHomeomorph R
  good := good

local notation "P" => family e index₀ sample B H N φ R good

def action (L : ℝ) (p : Parameter) (x : V) := B p.2 x + Real.exp (L*((p.1:ℝ)-1))*H x

theorem coordinate_action (L : ℝ) (p : Parameter) (x : V) :
    (P).action L p (e x) = action B H L p x := by
  change B p.2 (e.symm (e x)) + Real.exp (L*((p.1:ℝ)-1))*H (e.symm (e x)) = _
  rw [e.symm_apply_apply]
  rfl

theorem critical_comp {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : V ≃L[ℝ] Y) {A : V → ℝ} {x : V} (hA : DifferentiableAt ℝ A x) :
    fderiv ℝ (A ∘ T.symm) (T x) = 0 ↔ fderiv ℝ A x = 0 := by
  have d : HasFDerivAt (A ∘ T.symm) ((fderiv ℝ A x).comp T.symm.toContinuousLinearMap) (T x) := by
    have hx : HasFDerivAt A (fderiv ℝ A x) (T.symm (T x)) := by
      rw [T.symm_apply_apply]
      exact hA.hasFDerivAt
    exact hx.comp (T x) T.symm.toContinuousLinearMap.hasFDerivAt
  rw [d.fderiv]
  constructor
  · intro h
    ext y
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,T.symm_apply_apply,
      ContinuousLinearMap.zero_apply] using congrArg (fun K : Y →L[ℝ] ℝ => K (T y)) h
  · intro h
    rw [h,ContinuousLinearMap.zero_comp]

theorem coordinate_critical (L : ℝ) (p : Parameter) (x : V) (hd : DifferentiableAt ℝ (action B H L p) x) :
    critical ((P).action L p) (e x) ↔ fderiv ℝ (action B H L p) x = 0 :=
  critical_comp e hd

/-- The work estimate can be proved directly on the physical time maps and the
physical compact block. Its collar and its numerical constant are unchanged. -/
theorem leg {L T C : ℝ} {p q : Parameter}
    (bound : ∀ t u : ℝ, t ≤ -T → 1+T ≤ u → ∀ x : V,
      (∀ v ∈ Icc t u, (R.ramp p q).evolve () t v x ∈ N) →
      action B H L q ((R.ramp p q).evolve () t u x) ≤ action B H L p x+C) :
    (P).LegBound L T p q C := by
  intro t u ht hu y inside
  obtain ⟨x,rfl⟩ := e.surjective y
  have inc (v : ℝ) (hv : v ∈ Icc t u) : (R.ramp p q).evolve () t v x ∈ N := by
    have hx := inside v hv
    change e ((R.ramp p q).evolve () t v (e.symm (e x))) ∈ e '' N at hx
    rw [e.symm_apply_apply] at hx
    exact e.injective.mem_set_image.mp hx
  change (P).action L q (e ((R.ramp p q).evolve () t u (e.symm (e x)))) ≤ (P).action L p (e x)+C
  rw [e.symm_apply_apply,coordinate_action,coordinate_action]
  exact bound t u ht hu x inc

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.FlowCoordinates
