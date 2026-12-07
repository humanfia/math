import Mathlib

/-! # The two projections of a chart for an affine forcing equation -/

namespace Submission.Obl.Weinstein__irreducibleSliceProjectionChart
noncomputable section

open Filter Function
open scoped ContDiff Topology

variable {Z P X Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Test a chart tangent against a cokernel element. Surjectivity of the two
projections realizes arbitrary forcing increments, with a zero coupling
increment when the joint projection is surjective. -/
theorem projection_tangent_tests {φ : Z → P × (X × ℝ)} {z : Z}
    (hφ : DifferentiableAt ℝ φ z) (Q : P →L[ℝ] Y)
    {R : X × ℝ → Y} {D : (X × ℝ) →L[ℝ] Y} (hD : HasFDerivAt R D (φ z).2)
    (he : ∀ᶠ y in 𝓝 z, R (φ y).2 = Q (φ y).1)
    (ℓ : Y → ℝ) (b : ℝ) (hb : ∀ y, ℓ (D y) = y.2 * b)
    (p₀ : P) (r₀ : ℝ) :
    let π := fun y => p₀ + (φ y).1
    let ρ := fun y => r₀ + (φ y).2.2
    (Surjective (fderiv ℝ π z) → b = 0 → ∀ t, ℓ (Q t) = 0) ∧
      (Surjective (fderiv ℝ (fun y => (π y,ρ y)) z) → ∀ t, ℓ (Q t) = 0) := by
  let J := fderiv ℝ φ z
  let P' := (ContinuousLinearMap.fst ℝ P (X × ℝ)).comp J
  let X' := (ContinuousLinearMap.snd ℝ P (X × ℝ)).comp J
  let R' := (ContinuousLinearMap.snd ℝ X ℝ).comp X'
  have hp₀ : HasFDerivAt (fun y => (φ y).1) P' z := hφ.hasFDerivAt.fst
  have hx : HasFDerivAt (fun y => (φ y).2) X' z := hφ.hasFDerivAt.snd
  have hp : HasFDerivAt (fun y => p₀ + (φ y).1) P' z := hp₀.const_add p₀
  have hr : HasFDerivAt (fun y => r₀ + (φ y).2.2) R' z := hx.snd.const_add r₀
  change (fun y => R (φ y).2) =ᶠ[𝓝 z] (fun y => Q (φ y).1) at he
  have eq := ((hD.comp z hx).congr_of_eventuallyEq he.symm).unique (Q.hasFDerivAt.comp z hp₀)
  have hpair (v : Z) : ℓ (Q (P' v)) = R' v * b :=
    (congrArg ℓ (DFunLike.congr_fun eq v).symm).trans (hb (X' v))
  dsimp only
  rw [hp.fderiv,(hp.prodMk hr).fderiv]
  constructor
  · intro hπ hzero t
    obtain ⟨v,rfl⟩ := hπ t
    rw [hpair,hzero,mul_zero]
  · intro H t
    obtain ⟨v,hv⟩ := H (t,0)
    have hpv : P' v = t := congrArg Prod.fst hv
    have hrv : R' v = 0 := congrArg Prod.snd hv
    rw [← hpv,hpair,hrv,zero_mul]

end
end Submission.Obl.Weinstein__irreducibleSliceProjectionChart
