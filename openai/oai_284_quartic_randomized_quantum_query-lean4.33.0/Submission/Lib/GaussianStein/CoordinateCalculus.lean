/-
Adapted from: here:o012
Original proofs by session x0041.
-/

import Submission.Lib.GaussianStein.Chain

namespace Submission.Lib.GaussianStein

/-- A real linear functional is the sum of its coordinate contributions. -/
theorem linear_apply_eq_sum_coordinates {I : Type*} [Fintype I] [DecidableEq I]
    (L : (I → ℝ) →L[ℝ] ℝ) (v : I → ℝ) :
    L v = ∑ i : I, v i * L (Pi.single i 1) := by
  have hv : v = ∑ i : I, v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    L v = L (∑ i : I, v i • Pi.single i (1 : ℝ)) := congrArg L hv
    _ = _ := by simp

/-- A section varying only one coordinate has the corresponding basis-vector derivative. -/
theorem hasDerivAt_update_vector {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ℝ) (i : I) :
    HasDerivAt (fun x => Function.update v i x) (Pi.single i (1 : ℝ)) (v i) := by
  apply hasDerivAt_pi.mpr
  intro j
  convert! hasDerivAt_coordinate_update v i j using 1
  by_cases h : j = i
  · subst j
    simp
  · simp [Pi.single_apply, h, Ne.symm h]

/-- Derivatives along a finite-dimensional curve are sums of the scalar coordinate derivatives. -/
theorem hasDerivAt_finite_coordinate_chain {I : Type*} [Fintype I] [DecidableEq I]
    {F : (I → ℝ) → ℝ} {y : ℝ → I → ℝ} {dy p : I → ℝ} {x : ℝ}
    (hF : DifferentiableAt ℝ F (y x))
    (hp : ∀ i, HasDerivAt (fun u => F (Function.update (y x) i u)) (p i) (y x i))
    (hy : HasDerivAt y dy x) :
    HasDerivAt (fun u => F (y u)) (∑ i : I, dy i * p i) x := by
  have hc (i : I) : fderiv ℝ F (y x) (Pi.single i (1 : ℝ)) = p i := by
    have hFi : HasFDerivAt F (fderiv ℝ F (y x)) (Function.update (y x) i (y x i)) := by
      simpa only [Function.update_eq_self] using hF.hasFDerivAt
    exact (hFi.comp_hasDerivAt (y x i) (hasDerivAt_update_vector (y x) i)).unique (hp i)
  have h := hF.hasFDerivAt.comp_hasDerivAt x hy
  rw [linear_apply_eq_sum_coordinates] at h
  simp only [hc] at h
  convert! h using 1

end Submission.Lib.GaussianStein
