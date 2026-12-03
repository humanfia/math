import Submission.Obl.k4_bounded_fiber_volume

/-!
One-dimensional area bounds with multiplicity counted only at regular points.
They apply to the actual scalar functions on a chosen smooth algebraic branch;
critical fibers and constant components do not contribute variation.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set

noncomputable section

theorem det_real_continuousLinearMap (L : ℝ →L[ℝ] ℝ) : L.det = L 1 := by
  exact LinearMap.det_ring L.toLinearMap

/-- The total variation inside a bounded range is at most the range length
times the regular-fiber multiplicity. No bound on critical fibers is needed. -/
theorem lintegral_deriv_le_of_regular_fibers
    (S : Set ℝ) (hS : MeasurableSet S) (f d : ℝ → ℝ)
    (hd : Measurable d) (hderiv : ∀ x ∈ S, HasDerivAt f (d x) x)
    (hC1 : ∀ x ∈ S, ContDiffAt ℝ 1 f x)
    (a b : ℝ) (hrange : MapsTo f S (Icc a b)) (M : ℕ)
    (hfiber : ∀ y ∈ Icc a b,
      {x : ℝ | x ∈ S ∧ f x = y ∧ d x ≠ 0}.Finite ∧
      {x : ℝ | x ∈ S ∧ f x = y ∧ d x ≠ 0}.ncard ≤ M) :
    (∫⁻ x in S, ENNReal.ofReal |d x|) ≤
      (M : ENNReal) * ENNReal.ofReal (b - a) := by
  classical
  let R : Set ℝ := S ∩ {x | d x ≠ 0}
  have hR : MeasurableSet R := hS.inter ((hd (measurableSet_singleton 0)).compl)
  have hF (x : ℝ) (hx : x ∈ S) : fderiv ℝ f x = ContinuousLinearMap.toSpanSingleton ℝ (d x) :=
    (hderiv x hx).hasFDerivAt.fderiv
  have hdet (x : ℝ) (hx : x ∈ S) : (fderiv ℝ f x).det = d x := by
    rw [det_real_continuousLinearMap, hF x hx]
    simp
  have hlocal (x : ℝ) (hx : x ∈ R) :
      ∃ V : Set ℝ, IsOpen V ∧ x ∈ V ∧ InjOn f V := by
    apply Submission.Obl.k4_bounded_fiber_volume.exists_open_injOn_of_contDiffAt_det_ne_zero
      f x (hC1 x hx.1)
    rw [hdet x hx.1]
    exact hx.2
  have harea :=
    Submission.Obl.k4_bounded_fiber_volume.lintegral_abs_det_le_of_local_inj_finite_fibers
      volume R hR f (fderiv ℝ f)
      (fun x hx => (hderiv x hx.1).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
      hlocal (Icc a b) measurableSet_Icc (fun x hx => hrange hx.1) M
      (fun y hy => by simpa only [R, mem_ofPred_eq, mem_inter_iff, and_assoc,
        and_left_comm, and_comm] using hfiber y hy)
  have heq : (∫⁻ x in S, ENNReal.ofReal |d x|) =
      ∫⁻ x in R, ENNReal.ofReal |d x| := by
    rw [← lintegral_indicator hS, ← lintegral_indicator hR]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ S
    · by_cases hz : d x = 0 <;> simp [R, hx, hz]
    · simp [R, hx]
  rw [heq]
  calc
    (∫⁻ x in R, ENNReal.ofReal |d x|) =
        ∫⁻ x in R, ENNReal.ofReal |(fderiv ℝ f x).det| := by
      apply setLIntegral_congr_fun hR
      intro x hx
      exact congrArg (fun t : ℝ => ENNReal.ofReal |t|) (hdet x hx.1).symm
    _ ≤ (M : ENNReal) * ENNReal.ofReal (b - a) := by
      simpa only [Real.volume_Icc] using harea

/-- A derivative lower bound converts the same regular-fiber variation
estimate into a length estimate for the actual measurable strip preimage. -/
theorem length_le_of_regular_fibers
    (S : Set ℝ) (hS : MeasurableSet S) (f d : ℝ → ℝ)
    (hd : Measurable d) (hderiv : ∀ x ∈ S, HasDerivAt f (d x) x)
    (hC1 : ∀ x ∈ S, ContDiffAt ℝ 1 f x)
    (a b G : ℝ) (hG : 0 < G) (hlarge : ∀ x ∈ S, G ≤ |d x|)
    (hrange : MapsTo f S (Icc a b)) (M : ℕ)
    (hfiber : ∀ y ∈ Icc a b,
      {x : ℝ | x ∈ S ∧ f x = y ∧ d x ≠ 0}.Finite ∧
      {x : ℝ | x ∈ S ∧ f x = y ∧ d x ≠ 0}.ncard ≤ M) :
    ENNReal.ofReal G * volume S ≤
      (M : ENNReal) * ENNReal.ofReal (b - a) := by
  calc
    ENNReal.ofReal G * volume S ≤ ∫⁻ x in S, ENNReal.ofReal |d x| := by
      rw [← setLIntegral_const S]
      exact setLIntegral_mono' hS fun x hx => ENNReal.ofReal_le_ofReal (hlarge x hx)
    _ ≤ (M : ENNReal) * ENNReal.ofReal (b - a) :=
      lintegral_deriv_le_of_regular_fibers S hS f d hd hderiv hC1 a b hrange M hfiber

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
