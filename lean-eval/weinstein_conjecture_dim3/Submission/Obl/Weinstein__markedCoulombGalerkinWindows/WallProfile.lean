-- Adapted from this LOT tree, o070/x0171 at deb4397, WallProfile.lean.
-- Adapted from this LOT tree, o063/622f532 at 622f532, WallProfile.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicTransition
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.MonopoleTime

/-! Smooth outer confinement with a prescribed error in the physical equation. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicWall

open Set

theorem transition (A R : ℝ) (hA : 0 < A) {η : ℝ} (hη : 0 < η) :
    Nonempty (Transition A R η) := by
  have jets := Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate.sourceJets_of_constant_ends
    CappedProfile.smooth (fun _ ht => CappedProfile.left ht.le) (fun _ ht => CappedProfile.right ht.le)
  obtain ⟨J,hJ⟩ := jets.bound 2
  apply transition_of_bound A R hA hη (J := J)
  intro h
  simpa only [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_zero,Real.norm_eq_abs] using hJ h

/-- The additional harmonic force can be made small in time C¹ at every
point of a confined path, with an arbitrary inner radius and barrier amplitude. -/
theorem transition_for_error (A R D ε : ℝ) (hA : 0 < A) (hD : 0 ≤ D) (hε : 0 < ε) :
    ∃ (η : ℝ) (p : Transition A R η), 0 < η ∧
      ∀ (s h : ℝ → ℝ) (t v : ℝ), s t ∈ Icc (-2:ℝ) 2 →
        HasDerivAt s (velocity A (p.k (h t)) (s t)) t → HasDerivAt h v t → |v| ≤ D →
        |(s t+2)*deriv p.k (h t)| ≤ ε ∧
        |deriv (fun u => (s u+2)*deriv p.k (h u)) t| ≤ ε := by
  let η := ε/(5*A+4*D+4)
  have hd : 0 < 5*A+4*D+4 := by positivity
  have hη : 0 < η := div_pos hε hd
  obtain ⟨p⟩ := transition A R hA hη
  refine ⟨η,p,hη,fun s h t v hs ds dh hv => ?_⟩
  obtain ⟨h₁,h₂⟩ := coefficient_derivative p hA.le hs ds dh hv
  have heq : η*(5*A+4*D+4) = ε := div_mul_cancel₀ _ hd.ne'
  constructor
  · apply h₁.trans
    rw [← heq]
    nlinarith [mul_nonneg hη.le hA.le,mul_nonneg hη.le hD]
  · apply h₂.trans
    nlinarith

/-- One choice works on the entire logarithmic interval. Its amplitude and inner
radius exclude all unwanted low states while its spatial Hessian and time force
meet the prescribed error at every penalty parameter. -/
theorem parameters_for_reserve (B J : ℝ) {μ L D ε : ℝ}
    (hμ : 0 < μ) (hL : 0 ≤ L) (hD : 0 ≤ D) (hε : 0 < ε) :
    ∃ A R σ : ℝ, 5 ≤ A ∧ 0 < R ∧ 0 < σ ∧ B+J < 4*A/3 ∧ B+J < (μ*Real.exp (-L))*R ∧
      (∀ t : unitInterval, μ*Real.exp (-L) ≤ μ*Real.exp (L*((t:ℝ)-1))) ∧
      12*σ ≤ ε ∧ 5*A*σ+4*σ*D ≤ ε ∧ Nonempty (Transition A R σ) := by
  let u := μ*Real.exp (-L)
  let A := 5 + |B+J|
  let R := 1 + |B+J|/u
  let σ := ε/(12+5*A+4*D)
  have hu : 0 < u := mul_pos hμ (Real.exp_pos _)
  have hA : 5 ≤ A := by dsimp [A]; linarith [abs_nonneg (B+J)]
  have hApos : 0 < A := by linarith
  have hR : 0 < R := by dsimp [R]; positivity
  have hd : 0 < 12+5*A+4*D := by positivity
  have hσ : 0 < σ := div_pos hε hd
  have exactε : σ*(12+5*A+4*D) = ε := div_mul_cancel₀ _ hd.ne'
  refine ⟨A,R,σ,hA,hR,hσ,?_,?_,?_,?_,?_,transition A R hApos hσ⟩
  · dsimp [A]
    linarith [le_abs_self (B+J),abs_nonneg (B+J)]
  · change B+J < u*(1+|B+J|/u)
    rw [mul_add,mul_one,mul_div_cancel₀ _ hu.ne']
    linarith [le_abs_self (B+J)]
  · intro t
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hμ.le
    nlinarith only [mul_nonneg hL t.property.1]
  · nlinarith only [exactε,mul_nonneg hApos.le hσ.le,mul_nonneg hσ.le hD]
  · nlinarith only [exactε,hσ.le]

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicWall
