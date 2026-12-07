-- Adapted from this LOT tree, o060 at f6e9829, CoulombGap.lean.
-- Adapted from this LOT tree, o058/x0147 at 45f5aa8, CoulombGap.lean.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.FormStability

/-! Extract a uniform lower norm bound from the stability radius of a finite
Coulomb index. The radius works for either sign of a scalar spectral shift. -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex.CoulombGap

open Module Set GaugeInertia
open Submission.Obl.Weinstein__hessianSpectralWindows.DiscreteSpectral
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (A : End ℝ V)

private theorem shift_count (s : ℝ) : below (A-s • LinearMap.id) 0 = below A s := by
  apply congrArg (fun K : Submodule ℝ V => (finrank ℝ K : ℤ))
  apply congrArg (Submodule.span ℝ)
  ext x
  constructor
  · rintro ⟨e,he,ev⟩
    change A x - s • x = e • x at ev
    refine ⟨e+s, (by change e+s < s; exact add_lt_of_neg_left _ he),?_⟩
    rw [add_smul]
    exact eq_add_of_sub_eq ev
  · rintro ⟨e,he,ev⟩
    refine ⟨e-s,(show e-s < 0 from sub_neg.mpr (show e < s from he)),?_⟩
    change A x-s • x = (e-s) • x
    rw [ev,sub_smul]

/-- Translating a symmetric-form threshold is the same spectral count as
adding a scalar to the operator and testing at zero. -/
theorem count_add_scalar (s : ℝ) : below (A+s • LinearMap.id) 0 = below A (-s) := by
  simpa only [neg_smul,sub_neg_eq_add] using shift_count A (-s)

/-- A finite real Hessian whose negative signature is stable throughout a
quadratic ball has a spectral gap of at least that radius. -/
theorem lower_of_signature_ball (hA : A.IsSymmetric) {η : ℝ} (hη : 0 < η)
    (stable : ∀ J : QuadraticForm ℝ V, (∀ x, |J x| ≤ η*‖x‖^2) →
      sigNeg (energy A + J) = sigNeg (energy A)) (v : V) : η*‖v‖ ≤ ‖A v‖ := by
  have shift (s : ℝ) (hs : |s| ≤ η) : below A s = below A 0 := by
    let T := A-s • LinearMap.id
    have sym : T.IsSymmetric := by
      intro x y
      change ⟪A x-s • x,y⟫ = ⟪x,A y-s • y⟫
      rw [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,hA]
    let J := energy T - energy A
    have bound (x : V) : |J x| ≤ η*‖x‖^2 := by
      change |⟪A x-s • x,x⟫ - ⟪A x,x⟫| ≤ _
      rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
        show ⟪A x,x⟫-s*‖x‖^2-⟪A x,x⟫ = -(s*‖x‖^2) by ring,
        abs_neg,abs_mul,abs_of_nonneg (sq_nonneg ‖x‖)]
      exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
    have eqn : energy A + J = energy T := by dsimp only [J]; abel
    have rank := stable J bound
    rw [eqn] at rank
    calc
      _ = below T 0 := (shift_count A s).symm
      _ = (sigNeg (energy T) : ℤ) := (signature_eq_below sym).symm
      _ = (sigNeg (energy A) : ℤ) := congrArg (fun k : ℕ => (k : ℤ)) rank
      _ = _ := signature_eq_below hA
  have cuts := below_split hA (show -η ≤ η by linarith)
  rw [shift η (by rw [abs_of_pos hη]), shift (-η) (by rw [abs_neg,abs_of_pos hη])] at cuts
  have zero : finrank ℝ (band A (Ico (-η) η)) = 0 := by omega
  have empty := Submodule.finrank_eq_zero.mp zero
  let b := (finite_resolution hA).some
  have hv : v ∈ (band A (Ico (-η) η))ᗮ := by rw [empty,Submodule.bot_orthogonal_eq_top]; trivial
  have est := b.band_lower hA hv (c := 0) hη.le (fun i hi => by
    rw [sub_zero]
    by_contra! d
    exact hi ⟨(abs_lt.mp d).1.le, (abs_lt.mp d).2⟩)
  simpa only [zero_smul,sub_zero] using est

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex.CoulombGap
