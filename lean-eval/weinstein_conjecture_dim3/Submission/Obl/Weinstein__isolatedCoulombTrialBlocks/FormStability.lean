-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, FormStability.lean.
-- Adapted from this LOT tree, o060/x0156 at f9926de, FormStability.lean.
-- Adapted from this LOT tree, o058/x0147 at 45f5aa8, FormStability.lean.
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.QuadraticIndexStability

/-! Uniform control of finite Morse indices for a family of quadratic
forms given in non-orthogonal coordinates. -/

noncomputable section
namespace Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.MorseIndex

open Module GaugeInertia
open scoped RealInnerProductSpace

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup X] [Module ℝ X]

private def formOperator (Q : QuadraticForm ℝ V) : End ℝ V :=
  (InnerProductSpace.toDual ℝ V).symm.toLinearEquiv.toLinearMap.comp
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (QuadraticMap.associated Q))

private theorem form_pair (Q : QuadraticForm ℝ V) (x y : V) :
    ⟪formOperator Q x,y⟫ = QuadraticMap.associated Q x y :=
  InnerProductSpace.toDual_symm_apply

private theorem form_symmetric (Q : QuadraticForm ℝ V) : (formOperator Q).IsSymmetric := by
  intro x y
  calc
    _ = QuadraticMap.associated Q x y := form_pair Q x y
    _ = QuadraticMap.associated Q y x := QuadraticMap.associated_isSymm ℝ Q x y
    _ = ⟪formOperator Q y,x⟫ := (form_pair Q y x).symm
    _ = ⟪x,formOperator Q y⟫ := real_inner_comm _ _

private theorem form_value (Q : QuadraticForm ℝ V) (x : V) : ⟪formOperator Q x,x⟫ = Q x :=
  (form_pair Q x x).trans (QuadraticMap.associated_eq_self_apply ℝ Q x)

/-- A quadratic form in arbitrary finite coordinates has the same negative
signature as a uniformly close gapped symmetric operator in physical norm. -/
theorem signature_of_close_form (A : End ℝ V) (hA : A.IsSymmetric) (Q : QuadraticForm ℝ X)
    (F : X →ₗ[ℝ] V) (bij : Function.Bijective F) {δ : ℝ} (hδ : 0 < δ)
    (lower : ∀ x, δ*‖x‖ ≤ ‖A x‖)
    (close : ∀ a, |Q a-⟪A (F a),F a⟫| ≤ (δ/2)*‖F a‖^2) :
    sigNeg Q = sigNeg (energy A) := by
  let e := LinearEquiv.ofBijective F bij
  let P := Q.comp e.symm.toLinearMap
  let T := formOperator P
  have energyT : energy T = P := by ext1 x; exact form_value P x
  have eqv : Q.Equivalent P := by
    refine ⟨{toLinearEquiv := e, map_app' := ?_}⟩
    exact fun x => congrArg Q (e.symm_apply_apply x)
  have near (v : V) : |⟪T v,v⟫-⟪A v,v⟫| ≤ (δ/2)*‖v‖^2 := by
    obtain ⟨a,rfl⟩ := bij.2 v
    have fp : P (F a) = Q a := congrArg Q (e.symm_apply_apply a)
    rw [form_value,fp]
    exact close a
  have same := below_of_quadratic_close hA (form_symmetric P) (LinearEquiv.refl ℝ V) hδ lower near
  rw [← signature_eq_below hA,← signature_eq_below (form_symmetric P),energyT] at same
  exact eqv.sigNeg_eq.trans (Int.ofNat_inj.mp same)

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.MorseIndex
