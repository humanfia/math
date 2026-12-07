import Submission.Obl.Weinstein__irreducibleActionHalfArcs.ScalarPoisson

/-! # The scalar gauge row of the unperturbed Hessian -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ScalarRow

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__irreducibleActionHalfArcs
open VariationHilbert HessianGradient SpectralBands MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)

local notation "A" => operator g hu 0 0

def project : Domain g →ₗ[ℝ] Domain g where
  toFun d := scalarDomain g (scalarRowSmooth g d)
  map_add' d e := by
    apply field_injective g
    funext x
    exact Prod.ext (zero_add _).symm (Prod.ext (zero_add _).symm rfl)
  map_smul' k d := by
    apply field_injective g
    funext x
    exact Prod.ext (smul_zero k).symm (Prod.ext (smul_zero k).symm rfl)

omit [FiniteDimensional ℝ E] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless] in
theorem value (d : Domain g) (x : M) :
    field g (project g d) x = (0,0,(field g d x).2.2) := rfl

omit [T2Space M] [I.Boundaryless] in
private theorem inner_project (d e : Domain g) : inner ℝ (project g d) e =
    ∫ x, (field g d x).2.2 * (field g e x).2.2 ∂g.vol := by
  rw [inner_eq]
  apply integral_congr_ae
  filter_upwards with x
  simp [value,fiberPair_apply,variationPair,realPair]

omit [T2Space M] [I.Boundaryless] in
theorem symmetric : (project g).IsSymmetric := by
  intro d e
  rw [← real_inner_comm d (project g e),inner_project,inner_project]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm ..)

omit [T2Space M] [I.Boundaryless] in
private theorem contraction (v w : Domain g) (h : inner ℝ v v = inner ℝ v w) :
    ‖v‖ ≤ ‖w‖ := by
  rw [real_inner_self_eq_norm_sq] at h
  have hh := real_inner_le_norm v w
  nlinarith only [h,hh,sq_nonneg (‖v‖-‖w‖),norm_nonneg v,norm_nonneg w]

omit [T2Space M] [I.Boundaryless] in
theorem norm_project (d : Domain g) : ‖project g d‖ ≤ ‖d‖ := by
  apply contraction
  rw [inner_project,inner_project]
  rfl

theorem norm_action_project (d : Domain g) : ‖A (project g d)‖ ≤ ‖A d‖ := by
  apply contraction
  rw [operator_symmetric g hu 0 0 (project g d) (A (project g d)),
    operator_symmetric g hu 0 0 (project g d) (A d),inner_project,inner_project]
  apply integral_congr_ae
  filter_upwards with x
  exact congrArg (fun k => (field g d x).2.2 * k) (scalar_row_square g hu d x).symm

omit [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless] in
theorem action_value (d : Domain g) (x : M) :
    field g (A (project g d)) x =
      (fun j => -g.frame.deriv j (fun y => (field g d y).2.2) x,0,0) :=
  scalar_hessian g (u := u) _ x

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ScalarRow
