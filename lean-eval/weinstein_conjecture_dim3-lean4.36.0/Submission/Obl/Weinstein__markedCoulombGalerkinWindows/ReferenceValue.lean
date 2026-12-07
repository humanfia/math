-- Adapted from this LOT tree, o070/x0171 at deb4397, ReferenceValue.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.AbelianEquilibrium

/-! The value at the fixed critical point is independent of cutoff. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity (couplingTest)
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open MorseIndex
open scoped Manifold ContDiff RealInnerProductSpace Gradient
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local notation "C" => spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock)

theorem fixedCenter_value (h : OneForm I (M := M)) {n : ℕ} (hn : 2 ≤ n) (r : ℝ) :
    physicalAction g h n (r,fixedCenter g hn r) = -(r^2 / 4) * ‖couplingTest g‖^2 := by
  let b := contactColumn g hn
  let F (t : ℝ) := physicalAction g h n (r,t • b)
  have dF (t : ℝ) : HasDerivAt F ((2*t+r)*‖b‖^2) t := by
    have df := physical_trial_gradient g h n r (t • b)
    change HasGradientAt (fun y => physicalAction g h n (r,y)) (physicalGradient g h n (r,t • b)) (t • b) at df
    have fixed (x : M) : (field g (t • b).val x).2.1 = 0 := smul_zero _
    rw [fixed_gradient g h r hn _ fixed,map_smul,spatialOperator_contact,smul_smul,← add_smul] at df
    have db : HasDerivAt (fun s : ℝ => s • b) b t := by simpa using (hasDerivAt_id t).smul_const b
    have der := df.hasFDerivAt.comp_hasDerivAt t db
    change HasDerivAt F ⟪(t*2+r) • b,b⟫ t at der
    rwa [real_inner_smul_left,real_inner_self_eq_norm_sq,mul_comm t 2] at der
  let Q (t : ℝ) := (t^2+r*t)*‖b‖^2
  have dQ (t : ℝ) : HasDerivAt Q ((2*t+r)*‖b‖^2) t := by
    simpa [Q] using (((hasDerivAt_pow 2 t).add ((hasDerivAt_id t).const_mul r)).mul_const (‖b‖^2))
  have deriv0 (t : ℝ) : HasDerivAt (fun s => F s-Q s) 0 t := by
    simpa only [sub_self] using (dF t).fun_sub (dQ t)
  have eqn := is_const_of_deriv_eq_zero (fun t => (deriv0 t).differentiableAt) (fun t => (deriv0 t).deriv)
    (-(r/2)) 0
  have f0 : F 0 = 0 := by simp [F,physicalAction,CoulombAction.action,GalerkinAction.energy]
  change F (-(r/2)) = -(r^2/4)*‖b‖^2
  simp only [f0,Q,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,zero_mul,sub_zero] at eqn
  linarith only [eqn]

theorem fixedCenter_height {n : ℕ} (hn : 2 ≤ n) (r : ℝ) :
    trialHeight g n (fixedCenter g hn r) = 1 := by
  simp [trialHeight,fixedCenter_projection,HarmonicPenalty.height]


/-- The contact normalization makes the reference action strictly negative
before the positive harmonic coefficient is added. -/
theorem contact_norm_pos [Nonempty M] : 0 < ‖couplingTest g‖ := by
  apply norm_pos_iff.mpr
  intro eqn
  let x := Classical.choice (inferInstance : Nonempty M)
  have zero : g.frame.components a x = 0 :=
    congrArg (fun v => (field g v x).1) eqn
  have unit := g.unit x
  simp [zero] at unit

theorem fixedCenter_reference_value {n : ℕ} (hn : 2 ≤ n) {μ : ℝ} (hμ : 0 ≤ μ)
    (small : μ ≤ ‖couplingTest g‖^2 / 4) :
    let v := familyAction g (0 : OneForm I (M := M)) n (0,1,μ) (fixedCenter g hn 1)
    v ≤ 0 ∧ |v| ≤ ‖couplingTest g‖^2 / 4 := by
  dsimp only [familyAction]
  rw [fixedCenter_value g _ hn 1, fixedCenter_height]
  norm_num only [zero_mul,sub_zero,one_mul,one_pow,mul_one,add_zero]
  constructor
  · linarith only [small]
  · rw [abs_le]
    constructor <;> linarith [sq_nonneg ‖couplingTest g‖]

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
