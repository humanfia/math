-- Adapted from this LOT tree, o070/x0183 at fb27250, ReferenceConnectionTwist.lean.
-- Adapted from this LOT tree, o060/x0157 at 6b9eb57, ReferenceConnectionTwist.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.TwistedMagneticFlow
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpatialTimePowers

/-! # The linear Dirac column in the trial-family connection interpolation -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedInterior
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CorrectedInterior

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.SpinorFrame Submission.Lib.FramedWeitzenbock
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (reference_solves onSmooth scalarBlock)
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard
open SpectralBands HessianGradient
open scoped Manifold ContDiff GraphHilbert VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (h : OneForm I (M := M))

local notation "h₀" => And.left (reference_solves g h)
local notation "A" => operator g h₀ 0 1
local notation "S" => onSmooth g scalarBlock
local notation "Q" => testProduct g quadraticVariation

local notation "g₀" => And.left (reference_solves g (0 : OneForm I (M := M)))
local notation "A₀" => operator g g₀ 0 1
local notation "K" => GraphHilbert.testGraph A
local notation "K₀" => GraphHilbert.testGraph A₀

/-- Smooth pure connection column of the given exterior perturbation. -/
def connectionColumn : Domain g := ofSmooth g
  (v := fun x => (g.frame.components h x,0,0))
  ((contMDiff_pi_module_iff.mpr (fun j => Submission.Lib.ReebFlow.contMDiff_oneForm_apply h (g.frame.vec j))).prodMk_space
    (contMDiff_const.prodMk_space contMDiff_const))

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [I.Boundaryless] [BorelSpace M] in
theorem twist_column_rows (v : Domain g) (x : M) :
    field g (Q v (connectionColumn g h)) x =
      (0,∑ j, g.frame.components h x j • (Complex.I • cliff j (field g v x).2.1),0) := by
  change fiberEquiv.symm (quadraticFiber (field g v x) (g.frame.components h x,0,0)) = _
  rw [quadraticFiber_apply,fiberEquiv.symm_apply_apply]
  simp [realPair]
  rfl

omit [T2Space M] [CompactSpace M] [I.Boundaryless] [BorelSpace M] in
/-- At any smooth trial state the change of the ordinary reference Hessian
is precisely the fixed connection column in the bilinear monopole residual. -/
theorem reference_connection_twist (v : Domain g) :
    A v = A₀ v + Q v (connectionColumn g h) := by
  apply field_injective g
  funext x
  change field g (A v) x = field g (A₀ v) x + field g (Q v (connectionColumn g h)) x
  rw [CoulombAction.reference_rows,CoulombAction.reference_rows,twist_column_rows]
  refine Prod.ext (add_zero _).symm (Prod.ext ?_ (add_zero _).symm)
  have dir := frame_dirac_perturb g.frame (fun _ _ => 0) (g.frame.components h)
    (fun y => (field g v y).2.1) 1 x
  have hz : g.frame.components (0 : OneForm I (M := M)) = fun _ _ => 0 := funext fun _ => funext fun _ => rfl
  change g.frame.dirac (g.frame.components h) _ x = g.frame.dirac (g.frame.components (0 : OneForm I (M := M))) _ x+_
  rw [hz]
  simpa only [zero_add,one_mul,one_smul] using dir

theorem measured_reference_residual (v : Domain g) (s : ℝ) :
    monopoleResidual g h₀ 0 (K v,s) =
      smoothAsLp g (A v)+couplingColumn g s+smoothAsLp g (quadraticDomain g v) := by
  change graphAction g h₀ 0 1 (K v)+couplingColumn g s+graphBilinear g h₀ 0 1 quadraticFiber (K v) (K v) = _
  rw [graphAction_test,physicalEquiv_coe,←SpatialTimePowers.quadratic_measured g h₀ 0 1 v v]
  rfl

/-- The convex combination used in the native finite gradient has the same
reference graph on every leg, including intermediate interpolation values. -/
theorem interpolated_residual (v : Domain g) (s θ : ℝ) :
    (1-θ) • monopoleResidual g g₀ 0 (K₀ v,s)+θ • monopoleResidual g h₀ 0 (K v,s) =
      graphAction g g₀ 0 1 (K₀ v)+(graphBilinear g g₀ 0 1 quadraticFiber (K₀ v) (K₀ v)+
        (θ • graphBilinear g g₀ 0 1 quadraticFiber (K₀ v) (K₀ (connectionColumn g h))+couplingColumn g s)) := by
  let a₀ := smoothAsLp g (A₀ v)
  let q := smoothAsLp g (quadraticDomain g v)
  let w := smoothAsLp g (Q v (connectionColumn g h))
  let c₀ := couplingColumn g s
  have h₁ : monopoleResidual g g₀ 0 (K₀ v,s) = a₀+c₀+q := measured_reference_residual g 0 v s
  have eq : smoothAsLp g (A v) = a₀+w :=
    (congrArg (smoothAsLp g) (reference_connection_twist g h v)).trans ((smoothAsLp g).map_add ..)
  have h₂ : monopoleResidual g h₀ 0 (K v,s) = a₀+w+c₀+q :=
    (measured_reference_residual g h v s).trans (congrArg (fun z : SectionL2 g => z+c₀+q) eq)
  have aeq : graphAction g g₀ 0 1 (K₀ v) = a₀ := (graphAction_test g g₀ 0 1 v).trans (physicalEquiv_coe g _)
  have qe : graphBilinear g g₀ 0 1 quadraticFiber (K₀ v) (K₀ v) = q :=
    (SpatialTimePowers.quadratic_measured g g₀ 0 1 v v).symm
  have we : graphBilinear g g₀ 0 1 quadraticFiber (K₀ v) (K₀ (connectionColumn g h)) = w :=
    (SpatialTimePowers.quadratic_measured g g₀ 0 1 v _).symm
  calc
    _ = (1-θ) • (a₀+c₀+q)+θ • (a₀+w+c₀+q) := congrArg₂ (fun v w : SectionL2 g => (1-θ) • v+θ • w) h₁ h₂
    _ = a₀+(q+(θ • w+c₀)) := by module
    _ = _ := congrArg₂ (fun x y : SectionL2 g => x+y) aeq.symm
      (congrArg₂ (fun x y : SectionL2 g => x+y) qe.symm
        (congrArg (fun z : SectionL2 g => θ • z+c₀) we.symm))

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CorrectedInterior
