-- Adapted from this LOT tree, o070/x0171 at deb4397, TrialAction.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, TrialAction.lean.
-- Adapted from this LOT tree, o060/x0156 at 502c950, TrialAction.lean.
-- Adapted from this LOT tree, o060/x0157 at ba890a6, TrialAction.lean.
-- Adapted from this LOT tree, o058/x0147 at 93e7fb6, CoulombAction.lean.
-- Adapted from this LOT tree, o028/x0139 at 28a70e1, CoulombAction.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.GalerkinAction
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.SpatialCubic

/-! # The physical action and its gradient on finite Coulomb spaces -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombAction

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Set MeasureTheory UniformSpace Filter Function HessianGradient SpectralBands
open scoped Manifold ContDiff Topology RealInnerProductSpace Gradient
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r : ℝ)

local notation "A" => operator g hu r 1
local notation "J" => graphValue g hu r 1
local notation "T" => graphAction g hu r 1
local notation "D" => graphBilinear g hu r 1 SpatialCubic.spatialFiber

/-- Spatial Chern--Simons--Dirac polynomial, based at the center. -/
def action (η : ℝ) : GraphHilbert.Space A → ℝ :=
  GalerkinAction.energy J T D (couplingColumn g η)

variable (V : Submodule ℝ (Domain g)) [FiniteDimensional ℝ V]

/-- Lift a finite trial space, with its physical metric, to the completed Hessian graph. -/
def lift : V →L[ℝ] GraphHilbert.Space A :=
  ((GraphHilbert.testGraph A).comp V.subtype).toContinuousLinearMap

/-- Measured inclusion of the trial space. Its adjoint extracts the finite gradient. -/
def measured : V →L[ℝ] SectionL2 g := ((smoothAsLp g).comp V.subtype).toContinuousLinearMap

omit [I.Boundaryless] in
theorem value_lift : (J).comp (lift g hu r V) = measured g V := by
  ext1 z
  exact (graphValue_test g hu r 1 z.val).trans (physicalEquiv_coe g z.val)

omit [I.Boundaryless] [T2Space M] in
theorem measured_isometry : Isometry (measured g V) :=
  AddMonoidHomClass.isometry_of_norm _ fun z => norm_smoothAsLp g z.val

/-- Gradient of the spatial polynomial for every finite measured trial space. -/
theorem trial_gradient (η : ℝ) (z : V) :
    HasGradientAt (fun w => action g hu r η (lift g hu r V w))
      ((measured g V).adjoint (T (lift g hu r V z) + D (lift g hu r V z) (lift g hu r V z) + couplingColumn g η)) z := by
  have h := GalerkinAction.trial_gradient J T D
    (fun v w => (physical_graph_green g hu r 1 v w).trans (real_inner_comm _ _))
    (SpatialCubic.graph_cubic g hu r 1) (lift g hu r V) (couplingColumn g η) z
  rw [value_lift] at h
  exact h

/-- The degree-one and degree-two terms yield the actual projected monopole
residual as the measured gradient whenever the trial vectors are spatial. -/
theorem hasGradientAt_action (spatial : ∀ z : V, ∀ p, (field g z.val p).2.2 = 0) (η : ℝ) (z : V) :
    HasGradientAt (fun w => action g hu r η (lift g hu r V w))
      ((measured g V).adjoint (monopoleResidual g hu r (lift g hu r V z,η))) z := by
  let L := lift g hu r V
  have eqD : D (L z) (L z) = graphBilinear g hu r 1 quadraticFiber (L z) (L z) := by
    apply Lp.ext
    filter_upwards [graphBilinear_test g hu r 1 SpatialCubic.spatialFiber z.val z.val,
      graphBilinear_test g hu r 1 quadraticFiber z.val z.val] with p h₁ h₂
    have sp (v : Variation) (h : v.2.2 = 0) : SpatialCubic.spatial v = v := by
      rcases v with ⟨b,ψ,q⟩
      change q = 0 at h
      subst q
      rfl
    have e := sp _ (spatial z p)
    exact h₁.trans ((congrArg₂ (fun v w : Variation => quadraticFiber v w) e e).trans h₂.symm)
  have eqn : T (L z) + D (L z) (L z) + couplingColumn g η = monopoleResidual g hu r (L z,η) := by
    rw [eqD]
    change _ = T (L z) + couplingColumn g η + _
    abel
  have hs := trial_gradient g hu r V η z
  rw [← eqn]
  exact hs

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombAction
