-- Adapted from this LOT tree, o070/x0171 at deb4397, PhysicalSecondVariation.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CubicHessian
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.SpatialMeasurement
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialForms

/-! Identification of the second derivative of the finite Chern--Simons--Dirac
action with the unshifted form in the frozen observation. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.CoulombTrialData
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs (physical_inner_pair)
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (onSmooth scalarBlock referenceConfig reference_solves connectionForm connection_components)
open Set MeasureTheory MorseIndex HessianGradient SpectralBands
open scoped Manifold ContDiff RealInnerProductSpace Gradient
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

set_option maxHeartbeats 2000000 in
private theorem coefficient_pair (B : Fin 3 → ℝ) (d v w : Variation) (hv : v.2.2 = 0) (hw : w.2.2 = 0) :
    variationPair (hessianPotential B 0 v) w +
      variationPair (SpatialCubic.spatialVariation d v) w +
      variationPair (SpatialCubic.spatialVariation v d) w =
      variationPair (hessianPotential (B+d.1) d.2.1 v) w := by
  rcases v with ⟨b,s,z⟩
  rcases w with ⟨e,t,f⟩
  change z = 0 at hv
  change f = 0 at hw
  subst z
  subst f
  norm_num [variationPair,hessianPotential,SpatialCubic.spatialVariation_apply,Fin.sum_univ_succ,
    cliff,realPair,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,smul_eq_mul]
  ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "C" => spatialSpace D S
local notation "h₀" => And.left (reference_solves g h)
local notation "A" => operator g h₀ 0 1
local notation "G" => GraphHilbert.testGraph A

private theorem linearized_field {r : ℝ} (hr : 0 < r) (n : ℕ) (d v w : C n) (x : M) :
    let dv := field g d.val x
    let vv := field g v.val x
    let ww := fiberEquiv (field g w.val x)
    ⟪fiberEquiv (hessian g 0 (referenceConfig g h) 1 (field g v.val) x) +
      SpatialCubic.spatialFiber dv vv + SpatialCubic.spatialFiber vv dv,ww⟫ =
      ⟪fiberEquiv (hessian g r (fieldConfig g h r d.val) 1 (field g v.val) x),ww⟫ := by
  intro dv vv ww
  let B := g.frame.components h x
  have e₀ : coefficients g 0 (referenceConfig g h) 1 x = (B,0) := by
    simp [coefficients,B,referenceConfig]
  have e₁ : coefficients g r (fieldConfig g h r d.val) 1 x = (B+dv.1,dv.2.1) := by
    apply Prod.ext
    · funext i
      simp only [coefficients,one_smul]
      change B i + g.frame.components (connectionForm g d.val) x i = _
      rw [connection_components]
      rfl
    · change (1 * Real.sqrt (2*r)) • ((Real.sqrt (2*r))⁻¹ • dv.2.1) = dv.2.1
      rw [one_mul,smul_smul,mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne',one_smul]
  have e (a b : Variation) : SpatialCubic.spatialFiber a b = fiberEquiv (SpatialCubic.spatialVariation a b) :=
    (fiberEquiv.apply_symm_apply _).symm
  rw [hessian_of_coefficients g 0,hessian_of_coefficients g r,e₀,e₁,e dv vv,e vv dv]
  simp only [map_add,inner_add_left,ww,physical_inner_pair]
  linarith only [coefficient_pair B dv vv (field g w.val x)
    (no_scalar g ((mem_spatialSpace ..).mp v.property).2.1 x)
    (no_scalar g ((mem_spatialSpace ..).mp w.property).2.1 x)]

set_option maxHeartbeats 2000000 in
theorem physical_second_variation {r : ℝ} (hr : 0 < r) (n : ℕ) (d v w : C n) :
    fderiv ℝ (fderiv ℝ (fun y => physicalAction g h n (r,y))) d v w =
      ⟪operator g (fieldConfig_smooth g h r d.val) r 1 v.val,w.val⟫ := by
  let L := CoulombAction.lift g h₀ 0 (C n)
  let J := CoulombAction.measured g (C n)
  let T := (graphAction g h₀ 0 1).comp L
  let B := (graphBilinear g h₀ 0 1 SpatialCubic.spatialFiber).bilinearComp L L
  let p := couplingColumn g r
  have grad (x : C n) : HasFDerivAt (fun y => physicalAction g h n (r,y))
      ((innerSL ℝ (T x+B x x+p)).comp J) x := by
    have hd := (CoulombAction.trial_gradient g h₀ 0 (C n) r x).hasFDerivAt
    have eqn : (innerSL ℝ (T x+B x x+p)).comp J = innerSL ℝ (J.adjoint (T x+B x x+p)) := by
      ext u
      exact (J.adjoint_inner_left u (T x+B x x+p)).symm
    rw [eqn]
    exact hd
  rw [cubic_hessian J T B p _ grad d v w]
  change ⟪graphAction g h₀ 0 1 (G v.val) +
    graphBilinear g h₀ 0 1 SpatialCubic.spatialFiber (G d.val) (G v.val) +
    graphBilinear g h₀ 0 1 SpatialCubic.spatialFiber (G v.val) (G d.val),smoothAsLp g w.val⟫ = _
  rw [graphAction_test,physicalEquiv_coe,MeasureTheory.L2.inner_def,inner_eq]
  apply integral_congr_ae
  let Z := graphBilinear g h₀ 0 1 SpatialCubic.spatialFiber
  let a₀ := smoothAsLp g (A v.val)
  let z₁ := Z (G d.val) (G v.val)
  let z₂ := Z (G v.val) (G d.val)
  filter_upwards [Lp.coeFn_add (a₀+z₁) z₂,Lp.coeFn_add a₀ z₁,smoothAsLp_ae g (A v.val),
    graphBilinear_test g h₀ 0 1 SpatialCubic.spatialFiber d.val v.val,
    graphBilinear_test g h₀ 0 1 SpatialCubic.spatialFiber v.val d.val,
    smoothAsLp_ae g w.val] with x h₁ h₂ hv hdv hvd hw
  change ⟪(a₀+z₁+z₂) x,(smoothAsLp g w.val) x⟫ = _
  change (a₀+z₁+z₂) x = (a₀+z₁) x + z₂ x at h₁
  change (a₀+z₁) x = a₀ x + z₁ x at h₂
  change a₀ x = _ at hv
  change z₁ x = _ at hdv
  change z₂ x = _ at hvd
  rw [h₁,h₂,hv,hdv,hvd,hw]
  rw [operator_field,fiberPair_apply]
  exact (linearized_field g h hr n d v w x).trans (physical_inner_pair _ _)

theorem physical_hessian_shift {r : ℝ} (hr : 0 < r) (n : ℕ) (d v : C n) (σ : ℝ) :
    shiftedForm g r (fieldConfig g h r d.val) 1 σ (field g v.val) =
      fderiv ℝ (fderiv ℝ (fun y => physicalAction g h n (r,y))) d v v + σ * ‖v‖^2 := by
  rw [physical_second_variation g h hr, TrialForms.shifted_field g (fieldConfig_smooth g h r d.val)]
  change ⟪_ + σ • v.val,v.val⟫ = _
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  rfl

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
