-- Adapted from this LOT tree, o060/x0158 at 8e5139c, KineticTests.lean.
import Submission.Obl.Weinstein__expandingSlabGainApproximation.KineticField
import Submission.Obl.Weinstein__stationaryWindowActionConcentration.GraphValues

/-! # Testing the covariant velocity against a smooth spatial field -/

noncomputable section
namespace Submission.Obl.Weinstein__expandingSlabGainApproximation.KineticTests

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.SpinorFrame
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onMeasured onMeasured_smooth scalarBlock)
open VariationHilbert ReferenceFlow HessianGradient SpectralBands MeasureTheory Set Filter UniformSpace
open scoped Manifold ContDiff Interval Topology NNReal RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

set_option maxHeartbeats 300000

local notation "h₀" => (contMDiff_const (c := (0 : Spinor)) : ContMDiff I 𝓘(ℝ,Spinor) ∞ (Configuration.spinor (Picard.referenceConfig a)))
local notation "A" => operator g (u := Picard.referenceConfig a) h₀ 0 0
local notation "P" => onMeasured g scalarBlock

theorem scalar_measured (d : Domain g) : P (smoothAsLp g d) = smoothAsLp g (ScalarRow.project g d) := by
  rw [onMeasured_smooth]
  apply congrArg (smoothAsLp g)
  exact field_injective g (funext fun x => rfl)

def cappedPhase (S : ℝ≥0) (y : CappedSource.cap g.vol S) : SectionL2 g :=
  CappedSource.pair g.vol S y (P y.val)

theorem continuous_cappedPhase (S : ℝ≥0) : Continuous (cappedPhase g S) := by
  have h : Continuous (fun y : CappedSource.cap g.vol S => (y,P y.val)) :=
    continuous_id.prodMk ((onMeasured g scalarBlock).continuous.comp continuous_subtype_val)
  have comp := (CappedSource.continuous_pair g.vol S).comp h
  exact comp

theorem phase_eq {F : ℝ × M → Variation} (hF : TimePath.Smooth I F) {S : ℝ≥0} (t : ℝ)
    (cap : path g hF t ∈ CappedSource.cap g.vol S) :
    cappedPhase g S ⟨path g hF t,cap⟩ = path g (smooth_phase hF) t := by
  let y := path g hF t
  let d := TimePath.sectionAt g hF t
  have ps : P y = smoothAsLp g (ScalarRow.project g d) := by rw [show y = _ from at_slice g hF t,scalar_measured]
  apply Lp.ext
  filter_upwards [CappedSource.pair_ae g.vol S (⟨y,cap⟩ : CappedSource.cap g.vol S) (P y),
    CylinderCore.measured_ae g hF.continuous t,smoothAsLp_ae g (ScalarRow.project g d),
    CylinderCore.measured_ae g (smooth_phase hF).continuous t] with x q v sc w
  change CappedSource.pair g.vol S ⟨y,cap⟩ (P y) x = _
  change y x = _ at v
  change path g (smooth_phase hF) t x = _ at w
  rw [q,ps,v,sc,w,ScalarRow.value]
  simp only [ContinuousLinearEquiv.symm_apply_apply,quadraticFiber_apply]
  apply congrArg fiberEquiv
  apply Prod.ext
  · funext j
    change (1/2:ℝ)*realPair (Complex.I • cliff j (F (t,x)).2.1) (0:Spinor) = 0
    simp [realPair]
  · simp [phase]
    rfl

/-- The adjoint test for the exact-gradient part of the time component. -/
def scalarAdjoint {Z : ℝ × M → Variation} (hZ : TimePath.Smooth I Z) : C(ℝ,SectionL2 g) :=
  ⟨fun t => smoothAsLp g (ScalarRow.project g (A (TimePath.sectionAt g hZ t))),by
    have H := TimePath.smooth_action g (u := Picard.referenceConfig a) h₀ hZ
    exact (show Continuous (fun t => P (path g H t)) from (onMeasured g scalarBlock).continuous.comp (path g H).continuous).congr
      fun t => by rw [at_slice,scalar_measured]; rfl⟩

/-- Pairing the covariant velocity of a smooth field with a spatial test
uses its ordinary time derivative, a fixed adjoint test, and the spinor phase. -/
theorem test_identity {F Z : ℝ × M → Variation} (hF : TimePath.Smooth I F) (hZ : TimePath.Smooth I Z)
    (sp : ∀ p, (Z p).2.2 = 0) (t : ℝ) :
    ⟪path g (smooth_velocity g hF) t,path g hZ t⟫ =
      ⟪path g (TimePath.smooth_dt hF) t,path g hZ t⟫ +
      ⟪path g hF t,scalarAdjoint g hZ t⟫ + ⟪path g (smooth_phase hF) t,path g hZ t⟫ := by
  let d := TimePath.sectionAt g hF t
  let v := TimePath.sectionAt g (TimePath.smooth_dt hF) t
  let z := TimePath.sectionAt g hZ t
  let ϕ := TimePath.sectionAt g (smooth_phase hF) t
  have hv : TimePath.sectionAt g (smooth_velocity g hF) t =
      v - ScalarRow.project g v + A (ScalarRow.project g d) + ϕ := by
    apply field_injective g
    funext x
    simp only [map_add,map_sub,Pi.add_apply,Pi.sub_apply,ScalarRow.value]
    rw [ScalarRow.action_value g (u := Picard.referenceConfig a) h₀ d x]
    have dt := TimePath.hasDerivAt_slice hF t x
    have form (j : Fin 3) := (((ContinuousLinearMap.proj j).comp formPart).hasFDerivAt.comp_hasDerivAt t dt).deriv
    have spin := (spinPart.hasFDerivAt.comp_hasDerivAt t dt).deriv
    apply Prod.ext
    · funext j
      change deriv (fun s => (F (s,x)).1 j) t - _ = (TimePath.dt F (t,x)).1 j - 0 + -_ + 0
      rw [show deriv (fun s => (F (s,x)).1 j) t = _ from form j]
      abel
    · apply Prod.ext
      · change deriv (fun s => (F (s,x)).2.1) t + _ = (TimePath.dt F (t,x)).2.1 - 0 + 0 + _
        rw [show deriv (fun s => (F (s,x)).2.1) t = _ from spin]
        abel
      · change 0 = (TimePath.dt F (t,x)).2.2 - (TimePath.dt F (t,x)).2.2 + 0 + 0
        abel
  have sz : ScalarRow.project g z = 0 := field_injective g (funext fun x => by
    rw [ScalarRow.value,map_zero]; change (0,0,(Z (t,x)).2.2) = 0; rw [sp]; rfl)
  simp only [at_slice,scalarAdjoint,ContinuousMap.coe_mk,inner_measured,hv,inner_add_left,inner_sub_left]
  change _ = ⟪v,z⟫ + ⟪d,ScalarRow.project g (A z)⟫ + ⟪ϕ,z⟫
  rw [operator_symmetric g (u := Picard.referenceConfig a) h₀ 0 0,ScalarRow.symmetric g,ScalarRow.symmetric g,sz,inner_zero_right]
  abel

end Submission.Obl.Weinstein__expandingSlabGainApproximation.KineticTests
