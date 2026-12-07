import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.NativeWallCompactness
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.TwistedWallSpeed
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.HarmonicForce

/-! # Physical amplitude and temporal variation of the wall forcing -/

noncomputable section
namespace Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombMetric

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (reference_solves onSmooth scalarBlock onMeasured)
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
open CorrectedInterior SpatialFiberMaps Set Filter UniformSpace MorseIndex MeasureTheory
open scoped Manifold ContDiff Topology GraphHilbert VariationHilbert NNReal ENNReal RealInnerProductSpace
open scoped Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "F" => physicalEquiv g
local notation "C" => spatialSpace D S
local notation "j" => spatialInclusion D S F
local notation "e" => exactInclusion D S F
local notation "g₀" => And.left (reference_solves g (0 : OneForm I (M := M)))
local notation "A" => operator g g₀ 0 1
local notation "X" => GraphHilbert.Space A
local notation "K" => GraphHilbert.testGraph A
local notation "L" => graphL4 g g₀ 0 1
local notation "J" => graphValue g g₀ 0 1
local notation "T" => graphAction g g₀ 0 1
local notation "B" => exactProjection g
local notation "σ" => GaugePrimitive.phaseMap g g₀ 0 1
local notation "P" => extendedSpatialProjection D S F
local notation "Eₙ" => finiteExactProjection g
local notation "W" => Lp Variation 4 g.vol

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "Ω" => LinearMap.range (harmonicDomain g)
local notation "Q" => graphBilinear g g₀ 0 1 quadraticFiber
local notation "d₀" => connectionColumn g h

local instance : ENNReal.HolderTriple 4 4 2 := by
  constructor
  have eq : (4:ℝ≥0)⁻¹+4⁻¹=2⁻¹ := by norm_num
  simpa only [ENNReal.coe_add,ENNReal.coe_inv (show (4:ℝ≥0) ≠ 0 by norm_num),
    ENNReal.coe_inv (show (2:ℝ≥0) ≠ 0 by norm_num),ENNReal.coe_ofNat] using congrArg (fun t : ℝ≥0 => (t:ℝ≥0∞)) eq

local instance : FiniteDimensional ℝ Ω := by
  let := finite_harmonic g
  exact Module.Finite.range _

variable {a₀ u κ : ℝ} (p : HarmonicWall.Transition a₀ u κ)

theorem harmonicRead_graph (v : Domain g) :
    (harmonicRead g (J (K v))).val = harmonicCoordinate g v := by
  rw [graphValue_test,physicalEquiv_coe,harmonicRead_test]
  rfl

theorem harmonic_height_lipschitz {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] :
    LipschitzWith 1 (HarmonicPenalty.height (V := Z)) := by
  apply lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ) (fun x => (HarmonicPenalty.height_derivative x).differentiableAt)
  intro x
  change ‖fderiv ℝ HarmonicPenalty.height x‖ ≤ (1:ℝ)
  rw [(HarmonicPenalty.height_derivative x).fderiv,innerSL_apply_norm]
  exact HarmonicPenalty.norm_force x

/-- All harmonic ranges have a common pointwise bound after radial normalization.
The coupling and the total penalty amplitudes may be prescribed in advance. -/
theorem wall_field_bounds (r₀ m₀ : ℝ≥0) :
    ∃ H ≥ (0:ℝ), ∀ (r m : ℝ) (b : Ω), |r| ≤ r₀ → |m| ≤ m₀ →
      let β := r • couplingTest g + m • (HarmonicPenalty.force b).val
      ‖β‖ ≤ r₀*‖couplingTest g‖+m₀ ∧ (∀ x, (field g β x).2.1 = 0) ∧
        ∀ x, ∑ i, |(field g β x).1 i| ≤ H := by
  obtain ⟨k,hk,point⟩ := HarmonicForce.ramp_bound g
  refine ⟨3*r₀+m₀*k,by positivity,?_⟩
  intro r m b hr hm
  obtain ⟨x,hx⟩ := b.property
  have radial : (HarmonicPenalty.force b).val = harmonicDomain g (HarmonicForce.radial g x) := by
    rw [HarmonicForce.radial_field,hx]; rfl
  dsimp only
  refine ⟨(norm_add_le _ _).trans (add_le_add ?_ ?_),?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)
  · rw [norm_smul,Real.norm_eq_abs]
    change |m| * ‖HarmonicPenalty.force b‖ ≤ (m₀:ℝ)
    simpa only [mul_one] using mul_le_mul hm (HarmonicPenalty.norm_force b)
      (norm_nonneg _) m₀.coe_nonneg
  · intro y
    rw [radial]
    change r • (0:Spinor)+m • (0:Spinor) = 0
    rw [smul_zero,smul_zero,zero_add]
  · intro y
    rw [radial]
    exact point r₀ m₀ r m hr hm x y

set_option maxHeartbeats 850000 in
/-- Measured isometry preserves the temporal bound on the two magnetic terms. -/
theorem magnetic_columns_lipschitz {r c : ℝ → ℝ} {b : ℝ → Domain g} {r₁ m₁ : ℝ≥0}
    (lr : LipschitzWith r₁ r) (lb : LipschitzWith m₁ (fun t => c t • HarmonicPenalty.force (b t))) :
    LipschitzWith (r₁*‖couplingTest g‖₊+m₁) (fun t =>
      smoothAsLp g (r t • couplingTest g + c t • HarmonicPenalty.force (b t))) := by
  have l₁ : LipschitzWith (r₁*‖couplingTest g‖₊) (fun t => r t • couplingTest g) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [dist_eq_norm,←sub_smul,norm_smul,←dist_eq_norm,NNReal.coe_mul]
    calc
      _ ≤ (r₁*dist s t)*‖couplingTest g‖ := mul_le_mul_of_nonneg_right (lr.dist_le_mul s t) (norm_nonneg _)
      _ = _ := by rw [mul_right_comm]; rfl
  have ls := l₁.add lb
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [dist_eq_norm,←map_sub,←physicalEquiv_coe,LinearIsometryEquiv.norm_map,Completion.norm_coe]
  simpa only [dist_eq_norm] using ls.dist_le_mul s t

/-- Quantitative controls on the three smoothly interpolated clocks. -/
structure WallClockBounds (q : C(ℝ,WallProfileSpace Ω)) (r₀ r₁ a₁ : ℝ≥0) : Prop where
  twist_smooth : ContDiff ℝ ∞ (fun t => (q t).1.1)
  coupling_smooth : ContDiff ℝ ∞ (fun t => (q t).1.2.1)
  penalty_smooth : ContDiff ℝ ∞ (fun t => (q t).1.2.2)
  twist_lip : LipschitzWith a₁ (fun t => (q t).1.1)
  coupling_lip : LipschitzWith r₁ (fun t => (q t).1.2.1)
  penalty_lip : LipschitzWith 2 (fun t => (q t).1.2.2)
  twist_size : ∀ t, |(q t).1.1| ≤ 1
  coupling_size : ∀ t, |(q t).1.2.1| ≤ r₀
  penalty_size : ∀ t, |(q t).1.2.2| ≤ 1

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombMetric
