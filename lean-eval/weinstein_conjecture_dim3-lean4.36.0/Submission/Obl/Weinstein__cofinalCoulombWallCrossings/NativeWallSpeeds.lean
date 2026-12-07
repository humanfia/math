-- Adapted from this LOT tree, o070/x0182 at c39ddc1, NativeWallSpeeds.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.NativeWallCompactness
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.TrialVelocity
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.MetricMorseSource

/-! # Uniform finite spatial and scalar speeds on a fixed graph ball -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric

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
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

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

local instance nativeWallSpeedsFinite : FiniteDimensional ℝ Ω := by
  let := finite_harmonic g
  exact Module.Finite.range _

variable {a₀ u κ : ℝ} (p : HarmonicWall.Transition a₀ u κ)

/-- At a fixed graph radius the normalized Coulomb metric cannot amplify a finite
gradient by an amount depending on the spectral cutoff. -/
theorem native_tangent_bound {R : ℝ} (hR : 0 ≤ R) :
    ∃ M : ℝ≥0, ∀ n (d w : C n), ‖K d.val‖ ≤ R →
      ‖tangent (trialPhaseOperator g n d) w‖ ≤ M * ‖w‖ := by
  obtain ⟨b,hb,phase⟩ := trial_phase_bound g hR
  refine ⟨⟨1+b^2,by positivity⟩,fun n d w hd => ?_⟩
  have op : ‖trialPhaseOperator g n d‖ ≤ b := by
    change ‖(j n).adjoint.comp _‖ ≤ b
    have contraction : ‖(j n).adjoint‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]; exact window_contraction g _
    exact ((j n).adjoint.opNorm_comp_le _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) contraction).trans (phase n d.val hd))
  exact (tangent_bound _ _).trans (mul_le_mul_of_nonneg_right
    (add_le_add (le_refl 1) (pow_le_pow_left₀ (norm_nonneg _) op 2)) (norm_nonneg _))

/-- The complete unperturbed spatial velocity and the wall velocity are uniformly
bounded for every native cutoff in a fixed graph ball with a compact set of clocks. -/
theorem native_wall_speed {R : ℝ} (hR : 0 ≤ R) (U : Set Driver) (compact : IsCompact U) :
    ∃ b : ℝ≥0, ∀ n (d : C n) (q : Driver) (z : ℝ), ‖K d.val‖ ≤ R → q ∈ U → z ∈ Icc (-2:ℝ) 2 →
      ‖tangent (trialPhaseOperator g n d) (wallTrialGradient g h p n q z d)‖ ≤ b := by
  let V := (fun q : Driver => q.2.1) '' U
  have hv : IsCompact V := compact.image continuous_snd.fst
  obtain ⟨b₀,hb₀,raw₀⟩ := residual_bound g (reference_solves g 0) R hv
  obtain ⟨b₁,hb₁,raw₁⟩ := residual_bound g (reference_solves g h) R hv
  obtain ⟨t₀,ht₀⟩ := compact.exists_bound_of_continuousOn (f := fun q : Driver => 1-q.1)
    ((continuous_const.sub continuous_fst).continuousOn)
  obtain ⟨t₁,ht₁⟩ := compact.exists_bound_of_continuousOn (f := fun q : Driver => q.1) continuous_fst.continuousOn
  obtain ⟨t₂,ht₂⟩ := compact.exists_bound_of_continuousOn (f := fun q : Driver => q.2.2) continuous_snd.snd.continuousOn
  obtain ⟨b,estimate⟩ := native_tangent_bound g hR
  let total := |t₀| * b₀+|t₁| * b₁+(|t₂|+4 * |κ|)
  refine ⟨⟨(b:ℝ)*total,by dsimp [total]; positivity⟩,?_⟩
  intro n d q z hd hq hz
  apply (estimate n d _ hd).trans (mul_le_mul_of_nonneg_left ?_ b.coe_nonneg)
  have inV : q.2.1 ∈ V := ⟨q,hq,rfl⟩
  have adj (x : SectionL2 g) : ‖(j n).adjoint x‖ ≤ ‖x‖ := by
    apply ((j n).adjoint.le_opNorm x).trans
    apply mul_le_of_le_one_left (norm_nonneg x)
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact window_contraction g _
  have base : ‖physicalGradient g 0 n (q.2.1,d)‖ ≤ b₀ := (adj _).trans (raw₀ d.val hd _ inV)
  have pert : ‖physicalGradient g h n (q.2.1,d)‖ ≤ b₁ := (adj _).trans (raw₁ d.val hd _ inV)
  have coeff : |wallCoefficient g p n q z d| ≤ |t₂|+4 * |κ| := by
    apply (abs_add_le ..).trans
    apply add_le_add ((ht₂ q hq).trans (le_abs_self _))
    rw [abs_mul]
    have zz : |z+2| ≤ 4 := abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩
    have dk := p.slope (trialHeight g n d)
    exact mul_le_mul zz ((abs_of_nonneg dk.1).le.trans (dk.2.trans (le_abs_self _))) (abs_nonneg _) (by norm_num)
  apply (norm_add_le _ _).trans
  apply add_le_add ((norm_add_le _ _).trans ?_) ?_
  · rw [norm_smul,norm_smul]
    exact add_le_add (mul_le_mul ((ht₀ q hq).trans (le_abs_self _)) base (norm_nonneg _) (abs_nonneg _))
      (mul_le_mul ((ht₁ q hq).trans (le_abs_self _)) pert (norm_nonneg _) (abs_nonneg _))
  · rw [norm_smul,Real.norm_eq_abs]
    simpa only [mul_one] using mul_le_mul coeff (harmonic_norm g n d) (norm_nonneg _) (by positivity)

theorem wall_scalar_speed (hA : 0 ≤ a₀) (v z : ℝ) (hz : z ∈ Icc (-2:ℝ) 2) :
    |HarmonicWall.velocity a₀ (p.k v) z| ≤ 5*a₀ := by
  rw [abs_le,HarmonicWall.velocity]
  obtain ⟨hn,hu⟩ := p.range v
  have h2 : z^2 ≤ 4 := by nlinarith [mul_nonneg (show 0 ≤ 2-z by linarith [hz.2]) (show 0 ≤ z+2 by linarith [hz.1])]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h2 hA,mul_nonneg hA (sq_nonneg z)]

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
