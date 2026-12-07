-- Adapted from this LOT tree, o070/x0182 at febcd2a, NativeWallCompactness.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.NativeGraphCompactness
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.WallObservationSource

/-! # Compactness for the coupled native spatial and scalar equations -/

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

local instance : FiniteDimensional ℝ Ω := by
  let := finite_harmonic g
  exact Module.Finite.range _

variable {a₀ u κ : ℝ} (p : HarmonicWall.Transition a₀ u κ)

/-- The physical gradient in the spatial equation of the scalar-stabilized family. -/
def wallTrialGradient (n : ℕ) (q : Driver) (z : ℝ) (d : C n) : C n :=
  (1-q.1) • physicalGradient g 0 n (q.2.1,d) + q.1 • physicalGradient g h n (q.2.1,d) +
    wallCoefficient g p n q z d • harmonicGradient g n d

/-- The harmonic part of the limiting source as a smooth spatial field. -/
def limitWallField (q : WallProfileSpace Ω) (x : X) : Domain g :=
  wallFeedback g (Ω).subtype p q.1.2.1 q.1.2.2 (harmonicRead g (J x)) q.2.2

/-- The graph constraints and the two coupled, based evolution equations. -/
structure WallGraphSolution (q : C(ℝ,WallProfileSpace Ω)) (v : C(ℝ,X)) : Prop where
  rows : ∀ t, powerMap g g₀ 0 1 0 spatialRows (v t) = v t ∧ onMeasured g scalarBlock (T (v t)) = 0
  read : ∀ t, (q t).2.1 = harmonicRead g (J (v t))
  scalar : ∀ t, HasDerivAt (fun s => (q s).2.2) (HarmonicWall.velocity a₀
    (p.k (HarmonicPenalty.height (harmonicRead g (J (v t))))) (q t).2.2) t
  spatial : ∀ t, let y := Q (v t) (v t) + ((q t).1.1 • Q (v t) (K d₀) + smoothAsLp g (limitWallField g p (q t) (v t)))
    HasDerivAt (fun s => J (v s)) (-(T (v t)+(y-B y-σ (L (v t)) (B y)))) t

set_option maxHeartbeats 900000 in
/-- On each convergent sequence of clock, wall and harmonic profiles the true finite
trajectories have a strong graph limit, with both of the physical equations. -/
theorem native_wall_compact (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (pn : ℕ → C(ℝ,WallProfileSpace Ω)) (q : C(ℝ,WallProfileSpace Ω))
    (hp : Tendsto pn atTop (𝓝 q)) {k₀ : ℝ≥0} (lip : ∀ n, LipschitzWith k₀ (pn n))
    {U : Set (WallProfileSpace Ω)} (hU : IsCompact U) (inU : ∀ n t, pn n t ∈ U)
    (d : (n : ℕ) → ℝ → C (cut n)) {R : ℝ} (hR : 0 ≤ R) (bound : ∀ n t, ‖K (d n t).val‖ ≤ R)
    (read : ∀ n t, (pn n t).2.1 = harmonicRead g (j (cut n) (d n t)))
    (wall : ∀ n t, HasDerivAt (fun s => (pn n s).2.2)
      (HarmonicWall.velocity a₀ (p.k (HarmonicPenalty.height (pn n t).2.1)) (pn n t).2.2) t)
    (m : (n : ℕ) → ℝ → C (cut n)) (err : ℕ → C(ℝ,SectionL2 g))
    (measure : ∀ n t, j (cut n) (m n t) = err n t)
    (vanish : TendstoUniformly (fun n => ⇑(err n)) (fun _ => 0) atTop)
    {k₁ : ℝ≥0} (lm : ∀ n, LipschitzWith k₁ (err n)) {V : Set (SectionL2 g)} (hV : IsCompact V)
    (inV : ∀ n t, err n t ∈ V)
    (vel : ∀ n t, HasDerivAt (d n) (-(tangent (trialPhaseOperator g (cut n) (d n t))
      (wallTrialGradient g h p (cut n) (pn n t).1 (pn n t).2.2 (d n t))+m n t)) t) :
    ∃ (φ : ℕ → ℕ) (v : C(ℝ,X)), StrictMono φ ∧ (∀ t, ‖v t‖ ≤ R) ∧
      (∀ H : Set ℝ, IsCompact H → TendstoUniformlyOn (fun n t => K (d (φ n) t).val) v atTop H) ∧
      WallGraphSolution g h p q v := by
  let k (n : ℕ) (t : ℝ) := wallCoefficient g p (cut n) (pn n t).1 (pn n t).2.2 (d n t) • harmonicGradient g (cut n) (d n t)
  let raw (n : ℕ) (t : ℝ) := interpolatedTrialResidual g h (cut n) (pn n t).1.1 (pn n t).1.2.1 (d n t) (k n t)
  have mag (n : ℕ) (t : ℝ) (x : M) : (field g (k n t).val x).2.1 = 0 := by
    change _ • (field g (harmonicGradient g (cut n) (d n t)).val x).2.1 = 0
    rw [harmonic_spinor,smul_zero]
  have tests := fun n t => interpolated_trial_tests g h (cut n) (pn n t).1.1 (pn n t).1.2.1 (d n t) (k n t) (mag n t)
  let f : C(W × WallProfileSpace Ω, SectionL2 g) := ⟨wallSource g h p,(wallSource_smooth g h p).continuous⟩
  have hf (n : ℕ) (t : ℝ) : T (K (d n t).val)+f (L (K (d n t).val),pn n t) = raw n t := by
    have profileEq : pn n t = ((pn n t).1,harmonicRead g (j (cut n) (d n t)),(pn n t).2.2) :=
      Prod.ext rfl (Prod.ext (read n t) rfl)
    exact (congrArg (fun z => T (K (d n t).val)+f (L (K (d n t).val),z)) profileEq).trans
      (wallSource_test g h p (cut n) (pn n t).1 (pn n t).2.2 (d n t))
  obtain ⟨φ,v,hφ,hv,cv,rows,eqn⟩ := native_graph_compact_with_error g cut hc pn q hp lip hU inU f
    (fun s hs => wallSource_lipschitz g h p s U hs hU) d hR bound raw hf
    (fun n t => (tests n t).1) (fun n t => (tests n t).2.1) m err measure vanish lm hV inV
    (fun n t => by rw [show (j (cut n)).adjoint (raw n t) = _ from (tests n t).2.2]; exact vel n t)
  have rv (t : ℝ) : (q t).2.1 = harmonicRead g (J (v t)) := by
    have hp' := ((continuous_eval_const t).continuousAt.tendsto.comp hp).comp hφ.tendsto_atTop
    have a := (continuous_snd.fst : Continuous (fun z : WallProfileSpace Ω => z.2.1)).continuousAt.tendsto.comp hp'
    have b := ((harmonicRead g).continuous.comp (J).continuous).continuousAt.tendsto.comp
      ((cv {t} isCompact_singleton).tendsto_at (mem_singleton t))
    apply tendsto_nhds_unique a
    apply b.congr'
    apply Eventually.of_forall
    intro n
    exact (congrArg (harmonicRead g) (graphValue_test g g₀ 0 1 (d (φ n) t).val)).trans (read (φ n) t).symm
  refine ⟨φ,v,hφ,hv,cv,rows,rv,fun t => ?_,fun t => ?_⟩
  · rw [←rv]
    exact wallScalar_limit p pn q hp wall t
  · dsimp only [limitWallField]
    rw [←rv t]
    exact eqn t

/-- Smooth clocks turn any such limit into a jointly smooth spatial solution
with its based gauge scalar and the physical wall force. -/
theorem WallGraphSolution.realize [ConnectedSpace M] {v : C(ℝ,X)} {q : C(ℝ,WallProfileSpace Ω)} (sol : WallGraphSolution g h p q v)
    (sa : ContDiff ℝ ∞ (fun t => (q t).1.1)) (sr : ContDiff ℝ ∞ (fun t => (q t).1.2.1))
    (sm : ContDiff ℝ ∞ (fun t => (q t).1.2.2)) :
    ∃ u z : ℝ → Domain g, (∀ t, K (u t) = v t) ∧
      TimePath.Smooth I (fun w : ℝ × M => field g (u w.1) w.2) ∧
      TimePath.Smooth I (fun w : ℝ × M => field g (z w.1) w.2) ∧
      TimePath.Smooth I (fun w : ℝ × M => (field g (GaugePrimitive.basedPart g g₀ 0 1
        (onSmooth g scalarBlock (z w.1))) w.2).2.2) ∧
      (∀ t y, (field g (u t) y).2.2 = 0) ∧
      ∀ t y, HasDerivAt (fun s => field g (u s) y)
        (basedVelocity g 0 (u t) (z t) ((q t).1.1 • testProduct g quadraticVariation (u t) d₀ +
          limitWallField g p (q t) (v t)) y) t := by
  obtain ⟨_,src⟩ := coupled_wall_lifts g 0 (D).resolution d₀ (harmonicRead g) (Ω).subtype p
    sa sr sm v.continuous sol.scalar sol.spatial
  exact smooth_twisted_solution g 0 (D).resolution d₀ _ src sa v.continuous (fun t => (sol.rows t).1) sol.spatial

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
