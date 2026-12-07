-- Adapted from this LOT tree, o070/x0182 at c39ddc1, NativeWallExtraction.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.NativeWallSpeeds
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.NativeMorseControl
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.SmallTrialSources

/-! # Subsequence extraction from the actual small-Morse wall equations -/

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

local instance nativeWallExtractionFinite : FiniteDimensional ℝ Ω := by
  let := finite_harmonic g
  exact Module.Finite.range _

variable {a₀ u κ : ℝ} (p : HarmonicWall.Transition a₀ u κ)

set_option maxHeartbeats 1100000 in
/-- Compactness with a common smooth-limit clock requires only the two finite ODEs,
a fixed graph ball and scalar strip, and the cutoff-wise small Morse velocities.
The independent harmonic coordinate, scalar profile, and all error bounds are extracted here. -/
theorem extract_wall_trajectories (hA : 0 ≤ a₀) (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (clock : ℕ → C(ℝ,Driver)) (clock₀ : C(ℝ,Driver)) (clim : Tendsto clock atTop (𝓝 clock₀))
    {l₀ : ℝ≥0} (lc : ∀ n, LipschitzWith l₀ (clock n))
    {U : Set Driver} (compact : IsCompact U) (inU : ∀ n t, clock n t ∈ U)
    (z : ℕ → ℝ → ℝ) (d : (n : ℕ) → ℝ → C (cut n)) {R : ℝ} (hR : 0 ≤ R)
    (bound : ∀ n t, ‖K (d n t).val‖ ≤ R) (strip : ∀ n t, z n t ∈ Icc (-2:ℝ) 2)
    (w : (n : ℕ) → C (cut n) → C (cut n)) {ε : ℕ → ℝ} (small : Tendsto ε atTop (𝓝 0)) (one : ∀ n, ε n ≤ 1)
    (force : ∀ n, SmallNativeVelocity g (cut n) R (ε n) (w n))
    (zw : ∀ n t, HasDerivAt (z n) (HarmonicWall.velocity a₀ (p.k (trialHeight g (cut n) (d n t))) (z n t)) t)
    (dw : ∀ n t, HasDerivAt (d n) (-tangent (trialPhaseOperator g (cut n) (d n t))
      (wallTrialGradient g h p (cut n) (clock n t) (z n t) (d n t)+w n (d n t))) t) :
    ∃ (φ : ℕ → ℕ) (v : C(ℝ,X)) (q : C(ℝ,WallProfileSpace Ω)), StrictMono φ ∧
      (∀ t, ‖v t‖ ≤ R) ∧ (∀ t, (q t).1 = clock₀ t ∧ (q t).2.2 ∈ Icc (-2:ℝ) 2) ∧
      (∀ H : Set ℝ, IsCompact H → TendstoUniformlyOn (fun n t => K (d (φ n) t).val) v atTop H) ∧
      (∀ H : Set ℝ, IsCompact H → TendstoUniformlyOn (z ∘ φ) (fun t => (q t).2.2) atTop H) ∧
      WallGraphSolution g h p q v := by
  let m (n : ℕ) := morseVelocity g (cut n) (w n)
  let en (n : ℕ) := morseMeasurement g (cut n) (w n)
  have bd (n : ℕ) (t : ℝ) : d n t ∈ nativeGraphBall g (cut n) R := bound n t
  have me (n : ℕ) (t : ℝ) : ‖m n (d n t)‖ ≤ 1 := by
    rw [←window_norm F (C (cut n))]
    exact ((force n).size _ (bd n t)).trans (one n)
  have ve (n : ℕ) (t : ℝ) : HasDerivAt (d n) (-(tangent (trialPhaseOperator g (cut n) (d n t))
      (wallTrialGradient g h p (cut n) (clock n t) (z n t) (d n t))+m n (d n t))) t := by
    apply (dw n t).congr_deriv
    dsimp only [m,morseVelocity,tangent,scalar]
    simp only [map_add,map_neg,sub_neg_eq_add,neg_add]; abel
  obtain ⟨l,amp⟩ := native_wall_speed g h p hR U compact
  have ld (n : ℕ) : LipschitzWith (l+1) (d n) := by
    apply lipschitzWith_of_nnNorm_deriv_le (fun t => (ve n t).differentiableAt)
    intro t
    change ‖deriv (d n) t‖ ≤ (l:ℝ)+1
    rw [(ve n t).deriv,norm_neg]
    exact (norm_add_le ..).trans (add_le_add (amp _ _ _ _ (bound n t) (inU n t) (strip n t)) (me n t))
  let lz : ℝ≥0 := ⟨5*a₀,by positivity⟩
  have sz (n : ℕ) : LipschitzWith lz (z n) := by
    apply lipschitzWith_of_nnNorm_deriv_le (fun t => (zw n t).differentiableAt)
    intro t
    change ‖deriv (z n) t‖ ≤ 5*a₀
    rw [(zw n t).deriv,Real.norm_eq_abs]
    exact wall_scalar_speed p hA _ _ (strip n t)
  have le (n : ℕ) : LipschitzWith (l+1) (fun t => en n (d n t)) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    exact ((force n).lip.dist_le_mul _ (bd n s) _ (bd n t)).trans (by simpa only [NNReal.coe_one,one_mul] using (ld n).dist_le_mul s t)
  let err (n : ℕ) : C(ℝ,SectionL2 g) := ⟨_,(le n).continuous⟩
  let V (n : ℕ) := en n '' nativeGraphBall g (cut n) R
  have compactErr := SmallTrialSources.compact_sources (fun _ _ => (0 : SectionL2 g)) (fun n => ⇑(err n))
    isCompact_singleton (fun _ _ => mem_singleton _) V (fun n => (force n).compact)
    (fun n t => ⟨_,bd n t,rfl⟩) small (fun n _ ⟨x,hx,eq⟩ => eq ▸ (force n).size x hx)
  obtain ⟨⟨V₀,cv₀,iv₀⟩,vanish⟩ := compactErr
  have ierr (n : ℕ) (t : ℝ) : err n t ∈ V₀ := by simpa only [zero_add] using iv₀ n t
  let b (n : ℕ) (t : ℝ) := harmonicRead g (j (cut n) (d n t))
  have lb (n : ℕ) : LipschitzWith (‖harmonicRead g‖₊ * (l+1)) (b n) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    have eqd : dist (j (cut n) (d n s)) (j (cut n) (d n t)) = dist (d n s) (d n t) := by
      rw [dist_eq_norm,dist_eq_norm,←map_sub]
      exact window_norm F _ _
    apply ((harmonicRead g).lipschitzWith.dist_le_mul _ _).trans
    rw [eqd,NNReal.coe_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((ld n).dist_le_mul s t) (norm_nonneg _)
  let pn (n : ℕ) := (clock n).prodMk ((⟨b n,(lb n).continuous⟩ : C(ℝ,Ω)).prodMk ⟨z n,(sz n).continuous⟩)
  have lp (n : ℕ) : LipschitzWith (max l₀ (max (‖harmonicRead g‖₊*(l+1)) lz)) (pn n) := (lc n).prodMk ((lb n).prodMk (sz n))
  let rangeB := Metric.closedBall (0 : Ω) (‖harmonicRead g‖*R)
  let rangeP := U ×ˢ (rangeB ×ˢ Icc (-2:ℝ) 2)
  have cp : IsCompact rangeP := compact.prod ((isCompact_closedBall ..).prod isCompact_Icc)
  have ib (n : ℕ) (t : ℝ) : b n t ∈ rangeB := by
    change dist (b n t) 0 ≤ ‖harmonicRead g‖*R
    rw [dist_zero_right]
    apply ((harmonicRead g).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg (harmonicRead g)))
    rw [show ‖j (cut n) (d n t)‖ = _ from window_norm F _ _]
    exact (windowGraph_dominates g _ _).trans (bound n t)
  have ip (n : ℕ) (t : ℝ) : pn n t ∈ rangeP := ⟨inU n t,ib n t,strip n t⟩
  obtain ⟨θ,q,hθ,hq⟩ := FlowCompact.compact_paths pn (LipschitzWith.uniformEquicontinuous _ _ lp) cp ip
  have wall (n : ℕ) (t : ℝ) : HasDerivAt (fun s => (pn n s).2.2)
      (HarmonicWall.velocity a₀ (p.k (HarmonicPenalty.height (pn n t).2.1)) (pn n t).2.2) t := by
    change HasDerivAt (z n) (HarmonicWall.velocity a₀ (p.k (HarmonicPenalty.height (b n t))) (z n t)) t
    rw [show HarmonicPenalty.height (b n t) = _ from (native_height_read g _ _).symm]
    exact zw n t
  obtain ⟨ψ,v,hψ,bv,cv,solution⟩ := native_wall_compact g h p (cut ∘ θ) (hc.comp hθ.tendsto_atTop)
    (pn ∘ θ) q hq (fun n => lp (θ n)) cp (fun n => ip (θ n)) (fun n => d (θ n)) hR (fun n => bound (θ n))
    (fun _ _ => rfl) (fun n => wall (θ n)) (fun n t => m (θ n) (d (θ n) t)) (err ∘ θ) (fun _ _ => rfl)
    (fun s hs => hθ.tendsto_atTop.eventually (vanish s hs)) (fun n => le (θ n)) cv₀ (fun n => ierr (θ n)) (fun n => ve (θ n))
  refine ⟨θ ∘ ψ,v,q,hθ.comp hψ,bv,fun t => ?_,cv,?_,solution⟩
  · have point := (continuous_eval_const t).continuousAt.tendsto.comp hq
    have fc := (continuous_fst : Continuous (Prod.fst : WallProfileSpace Ω → Driver)).continuousAt.tendsto.comp point
    have sc := (continuous_snd.snd : Continuous (fun a : WallProfileSpace Ω => a.2.2)).continuousAt.tendsto.comp point
    exact ⟨tendsto_nhds_unique fc (((continuous_eval_const t).continuousAt.tendsto.comp clim).comp hθ.tendsto_atTop),
      isClosed_Icc.mem_of_tendsto sc (.of_forall fun n => strip (θ n) t)⟩
  · let proj : C(WallProfileSpace Ω,ℝ) := ⟨fun w => w.2.2,continuous_snd.snd⟩
    have cvz := (proj.continuous_postcomp.continuousAt.tendsto.comp hq).comp hψ.tendsto_atTop
    exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp cvz

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
