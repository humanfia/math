-- Adapted from this LOT tree, o070/x0182 at febcd2a, WallObservationSource.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.NativeHarmonicReadout
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.NativeResidualTests
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.WallFeedbackRegularity

/-! # One smooth lower-order source for all native scalar-wall cutoffs -/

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

/-- The three clock coefficients, the harmonic projection, and the auxiliary real coordinate. -/
abbrev WallProfileSpace (Z : Type*) := Driver × Z × ℝ

variable {a₀ u κ : ℝ} (p : HarmonicWall.Transition a₀ u κ)

def wallSource (w : W × WallProfileSpace Ω) : SectionL2 g :=
  let f := quadraticFiber.holderL g.vol 4 4 2
  f w.1 w.1 + (w.2.1.1 • f w.1 (L (K d₀)) +
    smoothAsLp g (wallFeedback g (Ω).subtype p w.2.1.2.1 w.2.1.2.2 w.2.2.1 w.2.2.2))

theorem wallSource_smooth : ContDiff ℝ ∞ (wallSource g h p) := by
  let f := quadraticFiber.holderL g.vol 4 4 2
  have a₁ : ContDiff ℝ ∞ (fun w : W × WallProfileSpace Ω => w.2.1.1) :=
    contDiff_fst.comp (contDiff_fst.comp contDiff_snd)
  have a₂ : ContDiff ℝ ∞ (fun w : W × WallProfileSpace Ω => w.2.1.2) :=
    contDiff_snd.comp (contDiff_fst.comp contDiff_snd)
  have a₃ : ContDiff ℝ ∞ (fun w : W × WallProfileSpace Ω => w.2.2) := contDiff_snd.comp contDiff_snd
  exact ((f.contDiff.comp contDiff_fst).clm_apply contDiff_fst).add
    ((a₁.smul ((f.contDiff.comp contDiff_fst).clm_apply contDiff_const)).add
      (wallFeedback_smooth g (smoothAsLp g) (Ω).subtype p (contDiff_fst.comp a₂)
        (contDiff_snd.comp a₂) (contDiff_fst.comp a₃) (contDiff_snd.comp a₃)))

theorem wallSource_lipschitz (s : Set W) (q : Set (WallProfileSpace Ω)) (hs : IsCompact s) (hq : IsCompact q) :
    ∃ c : ℝ≥0, LipschitzOnWith c (wallSource g h p) (s ×ˢ q) :=
  LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (hs.prod hq)
    ((wallSource_smooth g h p).of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).locallyLipschitz.locallyLipschitzOn

def wallCoefficient (n : ℕ) (q : Driver) (z : ℝ) (d : C n) : ℝ :=
  q.2.2+(z+2)*deriv p.k (trialHeight g n d)

/-- On every native trial the same smooth source, including its harmonic
force, represents the interpolated physical gradient plus the scalar wall. -/
theorem wallSource_test (n : ℕ) (q : Driver) (z : ℝ) (d : C n) :
    T (K d.val) + wallSource g h p (L (K d.val),q,harmonicRead g (j n d),z) =
      interpolatedTrialResidual g h n q.1 q.2.1 d
        (wallCoefficient g p n q z d • harmonicGradient g n d) := by
  let v := harmonicRead g (j n d)
  let c := wallCoefficient g p n q z d
  let m := harmonicGradient g n d
  have hf : smoothAsLp g (wallFeedback g (Ω).subtype p q.2.1 q.2.2 v z) =
      couplingColumn g q.2.1 + j n (c • m) := by
    let k := (HarmonicPenalty.force v).val
    have cp : q.2.2+(z+2)*deriv p.k (HarmonicPenalty.height v) = c :=
      congrArg (fun t : ℝ => q.2.2+(z+2)*deriv p.k t) (native_height_read g n d).symm
    have hm : smoothAsLp g k = j n m :=
      (congrArg (smoothAsLp g) (native_force_read g n d).symm).trans (physicalEquiv_coe g _).symm
    change smoothAsLp g (q.2.1 • couplingTest g + (q.2.2+(z+2)*deriv p.k (HarmonicPenalty.height v)) • k) = _
    rw [map_add,map_smul,map_smul,cp,hm,(j n).map_smul]
    rfl
  let lin := T (K d.val)
  let sq := Q (K d.val) (K d.val)
  let tw := q.1 • Q (K d.val) (K d₀)
  change lin+(sq+(tw+smoothAsLp g (wallFeedback g (Ω).subtype p q.2.1 q.2.2 v z))) = _
  rw [hf]
  have residual := interpolated_residual g h d.val q.2.1 q.1
  change lin+(sq+(tw+(couplingColumn g q.2.1+j n (c • m)))) = _ + j n (c • m)
  rw [residual]
  dsimp only [lin,sq,tw]
  abel

/-- The scalar differential equation passes to a compact-open profile limit
using the same subsequence as the spatial graph. -/
theorem wallScalar_limit {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (v : ℕ → C(ℝ,WallProfileSpace Z)) (v₀ : C(ℝ,WallProfileSpace Z)) (cv : Tendsto v atTop (𝓝 v₀))
    (der : ∀ n t, HasDerivAt (fun s => (v n s).2.2)
      (HarmonicWall.velocity a₀ (p.k (HarmonicPenalty.height (v n t).2.1)) (v n t).2.2) t) (t : ℝ) :
    HasDerivAt (fun s => (v₀ s).2.2)
      (HarmonicWall.velocity a₀ (p.k (HarmonicPenalty.height (v₀ t).2.1)) (v₀ t).2.2) t := by
  let f : C(WallProfileSpace Z,ℝ) :=
    ⟨fun z => HarmonicWall.velocity a₀ (p.k (HarmonicPenalty.height z.2.1)) z.2.2,
      by unfold HarmonicWall.velocity
         exact ((continuous_const.mul ((continuous_snd.snd.pow 2).sub continuous_const)).add
           (p.smooth.continuous.comp ((HarmonicPenalty.smooth_height (n := (∞ : WithTop ℕ∞))).continuous.comp continuous_snd.fst))).neg⟩
  have h := f.continuous_postcomp.continuousAt.tendsto.comp cv
  have hd := tendstoLocallyUniformly_iff_forall_isCompact.mpr
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp h)
  apply hasDerivAt_of_tendstoLocallyUniformlyOn (f := fun n s => (v n s).2.2) isOpen_univ
    (tendstoLocallyUniformlyOn_univ.mpr hd)
  · exact .of_forall (fun n s _ => der n s)
  · intro s _
    exact continuous_snd.snd.continuousAt.tendsto.comp ((continuous_eval_const s).continuousAt.tendsto.comp cv)
  · exact mem_univ _

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
