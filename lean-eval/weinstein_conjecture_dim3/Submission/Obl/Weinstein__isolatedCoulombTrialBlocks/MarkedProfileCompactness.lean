import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.MarkedCrossingCutoff
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.SampleWallRealization
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.GraphMorseSchedule
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.NativeWallExtraction
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.SampleDriverCompactness

/-! A smooth physical limit for every confined sequence of actual marked sample trajectories. -/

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
local notation "C" => spatialSpace D S

open InvariantMorse CappedProfile HarmonicWall
open scoped Gradient

variable {Q₀ : Type*} [Fintype Q₀] (r : Q₀ → ℝ) (hr : ∀ q, 1 ≤ r q) (L₀ η : ℝ)
  {a₀ radius κ : ℝ} (p : Transition a₀ radius κ) (B₀ : ℝ)

variable (outer : ℝ) (i j : Q₀) (cut : ℕ → ℕ) (b : ∀ n, markCoefficients g (cut n))
  (clock : ℕ → unitInterval) (init : ∀ n, Lifted (spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock) (cut n)))
local notation "γ" => (fun n : ℕ => markedSamplePath g h r hr L₀ η p B₀ (cut n) (b n) (clock n) i j (init n))
local notation "ρ" => blend (r i) (r j)

set_option maxHeartbeats 3500000 in
theorem compact_marked_samples [ConnectedSpace M] (hA : 0 ≤ a₀) (hc : Tendsto cut atTop atTop) (hB : 0 ≤ B₀)
    (force : ∀ n, SmallNativeVelocity g (cut n) B₀ (sourceTolerance (cut n)) (∇ (physicalMorse g (cut n) (b n))))
    (stay : ∀ n s, γ n s ∈ graphBlock g (cut n) B₀ outer) :
    SampleGraphLimit g h ρ cut (fun n s => (γ n s).snd) := by
  let a := sampleDriver L₀ η (r i) (r j)
  obtain ⟨ca,⟨l,lip⟩,U,hU,inU⟩ := sample_driver_compact L₀ η (r i) (r j)
  obtain ⟨t₀,θ,mono,lim⟩ := CompactSpace.tendsto_subseq clock
  let d (n : ℕ) (s : ℝ) := (γ n s).snd
  let z (n : ℕ) (s : ℝ) := (γ n s).fst
  let μ (n : ℕ) := markWeight L₀ η (clock n)
  let m (n : ℕ) := physicalMorse g (cut n) (b n)
  have inside (n : ℕ) (s : ℝ) := graphBlock_bound g _ (stay n s)
  have zw (n : ℕ) (s : ℝ) : HasDerivAt (z n) (HarmonicWall.velocity a₀ (p.k (trialHeight g (cut n) (d n s))) (z n s)) s :=
    (wall_sample_ode g h r L₀ η (cut n) p (m n) (smooth_physicalMorse g (cut n) (b n)) (graphCut_nonneg B₀)
      hr (clock n) i j 0 (init n) s (inside n s)).1
  have spatial (n : ℕ) (s : ℝ) : wallTrialGradient g h p (cut n) (a (clock n) s) (z n s) (d n s) + ∇ (m n) (d n s) =
      wallCrossGradient g h p (cut n) (m n) (μ n) (ρ s,γ n s) := by
    unfold wallTrialGradient wallCoefficient wallCrossGradient
    change ((1-1) • _ + (1:ℝ) • _ + _ • _) + _ = _
    simp only [sub_self,zero_smul,one_smul,zero_add] <;> rfl
  have dw (n : ℕ) (s : ℝ) : HasDerivAt (d n) (-tangent (trialPhaseOperator g (cut n) (d n s))
      (wallTrialGradient g h p (cut n) (a (clock n) s) (z n s) (d n s) + ∇ (m n) (d n s))) s := by
    rw [spatial]
    exact (wall_sample_rates g h p (cut n) (m n) (smooth_physicalMorse g (cut n) (b n))
      r hr L₀ η (graphCut_nonneg B₀) (clock n) i j (init n) s (inside n s)).1
  have cofinal := hc.comp mono.tendsto_atTop
  obtain ⟨φ,v,q,mono',_,times,cv,_,sol⟩ := extract_wall_trajectories g h p hA (cut ∘ θ) cofinal
    (fun n => a (clock (θ n))) (a t₀) (ca.continuousAt.tendsto.comp lim) (fun n => lip (clock (θ n)))
    hU (fun n => inU (clock (θ n))) (z ∘ θ) (fun n => d (θ n)) hB (fun n s => (stay (θ n) s).1)
    (fun n s => (stay (θ n) s).2.2) (fun n => ∇ (m (θ n))) (sourceTolerance_tendsto.comp cofinal)
    (fun n => sourceTolerance_le _) (fun n => force (θ n)) (fun n => zw (θ n)) (fun n => dw (θ n))
  obtain ⟨u,f,core,su,sf,col⟩ := sol.sample_columns g h p (blend_smooth (r i) (r j)) (μ := markWeight L₀ η t₀)
    (fun s => congrArg Prod.fst (times s).1) (fun s => congrArg (fun q : Driver => q.2.1) (times s).1)
    (fun s => congrArg (fun q : Driver => q.2.2) (times s).1)
  exact ⟨θ ∘ φ,v,u,f,mono.comp mono',cv,core,su,sf,col⟩

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombMetric
