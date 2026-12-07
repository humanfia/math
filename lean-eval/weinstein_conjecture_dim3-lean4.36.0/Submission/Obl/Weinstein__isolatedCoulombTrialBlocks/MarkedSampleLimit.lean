import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.StabilizedCrossingLevels
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.PerturbedGraphCrossing
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.MarkedBlockSequence
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.ReferenceGraphChange

/-! Passage from crossings of the actual marked family to a forced crossing of its physical limit. -/

noncomputable section
namespace Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombMetric

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (referenceConfig reference_solves onSmooth scalarBlock connectionForm)
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Filter MeasureTheory UniformSpace HessianGradient MorseIndex Set
open scoped Manifold ContDiff Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "F" => physicalEquiv g
local notation "h₀" => And.left (reference_solves g h)
local notation "g₀" => And.left (reference_solves g 0)
local notation "G₀" => GraphHilbert.testGraph (operator g g₀ 0 1)
local notation "G" => GraphHilbert.testGraph (operator g h₀ 0 1)
local notation "C" => spatialSpace D S

local notation "X" => exactSpace D S
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open ReferenceFlow
open CorrectedInterior ReferenceFlow.Picard
open Submission.Obl.Weinstein__expandingSlabGainApproximation

open Submission.Lib.MonopoleActionArcs Submission.Lib.SpinorFrame
open Submission.Lib.CoulombTrialData
open scoped Interval
local notation "A" => operator g h₀ 0 1
local notation "A₀" => operator g g₀ 0 1

open InvariantMorse CappedProfile HarmonicWall Submission.Lib.FiniteMorseApproximation
open scoped Gradient

abbrev markCoefficients (n : ℕ) := ℝ × Coeff (realModes g n) (complexModes g n)

variable {Q : Type*} [Fintype Q] (r : Q → ℝ) (hr : ∀ q, 1 ≤ r q) (L η : ℝ)
  {a₀ radius κ : ℝ} (p : Transition a₀ radius κ) (B : ℝ)

/-- The physical sample process underlying the family chosen on a fixed graph ball. -/
def markedSamplePath (n : ℕ) (b : markCoefficients g n) (t : unitInterval) (i j : Q) (y : Lifted (C n)) :
    ℝ → Lifted (C n) :=
  wallSamplePath g h p n (physicalMorse g n b) (smooth_physicalMorse g n b) r hr L η
    (graphCut_nonneg B) t i j y

variable (outer : ℝ) (i j : Q) (cut : ℕ → ℕ) (b : ∀ n, markCoefficients g (cut n))
  (clock : ℕ → unitInterval) (initial : ∀ n, Lifted (spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock) (cut n)))

local notation "γ" => (fun n : ℕ => markedSamplePath g h r hr L η p B (cut n) (b n) (clock n) i j (initial n))
local notation "ρ" => blend (r i) (r j)
local notation "Pₙ" => (fun n : ℕ => markedBlockFamily g h r hr L η (cut n) p (b n) B outer)

set_option maxHeartbeats 3000000 in
theorem forced_of_marked_sample_limit (hc : Tendsto cut atTop atTop) (hB : 0 ≤ B)
    (hL : 0 ≤ L) (hη : 0 < η) {δ : ℝ}
    (cap : ∀ n (d : C n) (μ s : ℝ), |μ| ≤ η → s ∈ Icc (-2:ℝ) 2 →
      let z := μ+(s+2)*deriv p.k (trialHeight g n d)
      (∀ x i, |(field g (z • (harmonicGradient g n d).val) x).1 i| ≤ δ) ∧
      ∀ x, (field g (z • (harmonicGradient g n d).val) x).2.1 = 0)
    {τ lo hi : ℕ → ℝ} {l v : ℝ} (hτ : Tendsto τ atTop (𝓝 0))
    (sm : ∀ n, smallOnGraph g (cut n) (b n) B (τ n))
    (hl : Tendsto lo atTop (𝓝 l)) (hv : Tendsto hi atTop (𝓝 v))
    (cross : ∀ n, (Pₙ n).Crosses L (clock n) i j (lo n) (hi n) (wallCoordinates g (cut n) (initial n)))
    (y : C(ℝ,GraphHilbert.Space A₀))
    (cv : ∀ K : Set ℝ, IsCompact K →
      TendstoUniformlyOn (fun n s => G₀ ((γ n s).snd).val) y atTop K)
    (u f : ℝ → Domain g) (core : ∀ t, G₀ (u t) = y t)
    (su : TimePath.Smooth I (fun q : ℝ × M => field g (u q.1) q.2))
    (sf : TimePath.Smooth I (fun q : ℝ × M => field g (f q.1) q.2))
    (col : ∀ s, smoothAsLp g (A₀ (f s)) =
      -exactProjection g (monopoleResidual g h₀ 0 (G (u s),ρ s))) :
    ForcedCrossing g h ρ δ l v := by
  let d (n : ℕ) (s : ℝ) := (γ n s).snd
  let μ (n : ℕ) := markWeight L η (clock n)
  let m (n : ℕ) := physicalMorse g (cut n) (b n)
  let k (n : ℕ) (s : ℝ) := (μ n+((γ n s).fst+2)*deriv p.k (trialHeight g (cut n) (d n s))) •
    harmonicGradient g (cut n) (d n s)
  let w (n : ℕ) (s : ℝ) := ∇ (m n) (d n s)
  let grad (n : ℕ) (s : ℝ) := wallCrossGradient g h p (cut n) (m n) (μ n) (ρ s,γ n s)
  let z (n : ℕ) (s : ℝ) := scalar (trialPhaseOperator g (cut n) (d n s)) (grad n s)
  let value (n : ℕ) (s : ℝ) := wallCrossValue g h p (cut n) (m n) (μ n) (ρ s) (γ n s)
  have levels (n : ℕ) := stabilized_crossing_levels g h r hr L η (cut n) p (m n)
    (smooth_physicalMorse g (cut n) (b n)) (graphCut_nonneg B) (graphBlock g (cut n) B outer)
    (markedGood (J := Option Q) g (cut n) (endpointForm (Q := Q) h) (endpointCoupling r) (markWeight L η) (b n))
    (clock n) i j (lo n) (hi n) (initial n) (cross n)
  have rates (n : ℕ) (s : ℝ) := wall_sample_rates g h p (cut n) (m n)
    (smooth_physicalMorse g (cut n) (b n)) r hr L η (graphCut_nonneg B) (clock n) i j (initial n) s
    (graphBlock_bound g _ ((levels n).1 s))
  have hs (n : ℕ) : ContDiff ℝ ∞ (γ n) := smooth_wallSamplePath g h p (cut n) (m n)
    (smooth_physicalMorse g (cut n) (b n)) r hr L η (graphCut_nonneg B) (clock n) i j (initial n)
  have hd (n : ℕ) : ContDiff ℝ ∞ (d n) := (WithLp.sndL 2 ℝ ℝ (C (cut n))).contDiff.comp (hs n)
  have hg (n : ℕ) : ContDiff ℝ ∞ (grad n) := (smooth_wallCrossGradient g h p (cut n) (m n)
    (smooth_physicalMorse g (cut n) (b n)) (μ n)).comp ((blend_smooth (r i) (r j)).prodMk (hs n))
  have bound (n : ℕ) (s : ℝ) : ‖G₀ (d n s).val‖ ≤ B := ((levels n).1 s).1
  have weight (n : ℕ) : |μ n| ≤ η := by
    rw [abs_of_pos (positive_markWeight L hη (clock n))]
    exact (markWeight_range hL hη.le (clock n)).2
  have polar (n : ℕ) (s : ℝ) := cap (cut n) (d n s) (μ n) (γ n s).fst (weight n) (((levels n).1 s).2.2)
  let x (n : ℕ) : C(ℝ,GraphHilbert.Space A) :=
    ⟨fun s => G (d n s).val, (((G).comp (C (cut n)).subtype).toContinuousLinearMap.continuous).comp (hd n).continuous⟩
  let Y : C(ℝ,GraphHilbert.Space A) :=
    ⟨fun s => referenceGraphChange g h (y s), (referenceGraphChange g h).continuous.comp y.continuous⟩
  have rep (t : ℝ) : G (u t) = Y t := (referenceGraphChange_test g h (u t)).symm.trans
    (congrArg (referenceGraphChange g h) (core t))
  have conv : Tendsto x atTop (𝓝 Y) := by
    apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
    intro K hK
    change TendstoUniformlyOn (fun n s => G (d n s).val) (fun s => referenceGraphChange g h (y s)) atTop K
    simpa only [Function.comp_def,referenceGraphChange_test] using
      (referenceGraphChange g h).uniformContinuous.comp_tendstoUniformlyOn (cv K hK)
  let line := fun t : unitInterval => (1-(t:ℝ)) • r i + (t:ℝ) • r j
  have cl : Continuous line := by dsimp [line]; fun_prop
  have ramp (s : ℝ) : ρ s ∈ range line := ⟨⟨step s,range_step s⟩,rfl⟩
  apply forced_of_perturbed_graph g h (blend_smooth _ _) hB (isCompact_range cl) ramp cut hc d grad k w z
    hd (fun n => smooth_trial_scalar g (cut n) (hd n) (hg n)) bound (fun _ _ => rfl) (fun _ _ => rfl)
    (fun n s => (rates n s).1) (fun n s => (polar n s).1) (fun n s => (polar n s).2) hτ
    (fun n s => (sm n (d n s) (bound n s)).2.1) x Y (fun _ _ => rfl) conv u f su sf rep
    (fun s => (rep s) ▸ (col s)) value hl hv _ (fun n => (levels n).2.1) (fun n => (levels n).2.2)
  intro n s
  refine ⟨_,(rates n s).2,?_⟩
  change _ - _^2 - (‖grad n s‖^2+‖z n s‖^2) ≤ _ - (‖grad n s‖^2+‖z n s‖^2)
  exact sub_le_sub_right (sub_le_self _ (sq_nonneg _)) _

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombMetric
