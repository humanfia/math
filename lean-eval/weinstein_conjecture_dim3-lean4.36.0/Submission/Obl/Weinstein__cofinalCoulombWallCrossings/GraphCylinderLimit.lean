-- Adapted from this LOT tree, o070/x0183 at fb27250, GraphCylinderLimit.lean.
-- Adapted from this LOT tree, o060/a4dfda0 at a4dfda0, GraphCylinderLimit.lean.
-- Adapted from this LOT tree, o060/x0156 at 0a17c84, GraphCylinderLimit.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.ContinuumExactVelocity
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.MeasuredReconstruction

/-! # Graph convergence on finite trajectories recovers physical convergence of the cylinder -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (referenceConfig reference_solves onSmooth scalarBlock)
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Filter MeasureTheory UniformSpace HessianGradient MorseIndex Set
open scoped Manifold ContDiff Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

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
local notation "j" => spatialInclusion D S F
local notation "e" => exactInclusion D S F

local notation "X" => exactSpace D S
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open ReferenceFlow
open CorrectedInterior ReferenceFlow.Picard
open Submission.Obl.Weinstein__expandingSlabGainApproximation

private theorem tendsto_of_local_error {Y : Type*} [NormedAddCommGroup Y]
    {a b : ℕ → C(ℝ,Y)} {w : C(ℝ,Y)} {ε : ℕ → ℝ}
    (lim : Tendsto a atTop (𝓝 w)) (he : Tendsto ε atTop (𝓝 0))
    (err : ∀ K : Set ℝ, IsCompact K → ∀ᶠ i in atTop, ∀ t ∈ K, ‖b i t-a i t‖ ≤ ε i) :
    Tendsto b atTop (𝓝 w) := by
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K hK
  have uniform := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp lim K hK
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro r hr
  have half := half_pos hr
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp uniform (r/2) half,err K hK,
    he.eventually_lt_const half] with i near bound small t ht
  have H := (dist_triangle (w t) (a i t) (b i t))
  have tail : dist (a i t) (b i t) ≤ ε i := by rw [dist_comm,dist_eq_norm]; exact bound t ht
  linarith only [H,near t ht,tail,small]

local notation "A" => operator g h₀ 0 1
local notation "J" => graphValue g h₀ 0 1

private def sourcePath (ρ : C(ℝ,ℝ)) (x : C(ℝ,GraphHilbert.Space A)) : C(ℝ,SectionL2 g) :=
  let f := monopoleResidual g h₀ 0
  let cf : Continuous f := continuous_iff_continuousAt.mpr fun p => (monopoleResidual_analytic g h₀ 0 p).continuousAt
  ⟨fun t => f (x t,ρ t),cf.comp (x.continuous.prodMk ρ.continuous)⟩

private theorem continuous_sourcePath (ρ : C(ℝ,ℝ)) : Continuous (sourcePath g h ρ) := by
  have f : Continuous (monopoleResidual g h₀ 0) :=
    continuous_iff_continuousAt.mpr fun p => (monopoleResidual_analytic g h₀ 0 p).continuousAt
  have pair : Continuous (fun p : C(ℝ,GraphHilbert.Space A) × ℝ => (p.1 p.2,ρ p.2)) :=
    continuous_eval.prodMk (ρ.continuous.comp continuous_snd)
  exact ContinuousMap.continuous_of_continuous_uncurry _ (f.comp pair)

/-- The scalar path of a finite trajectory converges with its strong spatial graph
path. The same measured velocity error controls the continuum exact projection
on every compact interval. -/
theorem physical_limit_of_graph (ρ : C(ℝ,ℝ)) (m : ℕ → ℕ)
    (d v k : ∀ n, ℝ → C (m n)) (z : ∀ n, ℝ → X (m n)) (cz : ∀ n, Continuous (z n))
    (zv : ∀ n t, z n t = scalar (trialPhaseOperator g (m n) (d n t)) (v n t))
    (x : ℕ → C(ℝ,GraphHilbert.Space A)) (u : C(ℝ,GraphHilbert.Space A))
    (core : ∀ n t, x n t = G (d n t).val) (hu : Tendsto x atTop (𝓝 u))
    (hF : ∀ n, TimePath.Smooth I (trajectoryField g h (m n) (d n) (z n)))
    {W : ℝ × M → Variation} (hW : TimePath.Smooth I W)
    (row : ∀ t, KineticTests.path g hW t = reconstructed g h (J (u t))
      (-exactProjection g (monopoleResidual g h₀ 0 (u t,ρ t))))
    {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (small : ∀ K : Set ℝ, IsCompact K → ∀ᶠ n in atTop, ∀ t ∈ K,
      ‖monopoleResidual g h₀ 0 (G (d n t).val,ρ t)+j (m n) (k n t)-
        velocity (j (m n)) (e (m n)) (trialPhase g (m n) (d n t).val) (v n t)‖ ≤ ε n) :
    Tendsto (fun n => KineticTests.path g (hF n)) atTop (𝓝 (KineticTests.path g hW)) := by
  let f : C(GraphHilbert.Space A, SectionL2 g) := ⟨J,(J).continuous⟩
  let P : C(SectionL2 g,SectionL2 g) := ⟨exactProjection g,(exactProjection g).continuous⟩
  let z' (n : ℕ) : C(ℝ,SectionL2 g) := ⟨fun t => e (m n) (z n t),(e (m n)).continuous.comp (cz n)⟩
  have spatial := ((ContinuousMap.continuous_postcomp f).tendsto u).comp hu
  have w := ((continuous_sourcePath g h ρ).tendsto u).comp hu
  have exactLimit := ((ContinuousMap.continuous_postcomp P).tendsto (sourcePath g h ρ u)).comp w
  have converge : Tendsto z' atTop (𝓝 (P.comp (sourcePath g h ρ u))) := by
    apply tendsto_of_local_error exactLimit he
    intro K hK
    filter_upwards [small K hK] with n hn t ht
    change ‖e (m n) (z n t)-exactProjection g (monopoleResidual g h₀ 0 (x n t,ρ t))‖ ≤ ε n
    rw [show e (m n) (z n t) = smoothAsLp g (z n t).val from physicalEquiv_coe g _,zv,core]
    exact (exact_coordinate_error g (m n) (d n t) (v n t) (k n t) _).trans (hn t ht)
  apply reconstructed_limit g h spatial converge.neg _ row
  intro n t
  rw [trajectory_reconstructed]
  change reconstructed g h (smoothAsLp g (d n t).val) (-smoothAsLp g (z n t).val) =
    reconstructed g h (J (x n t)) (-e (m n) (z n t))
  rw [core,graphValue_test,physicalEquiv_coe,show e (m n) (z n t) = _ from physicalEquiv_coe g (z n t).val]

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
