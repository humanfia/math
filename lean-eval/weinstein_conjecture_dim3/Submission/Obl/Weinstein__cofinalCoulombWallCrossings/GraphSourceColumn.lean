-- Adapted from this LOT tree, o070/x0183 at 3141dfd, GraphSourceColumn.lean.
-- Adapted from this LOT tree, o060/x0156 at cc4c28b, GraphSourceColumn.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.GraphCrossing

/-! # Identifying the scalar column of the continuum equation in the native reference frame -/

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

local notation "A" => operator g h₀ 0 1
local notation "Q" => graphBilinear g h₀ 0 1 quadraticFiber
local notation "P" => exactProjection g

omit [I.Boundaryless] in
/-- A source made from the prescribed ramp and a coclosed magnetic perturbation
has the same exact component as the coupling alone. -/
theorem projected_external (β k : Domain g) (s : ℝ)
    (co : ∀ x, g.frame.divergence (fun y => (field g k y).1) x = 0)
    (source : smoothAsLp g β = couplingColumn g s + smoothAsLp g k) :
    P (smoothAsLp g β) = P (couplingColumn g s) := by
  rw [source,map_add,exactProjection_coclosed g k co,add_zero]

/-- The smooth projected Coulomb equation uses the perturbed reference.
Its signed scalar column equals the exact projection of the entire native
monopole residual, with the native choice of reference operator. -/
theorem based_column (w : GraphHilbert.Space A) (β z : Domain g) (s : ℝ)
    (linear : P (graphAction g h₀ 0 1 w) = 0)
    (external : P (smoothAsLp g β) = P (couplingColumn g s))
    (col : smoothAsLp g (A (S z)) = -P (Q w w+smoothAsLp g β)) :
    smoothAsLp g ((D).op (S z)) = -P (monopoleResidual g h₀ 0 (w,s)) := by
  rw [← scalar_column_reference g h z,col]
  change -P (Q w w+smoothAsLp g β) = -P (graphAction g h₀ 0 1 w+couplingColumn g s+Q w w)
  simp only [map_add,linear,zero_add,external,add_comm (Q w w)]

/-- Recover a jointly smooth native potential with its signed exact column
from the smooth potential in the projected equation. -/
theorem smooth_native_potential (w : ℝ → GraphHilbert.Space A) (β z : ℝ → Domain g) (ρ : ℝ → ℝ)
    (smooth : TimePath.Smooth I (fun p : ℝ × M => field g (z p.1) p.2))
    (linear : ∀ t, P (graphAction g h₀ 0 1 (w t)) = 0)
    (external : ∀ t, P (smoothAsLp g (β t)) = P (couplingColumn g (ρ t)))
    (col : ∀ t, smoothAsLp g (A (S (z t))) = -P (Q (w t) (w t)+smoothAsLp g (β t))) :
    ∃ b : ℝ → Domain g, TimePath.Smooth I (fun p : ℝ × M => field g (b p.1) p.2) ∧
      ∀ t, smoothAsLp g ((D).op (b t)) = -P (monopoleResidual g h₀ 0 (w t,ρ t)) := by
  exact ⟨fun t => S (z t),scalarBlock.contDiff.contMDiff.comp smooth,
    fun t => based_column g h (w t) (β t) (z t) (ρ t) (linear t) (external t) (col t)⟩

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
