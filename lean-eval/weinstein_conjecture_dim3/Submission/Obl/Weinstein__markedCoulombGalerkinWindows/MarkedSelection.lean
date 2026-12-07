-- Adapted from this LOT tree, o070/x0171 at deb4397, MarkedSelection.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.MarkedFixed
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.PhysicalMorseBounds

/-! One full-measure set of regular weights for all marked fibers. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FiniteMorseApproximation
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FixedBlocks
open Set MeasureTheory Module MorseIndex InvariantMorse
open scoped Manifold ContDiff RealInnerProductSpace Topology Gradient
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local notation "C" => spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock)
local notation "K" => trialHarmonic g
local notation "X" => fun n : ℕ => State (realModes g n) (complexModes g n)
local notation "R" => fun n : ℕ => (Fin (realModes g n) → ℝ)
local notation "A" => fun n : ℕ => ℝ × Coeff (realModes g n) (complexModes g n)

set_option maxHeartbeats 1200000

def markedGood {J : Type*} (n : ℕ) (h : J → OneForm I (M := M)) (r : J → ℝ)
    (μ : ℝ → ℝ) (b : A n) : Set unitInterval :=
  {t | ∀ j x, critical (correctedMark g (h j) n (r j) (μ t) b) x →
    regularOrbit (correctedMark g (h j) n (r j) (μ t) b) x}

/-- Physical size can be chosen independently in each window. The same
perturbation regularizes every fixed center for all weights and all free
critical orbits simultaneously off a single null set. -/
theorem choose_marked {J : Type*} [Finite J] {n : ℕ} (hn : 2 ≤ n) (h : J → OneForm I (M := M))
    (r : J → ℝ) (μ : ℝ → ℝ) (hμ : ContDiff ℝ ∞ μ) (pos : ∀ t, 0 < μ t)
    {K₀ : Set (C n)} (compact : IsCompact K₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : A n, (∀ d ∈ K₀, |SimultaneousMorse.correction b (coordinates g n d)| < ε ∧
      ‖∇ (SimultaneousMorse.correction b ∘ coordinates g n) d‖ < ε ∧
      ‖fderiv ℝ (∇ (SimultaneousMorse.correction b ∘ coordinates g n)) d‖ < ε) ∧
      ∀ᵐ t : ℝ, ∀ ht : t ∈ Icc (0:ℝ) 1, (⟨t,ht⟩ : unitInterval) ∈ markedGood g n h r μ b := by
  let e := coordinates g n
  let U := {b : A n | ∀ d ∈ K₀, |SimultaneousMorse.correction b (e d)| < ε ∧
    ‖∇ (SimultaneousMorse.correction b ∘ e) d‖ < ε ∧
    ‖fderiv ℝ (∇ (SimultaneousMorse.correction b ∘ e)) d‖ < ε}
  have hu : U ∈ 𝓝 0 := SimultaneousMorse.physical_small e.toContinuousLinearMap compact hε
  obtain ⟨b,hb,fix,free⟩ := regular_marked g hn h r μ hμ pos hu
  refine ⟨b,hb,?_⟩
  filter_upwards [free] with t hfree ht
  intro j x critical
  rcases x with ⟨v,z⟩
  by_cases hz : z = 0
  · subst z
    have same := (fixed_marked_iff g (h j) hn (r j) (μ t) (pos t) b v).mp critical
    have coord := congrArg (fun d => (e d).1) same
    change (coordinates g n (realColumn g n v)).1 = _ at coord
    rw [realColumn_coordinates] at coord
    change v = (e (fixedCenter g hn (r j))).1 at coord
    change regularOrbit (correctedMark g (h j) n (r j) (μ t) b) (v,0)
    rw [coord]
    exact fix j t
  · exact hfree j (v,z) hz critical

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
