-- Adapted from this LOT tree, o070/x0171 at deb4397, WallDrivenAffine.lean.
-- Adapted from this LOT tree, o063/622f532 at 622f532, WallDrivenAffine.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.WallPhysical

/-! The physical action is affine in the three ramp coefficients at fixed state. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (reference_solves)
open CappedProfile Set MeasureTheory MorseIndex HarmonicWall HessianGradient
open scoped Manifold ContDiff Topology RealInnerProductSpace Gradient NNReal
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "C" => spatialSpace D S
local notation "P" => unitInterval × unitInterval


local notation "h₀" => And.left (reference_solves g h)

/-- The coefficient of the physical coupling uses the same measured field
on the reference and the perturbed fiber. -/
theorem physical_affine (n : ℕ) (s : ℝ) (d : C n) :
    physicalAction g h n (s,d) = physicalAction g h n (0,d) +
      s*inner ℝ (couplingColumn g 1) (smoothAsLp g d.val) := by
  let G := CoulombAction.lift g h₀ 0 (C n)
  have value : graphValue g h₀ 0 1 (G d) = smoothAsLp g d.val :=
    (graphValue_test g h₀ 0 1 d.val).trans (physicalEquiv_coe g d.val)
  have hfor : couplingColumn g s = s • couplingColumn g 1 := by
    simpa using (couplingColumn g).map_smul s (1:ℝ)
  unfold physicalAction CoulombAction.action GalerkinAction.energy
  change _ + ⟪couplingColumn g s,graphValue g h₀ 0 1 (G d)⟫ =
    (_ + ⟪couplingColumn g 0,graphValue g h₀ 0 1 (G d)⟫) + _
  rw [hfor,map_zero,inner_zero_left,add_zero,value,real_inner_smul_left]

theorem driver_affine (n : ℕ) (a : Driver) (d : C n) :
    familyAction g h n a d =
      (1-a.1)*physicalAction g 0 n (0,d) + a.1*physicalAction g h n (0,d) +
      a.2.1*inner ℝ (couplingColumn g 1) (smoothAsLp g d.val) + a.2.2*trialHeight g n d := by
  unfold familyAction
  rw [physical_affine g 0 n a.2.1 d,physical_affine g h n a.2.1 d]
  ring

/-- The actual action on a blended driver is the blend of the two frozen
actions at the common spatial state, including the harmonic coefficient. -/
theorem familyAction_blend (n : ℕ) (a b : Driver) (v : ℝ) (d : C n) :
    familyAction g h n (blend a b v) d = blend (familyAction g h n a d) (familyAction g h n b d) v := by
  rcases a with ⟨a₁,a₂,a₃⟩
  rcases b with ⟨b₁,b₂,b₃⟩
  simp only [driver_affine,blend,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul]
  ring

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
