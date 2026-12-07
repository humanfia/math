-- Adapted from this LOT tree, o070/x0183 at fb27250, NativeCrossing.lean.
-- Adapted from this LOT tree, o060/9d078db at 9d078db, NativeCrossing.lean.
-- Adapted from this LOT tree, o060/x0156 at b60acfb, NativeCrossing.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.SampleTrajectory
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.PhysicalFamily

/-! # Crossing levels on the physical trial family -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (referenceConfig reference_solves onSmooth scalarBlock formTest connectionForm connection_components)
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.MonopoleActionArcs Submission.Lib.SpinorFrame
open Submission.Lib.ReebFlow (contMDiff_oneForm_apply)
open Set MeasureTheory MorseIndex SpectralBands HessianGradient Module
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__expandingSlabGainApproximation
open scoped Manifold ContDiff RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "C" => spatialSpace D S
local notation "h₀" => And.left (reference_solves g h)
local notation "G" => GraphHilbert.testGraph (operator g h₀ 0 1)


local notation "X" => exactSpace D S

open CappedProfile Submission.Lib.FiniteMorseApproximation

variable {Q : Type*} [Fintype Q] (r : Q → ℝ) (hr : ∀ q, 1 ≤ r q) (L η : ℝ) (n : ℕ) {R : ℝ} (hR : 0 ≤ R)

local notation "U" => sampledFamily g h r L η n hR
local notation "a₀" => coefficients r L η

variable (i₀ : ℕ) (N : Set (spatialSpace (CoulombGrading.reference g) (onSmooth g scalarBlock) n)) (good : Set unitInterval)

local notation "e" => coordinates g n
local notation "P" => nativeFamily g h r hr L η n hR i₀ N good (sampleOffset g h r)

theorem native_sample_action (t : unitInterval) (q : Q) (x : C n) :
    (P).action L (t,(P).sample q) (e x) =
      rampAction g h n (η * Real.exp (L*((t:ℝ)-1))) (r q) x := by
  change (P).action L (t,sampleTime r hr q) (e x) = _
  rw [native_action,sample_coefficients,sampleOffset_value]
  rfl

/-- The full ordinary crossing provides confinement and the corresponding physical
action bounds on both semi-infinite collars. -/
theorem native_crossing_levels (t : unitInterval) (p q : Q) (l v : ℝ) (x : C n) :
    let μ := η * Real.exp (L*((t:ℝ)-1))
    let ρ := blend (r p) (r q)
    let d := samplePath g h r hr L η n hR t p q x
    (P).Crosses L t p q l v (e x) →
    (∀ u, d u ∈ N) ∧
    (∀ u ≤ 0, rampAction g h n μ (ρ u) (d u) ≤ l) ∧
      ∀ u ≥ 1, v ≤ rampAction g h n μ (ρ u) (d u) := by
  intro μ ρ d cross
  let b : Parameter := (t,(P).sample p)
  let c : Parameter := (t,(P).sample q)
  have path (u : ℝ) : ((P).ramps.ramp b c).evolve () 0 u (e x) = e (d u) := by
    change e (((U).ramps.ramp b c).evolve () 0 u ((e).symm (e x))) = e (((U).ramps.ramp b c).evolve () 0 u x)
    rw [(e).symm_apply_apply]
  refine ⟨fun u => ?_,fun u hu => ?_,fun u hu => ?_⟩
  · have hy : ((P).ramps.ramp b c).evolve () 0 u (e x) ∈ (P).block := cross.1 u
    rw [path] at hy
    exact (e).injective.mem_set_image.mp hy
  · have hy : (P).action L b (((P).ramps.ramp b c).evolve () 0 u (e x)) ≤ l := cross.2.1 u hu
    rw [path,native_sample_action] at hy
    simpa only [ρ,blend_left _ _ hu] using hy
  · have hy : v ≤ (P).action L c (((P).ramps.ramp b c).evolve () 0 u (e x)) := cross.2.2 u hu
    rw [path,native_sample_action] at hy
    simpa only [ρ,blend_right _ _ hu] using hy

open scoped Interval

/-- If a measured cutoff contains the block, every crossing with the stated spin,
kinetic and defect bounds meets the ordinary family's frozen slab test with zero tolerance. -/
theorem native_slab (m : ℕ) (K : ℝ) (t : unitInterval) (p q : Q) (l a₁ : ℝ) (x : C n) :
    let ρ := blend (r p) (r q)
    let μ := η * Real.exp (L*((t:ℝ)-1))
    let d := samplePath g h r hr L η n hR t p q x
    let v := rampGradient g h n μ ρ d
    let T := (m:ℝ)+1
    (∀ w ∈ N, ‖w‖ ≤ R) → (P).Crosses L t p q l a₁ (e x) →
    (∀ u ∈ Icc (-T) T, ∀ y, realPair (field g (d u).val y).2.1 (field g (d u).val y).2.1 ≤ K) →
    (∫ u in -T..T, ‖velocityDomain g n (d u) (v u)‖^2) ≤ K →
    (∀ u ∈ Icc (-T) T,
      ‖monopoleResidual g h₀ 0 (G (d u).val,ρ u)-smoothAsLp g (velocityDomain g n (d u) (v u))‖^2 ≤
        accuracy m/(2*T)) →
    ∃ b ∈ slabGains g h ρ K m, a₁ ≤ l+b := by
  intro ρ μ d v T inside cross spin budget defect
  obtain ⟨stay,first,last⟩ := native_crossing_levels g h r hr L η n hR i₀ N good t p q l a₁ x cross
  obtain ⟨b,hb,bound⟩ := sample_slab g h r hr L η n hR m K t p q x
    (fun u => inside _ (stay u)) spin budget defect
  exact ⟨b,hb,(last 1 le_rfl).trans (bound.trans (add_le_add (first 0 le_rfl) (le_refl b)))⟩

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
