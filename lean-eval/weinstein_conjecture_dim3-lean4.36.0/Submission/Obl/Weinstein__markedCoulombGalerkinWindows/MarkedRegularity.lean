-- Adapted from this LOT tree, o070/x0171 at deb4397, MarkedRegularity.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.FixedCoordinates
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.StationaryActionError
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.RotationDynamics
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.SimultaneousMorse

/-! A simultaneous invariant Morse perturbation for the marked physical actions. -/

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
open Module MorseIndex InvariantMorse MeasureTheory Set
open scoped Manifold ContDiff RealInnerProductSpace Topology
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
local notation "Z" => fun n : ℕ => (Fin (complexModes g n) → ℂ)

theorem coordinates_height (n : ℕ) (u : R n) (z : Z n) :
    trialHeight g n ((coordinates g n).symm (u,z)) = trialHeight g n (realColumn g n u) := by
  let e := coordinates g n
  let d := e.symm (u,z)
  have hb : trialRotation g n 0 d = realColumn g n u := by
    apply e.injective
    rw [show e (trialRotation g n 0 d) = _ from coordinates_rotate g n 0 d,realColumn_coordinates,
      show e d = (u,z) from e.apply_symm_apply _]
    exact Prod.ext rfl (zero_smul ℂ z)
  let P := (K n).orthogonalProjectionOnto
  have hz : P (spinorColumn g n d) = 0 := Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
    (fun k hk => spinorColumn_orthogonal g n d k hk.2)
  change P (d-trialRotation g n 0 d) = 0 at hz
  rw [map_sub,hb,sub_eq_zero] at hz
  exact congrArg HarmonicPenalty.height hz

def markedAction (h : OneForm I (M := M)) (n : ℕ) (r μ : ℝ) (x : X n) :=
  let d := (coordinates g n).symm x
  physicalAction g h n (r,d) + μ * trialHeight g n d

theorem marked_smooth (h : OneForm I (M := M)) (n : ℕ) (r : ℝ) (μ : ℝ → ℝ) (hμ : ContDiff ℝ ∞ μ) :
    ContDiff ℝ ∞ (Function.uncurry (fun t => markedAction g h n r (μ t))) := by
  let e := (coordinates g n).symm
  have height : ContDiff ℝ ∞ (trialHeight g n) := HarmonicPenalty.smooth_height.comp (K n).orthogonalProjectionOnto.contDiff
  exact ((smooth_physicalAction g h n).comp (contDiff_const.prodMk (e.contDiff.comp contDiff_snd))).add
    ((hμ.comp contDiff_fst).mul (height.comp (e.contDiff.comp contDiff_snd)))

theorem marked_rotate (h : OneForm I (M := M)) (n : ℕ) (r μ : ℝ) (z : ℂ) (hz : ‖z‖ = 1) (x : X n) :
    markedAction g h n r μ (rotate z x) = markedAction g h n r μ x := by
  obtain ⟨d,rfl⟩ := (coordinates g n).surjective x
  rw [← coordinates_rotate]
  simp only [markedAction,ContinuousLinearEquiv.symm_apply_apply]
  have eqn : familyAction g h n (1,r,μ) (trialRotation g n z d) = familyAction g h n (1,r,μ) d :=
    familyAction_rotate g h n z (unit_star hz) (1,r,μ) d
  simpa only [familyAction,sub_self,zero_mul,one_mul,zero_add] using eqn

/-- One arbitrarily small correction works at all marked couplings and all
positive weights, with regular free orbits for almost every penalty parameter. -/
theorem regular_marked {J : Type*} [Finite J] {n : ℕ} (hn : 2 ≤ n) (h : J → OneForm I (M := M))
    (r : J → ℝ) (μ : ℝ → ℝ) (hμ : ContDiff ℝ ∞ μ) (pos : ∀ t, 0 < μ t)
    {U : Set (ℝ × Coeff (realModes g n) (complexModes g n))} (hu : U ∈ 𝓝 0) :
    let f := fun j t x => markedAction g (h j) n (r j) (μ t) x
    let u := fun j => (coordinates g n (fixedCenter g hn (r j))).1
    ∃ b ∈ U, (∀ j t, regularOrbit (fun x => f j t x + SimultaneousMorse.correction b x) (u j,0)) ∧
      ∀ᵐ t : ℝ, ∀ j x, x.2 ≠ 0 → critical (fun y => f j t y + SimultaneousMorse.correction b y) x →
        regularOrbit (fun y => f j t y + SimultaneousMorse.correction b y) x := by
  intro f u
  apply SimultaneousMorse.exists_regular f (fun j => marked_smooth g (h j) n (r j) μ hμ)
    (fun j t => marked_rotate g (h j) n (r j) (μ t)) u _ _ hu
  · intro j t
    have center : realColumn g n (u j) = fixedCenter g hn (r j) :=
      realColumn_inverse g n _ (fixedCenter_spinor g hn (r j))
    exact real_hessian_injective g (h j) hn (r j) (μ t) (pos t)
      (realColumn g n) (realColumn_range g n) (realColumn_injective g n) (u j) center
  · intro j t
    let base (x : X n) := physicalAction g (h j) n (r j,(coordinates g n).symm x)
    let ht (v : R n) := trialHeight g n (realColumn g n v)
    have normal (s : ℝ) : Hess (fun z => f j s (u j,z)) 0 = Hess (fun z => base (u j,z)) 0 := by
      change Hess (fun z => base (u j,z) + μ s * trialHeight g n ((coordinates g n).symm (u j,z))) 0 = _
      simp_rw [coordinates_height]
      exact FixedRegularity.normal_height base ht (u j) (μ s)
    exact (normal t).trans (normal 0).symm

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
