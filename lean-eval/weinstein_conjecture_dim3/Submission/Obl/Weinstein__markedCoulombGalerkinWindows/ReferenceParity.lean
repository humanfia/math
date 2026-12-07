-- Adapted from this LOT tree, o070/x0171 at deb4397, ReferenceParity.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.FixedCoordinates
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.ReferenceQuadratic
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.MeasuredDegree
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.FixedDiagonal
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.RotationDynamics

/-! Parity of the physical reference calibration in the finite circle representation. -/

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
open Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FixedSignature
open Module MorseIndex GaugeInertia
open scoped Manifold ContDiff RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "C" => spatialSpace D S
local notation "K" => trialHarmonic g
local notation "X" => fun n : ℕ => State (realModes g n) (complexModes g n)
local notation "R" => fun n : ℕ => (Fin (realModes g n) → ℝ)

set_option maxHeartbeats 1600000 in
/-- The reference index is calibrated by the negative ordinary reference columns.
At a fixed spinor the only change in the real summand is a positive harmonic lift. -/
theorem reference_parity (n : ℕ) (f : X n → ℝ) (hf : ContDiff ℝ ∞ f)
    (inv : ∀ z : ℂ, ‖z‖ = 1 → ∀ x, f (rotate z x) = f x) (u : R n) (μ : ℝ) (hμ : 0 ≤ μ)
    (realForm : ∀ v : R n, Hess (fun y => f (y,0)) u v v =
      ⟪spatialOperator g n (realColumn g n v),realColumn g n v⟫ +
      μ * ‖(K n).orthogonalProjectionOnto (realColumn g n v)‖^2) :
    ((referenceIndex g n : ℤ) - index f (u,0)) % 2 = 0 := by
  let A := (spatialOperator g n).toContinuousLinearMap
  let e := coordinates g n
  let L := e.symm.toContinuousLinearMap
  let f₀ (x : X n) := (1/2 : ℝ)*⟪A (L x),L x⟫
  have smooth : ContDiff ℝ ∞ f₀ := contDiff_const.mul (((A.comp L).contDiff).inner ℝ L.contDiff)
  have invariant (z : ℂ) (hz : ‖z‖ = 1) (x : X n) : f₀ (rotate z x) = f₀ x := by
    obtain ⟨d,rfl⟩ := e.surjective x
    change f₀ (rotate z (coordinates g n d)) = f₀ (coordinates g n d)
    rw [← coordinates_rotate]
    change (1/2:ℝ)*⟪A (e.symm (e (trialRotation g n z d))),e.symm (e (trialRotation g n z d))⟫ =
      (1/2:ℝ)*⟪A (e.symm (e d)),e.symm (e d)⟫
    simp only [e.symm_apply_apply]
    change (1/2:ℝ)*⟪(D).op (spinRotation g z d.val),spinRotation g z d.val⟫ = _
    rw [reference_commutes,spinRotation_inner g z (unit_star hz)]
    rfl
  let Q := (energy (D).op).restrict (C n)
  have base : index f₀ (0,0) = referenceIndex g n := by
    let T := Q.comp L.toLinearMap
    have val (v : X n) : Hess f₀ (0,0) v v = T v := by
      change Hess f₀ (0,0) v v = ⟪A (L v),L v⟫
      exact half_hessian A (spatialOperator_symm g n) L (0,0) v v
    rw [StabilizedIndex.index_eq_signature f₀ (0,0) T val]
    exact StabilizedIndex.signature_stabilized (Q := Q) (T := T) L.toLinearMap e.toLinearMap
      (fun _ => le_rfl) (fun v => congrArg Q (e.symm_apply_apply v))
  let Q₀ := quadratic (Hess (fun y => f₀ (y,0)) 0)
  let Q₁ := quadratic (Hess (fun y => f (y,0)) u)
  have real₀ (v : R n) : Q₀ v = ⟪A (realColumn g n v),realColumn g n v⟫ :=
    half_hessian A (spatialOperator_symm g n) (realColumn g n) 0 v v
  have same := real_signature g n μ hμ Q₀ Q₁ real₀ (fun v => (realForm v).trans
    (congrArg (· + μ*‖(K n).orthogonalProjectionOnto (realColumn g n v)‖^2) (real₀ v).symm))
  rw [← base]
  exact FixedDiagonal.fixed_parity f₀ f smooth hf invariant inv 0 u same.symm

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
