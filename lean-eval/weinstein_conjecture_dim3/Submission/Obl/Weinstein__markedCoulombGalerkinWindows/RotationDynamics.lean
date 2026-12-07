-- Adapted from this LOT tree, o070/x0171 at deb4397, RotationDynamics.lean.
-- Adapted from this LOT tree, o063/935a6ef at 935a6ef, RotationDynamics.lean.
-- Adapted from this LOT tree, o060/x0156 at 8f62d8d, RotationDynamics.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.RotationColumns
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.SampledFlow

/-! # Circle invariance of the physical action and all the sampled ramp maps -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open CappedProfile Set MeasureTheory MorseIndex
open scoped Manifold ContDiff Topology RealInnerProductSpace Gradient NNReal
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

private theorem invariant_of_gradient {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (U : V ≃ₗᵢ[ℝ] V) (A : V → ℝ) (r : V → V) (grad : ∀ x, HasGradientAt A (r x) x)
    (comm : ∀ x, r (U x) = U (r x)) (x : V) : A (U x) = A x := by
  let T := U.toContinuousLinearEquiv.toContinuousLinearMap
  have diff : Differentiable ℝ A := fun y => (grad y).differentiableAt
  have de (y : V) : fderiv ℝ (A ∘ T) y = fderiv ℝ A y := by
    rw [((grad (T y)).hasFDerivAt.comp y T.hasFDerivAt).fderiv,(grad y).hasFDerivAt.fderiv]
    ext w
    change ⟪r (U y),U w⟫ = ⟪r y,w⟫
    rw [comm,U.inner_map_map]
  exact congrFun (eq_of_fderiv_eq (diff.comp T.differentiable) diff de 0 (by simp)) x

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "C" => spatialSpace D S
local notation "K" => trialHarmonic g

theorem unit_star {z : ℂ} (h : ‖z‖ = 1) : z*star z = 1 := by
  change z*(starRingEnd ℂ) z = 1
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
  norm_num

theorem harmonic_fixed (n : ℕ) (z : ℂ) (hz : z*star z = 1) (y : K n) :
    trialCircle g n z hz y.val = y.val := by
  apply Subtype.ext
  apply field_injective g
  funext x
  change field g (spinRotation g z y.val.val) x = field g y.val.val x
  rw [spinRotation_field]
  apply Prod.ext
  · rfl
  · exact Prod.ext (by rw [y.property.2 x,smul_zero]) rfl

theorem harmonicProjection_rotate (n : ℕ) (z : ℂ) (hz : z*star z = 1) (x : C n) :
    (K n).orthogonalProjectionOnto (trialCircle g n z hz x) = (K n).orthogonalProjectionOnto x := by
  let U := trialCircle g n z hz
  apply ext_inner_right ℝ
  intro w
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  calc ⟪U x,w.val⟫ = ⟪U x,U w.val⟫ := congrArg (fun v => ⟪U x,v⟫) (harmonic_fixed g n z hz w).symm
       _ = ⟪x,w.val⟫ := U.inner_map_map _ _

theorem trialHeight_rotate (n : ℕ) (z : ℂ) (hz : z*star z = 1) (x : C n) :
    trialHeight g n (trialCircle g n z hz x) = trialHeight g n x := by
  unfold trialHeight
  rw [harmonicProjection_rotate]

theorem harmonicGradient_rotate (n : ℕ) (z : ℂ) (hz : z*star z = 1) (x : C n) :
    let U := trialCircle g n z hz
    harmonicGradient g n (U x) = U (harmonicGradient g n x) := by
  dsimp only
  unfold harmonicGradient
  rw [harmonicProjection_rotate]
  exact (harmonic_fixed g n z hz _).symm

theorem familyGradient_rotate (n : ℕ) (z : ℂ) (hz : z*star z = 1) (p : Driver) (x : C n) :
    let U := trialCircle g n z hz
    familyGradient g h n (p,U x) = U (familyGradient g h n (p,x)) := by
  dsimp only
  unfold familyGradient
  rw [physicalGradient_rotate g 0 n z hz,physicalGradient_rotate g h n z hz,harmonicGradient_rotate g n z hz]
  simp only [map_add,map_smul]

theorem familyAction_rotate (n : ℕ) (z : ℂ) (hz : z*star z = 1) (p : Driver) (x : C n) :
    familyAction g h n p (trialCircle g n z hz x) = familyAction g h n p x :=
  invariant_of_gradient _ _ _ (family_gradient g h n p) (familyGradient_rotate g h n z hz p) x

variable {Q : Type*} [Fintype Q] (r : Q → ℝ) (L η : ℝ) (n : ℕ) {R : ℝ} (hR : 0 ≤ R)

local notation "F₀" => sampledFamily g h r L η n hR
local notation "a₀" => coefficients r L η

/-- Even intermediate ramp time maps commute with the physical spinor rotation. -/
theorem sampled_rotation (z : ℂ) (hz : z*star z = 1) (p q : unitInterval × unitInterval)
    (s t : ℝ) (x : C n) :
    let U := trialCircle g n z hz
    ((F₀).ramps.ramp p q).evolve () s t (U x) = U (((F₀).ramps.ramp p q).evolve () s t x) := by
  obtain ⟨U,hU,inc⟩ := blend_range a₀ (continuous_coefficients r L η)
  obtain ⟨k,_,hb⟩ := RegularizedFlow.truncated_bounds
    (smooth_downward (trialPhaseOperator g n) (smooth_familyGradient g h n)) hR hU
  apply (F₀).equivariant p q k (fun t => (hb _ (inc p q t)).1)
    (trialCircle g n z hz).toContinuousLinearEquiv.toContinuousLinearMap _ s t x
  intro t w
  exact downward_equivariant _ (trialCircle g n z hz) (trialPhaseOperator_rotate g n z hz)
    (familyGradient_rotate g h n z hz) hR (blend (a₀ p) (a₀ q) t) w

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
