-- Adapted from this LOT tree, o070/x0171 at deb4397, PhysicalTrialDynamics.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, PhysicalTrialDynamics.lean.
-- Adapted from this LOT tree, o060/x0156 at 4daffe9, PhysicalTrialDynamics.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.TrialVelocity
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicPenalty
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedRamps

/-! # Smooth corrected dynamics with a harmonic penalty on the physical cutoffs -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (referenceConfig reference_solves onSmooth scalarBlock)
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open MeasureTheory UniformSpace HessianGradient MorseIndex Set
open scoped Manifold ContDiff Topology RealInnerProductSpace Gradient NNReal ENNReal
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
local notation "C" => spatialSpace D S
local notation "X" => exactSpace D S
local notation "j" => spatialInclusion D S F
local notation "e" => exactInclusion D S F

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The true based phase is linear in the trial spinor even after both finite restrictions. -/
def trialPhaseOperator (n : ℕ) : C n →L[ℝ] X n →L[ℝ] C n := LinearMap.toContinuousLinearMap {
  toFun := fun d => (j n).adjoint.comp (trialPhase g n d.val)
  map_add' x y := by
    ext1 z
    change (j n).adjoint (trialPhase g n (x.val+y.val) z) =
      (j n).adjoint (trialPhase g n x.val z)+(j n).adjoint (trialPhase g n y.val z)
    simp [trialPhase]
  map_smul' t x := by
    ext1 z
    change (j n).adjoint (trialPhase g n (t • x.val) z) = t • (j n).adjoint (trialPhase g n x.val z)
    simp [trialPhase] }

/-- The harmonic connection directions are precisely the zero-spinor directions in the
kernel of the reference operator on the scalar-free, coclosed trial space. -/
def trialHarmonic (n : ℕ) : Submodule ℝ (C n) where
  carrier := {d | (D).op d.val = 0 ∧ ∀ x, (field g d.val x).2.1 = 0}
  zero_mem' := ⟨map_zero _, fun _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx,fx⟩ ⟨hy,fy⟩
    exact ⟨(map_add _ x.val y.val).trans (by rw [hx,hy,add_zero]),fun p =>
      show (field g x.val p).2.1 + (field g y.val p).2.1 = 0 by rw [fx,fy,add_zero]⟩
  smul_mem' := by
    rintro t x ⟨hx,fx⟩
    exact ⟨(map_smul _ t x.val).trans (by rw [hx,smul_zero]),fun p =>
      show t • (field g x.val p).2.1 = 0 by rw [fx,smul_zero]⟩

local notation "K" => trialHarmonic g

def trialHeight (n : ℕ) (d : C n) := HarmonicPenalty.height ((K n).orthogonalProjectionOnto d)

def harmonicGradient (n : ℕ) (d : C n) : C n :=
  (HarmonicPenalty.force ((K n).orthogonalProjectionOnto d) : K n)

theorem harmonic_norm (n : ℕ) (d : C n) : ‖harmonicGradient g n d‖ ≤ 1 := HarmonicPenalty.norm_force _

theorem harmonic_spinor (n : ℕ) (d : C n) (x : M) :
    (field g (harmonicGradient g n d).val x).2.1 = 0 :=
  (HarmonicPenalty.force ((K n).orthogonalProjectionOnto d)).property.2 x

theorem smooth_harmonic (n : ℕ) : ContDiff ℝ ∞ (harmonicGradient g n) := by
  have smooth : ContDiff ℝ ∞ (HarmonicPenalty.force : K n → K n) := by
    change ContDiff ℝ ∞ (fun x : K n => (HarmonicPenalty.height x)⁻¹ • x)
    exact (HarmonicPenalty.smooth_height (V := K n) |>.inv fun x => (HarmonicPenalty.height_pos x).ne').smul contDiff_id
  exact (K n).subtypeL.contDiff.comp (smooth.comp (K n).orthogonalProjectionOnto.contDiff)

theorem gradient_trialHeight (n : ℕ) (d : C n) : HasGradientAt (trialHeight g n) (harmonicGradient g n d) d := by
  let P := (K n).orthogonalProjectionOnto
  have hd := (HarmonicPenalty.height_derivative (P d)).comp d P.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hd using 1
  · rfl
  · ext v
    change ⟪harmonicGradient g n d,v⟫ = ⟪HarmonicPenalty.force (P d),P v⟫
    exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left
      (HarmonicPenalty.force (P d)) v).symm

def physicalGradient (n : ℕ) (z : ℝ × C n) : C n :=
  (j n).adjoint (monopoleResidual g h₀ 0 (CoulombAction.lift g h₀ 0 (C n) z.2,z.1))

theorem smooth_physicalGradient (n : ℕ) : ContDiff ℝ ∞ (physicalGradient g h n) := by
  have hr : ContDiff ℝ ∞ (monopoleResidual g h₀ 0) :=
    contDiff_iff_contDiffAt.mpr (fun x => (monopoleResidual_analytic g h₀ 0 x).contDiffAt)
  exact (j n).adjoint.contDiff.comp (hr.comp (((CoulombAction.lift g h₀ 0 (C n)).contDiff.comp contDiff_snd).prodMk contDiff_fst))

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
