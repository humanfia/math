-- Adapted from this LOT tree, o070/x0171 at deb4397, FixedCoordinates.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.FixedRealHessian

/-! The chosen real coordinates parameterize exactly the zero-spinor columns. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FiniteMorseApproximation
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (onSmooth scalarBlock)
open Module MorseIndex
open scoped Manifold ContDiff RealInnerProductSpace Gradient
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
local notation "B" => connectionTrial g
local notation "R" => fun n : ℕ => (Fin (realModes g n) → ℝ)
local notation "Z" => fun n : ℕ => (Fin (complexModes g n) → ℂ)

theorem coordinates_fixed (n : ℕ) (d : C n) : (coordinates g n d).2 = 0 ↔ d ∈ B n := by
  change (finBasis ℂ (spinorTrial g n)).equivFun (spinorPart g n d) = 0 ↔ ∀ x, (field g d.val x).2.1 = 0
  rw [(finBasis ℂ (spinorTrial g n)).equivFun.map_eq_zero_iff]
  exact ⟨fun hd x => congrArg (fun v : spinorTrial g n => v.val x) hd,fun hd => Subtype.ext (funext hd)⟩

def realColumn (n : ℕ) : R n →L[ℝ] C n :=
  (coordinates g n).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (R n) (Z n))

theorem realColumn_coordinates (n : ℕ) (x : R n) : coordinates g n (realColumn g n x) = (x,0) :=
  (coordinates g n).apply_symm_apply _

theorem realColumn_inverse (n : ℕ) (d : C n) (hd : d ∈ B n) :
    realColumn g n (coordinates g n d).1 = d := by
  apply (coordinates g n).injective
  rw [realColumn_coordinates]
  exact Prod.ext rfl ((coordinates_fixed g n d).mpr hd).symm

theorem realColumn_range (n : ℕ) : (realColumn g n).toLinearMap.range = B n := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    apply (coordinates_fixed g n _).mp
    exact congrArg Prod.snd (realColumn_coordinates g n x)
  · intro hv
    exact ⟨(coordinates g n v).1,realColumn_inverse g n v hv⟩

theorem realColumn_injective (n : ℕ) : Function.Injective (realColumn g n) := by
  intro x y hxy
  have eqn := congrArg (coordinates g n) hxy
  rw [realColumn_coordinates,realColumn_coordinates] at eqn
  exact congrArg Prod.fst eqn

/-- At the fixed critical point the harmonic penalty has the same strictly
negative real signature as curl, including in arbitrary real coordinates. -/
theorem real_signature (n : ℕ) (μ : ℝ) (hμ : 0 ≤ μ) (Q T : QuadraticForm ℝ (R n))
    (base : ∀ v, Q v = ⟪spatialOperator g n (realColumn g n v),realColumn g n v⟫)
    (shift : ∀ v, T v = Q v + μ * ‖(K n).orthogonalProjectionOnto (realColumn g n v)‖^2) :
    sigNeg T = sigNeg Q := by
  let L := realColumn g n
  let P := (K n).orthogonalProjectionOnto
  let proj := (K n).starProjection.toLinearMap
  let loc := (LinearMap.fst ℝ (R n) (Z n)).comp (coordinates g n).toLinearMap
  let i := loc.comp ((LinearMap.id - proj).comp L.toLinearMap)
  have inside (v : R n) : L v ∈ B n := (realColumn_range g n) ▸ L.toLinearMap.mem_range_self v
  have image (v : R n) : L (i v) = L v - (P (L v) : C n) :=
    realColumn_inverse g n _ ((B n).sub_mem (inside v) (P (L v)).property.2)
  have drop (v : R n) : P (L (i v)) = 0 := by
    rw [image,map_sub,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,sub_self]
  apply StabilizedIndex.signature_stabilized LinearMap.id i
  · intro v
    rw [LinearMap.id_apply,shift]
    exact le_add_of_nonneg_right (mul_nonneg hμ (sq_nonneg _))
  · intro v
    have killed : spatialOperator g n (P (L v) : C n) = 0 := Subtype.ext (P (L v)).property.1
    have perp : ⟪spatialOperator g n (L v),(P (L v) : C n)⟫ = 0 := by
      rw [spatialOperator_symm g n,killed,inner_zero_right]
    rw [shift,show (K n).orthogonalProjectionOnto (realColumn g n (i v)) = 0 from drop v,
      norm_zero,zero_pow (by decide),mul_zero,add_zero,base,base]
    change ⟪spatialOperator g n (L (i v)),L (i v)⟫ = ⟪spatialOperator g n (L v),L v⟫
    rw [image,map_sub,killed,sub_zero,inner_sub_right,perp,sub_zero]

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
