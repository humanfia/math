-- Adapted from this LOT tree, o070/x0171 at deb4397, TrialCircle.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, TrialCircle.lean.
-- Adapted from this LOT tree, o060/x0156 at 4daffe9, TrialCircle.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.PhysicalTrialColumns
import Submission.Obl.Weinstein__hessianSpectralWindows.GaugeSpectrum

/-! # The physical spinor circle representation on the spatial grading windows -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (referenceConfig reference_solves onSmooth scalarBlock)
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open MeasureTheory UniformSpace HessianGradient MorseIndex SpectralBands Set
open scoped Manifold ContDiff Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "C" => spatialSpace D S

def spinRotation (z : ℂ) : Domain g →ₗ[ℝ] Domain g := onSmooth g (changeVariation z)

theorem spinRotation_field (z : ℂ) (d : Domain g) (x : M) :
    field g (spinRotation g z d) x = ((field g d x).1,z • (field g d x).2.1,(field g d x).2.2) := rfl

theorem spinRotation_mul (z w : ℂ) (d : Domain g) :
    spinRotation g z (spinRotation g w d) = spinRotation g (z*w) d := by
  apply field_injective g
  funext x
  simp only [spinRotation_field,mul_smul]

theorem spinRotation_one (d : Domain g) : spinRotation g 1 d = d := by
  apply field_injective g
  funext x
  simp only [spinRotation_field,one_smul]

theorem scalar_spinRotation (z : ℂ) (d : Domain g) : S (spinRotation g z d) = S d := rfl

theorem reference_commutes (z : ℂ) (d : Domain g) :
    (D).op (spinRotation g z d) = spinRotation g z ((D).op d) := by
  apply field_injective g
  funext x
  change field g (operator g (reference_solves g 0).1 0 1 (spinRotation g z d)) x =
    changeVariation z (field g (operator g (reference_solves g 0).1 0 1 d) x)
  rw [CoulombAction.reference_rows,CoulombAction.reference_rows,changeVariation_apply]
  exact Prod.ext rfl (Prod.ext (ContactSpinConnection.dirac_complex_smul g.frame _
    (spinPart.contDiff.contMDiff.comp (field_smooth g d)) z x) rfl)

theorem spinRotation_window (z : ℂ) (n : ℕ) {d : Domain g} (hd : d ∈ space D n) :
    spinRotation g z d ∈ space D n := by
  induction hd using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨e,he,eqn⟩ := hv
    exact Submodule.subset_span ⟨e,he,(reference_commutes g z v).trans (by rw [eqn,map_smul])⟩
  | zero => rw [map_zero]; exact (space D n).zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact (space D n).add_mem hx hy
  | smul t x _ hx => rw [map_smul]; exact (space D n).smul_mem t hx

theorem spinRotation_spatial (z : ℂ) (n : ℕ) {d : Domain g} (hd : d ∈ C n) :
    spinRotation g z d ∈ C n := by
  obtain ⟨w,sp,div⟩ := (mem_spatialSpace ..).mp hd
  exact (mem_spatialSpace ..).mpr ⟨spinRotation_window g z n w,(scalar_spinRotation g z d).trans sp,
    by rw [reference_commutes,scalar_spinRotation,div]⟩

def trialRotation (n : ℕ) (z : ℂ) : C n →ₗ[ℝ] C n :=
  ((spinRotation g z).comp (C n).subtype).codRestrict (C n) (fun d => spinRotation_spatial g z n d.property)

theorem trialRotation_mul (n : ℕ) (z w : ℂ) (d : C n) :
    trialRotation g n z (trialRotation g n w d) = trialRotation g n (z*w) d :=
  Subtype.ext (spinRotation_mul g z w d.val)

theorem trialRotation_one (n : ℕ) (d : C n) : trialRotation g n 1 d = d := Subtype.ext (spinRotation_one g d.val)

theorem spinRotation_inner (z : ℂ) (hz : z*star z = 1) (v w : Domain g) :
    ⟪spinRotation g z v,spinRotation g z w⟫ = ⟪v,w⟫ := by
  rw [inner_eq,inner_eq]
  apply integral_congr_ae (.of_forall fun x => ?_)
  change fiberPair (field g (spinRotation g z v) x) (field g (spinRotation g z w) x) = _
  simp only [spinRotation_field,fiberPair_apply,variationPair,realPair_unit_phase hz]

/-- For unit parameters the actual rotation of the spinor is an isometry of the
finite physical Hilbert space. The inverse is the conjugate rotation. -/
def trialCircle (n : ℕ) (z : ℂ) (hz : z*star z = 1) : C n ≃ₗᵢ[ℝ] C n where
  toLinearEquiv := {
    toLinearMap := trialRotation g n z
    invFun := trialRotation g n (star z)
    left_inv := fun d => by
      change trialRotation g n (star z) (trialRotation g n z d) = d
      rw [trialRotation_mul,mul_comm,hz,trialRotation_one]
    right_inv := fun d => by
      change trialRotation g n z (trialRotation g n (star z) d) = d
      rw [trialRotation_mul,hz,trialRotation_one] }
  norm_map' := fun d => by
    have h := spinRotation_inner g z hz d.val d.val
    simp only [real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
