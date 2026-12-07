-- Adapted from this LOT tree, o070/x0183 at fb27250, TrialSpectralModes.lean.
-- Adapted from this LOT tree, o060/x0157 at 84e8774, TrialSpectralModes.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombProjectionLimit
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpectralApproximation

/-! # Identifying the smooth trial bands with the graph and measured spectral windows -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open MorseIndex UniformSpace Set Filter
open scoped Topology RealInnerProductSpace GraphHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  (D : Reference V) (S : V →ₗ[ℝ] V) (F : Completion V ≃ₗᵢ[ℝ] Y)

local notation "b" => D.resolution

/-- The actual finite sum of the chosen resolution vectors contains every
smooth eigenvector of the frozen window, including repeated eigenvalues. -/
theorem band_generated (n : ℕ) :
    space D n = Submodule.span ℝ ((b).vector '' ↑(Galerkin.indices b n)) := by
  let P := Submodule.span ℝ ((b).vector '' ↑(Galerkin.indices b n))
  let : FiniteDimensional ℝ P := FiniteDimensional.span_of_finite ℝ ((Galerkin.indices b n).finite_toSet.image _)
  have sub : P ≤ space D n := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact (b).mem_band ((Galerkin.mem_indices b n i).mp hi)
  apply le_antisymm _ sub
  intro v hv
  let w := v-P.starProjection v
  have hw : w ∈ space D n := (space D n).sub_mem hv (sub (P.starProjection_apply_mem v))
  have zero (i : (b).Index) : ⟪(b).vector i,w⟫ = 0 := by
    by_cases hi : i ∈ Galerkin.indices b n
    · exact (real_inner_comm _ _).trans (P.starProjection_inner_eq_zero v _ (Submodule.subset_span ⟨i,hi,rfl⟩))
    · exact (b).band_coefficient D.symmetric hw (i := i) (fun he => hi ((Galerkin.mem_indices ..).mpr he))
  have parseval := ((b).parseval w).tsum_eq
  simp only [zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,tsum_zero] at parseval
  have h : w = 0 := norm_eq_zero.mp (eq_zero_of_pow_eq_zero parseval.symm)
  exact (sub_eq_zero.mp h).symm ▸ P.starProjection_apply_mem v

theorem trial_modes (n : ℕ) {v : V} (hv : v ∈ space D n) :
    GraphHilbert.testGraph D.op v ∈ Galerkin.modes b n := by
  rw [band_generated] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    exact Submodule.subset_span ⟨i,hi,rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using (Galerkin.modes b n).add_mem hx hy
  | smul k x _ hx => simpa only [map_smul] using (Galerkin.modes b n).smul_mem k hx

theorem trial_target (n : ℕ) : windowRange F (space D n) = Galerkin.target b F n := by
  let i₀ := F.toLinearIsometry.comp (Completion.toComplₗᵢ (𝕜 := ℝ))
  have mem {v : V} (hv : v ∈ space D n) : i₀ v ∈ Galerkin.target b F n := by
    rw [band_generated] at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,hi,rfl⟩ := hx
      exact Submodule.subset_span ⟨i,hi,congrArg F ((b).included i).symm⟩
    | zero => simp
    | add x y _ _ hx hy => simpa only [map_add] using (Galerkin.target b F n).add_mem hx hy
    | smul k x _ hx => simpa only [map_smul] using (Galerkin.target b F n).smul_mem k hx
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact mem v.property
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    have vi : (b).vector i ∈ space D n := (b).mem_band ((Galerkin.mem_indices ..).mp hi)
    exact ⟨⟨_,vi⟩,congrArg F ((b).included i)⟩

theorem extended_projection_target (n : ℕ) (y : Y) :
    extendedSpatialProjection D S F n y ∈ Galerkin.target b F n := by
  rw [←trial_target]
  exact (windowRange F (space D n)).starProjection_apply_mem _

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
