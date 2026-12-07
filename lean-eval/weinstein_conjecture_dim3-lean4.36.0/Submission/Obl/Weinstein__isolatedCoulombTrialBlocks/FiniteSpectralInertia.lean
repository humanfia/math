-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, FiniteSpectralInertia.lean.
-- Adapted from this LOT tree, o060/x0156 at 5f01301, FiniteSpectralInertia.lean.
-- Adapted from this LOT tree, o058/x0147 at fa0fbc4, FiniteSpectralInertia.lean.
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.GaugeInertia
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.IndexTransport

/-! Signature and spectral-band conventions for finite real Hessians. -/

noncomputable section
namespace Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.GaugeInertia

open Module Set
open Submission.Obl.Weinstein__hessianSpectralWindows.DiscreteSpectral
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {A : V →ₗ[ℝ] V} (ha : A.IsSymmetric)

local notation "B" => ha.eigenvectorBasis rfl
local notation "μ" => ha.eigenvalues rfl

private def eigenCoordinates : V ≃ₗ[ℝ] (Fin (finrank ℝ V) → ℝ) :=
  ((B).repr.toLinearEquiv).trans (WithLp.linearEquiv 2 ℝ _)

private theorem coord_eq (v : V) (i : Fin (finrank ℝ V)) :
    eigenCoordinates ha v i = (B).repr v i := rfl

/-- Orthogonal diagonalization identifies an actual spectral band, including
every vector in a repeated eigenspace, with its coordinate subspace. -/
theorem band_rank (J : Set ℝ) :
    finrank ℝ (band A J) = {i | μ i ∈ J}.ncard := by
  let F := eigenCoordinates ha
  have eqn : (band A J).map F.toLinearMap = Pi.spanSubset ℝ {i | μ i ∈ J} := by
    apply le_antisymm
    · apply Submodule.map_le_iff_le_comap.mpr
      apply Submodule.span_le.mpr
      rintro v ⟨c,hc,ev⟩
      apply Pi.mem_spanSubset_iff.mpr
      intro i hi
      have diff : μ i ≠ c := fun eq => hi (show μ i ∈ J by rw [eq]; exact hc)
      have prod : μ i * F v i = c * F v i := by
        calc
          _ = F (A v) i := (ha.eigenvectorBasis_apply_self_apply rfl v i).symm
          _ = _ := by rw [ev,map_smul]; rfl
      exact (mul_eq_zero.mp ((sub_mul ..).trans (sub_eq_zero.mpr prod))).resolve_left (sub_ne_zero.mpr diff)
    · intro x hx
      let v := F.symm x
      refine ⟨v,?_,F.apply_symm_apply x⟩
      rw [← (B).sum_repr v]
      apply Submodule.sum_mem
      intro i _
      by_cases hi : μ i ∈ J
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ i,hi,ha.apply_eigenvectorBasis rfl i⟩)
      · have zero : (B).repr v i = 0 := (congrFun (F.apply_symm_apply x) i).trans
          (Pi.mem_spanSubset_iff.mp hx i hi)
        rw [zero,zero_smul]
        exact Submodule.zero_mem _
  calc
    _ = finrank ℝ ((band A J).map F.toLinearMap) :=
      (Submodule.equivMapOfInjective F.toLinearMap F.injective _).finrank_eq
    _ = _ := by rw [eqn,Pi.dim_spanSubset]

include ha

/-- The negative signature of the physical quadratic form is exactly the
strict negative spectral count used in the Galerkin grading. -/
theorem signature_eq_band : sigNeg (energy A) = finrank ℝ (band A (Iio 0)) := by
  have diag : (energy A).Equivalent (QuadraticMap.weightedSumSquares ℝ μ) := by
    refine ⟨{toLinearEquiv := eigenCoordinates ha, map_app' := ?_}⟩
    intro v
    change QuadraticMap.weightedSumSquares ℝ μ (eigenCoordinates ha v) = ⟪A v,v⟫
    rw [QuadraticMap.weightedSumSquares_apply,← (B).sum_inner_mul_inner (A v) v]
    apply Finset.sum_congr rfl
    intro i _
    rw [coord_eq,real_inner_comm (B i) (A v),← (B).repr_apply_apply,ha.eigenvectorBasis_apply_self_apply,
      ← (B).repr_apply_apply]
    change μ i * (_ * _) = (μ i * _) * _
    ring
  exact (QuadraticForm.sigNeg_of_equiv_weightedSumSquares diag).trans (band_rank ha (Iio 0)).symm

theorem signature_eq_below : (sigNeg (energy A) : ℤ) = MorseIndex.below A 0 :=
  congrArg (fun k : ℕ => (k : ℤ)) (signature_eq_band ha)

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.GaugeInertia
