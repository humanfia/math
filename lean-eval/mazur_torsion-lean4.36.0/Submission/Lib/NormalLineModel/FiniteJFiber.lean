import Submission.Lib.NormalLineModel.NormalizationFiber
import Submission.Lib.NormalLineModel.FiniteNormalCurve
/-! Adapted from: here:o024 (eb3308a). -/
namespace Submission.Lib.NormalLineModel
open Algebra Polynomial IsLocalRing
open scoped Polynomial TensorProduct
noncomputable section
variable (R N : Type*) [CommRing R] [IsLocalRing R] [CommRing N] [Algebra R N]
    [Algebra R[X] N] [IsScalarTower R R[X] N]
private abbrev k := ResidueField R
private abbrev B := k R ⊗[R] N
private abbrev red : N →ₐ[R] B R N := Algebra.TensorProduct.includeRight
/-- Polynomial coordinate on the closed fiber, induced by the polynomial coordinate of the cover. -/
def fiberLineMap : (k R)[X] →ₐ[k R] B R N :=
  aeval (red R N (algebraMap R[X] N X))
private theorem fiberLineMap_reduce : (fiberLineMap R N).toRingHom.comp (mapRingHom (residue R)) =
    (red R N).toRingHom.comp (algebraMap R[X] N) := by
  apply Polynomial.ringHom_ext
  · intro a
    change aeval _ (map (residue R) (C a)) = red R N (algebraMap R[X] N (algebraMap R R[X] a))
    rw [Polynomial.map_C, aeval_C, ← IsScalarTower.algebraMap_apply, AlgHom.commutes]
    exact (IsScalarTower.algebraMap_apply R (k R) (B R N) a).symm
  · change aeval _ (map (residue R) X) = _
    rw [map_X, aeval_X]
    rfl
omit [Algebra R[X] N] [IsScalarTower R R[X] N] in
private theorem red_surjective : Function.Surjective (red R N) :=
  TensorProduct.mk_surjective _ _ _ residue_surjective
omit [Algebra R[X] N] [IsScalarTower R R[X] N] in
private theorem red_zero_iff {π : R} (hπ : maximalIdeal R = Ideal.span {π}) (x : N) :
    red R N x = 0 ↔ algebraMap R N π ∣ x := by
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor N (maximalIdeal R)
  change e (Ideal.Quotient.mk ((maximalIdeal R).map _) x) = 0 ↔ _
  rw [map_eq_zero_iff e e.injective, Ideal.Quotient.eq_zero_iff_mem, hπ, Ideal.map_span,
    Set.image_singleton, Ideal.mem_span_singleton]
local instance : Algebra (k R)[X] (B R N) := (fiberLineMap R N).toRingHom.toAlgebra
local instance : IsScalarTower (k R) (k R)[X] (B R N) :=
  IsScalarTower.of_algebraMap_eq fun z => ((fiberLineMap R N).commutes z).symm
/-- A module-finite polynomial algebra stays module-finite over the polynomial
ring of the residue field. -/
theorem fiberLine_finite [Module.Finite R[X] N] : Module.Finite (k R)[X] (B R N) := by
  apply RingHom.finite_algebraMap.mp
  apply RingHom.Finite.of_comp_finite (f := mapRingHom (residue R))
  change ((fiberLineMap R N).toRingHom.comp _).Finite
  rw [fiberLineMap_reduce]
  exact (RingHom.Finite.of_surjective _ (red_surjective R N)).comp (RingHom.finite_algebraMap.mpr inferInstance)
set_option linter.overlappingInstances false in
/-- For a finite normalization of the affine line over a DVR, the closed
fiber is flat over the affine line of the residue field. -/
theorem normalization_fiberLine_flat (K L : Type*) [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Field L] [Algebra R[X] K] [IsFractionRing R[X] K] [Algebra R[X] L] [Algebra K L]
    [IsScalarTower R[X] K L] [Algebra.IsAlgebraic K L] [Algebra N L] [IsScalarTower R[X] N L]
    [IsIntegralClosure N R[X] L] : Module.Flat (k R)[X] (B R N) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hpr : Prime (C π) := prime_C_iff.mpr hπ.prime
  have : Module.IsTorsionFree (k R)[X] (B R N) := by
    apply Module.isTorsionFree_iff_smul_eq_zero.mpr
    intro F a hz
    obtain ⟨f, rfl⟩ := Polynomial.map_surjective (residue R) residue_surjective F
    obtain ⟨x, rfl⟩ := red_surjective R N a
    by_cases hf : C π ∣ f
    · left
      obtain ⟨v, rfl⟩ := hf
      have hπ₀ : residue R π = 0 := (residue_eq_zero_iff _).mpr
        (hπ.maximalIdeal_eq ▸ Submodule.mem_span_singleton_self π)
      simp [hπ₀]
    right
    have H : fiberLineMap R N (f.map (residue R)) = red R N (algebraMap R[X] N f) :=
      RingHom.congr_fun (fiberLineMap_reduce R N) f
    rw [Algebra.smul_def] at hz
    change fiberLineMap R N (f.map (residue R)) * red R N x = 0 at hz
    rw [H, ← map_mul, red_zero_iff R N hπ.maximalIdeal_eq] at hz
    rw [red_zero_iff R N hπ.maximalIdeal_eq]
    have hC : algebraMap R N π = algebraMap R[X] N (C π) := IsScalarTower.algebraMap_apply R R[X] N π
    rw [hC] at hz ⊢
    exact prime_dvd_of_dvd_scalar_normalization R[X] K L N hpr hf x hz
  infer_instance
set_option linter.overlappingInstances false in
/-- For a finite normalization over a DVR with perfect residue field, reducedness
and integral closedness of the special fiber suffice to prove its smoothness. -/
theorem normalization_fiber_smooth (K L : Type*) [IsDomain R] [IsDiscreteValuationRing R]
    [PerfectField (k R)] [Field K] [Field L] [Algebra R[X] K] [IsFractionRing R[X] K]
    [Algebra R[X] L] [Algebra K L] [IsScalarTower R[X] K L] [Algebra.IsAlgebraic K L]
    [Algebra N L] [IsScalarTower R[X] N L] [IsIntegralClosure N R[X] L] [Module.Finite R[X] N]
    [IsReduced (B R N)] [IsIntegrallyClosed (B R N)] : Algebra.Smooth (k R) (B R N) := by
  have := fiberLine_finite R N
  have := normalization_fiberLine_flat R N K L
  exact smooth_of_finite_normal_curve (k R) (B R N)
end
end Submission.Lib.NormalLineModel
