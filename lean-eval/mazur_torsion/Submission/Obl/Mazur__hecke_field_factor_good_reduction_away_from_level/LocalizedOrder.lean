-- Adapted from o093/x0210 and x0211 at 76d217c.
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.MarkedModularOrders
import Submission.Obl.Mazur__normalized_finite_j_open_smooth.ChartField
namespace Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.LocalizedOrder
open Polynomial
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.MarkedModularOrders
open Submission.Lib.ModularCuspChart
open scoped TensorProduct nonZeroDivisors
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (R : Type*) [CommRing R] [Algebra R ℚ] {L : Type*} [Field L] [CharZero L] (t : L)
def coefficients : R →+* L := (Rat.castHom L).comp (algebraMap R ℚ)
abbrev line := eval₂RingHom (coefficients R) t
abbrev ord := letI := (line R t).toAlgebra; integralClosure R[X] L
abbrev structureRingHom : R →+* ord R t :=
  letI := (line R t).toAlgebra
  (algebraMap R[X] (ord R t)).comp C
abbrev closed (k : Type*) [CommRing k] [Algebra R k] :=
  letI := (structureRingHom R t).toAlgebra
  k ⊗[R] ord R t
variable [IsDomain R] [IsFractionRing R ℚ]
/-- Two coefficient maps from a subring of the rationals coincide, including when the
subring is given abstractly by its rational fraction field. -/
theorem hom_ext {B : Type*} [CommRing B] (a b : R →+* B) : a = b := by
  let f := algebraMap R ℚ
  let e : R ≃+* f.range := RingEquiv.ofLeftInverse (IsFractionRing.injective R ℚ).hasLeftInverse.choose_spec
  have he := Mazur__prime_chart_smooth_at_cusps.ratSubring_hom_ext (a.comp e.symm.toRingHom) (b.comp e.symm.toRingHom)
  ext x
  have h := RingHom.congr_fun he (e x)
  change a (e.symm (e x)) = b (e.symm (e x)) at h
  rwa [e.symm_apply_apply] at h
/-- Construct the j-linear embedding from a marked embedding into a common field. -/
theorem field_map (K F : Type*) [Field K] [Field F] [Algebra R[X] K] [IsFractionRing R[X] K]
    [Algebra K F] (φ : L →+* F) (hx : φ t = algebraMap K F (algebraMap R[X] K X)) :
    letI := (line R t).toAlgebra
    ∃ (_ : Algebra K L), IsScalarTower R[X] K L ∧ Nonempty (L →ₐ[K] F) := by
  let := (line R t).toAlgebra
  let g := (algebraMap K F).comp (algebraMap R[X] K)
  have he : φ.comp (algebraMap R[X] L) = g := by
    apply Polynomial.ringHom_ext' (hom_ext R _ _)
    change φ (eval₂ _ _ X) = _
    rwa [eval₂_X]
  have hi : Function.Injective (algebraMap R[X] L) := by
    apply Function.Injective.of_comp (f := φ)
    change Function.Injective (φ.comp (algebraMap R[X] L))
    rw [he]
    exact (algebraMap K F).injective.comp (IsFractionRing.injective R[X] K)
  let := (IsFractionRing.lift (K := K) hi).toAlgebra
  have : IsScalarTower R[X] K L := .of_algebraMap_eq fun x ↦ (IsFractionRing.lift_algebraMap hi x).symm
  have hφ : φ.comp (algebraMap K L) = algebraMap K F := by
    apply IsLocalization.ringHom_ext R[X]⁰
    rw [RingHom.comp_assoc,← IsScalarTower.algebraMap_eq]
    exact he
  exact ⟨inferInstance,inferInstance,⟨{φ with commutes' := RingHom.congr_fun hφ}⟩⟩
end
end Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.LocalizedOrder
