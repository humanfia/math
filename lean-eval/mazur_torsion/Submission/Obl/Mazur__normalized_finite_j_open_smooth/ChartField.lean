import Submission.Obl.Mazur__normalized_finite_j_open_smooth.IntegralAlgebra
import Submission.Obl.Mazur__prime_chart_smooth_at_cusps.CuspSmooth
namespace Submission.Obl.Mazur__normalized_finite_j_open_smooth
open IsLocalRing Polynomial
open scoped nonZeroDivisors TensorProduct
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartNormalization Submission.Lib.PrimeChartCusps
open Submission.Obl.Mazur__prime_chart_smooth_at_cusps
noncomputable section
scoped instance jBaseAlgebra (p : ℕ) : Algebra BaseRing (jIntegralAlgebra p) :=
  (jStructure p).toAlgebra
scoped instance jBaseTower (p : ℕ) : IsScalarTower BaseRing BaseRing[X] (jIntegralAlgebra p) :=
  .of_algebraMap_eq' rfl
/-- The residue field of the valuation ring at five is perfect. All of its
endomorphisms agree on the image of the rational coefficient ring. -/
theorem perfect_base_residue : PerfectField (ResidueField BaseRing) := by
  let k := ResidueField BaseRing
  obtain ⟨p, hp⟩ := ExpChar.exists k
  have : PerfectRing k p := PerfectRing.ofSurjective k p fun x ↦ by
    obtain ⟨r, rfl⟩ := residue_surjective x
    exact ⟨residue BaseRing r, RingHom.congr_fun (ratSubring_hom_ext
      ((frobenius k p).comp (residue BaseRing)) (residue BaseRing)) r⟩
  exact PerfectRing.toPerfectField k p
/-- A field embedding which takes the q-expansion j to the specified rational
function respects the entire fraction field of the finite j-line. -/
theorem exists_j_field_algebra (p : ℕ) (K F : Type*) [Field K] [Field F]
    [Algebra BaseRing[X] K] [IsFractionRing BaseRing[X] K] [Algebra K F]
    (φ : functionField p →+* F) (hφ : φ (sourceParameter p)⁻¹ =
      algebraMap K F (algebraMap BaseRing[X] K X)) :
    ∃ (_ : Algebra K (functionField p)), IsScalarTower BaseRing[X] K (functionField p) ∧
      Nonempty (functionField p →ₐ[K] F) := by
  let P := BaseRing[X]
  let L := functionField p
  let b := (algebraMap K F).comp (algebraMap P K)
  have hb : φ.comp (algebraMap P L) = b := by
    apply Polynomial.ringHom_ext
    · intro r
      have hc := RingHom.congr_fun (ratSubring_hom_ext (φ.comp (fieldConstants p)) (b.comp C)) r
      change φ (eval₂ (fieldConstants p) _ (C r)) = _
      rw [eval₂_C]
      exact hc
    · change φ (eval₂ (fieldConstants p) _ X) = _
      rwa [eval₂_X]
  have hinj : Function.Injective (algebraMap P L) := by
    apply Function.Injective.of_comp (f := φ)
    change Function.Injective (φ.comp (algebraMap P L))
    rw [hb]
    exact (algebraMap K F).injective.comp (IsFractionRing.injective P K)
  let := (IsFractionRing.lift (K := K) hinj).toAlgebra
  have : IsScalarTower P K L := .of_algebraMap_eq fun x ↦ (IsFractionRing.lift_algebraMap hinj x).symm
  have he : φ.comp (algebraMap K L) = algebraMap K F := by
    apply IsLocalization.ringHom_ext P⁰
    rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
    exact hb
  exact ⟨inferInstance, inferInstance, ⟨{ φ with commutes' := RingHom.congr_fun he }⟩⟩
end
end Submission.Obl.Mazur__normalized_finite_j_open_smooth
