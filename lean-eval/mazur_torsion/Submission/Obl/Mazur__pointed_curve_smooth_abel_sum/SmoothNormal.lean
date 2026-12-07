import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Localization.LocalizationLocalization
namespace Submission.Obl.Mazur__pointed_curve_smooth_abel_sum
open scoped nonZeroDivisors TensorProduct
open Algebra TensorProduct
/-- The generic fiber of an étale domain over a normal domain is its fraction
field. Normality then follows from smooth base change of integral closure. -/
theorem integrallyClosed_of_etale (R S : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [Algebra R S] [Etale R S] : IsIntegrallyClosed S := by
  let F := FractionRing R
  let T := S ⊗[R] F
  let M := Algebra.algebraMapSubmonoid S R⁰
  have hi : Function.Injective (algebraMap R S) := FaithfulSMul.algebraMap_injective R S
  have hM : M ≤ S⁰ := map_le_nonZeroDivisors_of_injective _ hi le_rfl
  have : IsLocalization M T := IsLocalization.tensor F R⁰
  have : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors T hM
  let : Algebra F T := Algebra.TensorProduct.rightAlgebra
  have : Module.Finite F (F ⊗[R] S) := Module.Finite.of_quasiFinite
  have : Module.Finite F T := Module.Finite.of_surjective
    (Algebra.TensorProduct.commRight R F S).toLinearMap (AlgEquiv.surjective _)
  have hT : IsField T := isField_of_isIntegral_of_isField' (R := F) (Field.toIsField F)
  have hinj := IsLocalization.injective T hM
  have : IsFractionRing S T := by
    refine ⟨⟨?_, ?_, ?_⟩⟩
    · intro s
      exact (let _ := hT.toField; IsUnit.mk0 _ (map_ne_zero_of_mem_nonZeroDivisors _ hinj s.2))
    · intro z
      obtain ⟨⟨x, d⟩, h⟩ := IsLocalization.surj M z
      exact ⟨⟨x, ⟨d.1, hM d.2⟩⟩, h⟩
    · intro a b hab
      exact ⟨1, by simp [hinj hab]⟩
  apply (isIntegrallyClosed_iff T).mpr
  intro x hx
  obtain ⟨z, hz⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth
    (R := R) (S := S) (B := F)).surjective ⟨x, hx⟩
  have he : ((TensorProduct.toIntegralClosure R S F) z).1 = x := congrArg Subtype.val hz
  rw [← he]
  change ((TensorProduct.toIntegralClosure R S F) z).1 ∈ (algebraMap S T).range
  clear hz he hx x
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simpa only [map_add, Subalgebra.coe_add] using Subring.add_mem _ ha hb
  | tmul a b =>
    obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff F).mp ‹IsIntegrallyClosed R› b.2
    refine ⟨a * algebraMap R S r, ?_⟩
    change (a * algebraMap R S r) ⊗ₜ[R] 1 = a ⊗ₜ[R] b.1
    rw [← hr, Algebra.algebraMap_eq_smul_one (A := F), ← smul_tmul, Algebra.smul_def, mul_comm]
/-- A smooth domain of finite type over a field is integrally closed. -/
theorem integrallyClosed_of_smooth (k S : Type*) [Field k] [CommRing S] [IsDomain S]
    [Algebra k S] [Smooth k S] : IsIntegrallyClosed S := by
  apply IsIntegrallyClosed.of_localization_maximal
  intro P _ hP
  obtain ⟨f, hf, d, _, _, _⟩ := IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := P)
  let B := Localization.Away f
  let C := Localization.AtPrime P
  have hle : Submonoid.powers f ≤ P.primeCompl := Submonoid.powers_le.mpr hf
  let := IsLocalization.localizationAlgebraOfSubmonoidLe B C _ _ hle
  have := IsLocalization.localization_isScalarTower_of_submonoid_le B C _ _ hle
  have : IsLocalization (Algebra.algebraMapSubmonoid B P.primeCompl) C :=
    IsLocalization.isLocalization_of_submonoid_le B C _ _ hle
  have hnon := hle.trans P.primeCompl_le_nonZeroDivisors
  have : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B hnon
  have := integrallyClosed_of_etale (MvPolynomial (Fin d) k) B
  apply isIntegrallyClosed_of_isLocalization C (Algebra.algebraMapSubmonoid B P.primeCompl)
  exact map_le_nonZeroDivisors_of_injective _ (IsLocalization.injective B hnon)
    P.primeCompl_le_nonZeroDivisors
end Submission.Obl.Mazur__pointed_curve_smooth_abel_sum
