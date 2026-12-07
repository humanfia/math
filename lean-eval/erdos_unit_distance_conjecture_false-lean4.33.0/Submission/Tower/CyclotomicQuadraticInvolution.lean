import Submission.Tower.CyclotomicBaseChange
import Submission.Tower.Cohomology.ZModFieldUnitBridge

/-!
# The quadratic involution on the cyclotomic tensor base change

For a cubic base field, adjoining the third roots of unity has degree two.
This module constructs the automorphism that inverts the chosen primitive
cube root, extends it over a finite tensor base change while fixing the
original field factor, and proves that it commutes with the base-changed
Galois action.  Unit-level versions provide the exact hypotheses used by the
quadratic anti-invariant Kummer adjustment.
-/

namespace Submission.Tower

open Polynomial
open NumberField
open scoped TensorProduct Classical

set_option linter.style.haveILetI false

noncomputable def cyclotomicThreeConjugation
    (F : Type) [Field F] [CharZero F] [NumberField F]
    (hcubic : Module.finrank ℚ F = 3) :
    CyclotomicField 3 F ≃ₐ[F] CyclotomicField 3 F := by
  let K := CyclotomicField 3 F
  let zeta : K := IsCyclotomicExtension.zeta 3 F K
  have hzeta : IsPrimitiveRoot zeta 3 :=
    IsCyclotomicExtension.zeta_spec 3 F K
  exact IsCyclotomicExtension.fromZetaAut hzeta.inv
    (cyclotomicThree_irreducible_of_cubic F hcubic)

theorem cyclotomicThreeConjugation_zeta
    (F : Type) [Field F] [CharZero F] [NumberField F]
    (hcubic : Module.finrank ℚ F = 3) :
    cyclotomicThreeConjugation F hcubic
        (IsCyclotomicExtension.zeta 3 F (CyclotomicField 3 F)) =
      (IsCyclotomicExtension.zeta 3 F (CyclotomicField 3 F))⁻¹ := by
  let K := CyclotomicField 3 F
  let zeta : K := IsCyclotomicExtension.zeta 3 F K
  have hzeta : IsPrimitiveRoot zeta 3 :=
    IsCyclotomicExtension.zeta_spec 3 F K
  exact IsCyclotomicExtension.fromZetaAut_spec hzeta.inv
    (cyclotomicThree_irreducible_of_cubic F hcubic)

theorem cyclotomicThreeConjugation_involutive
    (F : Type) [Field F] [CharZero F] [NumberField F]
    (hcubic : Module.finrank ℚ F = 3) (x : CyclotomicField 3 F) :
    cyclotomicThreeConjugation F hcubic
        (cyclotomicThreeConjugation F hcubic x) = x := by
  let K := CyclotomicField 3 F
  let zeta : K := IsCyclotomicExtension.zeta 3 F K
  have hzeta : IsPrimitiveRoot zeta 3 :=
    IsCyclotomicExtension.zeta_spec 3 F K
  suffices (cyclotomicThreeConjugation F hcubic).trans
      (cyclotomicThreeConjugation F hcubic) = AlgEquiv.refl by
    exact DFunLike.congr_fun this x
  apply AlgEquiv.coe_toAlgHom_injective
  apply (hzeta.powerBasis F).algHom_ext
  simp only [AlgEquiv.coe_toAlgHom, IsPrimitiveRoot.powerBasis_gen,
    AlgEquiv.trans_apply]
  change cyclotomicThreeConjugation F hcubic
      (cyclotomicThreeConjugation F hcubic zeta) = zeta
  calc
    cyclotomicThreeConjugation F hcubic
        (cyclotomicThreeConjugation F hcubic zeta) =
        cyclotomicThreeConjugation F hcubic (zeta⁻¹) :=
      congrArg (cyclotomicThreeConjugation F hcubic)
        (cyclotomicThreeConjugation_zeta F hcubic)
    _ = (cyclotomicThreeConjugation F hcubic zeta)⁻¹ :=
      map_inv₀ (cyclotomicThreeConjugation F hcubic) zeta
    _ = (zeta⁻¹)⁻¹ :=
      congrArg Inv.inv (cyclotomicThreeConjugation_zeta F hcubic)
    _ = zeta := inv_inv zeta

noncomputable def cyclotomicThreeTensorConjugation
    (F L : Type)
    [Field F] [CharZero F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (hcubic : Module.finrank ℚ F = 3)
    (hP : IsPGroup 3 (L ≃ₐ[F] L)) :
    letI : Field ((CyclotomicField 3 F) ⊗[F] L) :=
      (cyclotomicThree_tensor_isField_of_cubic_pGroup F L hcubic hP).toField
    ((CyclotomicField 3 F) ⊗[F] L) ≃ₐ[F]
      ((CyclotomicField 3 F) ⊗[F] L) := by
  letI : Field ((CyclotomicField 3 F) ⊗[F] L) :=
    (cyclotomicThree_tensor_isField_of_cubic_pGroup F L hcubic hP).toField
  exact Algebra.TensorProduct.congr
    (cyclotomicThreeConjugation F hcubic) (AlgEquiv.refl : L ≃ₐ[F] L)

theorem cyclotomicThreeTensorConjugation_tmul
    (F L : Type)
    [Field F] [CharZero F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (hcubic : Module.finrank ℚ F = 3)
    (hP : IsPGroup 3 (L ≃ₐ[F] L))
    (x : CyclotomicField 3 F) (y : L) :
    letI : Field ((CyclotomicField 3 F) ⊗[F] L) :=
      (cyclotomicThree_tensor_isField_of_cubic_pGroup F L hcubic hP).toField
    cyclotomicThreeTensorConjugation F L hcubic hP (x ⊗ₜ[F] y) =
      cyclotomicThreeConjugation F hcubic x ⊗ₜ[F] y := by
  rfl

theorem cyclotomicThreeTensorConjugation_involutive
    (F L : Type)
    [Field F] [CharZero F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (hcubic : Module.finrank ℚ F = 3)
    (hP : IsPGroup 3 (L ≃ₐ[F] L))
    (x : (CyclotomicField 3 F) ⊗[F] L) :
    letI : Field ((CyclotomicField 3 F) ⊗[F] L) :=
      (cyclotomicThree_tensor_isField_of_cubic_pGroup F L hcubic hP).toField
    cyclotomicThreeTensorConjugation F L hcubic hP
        (cyclotomicThreeTensorConjugation F L hcubic hP x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
      rw [cyclotomicThreeTensorConjugation_tmul,
        cyclotomicThreeTensorConjugation_tmul,
        cyclotomicThreeConjugation_involutive]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem cyclotomicThreeTensorConjugation_commutes_baseChange
    (F L : Type)
    [Field F] [CharZero F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (hcubic : Module.finrank ℚ F = 3)
    (hP : IsPGroup 3 (L ≃ₐ[F] L))
    (g : L ≃ₐ[F] L) (x : (CyclotomicField 3 F) ⊗[F] L) :
    letI : Field ((CyclotomicField 3 F) ⊗[F] L) :=
      (cyclotomicThree_tensor_isField_of_cubic_pGroup F L hcubic hP).toField
    cyclotomicThreeTensorConjugation F L hcubic hP
        (tensorBaseChangeAut F (CyclotomicField 3 F) L g x) =
      tensorBaseChangeAut F (CyclotomicField 3 F) L g
        (cyclotomicThreeTensorConjugation F L hcubic hP x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Cyclotomic conjugation commutes with every automorphism of the
base-changed Galois extension. -/
theorem cyclotomicThreeTensorConjugation_commutes_galois
    (F L : Type)
    [Field F] [CharZero F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (hcubic : Module.finrank ℚ F = 3)
    (hP : IsPGroup 3 (L ≃ₐ[F] L)) :
    letI : Field ((CyclotomicField 3 F) ⊗[F] L) :=
      (cyclotomicThree_tensor_isField_of_cubic_pGroup F L hcubic hP).toField
    let K := CyclotomicField 3 F
    let E := K ⊗[F] L
    letI : IsGalois K E :=
      (cyclotomicThree_tensor_isGalois_pGroup F L hcubic hP).1
    ∀ (g : Gal(E/K)) (x : E),
      cyclotomicThreeTensorConjugation F L hcubic hP (g x) =
        g (cyclotomicThreeTensorConjugation F L hcubic hP x) := by
  dsimp only
  intro g x
  obtain ⟨sigma, hsigma⟩ :=
    cyclotomicThree_tensorBaseChangeAut_bijective F L hcubic hP |>.2 g
  subst g
  exact cyclotomicThreeTensorConjugation_commutes_baseChange
    F L hcubic hP sigma x

/-- Cyclotomic conjugation inverts the primitive cube root embedded in the
tensor base change. -/
theorem cyclotomicThreeTensorConjugation_mappedZeta
    (F L : Type)
    [Field F] [CharZero F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (hcubic : Module.finrank ℚ F = 3)
    (hP : IsPGroup 3 (L ≃ₐ[F] L)) :
    letI : Field ((CyclotomicField 3 F) ⊗[F] L) :=
      (cyclotomicThree_tensor_isField_of_cubic_pGroup F L hcubic hP).toField
    let K := CyclotomicField 3 F
    let E := K ⊗[F] L
    let zeta : K := IsCyclotomicExtension.zeta 3 F K
    cyclotomicThreeTensorConjugation F L hcubic hP
        (algebraMap K E zeta) =
      (algebraMap K E zeta)⁻¹ := by
  dsimp only
  letI : Field ((CyclotomicField 3 F) ⊗[F] L) :=
    (cyclotomicThree_tensor_isField_of_cubic_pGroup F L hcubic hP).toField
  change cyclotomicThreeTensorConjugation F L hcubic hP
      (IsCyclotomicExtension.zeta 3 F (CyclotomicField 3 F) ⊗ₜ[F] (1 : L)) = _
  rw [cyclotomicThreeTensorConjugation_tmul,
    cyclotomicThreeConjugation_zeta]
  change (IsCyclotomicExtension.zeta 3 F (CyclotomicField 3 F))⁻¹
      ⊗ₜ[F] (1 : L) =
    (IsCyclotomicExtension.zeta 3 F (CyclotomicField 3 F) ⊗ₜ[F] (1 : L))⁻¹
  simpa only [Algebra.TensorProduct.includeLeft_apply] using
    (map_inv₀
      (Algebra.TensorProduct.includeLeft :
        CyclotomicField 3 F →ₐ[F] (CyclotomicField 3 F) ⊗[F] L)
      (IsCyclotomicExtension.zeta 3 F (CyclotomicField 3 F)))

noncomputable def cyclotomicThreeTensorUnitConjugation
    (F L : Type)
    [Field F] [CharZero F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (hcubic : Module.finrank ℚ F = 3)
    (hP : IsPGroup 3 (L ≃ₐ[F] L)) :
    letI : Field ((CyclotomicField 3 F) ⊗[F] L) :=
      (cyclotomicThree_tensor_isField_of_cubic_pGroup F L hcubic hP).toField
    ((CyclotomicField 3 F) ⊗[F] L)ˣ ≃*
      ((CyclotomicField 3 F) ⊗[F] L)ˣ := by
  letI : Field ((CyclotomicField 3 F) ⊗[F] L) :=
    (cyclotomicThree_tensor_isField_of_cubic_pGroup F L hcubic hP).toField
  exact Units.mapEquiv
    (cyclotomicThreeTensorConjugation F L hcubic hP).toMulEquiv

theorem cyclotomicThreeTensorUnitConjugation_involutive
    (F L : Type)
    [Field F] [CharZero F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (hcubic : Module.finrank ℚ F = 3)
    (hP : IsPGroup 3 (L ≃ₐ[F] L))
    (x : ((CyclotomicField 3 F) ⊗[F] L)ˣ) :
    letI : Field ((CyclotomicField 3 F) ⊗[F] L) :=
      (cyclotomicThree_tensor_isField_of_cubic_pGroup F L hcubic hP).toField
    cyclotomicThreeTensorUnitConjugation F L hcubic hP
        (cyclotomicThreeTensorUnitConjugation F L hcubic hP x) = x := by
  apply Units.ext
  exact cyclotomicThreeTensorConjugation_involutive F L hcubic hP x

theorem cyclotomicThreeTensorUnitConjugation_commutes_galois
    (F L : Type)
    [Field F] [CharZero F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (hcubic : Module.finrank ℚ F = 3)
    (hP : IsPGroup 3 (L ≃ₐ[F] L)) :
    letI : Field ((CyclotomicField 3 F) ⊗[F] L) :=
      (cyclotomicThree_tensor_isField_of_cubic_pGroup F L hcubic hP).toField
    let K := CyclotomicField 3 F
    let E := K ⊗[F] L
    letI : IsGalois K E :=
      (cyclotomicThree_tensor_isGalois_pGroup F L hcubic hP).1
    letI : MulDistribMulAction Gal(E/K) Eˣ :=
      LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K E
    ∀ (g : Gal(E/K)) (x : Eˣ),
      cyclotomicThreeTensorUnitConjugation F L hcubic hP (g • x) =
        g • cyclotomicThreeTensorUnitConjugation F L hcubic hP x := by
  dsimp only
  intro g x
  obtain ⟨sigma, hsigma⟩ :=
    cyclotomicThree_tensorBaseChangeAut_bijective F L hcubic hP |>.2 g
  subst g
  apply Units.ext
  exact cyclotomicThreeTensorConjugation_commutes_baseChange
    F L hcubic hP sigma x

theorem cyclotomicThreeTensorUnitConjugation_mappedPrimitiveRoot
    (F L : Type)
    [Field F] [CharZero F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (hcubic : Module.finrank ℚ F = 3)
    (hP : IsPGroup 3 (L ≃ₐ[F] L)) :
    letI : Field ((CyclotomicField 3 F) ⊗[F] L) :=
      (cyclotomicThree_tensor_isField_of_cubic_pGroup F L hcubic hP).toField
    let K := CyclotomicField 3 F
    let E := K ⊗[F] L
    let zeta : K := IsCyclotomicExtension.zeta 3 F K
    let hzeta : IsPrimitiveRoot zeta 3 :=
      IsCyclotomicExtension.zeta_spec 3 F K
    cyclotomicThreeTensorUnitConjugation F L hcubic hP
        (Cohomology.mappedPrimitiveRootUnit K E 3 zeta hzeta) =
      (Cohomology.mappedPrimitiveRootUnit K E 3 zeta hzeta)⁻¹ := by
  letI : Field ((CyclotomicField 3 F) ⊗[F] L) :=
    (cyclotomicThree_tensor_isField_of_cubic_pGroup F L hcubic hP).toField
  apply Units.ext
  rw [Units.val_inv_eq_inv_val]
  change cyclotomicThreeTensorConjugation F L hcubic hP
      (algebraMap (CyclotomicField 3 F)
        ((CyclotomicField 3 F) ⊗[F] L)
        (IsCyclotomicExtension.zeta 3 F (CyclotomicField 3 F))) = _
  change cyclotomicThreeTensorConjugation F L hcubic hP
      (IsCyclotomicExtension.zeta 3 F (CyclotomicField 3 F) ⊗ₜ[F] (1 : L)) = _
  rw [cyclotomicThreeTensorConjugation_tmul,
    cyclotomicThreeConjugation_zeta]
  change (IsCyclotomicExtension.zeta 3 F (CyclotomicField 3 F))⁻¹
      ⊗ₜ[F] (1 : L) =
    (IsCyclotomicExtension.zeta 3 F (CyclotomicField 3 F) ⊗ₜ[F] (1 : L))⁻¹
  simpa only [Algebra.TensorProduct.includeLeft_apply] using
    (map_inv₀
      (Algebra.TensorProduct.includeLeft :
        CyclotomicField 3 F →ₐ[F] (CyclotomicField 3 F) ⊗[F] L)
      (IsCyclotomicExtension.zeta 3 F (CyclotomicField 3 F)))

theorem cyclotomicThreeTensorUnitConjugation_zmodToFieldUnits
    (F L : Type)
    [Field F] [CharZero F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (hcubic : Module.finrank ℚ F = 3)
    (hP : IsPGroup 3 (L ≃ₐ[F] L))
    (c : ZMod 3) :
    letI : Field ((CyclotomicField 3 F) ⊗[F] L) :=
      (cyclotomicThree_tensor_isField_of_cubic_pGroup F L hcubic hP).toField
    let K := CyclotomicField 3 F
    let E := K ⊗[F] L
    let zeta : K := IsCyclotomicExtension.zeta 3 F K
    let hzeta : IsPrimitiveRoot zeta 3 :=
      IsCyclotomicExtension.zeta_spec 3 F K
    cyclotomicThreeTensorUnitConjugation F L hcubic hP
        (Cohomology.zmodToFieldUnits K E 3 zeta hzeta c) =
      (Cohomology.zmodToFieldUnits K E 3 zeta hzeta c)⁻¹ := by
  dsimp only
  rw [Cohomology.zmodToFieldUnits, AddChar.zmodChar_apply]
  rw [map_pow,
    cyclotomicThreeTensorUnitConjugation_mappedPrimitiveRoot]
  exact inv_pow _ _

end Submission.Tower
