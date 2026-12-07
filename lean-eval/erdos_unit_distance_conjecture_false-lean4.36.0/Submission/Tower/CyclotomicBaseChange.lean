import Submission.Tower.ShafarevichSpecialization
import Submission.Tower.Cohomology.UnramifiedPGroupFieldUnitH2
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.RingTheory.Unramified.Dedekind
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.Flat.Domain
import Mathlib.RingTheory.Localization.BaseChange

namespace Submission.Tower

open Polynomial
open NumberField
open scoped TensorProduct Classical

set_option linter.style.haveILetI false

theorem cyclotomicThree_irreducible_of_cubic
    (F : Type) [Field F] [CharZero F] [NumberField F]
    (hcubic : Module.finrank ℚ F = 3) :
    Irreducible (Polynomial.cyclotomic 3 F) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [Finset.mem_Icc]
    have hpoly : Polynomial.cyclotomic 3 F =
        (X ^ 2 + X + 1 : F[X]) := by
      norm_num
    rw [hpoly]
    have hdeg : (X ^ 2 + X + 1 : F[X]).natDegree = 2 := by
      compute_degree
      exact one_ne_zero
    omega
  · intro z hz
    apply no_primitive_cubeRoot_of_cubic F hcubic
    exact ⟨z, Polynomial.isRoot_cyclotomic_iff.mp hz⟩

theorem cyclotomicThree_finrank_of_cubic
    (F : Type) [Field F] [CharZero F] [NumberField F]
    (hcubic : Module.finrank ℚ F = 3) :
    Module.finrank F (CyclotomicField 3 F) = 2 := by
  rw [IsCyclotomicExtension.finrank (CyclotomicField 3 F)
    (cyclotomicThree_irreducible_of_cubic F hcubic)]
  decide

theorem cyclotomicThree_tensor_isField_of_cubic_pGroup
    (F L : Type)
    [Field F] [CharZero F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (hcubic : Module.finrank ℚ F = 3)
    (hP : IsPGroup 3 (L ≃ₐ[F] L)) :
    IsField ((CyclotomicField 3 F) ⊗[F] L) := by
  let K := CyclotomicField 3 F
  let Ω := AlgebraicClosure F
  let fK : K →ₐ[F] Ω := IsAlgClosed.lift
  let fL : L →ₐ[F] Ω := IsAlgClosed.lift
  have hK : Module.finrank F fK.fieldRange = 2 := by
    rw [← fK.equivFieldRange.toLinearEquiv.finrank_eq]
    exact cyclotomicThree_finrank_of_cubic F hcubic
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hP
  have hL : Module.finrank F fL.fieldRange = 3 ^ m := by
    rw [← fL.equivFieldRange.toLinearEquiv.finrank_eq]
    calc
      Module.finrank F L = Nat.card (L ≃ₐ[F] L) :=
        (IsGalois.card_aut_eq_finrank F L).symm
      _ = 3 ^ m := hm
  have hcoprime : (Module.finrank F fK.fieldRange).Coprime
      (Module.finrank F fL.fieldRange) := by
    rw [hK, hL]
    exact (by decide : Nat.Prime 3).coprime_pow_of_not_dvd (by decide)
  have hLD : fK.fieldRange.LinearDisjoint fL.fieldRange :=
    IntermediateField.LinearDisjoint.of_finrank_coprime hcoprime
  exact hLD.isField_of_isAlgebraic' (.inl inferInstance)

noncomputable def tensorBaseChangeAut
    (F K L : Type)
    [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L]
    [Field (K ⊗[F] L)] :
    (L ≃ₐ[F] L) →* ((K ⊗[F] L) ≃ₐ[K] (K ⊗[F] L)) where
  toFun σ := Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) σ
  map_one' := by
    exact Algebra.TensorProduct.congr_refl
  map_mul' σ τ := by
    apply AlgEquiv.coe_toAlgHom_injective
    exact Algebra.TensorProduct.map_id_comp σ.toAlgHom τ.toAlgHom

theorem tensorBaseChangeAut_injective
    (F K L : Type)
    [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L]
    [Field (K ⊗[F] L)] :
    Function.Injective (tensorBaseChangeAut F K L) := by
  intro σ τ hστ
  ext x
  have hx := DFunLike.congr_fun hστ (1 ⊗ₜ[F] x)
  apply Algebra.TensorProduct.includeRight_injective
    (RingHom.injective (algebraMap F K))
  simpa [tensorBaseChangeAut,
    Algebra.TensorProduct.includeRight_apply] using hx

theorem cyclotomicThree_tensor_isGalois_pGroup
    (F L : Type)
    [Field F] [CharZero F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (hcubic : Module.finrank ℚ F = 3)
    (hP : IsPGroup 3 (L ≃ₐ[F] L)) :
    letI : Field ((CyclotomicField 3 F) ⊗[F] L) :=
      (cyclotomicThree_tensor_isField_of_cubic_pGroup
        F L hcubic hP).toField
    IsGalois (CyclotomicField 3 F) ((CyclotomicField 3 F) ⊗[F] L) ∧
      IsPGroup 3
        (((CyclotomicField 3 F) ⊗[F] L) ≃ₐ[CyclotomicField 3 F]
          ((CyclotomicField 3 F) ⊗[F] L)) := by
  let K := CyclotomicField 3 F
  let E := K ⊗[F] L
  letI : Field E :=
    (cyclotomicThree_tensor_isField_of_cubic_pGroup
      F L hcubic hP).toField
  letI : NumberField E := NumberField.of_module_finite K E
  have hfinrank : Module.finrank K E = Module.finrank F L := by
    exact Module.finrank_baseChange
  have hinj : Function.Injective (tensorBaseChangeAut F K L) :=
    tensorBaseChangeAut_injective F K L
  have hcard_le : Nat.card (E ≃ₐ[K] E) ≤ Module.finrank K E := by
    calc
      Nat.card (E ≃ₐ[K] E) = Nat.card (E →ₐ[K] E) :=
        Nat.card_congr (Algebra.IsAlgebraic.algEquivEquivAlgHom K E)
      _ ≤ Module.finrank K E := card_algHom_le_finrank K E E
  have hcard_ge : Module.finrank K E ≤ Nat.card (E ≃ₐ[K] E) := by
    rw [hfinrank, ← IsGalois.card_aut_eq_finrank F L]
    exact Nat.card_le_card_of_injective _ hinj
  have hcard : Nat.card (E ≃ₐ[K] E) = Module.finrank K E :=
    Nat.le_antisymm hcard_le hcard_ge
  letI : IsGalois K E := IsGalois.of_card_aut_eq_finrank K E hcard
  refine ⟨inferInstance, ?_⟩
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hP
  apply IsPGroup.iff_card.mpr
  refine ⟨m, ?_⟩
  rw [IsGalois.card_aut_eq_finrank K E, hfinrank,
    ← IsGalois.card_aut_eq_finrank F L]
  exact hm

/-- Base change identifies the original finite Galois group with the Galois
group of the cyclotomic tensor extension. -/
theorem cyclotomicThree_tensorBaseChangeAut_bijective
    (F L : Type)
    [Field F] [CharZero F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (hcubic : Module.finrank ℚ F = 3)
    (hP : IsPGroup 3 (L ≃ₐ[F] L)) :
    letI : Field ((CyclotomicField 3 F) ⊗[F] L) :=
      (cyclotomicThree_tensor_isField_of_cubic_pGroup
        F L hcubic hP).toField
    Function.Bijective
      (tensorBaseChangeAut F (CyclotomicField 3 F) L) := by
  let K := CyclotomicField 3 F
  let E := K ⊗[F] L
  letI : Field E :=
    (cyclotomicThree_tensor_isField_of_cubic_pGroup
      F L hcubic hP).toField
  obtain ⟨hGalois, _⟩ :=
    cyclotomicThree_tensor_isGalois_pGroup F L hcubic hP
  letI : IsGalois K E := hGalois
  apply (tensorBaseChangeAut_injective F K L).bijective_of_nat_card_le
  rw [IsGalois.card_aut_eq_finrank K E,
    Module.finrank_baseChange,
    ← IsGalois.card_aut_eq_finrank F L]

/-- The multiplicative equivalence on Galois groups induced by cyclotomic
base change.  Its underlying map is definitionally `tensorBaseChangeAut`. -/
noncomputable def cyclotomicThree_tensorBaseChangeAutEquiv
    (F L : Type)
    [Field F] [CharZero F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (hcubic : Module.finrank ℚ F = 3)
    (hP : IsPGroup 3 (L ≃ₐ[F] L)) :
    letI : Field ((CyclotomicField 3 F) ⊗[F] L) :=
      (cyclotomicThree_tensor_isField_of_cubic_pGroup
        F L hcubic hP).toField
    (L ≃ₐ[F] L) ≃* (((CyclotomicField 3 F) ⊗[F] L)
      ≃ₐ[CyclotomicField 3 F] ((CyclotomicField 3 F) ⊗[F] L)) := by
  letI : Field ((CyclotomicField 3 F) ⊗[F] L) :=
    (cyclotomicThree_tensor_isField_of_cubic_pGroup
      F L hcubic hP).toField
  exact MulEquiv.ofBijective
    (tensorBaseChangeAut F (CyclotomicField 3 F) L)
    (cyclotomicThree_tensorBaseChangeAut_bijective F L hcubic hP)

theorem ringOfIntegers_formallyUnramified_of_everywhereUnramified
    (F L : Type)
    [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L]
    (hunram : IsEverywhereUnramified F L) :
    Algebra.FormallyUnramified (𝓞 F) (𝓞 L) := by
  rw [Algebra.formallyUnramified_iff_forall]
  intro q
  by_cases hq : q.1 = ⊥
  · simpa only [hq] using
      (Algebra.isUnramifiedAt_bot (R := 𝓞 F) (S := 𝓞 L))
  · rw [← Ideal.ramificationIdx_eq_one_iff]
    apply hunram.1 (q.1.under (𝓞 F)) q.1 inferInstance
      (q.1.under_ne_bot (𝓞 F) hq)
    exact ⟨inferInstance, inferInstance⟩

theorem ringOfIntegers_tensor_isDomain
    (F K L : Type)
    [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K]
    [Field L] [NumberField L] [Algebra F L]
    (hfield : IsField (K ⊗[F] L)) :
    IsDomain ((𝓞 K) ⊗[𝓞 F] (𝓞 L)) := by
  letI : Field (K ⊗[F] L) := hfield.toField
  let e : K ⊗[F] L ≃ₐ[F] K ⊗[𝓞 F] L :=
    IsLocalization.algebraTensorEquiv (nonZeroDivisors (𝓞 F)) F K L
  letI : IsDomain (K ⊗[𝓞 F] L) :=
    e.symm.toMulEquiv.isDomain (K ⊗[F] L)
  let fK : (𝓞 K) →ₐ[𝓞 F] K := IsScalarTower.toAlgHom (𝓞 F) (𝓞 K) K
  let fL : (𝓞 L) →ₐ[𝓞 F] L := IsScalarTower.toAlgHom (𝓞 F) (𝓞 L) L
  have hfK : Function.Injective fK :=
    FaithfulSMul.algebraMap_injective (𝓞 K) K
  have hfL : Function.Injective fL :=
    FaithfulSMul.algebraMap_injective (𝓞 L) L
  have hinjLinear : Function.Injective
      (TensorProduct.map fK.toLinearMap fL.toLinearMap) :=
    TensorProduct.map_injective_of_flat_flat_of_isDomain
      fK.toLinearMap fL.toLinearMap hfK hfL
  have hinj : Function.Injective (Algebra.TensorProduct.map fK fL) := by
    exact hinjLinear
  exact hinj.isDomain (Algebra.TensorProduct.map fK fL).toRingHom

noncomputable def ringOfIntegersTensorMap
    (F K L : Type)
    [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K]
    [Field L] [NumberField L] [Algebra F L]
    [Field (K ⊗[F] L)] :
    ((𝓞 K) ⊗[𝓞 F] (𝓞 L)) →ₐ[𝓞 F] (K ⊗[F] L) :=
  ((IsLocalization.algebraTensorEquiv
      (nonZeroDivisors (𝓞 F)) F K L).symm.restrictScalars (𝓞 F)).toAlgHom.comp
    (Algebra.TensorProduct.map
      (IsScalarTower.toAlgHom (𝓞 F) (𝓞 K) K)
      (IsScalarTower.toAlgHom (𝓞 F) (𝓞 L) L))

@[simp]
theorem ringOfIntegersTensorMap_tmul
    (F K L : Type)
    [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K]
    [Field L] [NumberField L] [Algebra F L]
    [Field (K ⊗[F] L)] (x : 𝓞 K) (y : 𝓞 L) :
    ringOfIntegersTensorMap F K L (x ⊗ₜ[𝓞 F] y) =
      algebraMap (𝓞 K) K x ⊗ₜ[F] algebraMap (𝓞 L) L y := by
  rfl

theorem ringOfIntegersTensorMap_injective
    (F K L : Type)
    [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K]
    [Field L] [NumberField L] [Algebra F L]
    (hfield : IsField (K ⊗[F] L)) :
    letI : Field (K ⊗[F] L) := hfield.toField
    Function.Injective (ringOfIntegersTensorMap F K L) := by
  letI : Field (K ⊗[F] L) := hfield.toField
  let e : K ⊗[F] L ≃ₐ[F] K ⊗[𝓞 F] L :=
    IsLocalization.algebraTensorEquiv (nonZeroDivisors (𝓞 F)) F K L
  let fK : (𝓞 K) →ₐ[𝓞 F] K := IsScalarTower.toAlgHom (𝓞 F) (𝓞 K) K
  let fL : (𝓞 L) →ₐ[𝓞 F] L := IsScalarTower.toAlgHom (𝓞 F) (𝓞 L) L
  have hfK : Function.Injective fK :=
    FaithfulSMul.algebraMap_injective (𝓞 K) K
  have hfL : Function.Injective fL :=
    FaithfulSMul.algebraMap_injective (𝓞 L) L
  have hmap : Function.Injective (Algebra.TensorProduct.map fK fL) := by
    exact TensorProduct.map_injective_of_flat_flat_of_isDomain
      fK.toLinearMap fL.toLinearMap hfK hfL
  exact e.symm.injective.comp hmap

theorem ringOfIntegersTensor_isFractionRing
    (F K L : Type)
    [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K]
    [Field L] [NumberField L] [Algebra F L]
    (hfield : IsField (K ⊗[F] L)) :
    letI : Field (K ⊗[F] L) := hfield.toField
    letI : Algebra ((𝓞 K) ⊗[𝓞 F] (𝓞 L)) (K ⊗[F] L) :=
      (ringOfIntegersTensorMap F K L).toRingHom.toAlgebra
    IsFractionRing ((𝓞 K) ⊗[𝓞 F] (𝓞 L)) (K ⊗[F] L) := by
  let E := K ⊗[F] L
  let T := (𝓞 K) ⊗[𝓞 F] (𝓞 L)
  letI : Field E := hfield.toField
  letI : IsDomain T := ringOfIntegers_tensor_isDomain F K L hfield
  let j : T →ₐ[𝓞 F] E := ringOfIntegersTensorMap F K L
  letI : Algebra T E := j.toRingHom.toAlgebra
  have hj : Function.Injective (algebraMap T E) :=
    ringOfIntegersTensorMap_injective F K L hfield
  letI : FaithfulSMul T E :=
    (faithfulSMul_iff_algebraMap_injective T E).mpr hj
  apply IsFractionRing.of_field
  intro z
  suffices ∃ x y : T, y ≠ 0 ∧
      z = algebraMap T E x / algebraMap T E y by
    obtain ⟨x, y, _, hxy⟩ := this
    exact ⟨x, y, hxy⟩
  induction z using TensorProduct.induction_on with
  | zero =>
      exact ⟨0, 1, one_ne_zero, by simp⟩
  | tmul k l =>
      obtain ⟨ak, bk, hbk, hk⟩ := IsFractionRing.div_surjective (𝓞 K) k
      obtain ⟨al, bl, hbl, hl⟩ := IsFractionRing.div_surjective (𝓞 L) l
      let num : T := ak ⊗ₜ[𝓞 F] al
      let den : T := bk ⊗ₜ[𝓞 F] bl
      have hbk0 : algebraMap (𝓞 K) K bk ≠ 0 :=
        (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr
          (mem_nonZeroDivisors_iff_ne_zero.mp hbk)
      have hbl0 : algebraMap (𝓞 L) L bl ≠ 0 :=
        (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 L) L)).mpr
          (mem_nonZeroDivisors_iff_ne_zero.mp hbl)
      have hleft :
          (Algebra.TensorProduct.includeLeft : K →ₐ[F] E)
              (algebraMap (𝓞 K) K bk) ≠ 0 :=
        by simpa using
          (Algebra.TensorProduct.includeLeft_injective
            (R := F) (S := F) (A := K) (B := L)
            (RingHom.injective (algebraMap F L))).ne hbk0
      have hright :
          (Algebra.TensorProduct.includeRight : L →ₐ[F] E)
              (algebraMap (𝓞 L) L bl) ≠ 0 :=
        by simpa using
          (Algebra.TensorProduct.includeRight_injective
            (R := F) (A := K) (B := L)
            (RingHom.injective (algebraMap F K))).ne hbl0
      have hjden : algebraMap T E den ≠ 0 := by
        change algebraMap (𝓞 K) K bk ⊗ₜ[F]
          algebraMap (𝓞 L) L bl ≠ 0
        rw [show algebraMap (𝓞 K) K bk ⊗ₜ[F]
            algebraMap (𝓞 L) L bl =
            (Algebra.TensorProduct.includeLeft : K →ₐ[F] E)
                (algebraMap (𝓞 K) K bk) *
              (Algebra.TensorProduct.includeRight : L →ₐ[F] E)
                (algebraMap (𝓞 L) L bl) by simp]
        exact mul_ne_zero hleft hright
      have hden : den ≠ 0 := fun hzero => hjden (by simp [hzero])
      refine ⟨num, den, hden, ?_⟩
      change k ⊗ₜ[F] l =
        (algebraMap (𝓞 K) K ak ⊗ₜ[F] algebraMap (𝓞 L) L al) /
          (algebraMap (𝓞 K) K bk ⊗ₜ[F] algebraMap (𝓞 L) L bl)
      rw [← hk, ← hl]
      calc
        (algebraMap (𝓞 K) K ak / algebraMap (𝓞 K) K bk) ⊗ₜ[F]
              (algebraMap (𝓞 L) L al / algebraMap (𝓞 L) L bl) =
            (Algebra.TensorProduct.includeLeft : K →ₐ[F] E)
                (algebraMap (𝓞 K) K ak / algebraMap (𝓞 K) K bk) *
              (Algebra.TensorProduct.includeRight : L →ₐ[F] E)
                (algebraMap (𝓞 L) L al / algebraMap (𝓞 L) L bl) := by
                  rw [Algebra.TensorProduct.includeLeft_apply,
                    Algebra.TensorProduct.includeRight_apply,
                    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        _ = ((Algebra.TensorProduct.includeLeft : K →ₐ[F] E)
                (algebraMap (𝓞 K) K ak) /
              (Algebra.TensorProduct.includeLeft : K →ₐ[F] E)
                (algebraMap (𝓞 K) K bk)) *
            ((Algebra.TensorProduct.includeRight : L →ₐ[F] E)
                (algebraMap (𝓞 L) L al) /
              (Algebra.TensorProduct.includeRight : L →ₐ[F] E)
                (algebraMap (𝓞 L) L bl)) := by
                  simp only [map_div₀]
        _ = ((Algebra.TensorProduct.includeLeft : K →ₐ[F] E)
                (algebraMap (𝓞 K) K ak) *
              (Algebra.TensorProduct.includeRight : L →ₐ[F] E)
                (algebraMap (𝓞 L) L al)) /
            ((Algebra.TensorProduct.includeLeft : K →ₐ[F] E)
                (algebraMap (𝓞 K) K bk) *
              (Algebra.TensorProduct.includeRight : L →ₐ[F] E)
                (algebraMap (𝓞 L) L bl)) := by
                  rw [div_mul_div_comm]
        _ = (algebraMap (𝓞 K) K ak ⊗ₜ[F] algebraMap (𝓞 L) L al) /
            (algebraMap (𝓞 K) K bk ⊗ₜ[F] algebraMap (𝓞 L) L bl) := by
                  simp
  | add x y hx hy =>
      obtain ⟨a, b, hb, hx⟩ := hx
      obtain ⟨c, d, hd, hy⟩ := hy
      refine ⟨a * d + c * b, b * d, mul_ne_zero hb hd, ?_⟩
      rw [hx, hy, map_add, map_mul, map_mul, map_mul]
      have hb' : algebraMap T E b ≠ 0 := by
        simpa using hj.ne hb
      have hd' : algebraMap T E d ≠ 0 := by
        simpa using hj.ne hd
      rw [div_add_div _ _ hb' hd']
      ring

theorem tensor_isEverywhereUnramified
    (F K L : Type)
    [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K]
    [Field L] [NumberField L] [Algebra F L]
    (hfield : IsField (K ⊗[F] L))
    (hunram : IsEverywhereUnramified F L)
    (hreal : NumberField.InfinitePlace.nrRealPlaces K = 0) :
    letI : Field (K ⊗[F] L) := hfield.toField
    letI : NumberField (K ⊗[F] L) :=
      NumberField.of_module_finite K (K ⊗[F] L)
    IsEverywhereUnramified K (K ⊗[F] L) := by
  let E := K ⊗[F] L
  let T := (𝓞 K) ⊗[𝓞 F] (𝓞 L)
  letI : Field E := hfield.toField
  letI : NumberField E := NumberField.of_module_finite K E
  letI : IsDomain T :=
    ringOfIntegers_tensor_isDomain F K L hfield
  let j : T →ₐ[𝓞 F] E := ringOfIntegersTensorMap F K L
  letI : Algebra T E := j.toRingHom.toAlgebra
  have hj : Function.Injective (algebraMap T E) :=
    ringOfIntegersTensorMap_injective F K L hfield
  letI : FaithfulSMul T E :=
    (faithfulSMul_iff_algebraMap_injective T E).mpr hj
  letI : Algebra.FormallyUnramified (𝓞 F) (𝓞 L) :=
    ringOfIntegers_formallyUnramified_of_everywhereUnramified
      F L hunram
  letI : Algebra.FormallyUnramified (𝓞 K) T := inferInstance
  letI : Module.Finite (𝓞 K) T :=
    Module.Finite.base_change (𝓞 F) (𝓞 K) (𝓞 L)
  letI : IsDedekindDomain T :=
    IsDedekindDomain.of_formallyUnramified (𝓞 K) T
  letI : IsFractionRing T E :=
    ringOfIntegersTensor_isFractionRing F K L hfield
  let hscalar : IsScalarTower (𝓞 K) T E := by
    apply IsScalarTower.of_algebraMap_eq'
    ext x
    rfl
  letI : IsScalarTower (𝓞 K) T E := hscalar
  letI : Algebra.IsIntegral (𝓞 K) T :=
    by infer_instance
  letI : IsIntegralClosure T (𝓞 K) E :=
    @IsIntegralClosure.of_isIntegrallyClosed
      T (𝓞 K) _ _ E _ _ _ _ _ _ hscalar inferInstance
  let eO : (𝓞 E) ≃ₐ[𝓞 K] T :=
    @NumberField.RingOfIntegers.algEquiv
      K E _ _ _ T _ _ _ hscalar inferInstance
  letI : Algebra.FormallyUnramified (𝓞 K) (𝓞 E) :=
    Algebra.FormallyUnramified.of_equiv eO.symm
  refine IsEverywhereUnramified.of_local K E ?_ ?_
  · intro p P hp hne hP
    letI : P.IsPrime := hP.1
    letI : Algebra.IsUnramifiedAt (𝓞 K) P :=
      (Algebra.formallyUnramified_iff_forall
        (R := 𝓞 K) (A := 𝓞 E)).mp (by infer_instance) ⟨P, inferInstance⟩
    exact Ideal.ramificationIdx_eq_one P (𝓞 K)
  · intro w hw
    have hnonempty : Nonempty
        {v : NumberField.InfinitePlace K // v.IsReal} :=
      ⟨⟨w, hw⟩⟩
    have hpos : 0 < Fintype.card
        {v : NumberField.InfinitePlace K // v.IsReal} :=
      Fintype.card_pos_iff.mpr hnonempty
    exact (Nat.ne_of_gt hpos hreal).elim

theorem cyclotomicThree_nrRealPlaces_eq_zero
    (F : Type) [Field F] [NumberField F] :
    NumberField.InfinitePlace.nrRealPlaces (CyclotomicField 3 F) = 0 := by
  exact NumberField.InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt
    (K := CyclotomicField 3 F) (by decide)
    (IsCyclotomicExtension.zeta_spec 3 F (CyclotomicField 3 F))

theorem cyclotomicThree_tensor_isEverywhereUnramified
    (F L : Type)
    [Field F] [CharZero F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (hcubic : Module.finrank ℚ F = 3)
    (hP : IsPGroup 3 (L ≃ₐ[F] L))
    (hunram : IsEverywhereUnramified F L) :
    letI : Field ((CyclotomicField 3 F) ⊗[F] L) :=
      (cyclotomicThree_tensor_isField_of_cubic_pGroup
        F L hcubic hP).toField
    letI : NumberField ((CyclotomicField 3 F) ⊗[F] L) :=
      NumberField.of_module_finite (CyclotomicField 3 F)
        ((CyclotomicField 3 F) ⊗[F] L)
    IsEverywhereUnramified (CyclotomicField 3 F)
      ((CyclotomicField 3 F) ⊗[F] L) := by
  let K := CyclotomicField 3 F
  let E := K ⊗[F] L
  let hfield : IsField E :=
    cyclotomicThree_tensor_isField_of_cubic_pGroup
      F L hcubic hP
  exact tensor_isEverywhereUnramified F K L hfield hunram
    (cyclotomicThree_nrRealPlaces_eq_zero F)

/-- The finite coefficient map to field units vanishes after adjoining a
primitive cube root to a cubic base and base-changing an everywhere
unramified finite Galois three-extension. -/
theorem cyclotomicThree_fieldUnit_isMulCoboundary₂
    (F L : Type)
    [Field F] [CharZero F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (hcubic : Module.finrank ℚ F = 3)
    (hP : IsPGroup 3 (L ≃ₐ[F] L))
    (hunram : IsEverywhereUnramified F L)
    (c :
      ((((CyclotomicField 3 F) ⊗[F] L) ≃ₐ[CyclotomicField 3 F]
          ((CyclotomicField 3 F) ⊗[F] L)) ×
        (((CyclotomicField 3 F) ⊗[F] L) ≃ₐ[CyclotomicField 3 F]
          ((CyclotomicField 3 F) ⊗[F] L))) →
        ((CyclotomicField 3 F) ⊗[F] L)ˣ)
    (hc :
      letI : Field ((CyclotomicField 3 F) ⊗[F] L) :=
        (cyclotomicThree_tensor_isField_of_cubic_pGroup
          F L hcubic hP).toField
      letI :=
        LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction
          (CyclotomicField 3 F) ((CyclotomicField 3 F) ⊗[F] L)
      groupCohomology.IsMulCocycle₂ c)
    (htors : ∀ gh, c gh ^ 3 = 1) :
    letI : Field ((CyclotomicField 3 F) ⊗[F] L) :=
      (cyclotomicThree_tensor_isField_of_cubic_pGroup
        F L hcubic hP).toField
    letI :=
      LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction
        (CyclotomicField 3 F) ((CyclotomicField 3 F) ⊗[F] L)
    groupCohomology.IsMulCoboundary₂ c := by
  let K := CyclotomicField 3 F
  let E := K ⊗[F] L
  letI : Field E :=
    (cyclotomicThree_tensor_isField_of_cubic_pGroup
      F L hcubic hP).toField
  letI : NumberField E := NumberField.of_module_finite K E
  obtain ⟨hGalois, hEP⟩ :=
    cyclotomicThree_tensor_isGalois_pGroup F L hcubic hP
  letI : IsGalois K E := hGalois
  have hEunram : IsEverywhereUnramified K E :=
    cyclotomicThree_tensor_isEverywhereUnramified
      F L hcubic hP hunram
  exact
    Cohomology.fieldUnit_isMulCoboundary₂_of_pow_eq_one_of_everywhereUnramified_pGroup
      K E 3 hEP hEunram 3 (by decide) c hc htors

end Submission.Tower
