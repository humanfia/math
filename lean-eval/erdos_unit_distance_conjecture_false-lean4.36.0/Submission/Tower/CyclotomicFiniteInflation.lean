import Submission.Tower.CyclotomicBaseChange
import Submission.Tower.Cohomology.FiniteZModKummerAdjustment

namespace Submission.Tower

open NumberField
open scoped TensorProduct Classical

set_option linter.style.haveILetI false

theorem cyclotomicThree_zmod_isFieldUnitCoboundary₂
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
          ((CyclotomicField 3 F) ⊗[F] L))) → ZMod 3)
    (hc : ∀ g h j,
      c (g * h, j) + c (g, h) = c (h, j) + c (g, h * j)) :
    letI : Field ((CyclotomicField 3 F) ⊗[F] L) :=
      (cyclotomicThree_tensor_isField_of_cubic_pGroup
        F L hcubic hP).toField
    let ζ := IsCyclotomicExtension.zeta 3 F (CyclotomicField 3 F)
    let hζ := IsCyclotomicExtension.zeta_spec 3 F (CyclotomicField 3 F)
    letI :=
      LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction
        (CyclotomicField 3 F) ((CyclotomicField 3 F) ⊗[F] L)
    groupCohomology.IsMulCoboundary₂
      (fun gh ↦ Cohomology.zmodToFieldUnits
        (CyclotomicField 3 F) ((CyclotomicField 3 F) ⊗[F] L)
        3 ζ hζ (c gh)) := by
  let K := CyclotomicField 3 F
  let E := K ⊗[F] L
  letI : Field E :=
    (cyclotomicThree_tensor_isField_of_cubic_pGroup F L hcubic hP).toField
  let ζ := IsCyclotomicExtension.zeta 3 F K
  have hζ : IsPrimitiveRoot ζ 3 :=
    IsCyclotomicExtension.zeta_spec 3 F K
  letI :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K E
  apply cyclotomicThree_fieldUnit_isMulCoboundary₂ F L hcubic hP hunram
  · exact Cohomology.zmodToFieldUnits_isMulCocycle₂ K E 3 ζ hζ c hc
  · intro gh
    exact Cohomology.zmodToFieldUnits_pow K E 3 ζ hζ (c gh)

noncomputable def cyclotomicThree_transportZModTwo
    (F L : Type)
    [Field F] [CharZero F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (hcubic : Module.finrank ℚ F = 3)
    (hP : IsPGroup 3 (L ≃ₐ[F] L))
    (c : (L ≃ₐ[F] L) × (L ≃ₐ[F] L) → ZMod 3) :
    letI : Field ((CyclotomicField 3 F) ⊗[F] L) :=
      (cyclotomicThree_tensor_isField_of_cubic_pGroup
        F L hcubic hP).toField
    ((((CyclotomicField 3 F) ⊗[F] L) ≃ₐ[CyclotomicField 3 F]
        ((CyclotomicField 3 F) ⊗[F] L)) ×
      (((CyclotomicField 3 F) ⊗[F] L) ≃ₐ[CyclotomicField 3 F]
        ((CyclotomicField 3 F) ⊗[F] L))) → ZMod 3 := by
  letI : Field ((CyclotomicField 3 F) ⊗[F] L) :=
    (cyclotomicThree_tensor_isField_of_cubic_pGroup F L hcubic hP).toField
  let e := cyclotomicThree_tensorBaseChangeAutEquiv F L hcubic hP
  exact fun gh ↦ c (e.symm gh.1, e.symm gh.2)

theorem cyclotomicThree_transportZModTwo_isCocycle
    (F L : Type)
    [Field F] [CharZero F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (hcubic : Module.finrank ℚ F = 3)
    (hP : IsPGroup 3 (L ≃ₐ[F] L))
    (c : (L ≃ₐ[F] L) × (L ≃ₐ[F] L) → ZMod 3)
    (hc : ∀ g h j,
      c (g * h, j) + c (g, h) = c (h, j) + c (g, h * j)) :
    letI : Field ((CyclotomicField 3 F) ⊗[F] L) :=
      (cyclotomicThree_tensor_isField_of_cubic_pGroup
        F L hcubic hP).toField
    ∀ g h j,
      cyclotomicThree_transportZModTwo F L hcubic hP c (g * h, j) +
          cyclotomicThree_transportZModTwo F L hcubic hP c (g, h) =
        cyclotomicThree_transportZModTwo F L hcubic hP c (h, j) +
          cyclotomicThree_transportZModTwo F L hcubic hP c (g, h * j) := by
  letI : Field ((CyclotomicField 3 F) ⊗[F] L) :=
    (cyclotomicThree_tensor_isField_of_cubic_pGroup F L hcubic hP).toField
  intro g h j
  simpa [cyclotomicThree_transportZModTwo] using
    hc ((cyclotomicThree_tensorBaseChangeAutEquiv F L hcubic hP).symm g)
      ((cyclotomicThree_tensorBaseChangeAutEquiv F L hcubic hP).symm h)
      ((cyclotomicThree_tensorBaseChangeAutEquiv F L hcubic hP).symm j)

noncomputable def cyclotomicThree_zmodFieldPrimitive
    (F L : Type)
    [Field F] [CharZero F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (hcubic : Module.finrank ℚ F = 3)
    (hP : IsPGroup 3 (L ≃ₐ[F] L))
    (hunram : IsEverywhereUnramified F L)
    (c : (L ≃ₐ[F] L) × (L ≃ₐ[F] L) → ZMod 3)
    (hc : ∀ g h j,
      c (g * h, j) + c (g, h) = c (h, j) + c (g, h * j)) :
    letI : Field ((CyclotomicField 3 F) ⊗[F] L) :=
      (cyclotomicThree_tensor_isField_of_cubic_pGroup
        F L hcubic hP).toField
    let K := CyclotomicField 3 F
    let E := K ⊗[F] L
    let hGalois :=
      (cyclotomicThree_tensor_isGalois_pGroup F L hcubic hP).1
    letI : IsGalois K E := hGalois
    Gal(E/K) → Eˣ := by
  let K := CyclotomicField 3 F
  let E := K ⊗[F] L
  letI : Field E :=
    (cyclotomicThree_tensor_isField_of_cubic_pGroup F L hcubic hP).toField
  letI : IsGalois K E :=
    (cyclotomicThree_tensor_isGalois_pGroup F L hcubic hP).1
  let cE := cyclotomicThree_transportZModTwo F L hcubic hP c
  let ζ := IsCyclotomicExtension.zeta 3 F K
  have hζ : IsPrimitiveRoot ζ 3 := IsCyclotomicExtension.zeta_spec 3 F K
  letI :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K E
  have hcE : ∀ g h j,
      cE (g * h, j) + cE (g, h) = cE (h, j) + cE (g, h * j) :=
    cyclotomicThree_transportZModTwo_isCocycle
      F L hcubic hP c hc
  exact Classical.choose
    (cyclotomicThree_zmod_isFieldUnitCoboundary₂
      F L hcubic hP hunram cE hcE)

theorem cyclotomicThree_zmodFieldPrimitive_spec
    (F L : Type)
    [Field F] [CharZero F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (hcubic : Module.finrank ℚ F = 3)
    (hP : IsPGroup 3 (L ≃ₐ[F] L))
    (hunram : IsEverywhereUnramified F L)
    (c : (L ≃ₐ[F] L) × (L ≃ₐ[F] L) → ZMod 3)
    (hc : ∀ g h j,
      c (g * h, j) + c (g, h) = c (h, j) + c (g, h * j)) :
    letI : Field ((CyclotomicField 3 F) ⊗[F] L) :=
      (cyclotomicThree_tensor_isField_of_cubic_pGroup
        F L hcubic hP).toField
    let K := CyclotomicField 3 F
    let E := K ⊗[F] L
    let hGalois :=
      (cyclotomicThree_tensor_isGalois_pGroup F L hcubic hP).1
    letI : IsGalois K E := hGalois
    let cE := cyclotomicThree_transportZModTwo F L hcubic hP c
    let ζ := IsCyclotomicExtension.zeta 3 F K
    let hζ := IsCyclotomicExtension.zeta_spec 3 F K
    let b := cyclotomicThree_zmodFieldPrimitive
      F L hcubic hP hunram c hc
    letI :=
      LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K E
    ∀ g h, g • b h / b (g * h) * b g =
      Cohomology.zmodToFieldUnits K E 3 ζ hζ (cE (g, h)) := by
  let K := CyclotomicField 3 F
  let E := K ⊗[F] L
  letI : Field E :=
    (cyclotomicThree_tensor_isField_of_cubic_pGroup F L hcubic hP).toField
  letI : IsGalois K E :=
    (cyclotomicThree_tensor_isGalois_pGroup F L hcubic hP).1
  let cE := cyclotomicThree_transportZModTwo F L hcubic hP c
  let ζ := IsCyclotomicExtension.zeta 3 F K
  have hζ : IsPrimitiveRoot ζ 3 := IsCyclotomicExtension.zeta_spec 3 F K
  letI :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K E
  have hcE : ∀ g h j,
      cE (g * h, j) + cE (g, h) = cE (h, j) + cE (g, h * j) :=
    cyclotomicThree_transportZModTwo_isCocycle
      F L hcubic hP c hc
  simpa [cyclotomicThree_zmodFieldPrimitive] using
    (Classical.choose_spec
      (cyclotomicThree_zmod_isFieldUnitCoboundary₂
        F L hcubic hP hunram cE hcE))

theorem cyclotomicThree_finite_zeroPullback
    (F L : Type)
    [Field F] [CharZero F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (hcubic : Module.finrank ℚ F = 3)
    (hP : IsPGroup 3 (L ≃ₐ[F] L))
    (hunram : IsEverywhereUnramified F L)
    (c : (L ≃ₐ[F] L) × (L ≃ₐ[F] L) → ZMod 3)
    (hc : ∀ g h j,
      c (g * h, j) + c (g, h) = c (h, j) + c (g, h * j)) :
    letI : Field ((CyclotomicField 3 F) ⊗[F] L) :=
      (cyclotomicThree_tensor_isField_of_cubic_pGroup
        F L hcubic hP).toField
    let K := CyclotomicField 3 F
    let E := K ⊗[F] L
    let hGalois :=
      (cyclotomicThree_tensor_isGalois_pGroup F L hcubic hP).1
    letI : IsGalois K E := hGalois
    let cE := cyclotomicThree_transportZModTwo F L hcubic hP c
    let ζ := IsCyclotomicExtension.zeta 3 F K
    let hζ := IsCyclotomicExtension.zeta_spec 3 F K
    letI :=
      LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K E
    let hb := cyclotomicThree_zmodFieldPrimitive_spec
      F L hcubic hP hunram c hc
    let cUnit : Gal(E/K) × Gal(E/K) → Eˣ :=
      fun gh ↦ Cohomology.zmodToFieldUnits K E 3 ζ hζ (cE gh)
    let hcUnit : ∀ g h, cUnit (g, h) ^ 3 = 1 :=
      fun g h ↦ Cohomology.zmodToFieldUnits_pow K E 3 ζ hζ (cE (g, h))
    let a := Cohomology.powerPrimitiveHilbert90Generator K E 3 hb hcUnit
    let E' := Cohomology.finiteGaloisRootClosure K E 3 (by decide) a
    ∃ d : Gal(E'/K) → ZMod 3, ∀ s t,
      d t - d (s * t) + d s =
        Cohomology.pullbackZModTwo
          (Cohomology.galoisRestrictionHom K E E') cE (s, t) := by
  let K := CyclotomicField 3 F
  let E := K ⊗[F] L
  letI : Field E :=
    (cyclotomicThree_tensor_isField_of_cubic_pGroup F L hcubic hP).toField
  letI : IsGalois K E :=
    (cyclotomicThree_tensor_isGalois_pGroup F L hcubic hP).1
  let cE := cyclotomicThree_transportZModTwo F L hcubic hP c
  let ζ := IsCyclotomicExtension.zeta 3 F K
  have hζ : IsPrimitiveRoot ζ 3 := IsCyclotomicExtension.zeta_spec 3 F K
  letI :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K E
  have hb := cyclotomicThree_zmodFieldPrimitive_spec
    F L hcubic hP hunram c hc
  exact Cohomology.exists_zmod_primitive_in_finiteGaloisRootClosure
    K E 3 (by decide) ζ hζ hb

end Submission.Tower
