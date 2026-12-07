import Submission.Tower.CyclotomicFiniteInflation
import Submission.Tower.Cohomology.FiniteQuotientFiveTerm

/-!
# Finite cyclotomic transgression input

This module identifies the finite Galois pullback produced by the cyclotomic
Kummer adjustment with a surjection onto the original Galois group.  Together
with
`FiniteQuotientFiveTerm.exists_transgression_preimage_of_surjective_coboundary`,
the endpoint says that every finite-stage class under consideration is an
explicit transgression from the kernel of a finite Galois restriction map.
-/

namespace Submission.Tower

open NumberField
open scoped TensorProduct Classical

set_option linter.style.haveILetI false

/-- The finite root-closure restriction map is surjective onto the original
Galois group, and the original `ZMod 3` cocycle becomes an explicit
coboundary along that exact map. -/
theorem cyclotomicThree_finite_surjective_zeroPullback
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
    let e := cyclotomicThree_tensorBaseChangeAutEquiv F L hcubic hP
    let q : Gal(E'/K) →* Gal(L/F) :=
      e.symm.toMonoidHom.comp (Cohomology.galoisRestrictionHom K E E')
    Function.Surjective q ∧
      ∃ d : Gal(E'/K) → ZMod 3, ∀ s t,
        d t - d (s * t) + d s = c (q s, q t) := by
  dsimp only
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
  let cUnit : Gal(E/K) × Gal(E/K) → Eˣ :=
    fun gh ↦ Cohomology.zmodToFieldUnits K E 3 ζ hζ (cE gh)
  have hcUnit : ∀ g h, cUnit (g, h) ^ 3 = 1 :=
    fun g h ↦ Cohomology.zmodToFieldUnits_pow K E 3 ζ hζ (cE (g, h))
  let a := Cohomology.powerPrimitiveHilbert90Generator K E 3 hb hcUnit
  let E' := Cohomology.finiteGaloisRootClosure K E 3 (by decide) a
  let e := cyclotomicThree_tensorBaseChangeAutEquiv F L hcubic hP
  let q : Gal(E'/K) →* Gal(L/F) :=
    e.symm.toMonoidHom.comp (Cohomology.galoisRestrictionHom K E E')
  have hq : Function.Surjective q :=
    e.symm.surjective.comp
      (AlgEquiv.restrictNormalHom_surjective
        (F := K) (K₁ := E) (E := E'))
  refine ⟨hq, ?_⟩
  obtain ⟨d, hd⟩ := cyclotomicThree_finite_zeroPullback
    F L hcubic hP hunram c hc
  refine ⟨d, ?_⟩
  intro s t
  have hqs : q s = e.symm (Cohomology.galoisRestrictionHom K E E' s) := rfl
  have hqt : q t = e.symm (Cohomology.galoisRestrictionHom K E E' t) := rfl
  rw [hqs, hqt]
  simpa [K, E, E', a, cUnit, hcUnit, hb, ζ, hζ, e, cE,
    cyclotomicThree_transportZModTwo,
    Cohomology.pullbackZModTwo] using hd s t

end Submission.Tower
