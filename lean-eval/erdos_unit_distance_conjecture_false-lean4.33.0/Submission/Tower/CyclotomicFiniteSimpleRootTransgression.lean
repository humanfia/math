import Submission.Tower.CyclotomicFiniteInflation
import Submission.Tower.Cohomology.InvariantKummerSimpleRootAdjustment

/-!
# Finite cyclotomic transgression in the simple cubic root span

The Hilbert--90 generator attached to a finite-stage `ZMod 3` cocycle has a
Galois-invariant Kummer class.  Since the cyclotomic base contains the cube
roots of unity, adjoining one cube root is already normal over the base.  This
module therefore sharpens `CyclotomicFiniteTransgression`: the cocycle dies
after pullback to that single cubic root span, rather than only after passage
to an unrestricted normal closure.
-/

namespace Submission.Tower

open NumberField
open scoped TensorProduct Classical

set_option linter.style.haveILetI false

/-- The restriction map from the normal simple-root span is onto the original
finite-stage Galois group, and the original cocycle is a coboundary after
pullback along that map. -/
theorem cyclotomicThree_simpleRoot_surjective_zeroPullback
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
    let zeta := IsCyclotomicExtension.zeta 3 F K
    let hzeta := IsCyclotomicExtension.zeta_spec 3 F K
    letI :=
      LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K E
    let hb := cyclotomicThree_zmodFieldPrimitive_spec
      F L hcubic hP hunram c hc
    let cUnit : Gal(E/K) × Gal(E/K) → Eˣ :=
      fun gh ↦ Cohomology.zmodToFieldUnits K E 3 zeta hzeta (cE gh)
    let hcUnit : ∀ g h, cUnit (g, h) ^ 3 = 1 :=
      fun g h ↦ Cohomology.zmodToFieldUnits_pow
        K E 3 zeta hzeta (cE (g, h))
    let a := Cohomology.powerPrimitiveHilbert90Generator K E 3 hb hcUnit
    let hinv :=
      Cohomology.powerPrimitiveHilbert90Generator_cubeInvariant K E hb hcUnit
    let E' := Cohomology.finiteRootSpan K E 3 (by norm_num) a
    let hE' := Cohomology.finiteRootSpan_isGalois_of_cube_invariant
      K E zeta hzeta a hinv
    letI : IsGalois K E' := hE'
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
  let zeta := IsCyclotomicExtension.zeta 3 F K
  have hzeta : IsPrimitiveRoot zeta 3 :=
    IsCyclotomicExtension.zeta_spec 3 F K
  letI :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K E
  have hb := cyclotomicThree_zmodFieldPrimitive_spec
    F L hcubic hP hunram c hc
  let cUnit : Gal(E/K) × Gal(E/K) → Eˣ :=
    fun gh ↦ Cohomology.zmodToFieldUnits K E 3 zeta hzeta (cE gh)
  have hcUnit : ∀ g h, cUnit (g, h) ^ 3 = 1 :=
    fun g h ↦ Cohomology.zmodToFieldUnits_pow
      K E 3 zeta hzeta (cE (g, h))
  let a := Cohomology.powerPrimitiveHilbert90Generator K E 3 hb hcUnit
  have hinv :=
    Cohomology.powerPrimitiveHilbert90Generator_cubeInvariant K E hb hcUnit
  let E' := Cohomology.finiteRootSpan K E 3 (by norm_num) a
  let _ : IsGalois K E' :=
    Cohomology.finiteRootSpan_isGalois_of_cube_invariant
      K E zeta hzeta a hinv
  let e := cyclotomicThree_tensorBaseChangeAutEquiv F L hcubic hP
  let q : Gal(E'/K) →* Gal(L/F) :=
    e.symm.toMonoidHom.comp (Cohomology.galoisRestrictionHom K E E')
  have hq : Function.Surjective q :=
    e.symm.surjective.comp
      (AlgEquiv.restrictNormalHom_surjective
        (F := K) (K₁ := E) (E := E'))
  refine ⟨hq, ?_⟩
  obtain ⟨d, hd⟩ :=
    Cohomology.exists_zmod_primitive_in_finiteRootSpan
      K E zeta hzeta hb
  refine ⟨d, ?_⟩
  intro s t
  have hqs : q s = e.symm (Cohomology.galoisRestrictionHom K E E' s) := rfl
  have hqt : q t = e.symm (Cohomology.galoisRestrictionHom K E E' t) := rfl
  rw [hqs, hqt]
  simpa [K, E, E', a, cUnit, hcUnit, hb, zeta, hzeta, e, cE,
    cyclotomicThree_transportZModTwo,
    Cohomology.pullbackZModTwo] using hd s t

end Submission.Tower
