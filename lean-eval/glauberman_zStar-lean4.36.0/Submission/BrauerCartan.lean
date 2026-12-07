import Submission.BrauerReciprocity
import Submission.BrauerProjectiveRank
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra

namespace Submission

open CategoryTheory
noncomputable section

attribute [local instance] Fintype.ofFinite
local instance {α : Type*} : DecidableEq α := Classical.decEq α
open scoped BigOperators

private noncomputable def groupAlgebraSandwich
    {k G : Type} [CommRing k] [Group G]
    (e f : MonoidAlgebra k G) :
    Module.End k (MonoidAlgebra k G) :=
  (LinearMap.mulRight k f).comp (LinearMap.mulLeft k e)

private theorem groupAlgebraSandwich_apply
    {k G : Type} [CommRing k] [Group G]
    (e f x : MonoidAlgebra k G) :
    groupAlgebraSandwich e f x = e * x * f :=
  rfl

private theorem groupAlgebraSandwich_idempotent
    {k G : Type} [CommRing k] [Group G]
    (e f : MonoidAlgebra k G) (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) :
    (groupAlgebraSandwich e f).comp (groupAlgebraSandwich e f) =
      groupAlgebraSandwich e f := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, groupAlgebraSandwich_apply]
  calc
    e * (e * x * f) * f = (e * e) * x * (f * f) := by
      simp only [mul_assoc]
    _ = e * x * f := by rw [he.eq, hf.eq]

private noncomputable abbrev principalProjectiveIdeal
    {k G : Type} [CommRing k] [Group G]
    (e : MonoidAlgebra k G) : Ideal (MonoidAlgebra k G) :=
  Ideal.span {e}

private noncomputable abbrev principalProjectiveRepresentation
    {k G : Type} [Field k] [Group G]
    (e : MonoidAlgebra k G) :
    Representation k G (principalProjectiveIdeal e) :=
  Representation.ofModule' (principalProjectiveIdeal e)

private noncomputable abbrev principalProjectiveFDRep
    {k G : Type} [Field k] [Group G] [Finite G]
    (e : MonoidAlgebra k G) : FDRep k G :=
  FDRep.of (principalProjectiveRepresentation e)

private noncomputable abbrev principalProjectiveRep
    {k G : Type} [Field k] [Group G] [Finite G]
    (e : MonoidAlgebra k G) : Rep k G :=
  (forget₂ (FDRep k G) (Rep k G)).obj (principalProjectiveFDRep e)

private abbrev PrincipalProjectiveHom
    {k G : Type} [Field k] [Group G]
    (e f : MonoidAlgebra k G) :=
  principalProjectiveIdeal e →ₗ[MonoidAlgebra k G]
    principalProjectiveIdeal f

private theorem principalProjectiveIdeal_mul_idempotent
    {k G : Type} [CommRing k] [Group G]
    (e : MonoidAlgebra k G) (he : IsIdempotentElem e)
    (x : principalProjectiveIdeal e) :
    (x : MonoidAlgebra k G) * e = x := by
  refine Submodule.span_induction (p := fun y _ ↦ y * e = y)
    ?_ ?_ ?_ ?_ x.property
  · intro y hy
    simp only [Set.mem_singleton_iff] at hy
    subst y
    exact he.eq
  · simp
  · intro y z _ _ hy hz
    rw [add_mul, hy, hz]
  · intro a y _ hy
    change (a * y) * e = a * y
    rw [mul_assoc, hy]

private noncomputable def principalProjectiveHomToSandwich
    {k G : Type} [Field k] [Group G]
    (e f : MonoidAlgebra k G) (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) :
    PrincipalProjectiveHom e f →ₗ[k]
      LinearMap.range (groupAlgebraSandwich e f) where
  toFun F := by
    let generator : principalProjectiveIdeal e :=
      ⟨e, Ideal.mem_span_singleton_self e⟩
    let y : principalProjectiveIdeal f := F generator
    refine ⟨(y : MonoidAlgebra k G), ⟨(y : MonoidAlgebra k G), ?_⟩⟩
    change e * (y : MonoidAlgebra k G) * f = y
    rw [mul_assoc, principalProjectiveIdeal_mul_idempotent f hf y]
    calc
      e * (y : MonoidAlgebra k G) =
          (e • y : principalProjectiveIdeal f) := rfl
      _ = F (e • generator) := by
        exact congrArg Subtype.val (F.map_smul e generator).symm
      _ = F generator := by
        apply congrArg Subtype.val
        apply congrArg F
        apply Subtype.ext
        exact he.eq
  map_add' F H := by
    apply Subtype.ext
    rfl
  map_smul' a F := by
    apply Subtype.ext
    rfl

private noncomputable def sandwichToPrincipalProjectiveHom
    {k G : Type} [Field k] [Group G]
    (e f : MonoidAlgebra k G) :
    LinearMap.range (groupAlgebraSandwich e f) →ₗ[k]
      PrincipalProjectiveHom e f where
  toFun y :=
    { toFun := fun x ↦ ⟨(x : MonoidAlgebra k G) *
          (y : MonoidAlgebra k G), by
        obtain ⟨a, ha⟩ := y.property
        rw [← ha]
        change (x : MonoidAlgebra k G) * (e * a * f) ∈
          Ideal.span {f}
        rw [← mul_assoc, ← mul_assoc]
        exact (Ideal.span {f}).smul_mem
          ((x : MonoidAlgebra k G) * e * a)
          (Ideal.mem_span_singleton_self f)⟩
      map_add' := by
        intro x z
        apply Subtype.ext
        exact add_mul _ _ _
      map_smul' := by
        intro a x
        apply Subtype.ext
        exact mul_assoc _ _ _ }
  map_add' y z := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact mul_add _ _ _
  map_smul' a y := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact mul_smul_comm a (x : MonoidAlgebra k G)
      (y : MonoidAlgebra k G)

private noncomputable def principalProjectiveHomSandwichEquiv
    {k G : Type} [Field k] [Group G]
    (e f : MonoidAlgebra k G) (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) :
    PrincipalProjectiveHom e f ≃ₗ[k]
      LinearMap.range (groupAlgebraSandwich e f) := by
  apply LinearEquiv.ofLinear
    (principalProjectiveHomToSandwich e f he hf)
    (sandwichToPrincipalProjectiveHom e f)
  · apply LinearMap.ext
    intro y
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    apply Subtype.ext
    obtain ⟨a, ha⟩ := y.property
    change e * (y : MonoidAlgebra k G) = y
    rw [← ha]
    change e * (e * a * f) = e * a * f
    calc
      e * (e * a * f) = (e * e) * a * f := by
        simp only [mul_assoc]
      _ = e * a * f := by rw [he.eq]
  · apply LinearMap.ext
    intro F
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    let generator : principalProjectiveIdeal e :=
      ⟨e, by
        change e ∈ Ideal.span {e}
        exact Ideal.mem_span_singleton_self e⟩
    change (x : MonoidAlgebra k G) *
        (F generator : principalProjectiveIdeal f) = F x
    calc
      (x : MonoidAlgebra k G) *
          (F generator : principalProjectiveIdeal f) =
          (((x : MonoidAlgebra k G) • F generator :
            principalProjectiveIdeal f) : MonoidAlgebra k G) := rfl
      _ = F ((x : MonoidAlgebra k G) • generator) := by
        exact congrArg Subtype.val
          (F.map_smul (x : MonoidAlgebra k G) generator).symm
      _ = F x := by
        apply congrArg Subtype.val
        apply congrArg F
        apply Subtype.ext
        exact principalProjectiveIdeal_mul_idempotent e he x

private theorem ofModule'_asAlgebraHom_apply_apply
    {k G M : Type} [Field k] [Group G] [AddCommGroup M]
    [Module k M] [Module (MonoidAlgebra k G) M]
    [IsScalarTower k (MonoidAlgebra k G) M]
    (a : MonoidAlgebra k G) (x : M) :
    (Representation.ofModule' M).asAlgebraHom a x = a • x := by
  apply MonoidAlgebra.induction_on a
  · intro g
    simp only [one_smul, MonoidAlgebra.lift_symm_apply,
      MonoidAlgebra.of_apply, Representation.asAlgebraHom_single,
      Representation.ofModule', Algebra.lsmul_apply]
  · intro b c hb hc
    simp only [hb, hc, map_add, add_smul, LinearMap.add_apply]
  · intro r b hb
    simp only [hb, map_smul, LinearMap.smul_apply, smul_assoc]

private noncomputable def principalProjectiveCarrierEquiv
    {k G : Type} [Field k] [Group G] [Finite G]
    (e : MonoidAlgebra k G) :
    principalProjectiveRep e ≃ₗ[k] principalProjectiveIdeal e := by
  change principalProjectiveIdeal e ≃ₗ[k] principalProjectiveIdeal e
  exact LinearEquiv.refl k (principalProjectiveIdeal e)

private noncomputable def principalProjectiveModuleIdealEquiv
    {k G : Type} [Field k] [Group G] [Finite G]
    (e : MonoidAlgebra k G) :
    (principalProjectiveRep e).ρ.asModule ≃ₗ[k]
      principalProjectiveIdeal e :=
  (principalProjectiveRep e).ρ.asModuleEquiv.trans
    (principalProjectiveCarrierEquiv e)

private theorem principalProjectiveModuleIdealEquiv_map_smul
    {k G : Type} [Field k] [Group G] [Finite G]
    (e a : MonoidAlgebra k G)
    (x : (principalProjectiveRep e).ρ.asModule) :
    principalProjectiveModuleIdealEquiv e (a • x) =
      a • principalProjectiveModuleIdealEquiv e x := by
  rw [principalProjectiveModuleIdealEquiv, LinearEquiv.trans_apply,
    Representation.asModuleEquiv_map_smul]
  change (Representation.ofModule'
      (principalProjectiveIdeal e)).asAlgebraHom a
        ((principalProjectiveCarrierEquiv e)
          ((principalProjectiveRep e).ρ.asModuleEquiv x)) =
    a • (principalProjectiveCarrierEquiv e)
      ((principalProjectiveRep e).ρ.asModuleEquiv x)
  exact ofModule'_asAlgebraHom_apply_apply _ _

private abbrev PrincipalProjectiveRepHom
    {k G : Type} [Field k] [Group G] [Finite G]
    (e f : MonoidAlgebra k G) :=
  ((forget₂ (FDRep k G) (Rep k G)).obj
      (principalProjectiveFDRep e)).ρ.asModule
    →ₗ[MonoidAlgebra k G]
  ((forget₂ (FDRep k G) (Rep k G)).obj
      (principalProjectiveFDRep f)).ρ.asModule

private noncomputable def principalProjectiveRepHomToIdealHom
    {k G : Type} [Field k] [Group G] [Finite G]
  (e f : MonoidAlgebra k G) :
    PrincipalProjectiveRepHom e f →ₗ[k]
      PrincipalProjectiveHom e f where
  toFun F :=
    { toFun := fun x ↦
        principalProjectiveModuleIdealEquiv f
          (F ((principalProjectiveModuleIdealEquiv e).symm x))
      map_add' := by
        intro x y
        simp only [map_add]
      map_smul' := by
        intro a x
        have hsource :
            (principalProjectiveModuleIdealEquiv e).symm (a • x) =
              a • (principalProjectiveModuleIdealEquiv e).symm x := by
          apply (principalProjectiveModuleIdealEquiv e).injective
          rw [LinearEquiv.apply_symm_apply,
            principalProjectiveModuleIdealEquiv_map_smul]
          simp only [LinearEquiv.apply_symm_apply]
        rw [hsource, F.map_smul,
          principalProjectiveModuleIdealEquiv_map_smul]
        rfl }
  map_add' F H := by
    ext x
    rfl
  map_smul' a F := by
    ext x
    rfl

private noncomputable def principalProjectiveIdealHomToRepHom
    {k G : Type} [Field k] [Group G] [Finite G]
  (e f : MonoidAlgebra k G) :
    PrincipalProjectiveHom e f →ₗ[k]
      PrincipalProjectiveRepHom e f where
  toFun F :=
    { toFun := fun x ↦
        (principalProjectiveModuleIdealEquiv f).symm
          (F (principalProjectiveModuleIdealEquiv e x))
      map_add' := by
        intro x y
        simp only [map_add]
      map_smul' := by
        intro a x
        apply (principalProjectiveModuleIdealEquiv f).injective
        rw [principalProjectiveModuleIdealEquiv_map_smul,
          LinearEquiv.apply_symm_apply,
          principalProjectiveModuleIdealEquiv_map_smul,
          LinearEquiv.apply_symm_apply, F.map_smul]
        rfl }
  map_add' F H := by
    ext x
    apply (principalProjectiveModuleIdealEquiv f).injective
    rfl
  map_smul' a F := by
    ext x
    apply (principalProjectiveModuleIdealEquiv f).injective
    rfl

private noncomputable def principalProjectiveRepHomIdealHomEquiv
    {k G : Type} [Field k] [Group G] [Finite G]
    (e f : MonoidAlgebra k G) :
    PrincipalProjectiveRepHom e f ≃ₗ[k]
      PrincipalProjectiveHom e f := by
  apply LinearEquiv.ofLinear
    (principalProjectiveRepHomToIdealHom e f)
    (principalProjectiveIdealHomToRepHom e f)
  · apply LinearMap.ext
    intro F
    apply LinearMap.ext
    intro x
    simp [principalProjectiveRepHomToIdealHom,
      principalProjectiveIdealHomToRepHom]
  · apply LinearMap.ext
    intro F
    apply LinearMap.ext
    intro x
    simp [principalProjectiveRepHomToIdealHom,
      principalProjectiveIdealHomToRepHom]

private noncomputable def repHomToPrincipalProjectiveRepHom
    {k G : Type} [Field k] [Group G] [Finite G]
    (e f : MonoidAlgebra k G) :
    (((forget₂ (FDRep k G) (Rep k G)).obj
        (principalProjectiveFDRep e)) ⟶
      ((forget₂ (FDRep k G) (Rep k G)).obj
        (principalProjectiveFDRep f))) →ₗ[k]
      PrincipalProjectiveRepHom e f where
  toFun F := (Rep.toModuleMonoidAlgebra.map F).hom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem repHomToPrincipalProjectiveRepHom_bijective
    {k G : Type} [Field k] [Group G] [Finite G]
    (e f : MonoidAlgebra k G) :
    Function.Bijective (repHomToPrincipalProjectiveRepHom e f) := by
  constructor
  · intro F H hFH
    apply (Rep.toModuleMonoidAlgebra
      (k := k) (G := G)).map_injective
    ext x
    exact LinearMap.congr_fun hFH x
  · intro F
    obtain ⟨H, hH⟩ := (Rep.toModuleMonoidAlgebra
      (k := k) (G := G)).map_surjective (ModuleCat.ofHom F)
    refine ⟨H, ?_⟩
    apply LinearMap.ext
    intro x
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hH) x

private noncomputable def principalProjectiveHomFDRepEquiv
    {k G : Type} [Field k] [Group G] [Finite G]
    (e f : MonoidAlgebra k G) :
    PrincipalProjectiveHom e f ≃ₗ[k]
      (principalProjectiveFDRep e ⟶ principalProjectiveFDRep f) :=
  (principalProjectiveRepHomIdealHomEquiv e f).symm.trans
    ((LinearEquiv.ofBijective (repHomToPrincipalProjectiveRepHom e f)
      (repHomToPrincipalProjectiveRepHom_bijective e f)).symm.trans
    (FDRep.forget₂HomLinearEquiv
      (principalProjectiveFDRep e) (principalProjectiveFDRep f)))

private theorem principalProjectiveFDRep_hom_finrank
    {k G : Type} [Field k] [Group G] [Finite G]
    (e f : MonoidAlgebra k G) (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) :
    Module.finrank k
        (principalProjectiveFDRep e ⟶ principalProjectiveFDRep f) =
      Module.finrank k
        (LinearMap.range (groupAlgebraSandwich e f)) := by
  rw [← (principalProjectiveHomFDRepEquiv e f).finrank_eq,
    (principalProjectiveHomSandwichEquiv e f he hf).finrank_eq]

private noncomputable def principalProjectiveProjection
    {k G : Type} [Field k] [Group G]
    (e : MonoidAlgebra k G) :
    MonoidAlgebra k G →ₗ[MonoidAlgebra k G]
      principalProjectiveIdeal e :=
  (LinearMap.mulRight (MonoidAlgebra k G) e).codRestrict
    (principalProjectiveIdeal e) (by
      intro x
      exact (Ideal.span {e}).smul_mem x
        (Ideal.mem_span_singleton_self e))

private theorem principalProjectiveProjection_apply
    {k G : Type} [Field k] [Group G]
    (e x : MonoidAlgebra k G) :
    (principalProjectiveProjection e x : MonoidAlgebra k G) = x * e :=
  rfl

private theorem principalProjectiveProjection_subtype
    {k G : Type} [Field k] [Group G]
    (e : MonoidAlgebra k G) (he : IsIdempotentElem e)
    (x : principalProjectiveIdeal e) :
    principalProjectiveProjection e x = x := by
  apply Subtype.ext
  exact principalProjectiveIdeal_mul_idempotent e he x

private theorem principalProjectiveRepresentation_apply
    {k G : Type} [Field k] [Group G]
    (e : MonoidAlgebra k G) (g : G)
    (x : principalProjectiveIdeal e) :
    ((principalProjectiveRepresentation e g x :
        principalProjectiveIdeal e) : MonoidAlgebra k G) =
      MonoidAlgebra.of k G g * x := by
  rfl

private theorem groupAlgebra_trace_mulRight_mulLeft
    {k G : Type} [Field k] [Group G] [Fintype G]
    (g : G) (e : MonoidAlgebra k G) :
    LinearMap.trace k (MonoidAlgebra k G)
      ((LinearMap.mulRight k e).comp
        (LinearMap.mulLeft k (MonoidAlgebra.of k G g))) =
      ∑ h : G, e.coeff (h⁻¹ * g⁻¹ * h) := by
  classical
  let basis : Module.Basis G k (MonoidAlgebra k G) :=
    Finsupp.basisSingleOne.map (MonoidAlgebra.coeffLinearEquiv k).symm
  rw [LinearMap.trace_eq_matrix_trace k basis]
  simp only [Matrix.trace, Matrix.diag_apply]
  apply Finset.sum_congr rfl
  intro h _
  rw [LinearMap.toMatrix_apply]
  change ((MonoidAlgebra.of k G g * MonoidAlgebra.single h 1) * e).coeff h = _
  change ((MonoidAlgebra.single g 1 * MonoidAlgebra.single h 1) * e).coeff h = _
  rw [MonoidAlgebra.single_mul_single, one_mul,
    MonoidAlgebra.coeff_mul_apply_left]
  simp

private theorem principalProjectiveFDRep_character
    {k G : Type} [Field k] [Group G] [Finite G]
    (e : MonoidAlgebra k G) (he : IsIdempotentElem e) (g : G) :
    (principalProjectiveFDRep e).character g =
      ∑ h : G, e.coeff (h⁻¹ * g⁻¹ * h) := by
  let inclusion : principalProjectiveIdeal e →ₗ[k]
      MonoidAlgebra k G :=
    (principalProjectiveIdeal e).subtype.restrictScalars k
  let leftG : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G :=
    LinearMap.mulLeft k (MonoidAlgebra.of k G g)
  let projection : MonoidAlgebra k G →ₗ[k]
      principalProjectiveIdeal e :=
    (principalProjectiveProjection e).restrictScalars k
  have hleft : (projection.comp leftG).comp inclusion =
      principalProjectiveRepresentation e g := by
    apply LinearMap.ext
    intro x
    exact principalProjectiveProjection_subtype e he
      (principalProjectiveRepresentation e g x)
  have hambient : inclusion.comp (projection.comp leftG) =
      (LinearMap.mulRight k e).comp leftG := by
    rfl
  rw [FDRep.character]
  change LinearMap.trace k (principalProjectiveIdeal e)
      (principalProjectiveRepresentation e g) = _
  rw [← hleft, LinearMap.trace_comp_comm', hambient]
  exact groupAlgebra_trace_mulRight_mulLeft g e

private noncomputable def brauerIrrepFractionProjectiveIdempotent
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G) :
    MonoidAlgebra BrauerWittFractionField G :=
  MonoidAlgebra.mapRingHom G
    (algebraMap BrauerWittRing BrauerWittFractionField)
    (brauerIrrepWittProjectiveIdempotent φ)

private theorem brauerIrrepFractionProjectiveIdempotent_isIdempotent
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G) :
    IsIdempotentElem (brauerIrrepFractionProjectiveIdempotent φ) :=
  (brauerIrrepWittProjectiveIdempotent_isIdempotent φ).map
    (MonoidAlgebra.mapRingHom G
      (algebraMap BrauerWittRing BrauerWittFractionField))

private theorem fractionPrincipalProjective_character
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G) (g : G) :
    (principalProjectiveFDRep
        (brauerIrrepFractionProjectiveIdempotent φ)).character g =
      (brauerIrrepCharacteristicZeroProjectiveFDRep φ).character g := by
  rw [principalProjectiveFDRep_character
    (brauerIrrepFractionProjectiveIdempotent φ)
    (brauerIrrepFractionProjectiveIdempotent_isIdempotent φ),
    brauerIrrepCharacteristicZeroProjectiveFDRep_character]
  apply Finset.sum_congr rfl
  intro h _
  simp [brauerIrrepFractionProjectiveIdempotent]

private theorem brauerIrrepProjectiveClassFunction_star
    {G : Type} [Group G] [Finite G]
    (φ : BrauerIrrep G) (g : G) :
    star (brauerIrrepProjectiveClassFunction φ (ConjClasses.mk g)) =
      brauerIrrepProjectiveClassFunction φ (ConjClasses.mk g⁻¹) := by
  rw [brauerIrrepProjectiveClassFunction_eq_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro χ _
  rw [star_mul]
  rw [decompositionNumberAtOne_eq_compositionMultiplicity]
  rw [star_natCast]
  calc
    star (ordinaryIrrepFamily G χ (ConjClasses.mk g)) *
          (brauerCompositionMultiplicity
            (ordinaryReducedRepresentation χ) φ : ℂ) =
        (brauerCompositionMultiplicity
            (ordinaryReducedRepresentation χ) φ : ℂ) *
          star (ordinaryIrrepFamily G χ (ConjClasses.mk g)) := mul_comm _ _
    _ = (brauerCompositionMultiplicity
            (ordinaryReducedRepresentation χ) φ : ℂ) *
          ordinaryIrrepFamily G χ (ConjClasses.mk g⁻¹) := by
      exact congrArg
        (fun z : ℂ ↦
          (brauerCompositionMultiplicity
            (ordinaryReducedRepresentation χ) φ : ℂ) * z)
        (ordinaryCharacter_inv χ g).symm

private theorem projectiveClassFunction_inner_eq_fraction_hom_finrank
    {G : Type} [Group G] [Finite G]
    (φ ψ : BrauerIrrep G) :
    Representation.classFunctionInner
        (brauerIrrepProjectiveClassFunction ψ)
        (brauerIrrepProjectiveClassFunction φ) =
      brauerWittFractionFieldComplexEmbedding
        (Module.finrank BrauerWittFractionField
          (principalProjectiveFDRep
              (brauerIrrepFractionProjectiveIdempotent φ) ⟶
            principalProjectiveFDRep
              (brauerIrrepFractionProjectiveIdempotent ψ))) := by
  classical
  have hcard : (Nat.card G : BrauerWittFractionField) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := G)).ne'
  letI : Invertible (Nat.card G : BrauerWittFractionField) :=
    invertibleOfNonzero hcard
  have hscalar := FDRep.scalar_product_char_eq_finrank_equivariant
    (principalProjectiveFDRep
      (brauerIrrepFractionProjectiveIdempotent φ))
    (principalProjectiveFDRep
      (brauerIrrepFractionProjectiveIdempotent ψ))
  unfold Representation.classFunctionInner
  simp_rw [brauerIrrepProjectiveClassFunction_star]
  simp_rw [brauerIrrepProjectiveClassFunction_mk,
    brauerIrrepProjectiveCharacter]
  simp_rw [← fractionPrincipalProjective_character]
  calc
    (Nat.card G : ℂ)⁻¹ *
          ∑ x : G,
            brauerWittFractionFieldComplexEmbedding
                ((principalProjectiveFDRep
                  (brauerIrrepFractionProjectiveIdempotent ψ)).character x) *
              brauerWittFractionFieldComplexEmbedding
                ((principalProjectiveFDRep
                  (brauerIrrepFractionProjectiveIdempotent φ)).character x⁻¹) =
        brauerWittFractionFieldComplexEmbedding
          ((Nat.card G : BrauerWittFractionField)⁻¹ *
            ∑ x : G,
              (principalProjectiveFDRep
                  (brauerIrrepFractionProjectiveIdempotent ψ)).character x *
                (principalProjectiveFDRep
                  (brauerIrrepFractionProjectiveIdempotent φ)).character x⁻¹) := by
      rw [map_mul, map_inv₀, map_natCast, map_sum]
      simp only [map_mul]
    _ = _ := congrArg brauerWittFractionFieldComplexEmbedding hscalar

private noncomputable def groupAlgebraBaseChangeEquiv
    {R k G : Type} [CommRing R] [Field k] [Algebra R k] [Group G] :
    TensorProduct R k (MonoidAlgebra R G) ≃ₗ[k] MonoidAlgebra k G :=
  ((MonoidAlgebra.coeffLinearEquiv R).baseChange R k).trans
    ((TensorProduct.finsuppRight R k k R G).trans
      ((Finsupp.lcongr (Equiv.refl G)
          (TensorProduct.AlgebraTensorModule.rid R k k)).trans
        (MonoidAlgebra.coeffLinearEquiv k).symm))

private theorem groupAlgebraBaseChangeEquiv_tmul
    {R k G : Type} [CommRing R] [Field k] [Algebra R k] [Group G]
    (a : k) (x : MonoidAlgebra R G) :
    groupAlgebraBaseChangeEquiv (a ⊗ₜ[R] x) =
      a • MonoidAlgebra.mapRingHom G (algebraMap R k) x := by
  apply MonoidAlgebra.coeff_injective
  ext g
  simp [groupAlgebraBaseChangeEquiv, Algebra.smul_def, mul_comm]

private theorem groupAlgebraSandwich_baseChange_commutes
    {R k G : Type} [CommRing R] [Field k] [Algebra R k] [Group G]
    (e f : MonoidAlgebra R G) :
    (groupAlgebraBaseChangeEquiv (R := R) (k := k) (G := G)).toLinearMap.comp
        ((groupAlgebraSandwich e f).baseChange k) =
      (groupAlgebraSandwich
          (MonoidAlgebra.mapRingHom G (algebraMap R k) e)
          (MonoidAlgebra.mapRingHom G (algebraMap R k) f)).comp
        (groupAlgebraBaseChangeEquiv
          (R := R) (k := k) (G := G)).toLinearMap := by
  apply LinearMap.ext
  intro tensor
  induction tensor using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
      simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul,
        groupAlgebraSandwich_apply]
      change groupAlgebraBaseChangeEquiv
            (R := R) (k := k) (G := G) (a ⊗ₜ[R] (e * x * f)) =
        MonoidAlgebra.mapRingHom G (algebraMap R k) e *
          groupAlgebraBaseChangeEquiv
            (R := R) (k := k) (G := G) (a ⊗ₜ[R] x) *
          MonoidAlgebra.mapRingHom G (algebraMap R k) f
      rw [groupAlgebraBaseChangeEquiv_tmul,
        groupAlgebraBaseChangeEquiv_tmul, map_mul, map_mul]
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  | add x y hx hy =>
      simp only [map_add, hx, hy]

private noncomputable def rangeEquivOfConjugate
    {k M N : Type} [Field k] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N]
    (E : M ≃ₗ[k] N) (p : Module.End k M) (q : Module.End k N)
    (h : E.toLinearMap.comp p = q.comp E.toLinearMap) :
    LinearMap.range p ≃ₗ[k] LinearMap.range q := by
  let forward : LinearMap.range p →ₗ[k] LinearMap.range q :=
    { toFun := fun y ↦ ⟨E y, by
          obtain ⟨x, hx⟩ := y.property
          refine ⟨E x, ?_⟩
          calc
            q (E x) = E (p x) := (LinearMap.congr_fun h x).symm
            _ = E y := congrArg E hx⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        exact E.map_add x y
      map_smul' := by
        intro a x
        apply Subtype.ext
        exact E.map_smul a x }
  apply LinearEquiv.ofBijective forward
  constructor
  · intro x y hxy
    apply Subtype.ext
    exact E.injective (congrArg Subtype.val hxy)
  · intro y
    obtain ⟨x, hx⟩ := y.property
    let z : LinearMap.range p :=
      ⟨p (E.symm x), LinearMap.mem_range_self p (E.symm x)⟩
    refine ⟨z, ?_⟩
    apply Subtype.ext
    calc
      E (p (E.symm x)) = q (E (E.symm x)) :=
        LinearMap.congr_fun h (E.symm x)
      _ = q x := by rw [E.apply_symm_apply]
      _ = y := hx

private noncomputable def groupAlgebraSandwichBaseChangeRangeEquiv
    {R k G : Type} [CommRing R] [Field k] [Algebra R k] [Group G]
    (e f : MonoidAlgebra R G) :
    LinearMap.range ((groupAlgebraSandwich e f).baseChange k) ≃ₗ[k]
      LinearMap.range
        (groupAlgebraSandwich
          (MonoidAlgebra.mapRingHom G (algebraMap R k) e)
          (MonoidAlgebra.mapRingHom G (algebraMap R k) f)) :=
  rangeEquivOfConjugate
    (groupAlgebraBaseChangeEquiv (R := R) (k := k) (G := G))
    ((groupAlgebraSandwich e f).baseChange k)
    (groupAlgebraSandwich
      (MonoidAlgebra.mapRingHom G (algebraMap R k) e)
      (MonoidAlgebra.mapRingHom G (algebraMap R k) f))
    (groupAlgebraSandwich_baseChange_commutes e f)

private noncomputable def brauerWittProjectiveSandwich
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G) :
    Module.End BrauerWittRing (MonoidAlgebra BrauerWittRing G) :=
  groupAlgebraSandwich
    (brauerIrrepWittProjectiveIdempotent φ)
    (brauerIrrepWittProjectiveIdempotent ψ)

private theorem brauerWittProjectiveSandwich_idempotent
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G) :
    (brauerWittProjectiveSandwich φ ψ).comp
        (brauerWittProjectiveSandwich φ ψ) =
      brauerWittProjectiveSandwich φ ψ :=
  groupAlgebraSandwich_idempotent _ _
    (brauerIrrepWittProjectiveIdempotent_isIdempotent φ)
    (brauerIrrepWittProjectiveIdempotent_isIdempotent ψ)

private noncomputable def brauerWittProjectiveSandwichRangeBasisData
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G) :
    Σ n : ℕ, Module.Basis (Fin n) BrauerWittRing
      (LinearMap.range (brauerWittProjectiveSandwich φ ψ)) := by
  let basis : Module.Basis G BrauerWittRing
      (MonoidAlgebra BrauerWittRing G) :=
    Finsupp.basisSingleOne.map
      (MonoidAlgebra.coeffLinearEquiv BrauerWittRing).symm
  exact Submodule.basisOfPid
    (R := BrauerWittRing)
    (M := MonoidAlgebra BrauerWittRing G) basis
    (LinearMap.range (brauerWittProjectiveSandwich φ ψ))

private noncomputable def brauerWittProjectiveSandwichRank
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G) : ℕ :=
  (brauerWittProjectiveSandwichRangeBasisData φ ψ).1

private noncomputable def brauerWittProjectiveSandwichRangeBasis
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G) :
    Module.Basis (Fin (brauerWittProjectiveSandwichRank φ ψ))
      BrauerWittRing
      (LinearMap.range (brauerWittProjectiveSandwich φ ψ)) :=
  (brauerWittProjectiveSandwichRangeBasisData φ ψ).2

private theorem brauerWittProjectiveSandwich_baseChange_finrank
    {k G : Type} [Field k] [Algebra BrauerWittRing k]
    [Group G] [Finite G] (φ ψ : BrauerIrrep G) :
    Module.finrank k
        (LinearMap.range
          ((brauerWittProjectiveSandwich φ ψ).baseChange k)) =
      brauerWittProjectiveSandwichRank φ ψ := by
  calc
    Module.finrank k
        (LinearMap.range
          ((brauerWittProjectiveSandwich φ ψ).baseChange k)) =
        Fintype.card
          (Fin (brauerWittProjectiveSandwichRank φ ψ)) :=
      idempotent_range_finrank_baseChange_of_basis
        (brauerWittProjectiveSandwich φ ψ)
        (brauerWittProjectiveSandwich_idempotent φ ψ)
        (brauerWittProjectiveSandwichRangeBasis φ ψ)
    _ = brauerWittProjectiveSandwichRank φ ψ := Fintype.card_fin _

private theorem modularProjectiveSandwich_finrank
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G) :
    Module.finrank BrauerField
        (LinearMap.range
          (groupAlgebraSandwich
            (brauerIrrepProjectiveIdempotent φ)
            (brauerIrrepProjectiveIdempotent ψ))) =
      brauerWittProjectiveSandwichRank φ ψ := by
  letI : Algebra BrauerWittRing BrauerField :=
    brauerWittReduction.toAlgebra
  have hφ : MonoidAlgebra.mapRingHom G
        (algebraMap BrauerWittRing BrauerField)
        (brauerIrrepWittProjectiveIdempotent φ) =
      brauerIrrepProjectiveIdempotent φ := by
    change brauerWittGroupAlgebraReduction G
        (brauerIrrepWittProjectiveIdempotent φ) = _
    exact brauerIrrepWittProjectiveIdempotent_reduction φ
  have hψ : MonoidAlgebra.mapRingHom G
        (algebraMap BrauerWittRing BrauerField)
        (brauerIrrepWittProjectiveIdempotent ψ) =
      brauerIrrepProjectiveIdempotent ψ := by
    change brauerWittGroupAlgebraReduction G
        (brauerIrrepWittProjectiveIdempotent ψ) = _
    exact brauerIrrepWittProjectiveIdempotent_reduction ψ
  rw [← hφ, ← hψ,
    ← (groupAlgebraSandwichBaseChangeRangeEquiv
      (brauerIrrepWittProjectiveIdempotent φ)
      (brauerIrrepWittProjectiveIdempotent ψ)).finrank_eq]
  exact brauerWittProjectiveSandwich_baseChange_finrank φ ψ

private theorem fractionProjectiveSandwich_finrank
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G) :
    Module.finrank BrauerWittFractionField
        (LinearMap.range
          (groupAlgebraSandwich
            (brauerIrrepFractionProjectiveIdempotent φ)
            (brauerIrrepFractionProjectiveIdempotent ψ))) =
      brauerWittProjectiveSandwichRank φ ψ := by
  unfold brauerIrrepFractionProjectiveIdempotent
  rw [← (groupAlgebraSandwichBaseChangeRangeEquiv
      (k := BrauerWittFractionField)
      (brauerIrrepWittProjectiveIdempotent φ)
      (brauerIrrepWittProjectiveIdempotent ψ)).finrank_eq]
  exact brauerWittProjectiveSandwich_baseChange_finrank φ ψ

private abbrev PrincipalProjectiveTargetRepHom
    {k G : Type} [Field k] [Group G] [Finite G]
    (e f : MonoidAlgebra k G) :=
  principalProjectiveIdeal e →ₗ[MonoidAlgebra k G]
    (principalProjectiveRep f).ρ.asModule

private noncomputable def principalProjectiveTargetRepHomToIdealHom
    {k G : Type} [Field k] [Group G] [Finite G]
    (e f : MonoidAlgebra k G) :
    PrincipalProjectiveTargetRepHom e f →ₗ[k]
      PrincipalProjectiveHom e f where
  toFun F :=
    { toFun := fun x ↦ principalProjectiveModuleIdealEquiv f (F x)
      map_add' := by
        intro x y
        simp only [map_add]
      map_smul' := by
        intro a x
        rw [F.map_smul,
          principalProjectiveModuleIdealEquiv_map_smul]
        rfl }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def principalProjectiveIdealHomToTargetRepHom
    {k G : Type} [Field k] [Group G] [Finite G]
    (e f : MonoidAlgebra k G) :
    PrincipalProjectiveHom e f →ₗ[k]
      PrincipalProjectiveTargetRepHom e f where
  toFun F :=
    { toFun := fun x ↦
        (principalProjectiveModuleIdealEquiv f).symm (F x)
      map_add' := by
        intro x y
        simp only [map_add]
      map_smul' := by
        intro a x
        apply (principalProjectiveModuleIdealEquiv f).injective
        rw [principalProjectiveModuleIdealEquiv_map_smul,
          LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
          F.map_smul]
        rfl }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def principalProjectiveTargetRepHomIdealHomEquiv
    {k G : Type} [Field k] [Group G] [Finite G]
    (e f : MonoidAlgebra k G) :
    PrincipalProjectiveTargetRepHom e f ≃ₗ[k]
      PrincipalProjectiveHom e f := by
  apply LinearEquiv.ofLinear
    (principalProjectiveTargetRepHomToIdealHom e f)
    (principalProjectiveIdealHomToTargetRepHom e f)
  · apply LinearMap.ext
    intro F
    apply LinearMap.ext
    intro x
    exact (principalProjectiveModuleIdealEquiv f).symm_apply_apply (F x)
  · apply LinearMap.ext
    intro F
    apply LinearMap.ext
    intro x
    exact (principalProjectiveModuleIdealEquiv f).apply_symm_apply (F x)

noncomputable def brauerIrrepModularProjectiveRepresentation
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G) :
    Representation BrauerField G (brauerIrrepProjectiveIdeal φ) :=
  Representation.ofModule' (brauerIrrepProjectiveIdeal φ)

noncomputable def brauerIrrepModularProjectiveFDRep
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G) :
    FDRep BrauerField G :=
  FDRep.of (brauerIrrepModularProjectiveRepresentation φ)

abbrev ModularCartanHom
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G) :=
  brauerIrrepProjectiveIdeal φ →ₗ[ModularGroupAlgebra G]
    brauerIrrepProjectiveIdeal ψ

noncomputable def modularCartanEntry
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G) : ℕ :=
  Module.finrank BrauerField (ModularCartanHom φ ψ)

noncomputable def modularProjectiveHomCartanEquiv
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G) :
    ModularProjectiveHom φ (brauerIrrepModularProjectiveFDRep ψ) ≃ₗ[BrauerField]
      ModularCartanHom φ ψ := by
  unfold brauerIrrepModularProjectiveFDRep
  unfold brauerIrrepModularProjectiveRepresentation
  unfold brauerIrrepProjectiveIdeal
  exact principalProjectiveTargetRepHomIdealHomEquiv
    (brauerIrrepProjectiveIdempotent φ)
    (brauerIrrepProjectiveIdempotent ψ)

theorem modularCartanEntry_eq_compositionMultiplicity
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G) :
    modularCartanEntry φ ψ =
      brauerCompositionMultiplicity
        (brauerIrrepModularProjectiveFDRep ψ) φ := by
  rw [modularCartanEntry,
    ← (modularProjectiveHomCartanEquiv φ ψ).finrank_eq]
  exact modularProjectiveHom_finrank_eq_compositionMultiplicity φ
    (brauerIrrepModularProjectiveFDRep ψ)

private theorem modularCartanEntry_eq_sandwich_finrank
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G) :
    modularCartanEntry φ ψ =
      Module.finrank BrauerField
        (LinearMap.range
          (groupAlgebraSandwich
            (brauerIrrepProjectiveIdempotent φ)
            (brauerIrrepProjectiveIdempotent ψ))) := by
  unfold modularCartanEntry ModularCartanHom brauerIrrepProjectiveIdeal
  exact (principalProjectiveHomSandwichEquiv
    (brauerIrrepProjectiveIdempotent φ)
    (brauerIrrepProjectiveIdempotent ψ)
    (brauerIrrepProjectiveIdempotent_isIdempotent φ)
    (brauerIrrepProjectiveIdempotent_isIdempotent ψ)).finrank_eq

theorem brauerIrrepProjectiveIdempotent_sandwich_eq_zero_of_cartanEntry_eq_zero
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G)
    (hzero : modularCartanEntry φ ψ = 0)
    (a : ModularGroupAlgebra G) :
    brauerIrrepProjectiveIdempotent φ * a *
        brauerIrrepProjectiveIdempotent ψ = 0 := by
  rw [modularCartanEntry_eq_sandwich_finrank] at hzero
  let y : LinearMap.range
      (groupAlgebraSandwich
        (brauerIrrepProjectiveIdempotent φ)
        (brauerIrrepProjectiveIdempotent ψ)) :=
    ⟨brauerIrrepProjectiveIdempotent φ * a *
        brauerIrrepProjectiveIdempotent ψ, ⟨a, rfl⟩⟩
  exact congrArg Subtype.val
    ((finrank_zero_iff_forall_zero.mp hzero) y)

theorem brauerIrrepProjectiveIdempotent_ne_zero
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G) :
    brauerIrrepProjectiveIdempotent φ ≠ 0 := by
  have hquotient : brauerIrrepQuotientIdempotent φ ≠ 0 := by
    intro hzero
    have hspan : Ideal.span {brauerIrrepQuotientIdempotent φ} = ⊥ := by
      simp [hzero]
    letI : IsSimpleModule (ModularSemisimpleQuotient G)
        (Ideal.span {brauerIrrepQuotientIdempotent φ}) :=
      brauerIrrepQuotientIdempotent_span_isSimpleModule φ
    letI : Nontrivial (Ideal.span {brauerIrrepQuotientIdempotent φ}) :=
      IsSimpleModule.nontrivial (ModularSemisimpleQuotient G)
        (Ideal.span {brauerIrrepQuotientIdempotent φ})
    have hsubsingleton :
        Subsingleton (Ideal.span {brauerIrrepQuotientIdempotent φ}) := by
      rw [hspan]
      infer_instance
    exact not_subsingleton_iff_nontrivial.mpr inferInstance hsubsingleton
  intro hzero
  apply hquotient
  rw [← brauerIrrepProjectiveIdempotent_quotient φ, hzero, map_zero]

private theorem modularCartanEntry_eq_fraction_hom_finrank
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G) :
    modularCartanEntry φ ψ =
      Module.finrank BrauerWittFractionField
        (principalProjectiveFDRep
            (brauerIrrepFractionProjectiveIdempotent φ) ⟶
          principalProjectiveFDRep
            (brauerIrrepFractionProjectiveIdempotent ψ)) := by
  calc
    modularCartanEntry φ ψ =
        Module.finrank BrauerField
          (LinearMap.range
            (groupAlgebraSandwich
              (brauerIrrepProjectiveIdempotent φ)
              (brauerIrrepProjectiveIdempotent ψ))) :=
      modularCartanEntry_eq_sandwich_finrank φ ψ
    _ = brauerWittProjectiveSandwichRank φ ψ :=
      modularProjectiveSandwich_finrank φ ψ
    _ = Module.finrank BrauerWittFractionField
          (LinearMap.range
            (groupAlgebraSandwich
              (brauerIrrepFractionProjectiveIdempotent φ)
              (brauerIrrepFractionProjectiveIdempotent ψ))) :=
      (fractionProjectiveSandwich_finrank φ ψ).symm
    _ = Module.finrank BrauerWittFractionField
          (principalProjectiveFDRep
              (brauerIrrepFractionProjectiveIdempotent φ) ⟶
            principalProjectiveFDRep
              (brauerIrrepFractionProjectiveIdempotent ψ)) :=
      (principalProjectiveFDRep_hom_finrank _ _
        (brauerIrrepFractionProjectiveIdempotent_isIdempotent φ)
        (brauerIrrepFractionProjectiveIdempotent_isIdempotent ψ)).symm

theorem modularCartanEntry_cast_eq_projectiveClassFunction_inner
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G) :
    (modularCartanEntry φ ψ : ℂ) =
      Representation.classFunctionInner
        (brauerIrrepProjectiveClassFunction ψ)
        (brauerIrrepProjectiveClassFunction φ) := by
  rw [projectiveClassFunction_inner_eq_fraction_hom_finrank,
    ← modularCartanEntry_eq_fraction_hom_finrank]
  exact (map_natCast brauerWittFractionFieldComplexEmbedding
    (modularCartanEntry φ ψ)).symm

private theorem classFunctionInner_sum_right
    {G : Type} {ι : Type*} [Group G] [Finite G] [Fintype ι]
    (a : ι → ℂ) (f : ι → Representation.ClassFunction G)
    (ψ : Representation.ClassFunction G) :
    Representation.classFunctionInner ψ (∑ i, a i • f i) =
      ∑ i, star (a i) * Representation.classFunctionInner ψ (f i) := by
  classical
  unfold Representation.classFunctionInner
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum,
    star_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro x _
  ring

private theorem projectiveClassFunction_inner_eq_decomposition_sum
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G) :
    Representation.classFunctionInner
        (brauerIrrepProjectiveClassFunction ψ)
        (brauerIrrepProjectiveClassFunction φ) =
      ∑ χ : OrdinaryIrrep G,
        decompositionNumberAtOne χ φ *
          decompositionNumberAtOne χ ψ := by
  rw [brauerIrrepProjectiveClassFunction_eq_sum φ]
  calc
    Representation.classFunctionInner
        (brauerIrrepProjectiveClassFunction ψ)
        (∑ χ : OrdinaryIrrep G,
          decompositionNumberAtOne χ φ • ordinaryIrrepFamily G χ) =
      ∑ χ : OrdinaryIrrep G,
        star (decompositionNumberAtOne χ φ) *
          Representation.classFunctionInner
            (brauerIrrepProjectiveClassFunction ψ)
            (ordinaryIrrepFamily G χ) :=
      classFunctionInner_sum_right (G := G) (ι := OrdinaryIrrep G)
        (fun χ : OrdinaryIrrep G ↦ decompositionNumberAtOne χ φ)
        (ordinaryIrrepFamily G)
        (brauerIrrepProjectiveClassFunction ψ)
    _ = ∑ χ : OrdinaryIrrep G,
        decompositionNumberAtOne χ φ *
          decompositionNumberAtOne χ ψ := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [brauerIrrepProjectiveClassFunction_inner]
      rw [decompositionNumberAtOne_eq_compositionMultiplicity,
        star_natCast]

theorem modularCartanEntry_eq_decomposition_sum
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G) :
    (modularCartanEntry φ ψ : ℂ) =
      ∑ χ : OrdinaryIrrep G,
        decompositionNumberAtOne χ φ *
          decompositionNumberAtOne χ ψ := by
  rw [modularCartanEntry_cast_eq_projectiveClassFunction_inner,
    projectiveClassFunction_inner_eq_decomposition_sum]

end

end Submission
