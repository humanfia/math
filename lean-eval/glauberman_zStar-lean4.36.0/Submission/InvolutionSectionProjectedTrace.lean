import Submission.OrdinaryPrimitiveConvolution
import Submission.DadeSectionFilterReduction

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

noncomputable def ordinaryPowersCentralizerElement
    {G : Type} [Group G] (t : G) :
    Subgroup.centralizer (Subgroup.zpowers t : Set G) :=
  ⟨t, by
    rw [centralizer_zpowers_eq_centralizer_singleton]
    exact (ordinaryInvolutionCentralizerElement t).property⟩

theorem transportedOrdinaryPrimitiveIdempotentComplex_eq_domCongr
    {G : Type} [Group G] [Finite G]
    (t : G)
    (ψ : OrdinaryIrrep
      (Subgroup.centralizer (Subgroup.zpowers t : Set G))) :
    transportedOrdinaryPrimitiveIdempotentComplex t ψ =
      MonoidAlgebra.domCongr ℂ ℂ
        (MulEquiv.subgroupCongr
          (centralizer_zpowers_eq_centralizer_singleton t))
        (complexifiedOrdinaryPrimitiveIdempotent ψ) := by
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro g
  simp [transportedOrdinaryPrimitiveIdempotentComplex,
    complexifiedOrdinaryPrimitiveIdempotent,
    MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_domCongr]

theorem ordinaryRepresentation_groupAlgebraAction_domCongr_centralizer
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (a : MonoidAlgebra ℂ
      (Subgroup.centralizer (Subgroup.zpowers t : Set G))) :
    representationGroupAlgebraActionOf
        ((FDRep.ρ χ.rep).comp
          (Subgroup.centralizer ({t} : Set G)).subtype)
        (MonoidAlgebra.domCongr ℂ ℂ
          (MulEquiv.subgroupCongr
            (centralizer_zpowers_eq_centralizer_singleton t)) a) =
      representationGroupAlgebraActionOf
        ((FDRep.ρ χ.rep).comp
          (Subgroup.centralizer (Subgroup.zpowers t : Set G)).subtype) a := by
  let e := MulEquiv.subgroupCongr
    (centralizer_zpowers_eq_centralizer_singleton t)
  induction a using MonoidAlgebra.induction_on with
  | of g =>
      simp only [MonoidAlgebra.of_apply, MonoidAlgebra.domCongr_single,
        representationGroupAlgebraActionOf,
        Representation.asAlgebraHom_single, one_smul, MonoidHom.comp_apply]
      rfl
  | add left right hleft hright =>
      rw [map_add, map_add, map_add, hleft, hright]
  | smul r element helement =>
      rw [map_smul, map_smul, map_smul, helement]

theorem trace_mul_groupAlgebraAction_eq_classFunctionPairing
    {H V : Type} [Group H] [Finite H]
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ρ : Representation ℂ H V) (T : Module.End ℂ V)
    (f : Representation.ClassFunction H)
    (htrace : ∀ h,
      LinearMap.trace ℂ V (T * ρ h) = f (ConjClasses.mk h))
    (a : MonoidAlgebra ℂ H) :
    LinearMap.trace ℂ V (T * representationGroupAlgebraActionOf ρ a) =
      classFunctionGroupAlgebraPairing f a := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
      classical
      simp only [MonoidAlgebra.of_apply, representationGroupAlgebraActionOf,
        Representation.asAlgebraHom_single, one_smul,
        classFunctionGroupAlgebraPairing,
        MonoidAlgebra.coeff_single, Finsupp.single_apply,
        ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
      exact htrace g
  | add left right hleft hright =>
      rw [map_add, mul_add, map_add, hleft, hright]
      simp only [classFunctionGroupAlgebraPairing,
        MonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul,
        Finset.sum_add_distrib]
  | smul r element helement =>
      rw [map_smul]
      rw [mul_smul_comm, map_smul, helement]
      simp only [classFunctionGroupAlgebraPairing,
        MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
        mul_assoc, Finset.mul_sum]

theorem ordinarySection_pairing_eq_involution_mul_action_trace
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (a : MonoidAlgebra ℂ
      (Subgroup.centralizer (Subgroup.zpowers t : Set G))) :
    classFunctionGroupAlgebraPairing
        (ordinarySectionFullClassFunction χ t) a =
      LinearMap.trace ℂ χ.rep
        ((FDRep.ρ χ.rep) t *
          representationGroupAlgebraActionOf
            ((FDRep.ρ χ.rep).comp
              (Subgroup.centralizer (Subgroup.zpowers t : Set G)).subtype) a) := by
  apply Eq.symm
  apply trace_mul_groupAlgebraAction_eq_classFunctionPairing
  intro h
  change LinearMap.trace ℂ χ.rep
      ((FDRep.ρ χ.rep) t * (FDRep.ρ χ.rep) (h : G)) =
    χ.character (t * (h : G))
  rw [← map_mul]
  rfl

set_option maxHeartbeats 2000000 in
theorem ordinaryCentralizerComplex_projected_trace_eq_sectionCoefficient
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (ψ : OrdinaryIrrep
      (Subgroup.centralizer (Subgroup.zpowers t : Set G)))
    (v : Subgroup.centralizer (Subgroup.zpowers t : Set G)) :
    LinearMap.trace ℂ χ.rep
        ((FDRep.ρ χ.rep)
            (((ordinaryInvolutionCentralizerElement t) *
              (MulEquiv.subgroupCongr
                (centralizer_zpowers_eq_centralizer_singleton t)) v :
              Subgroup.centralizer ({t} : Set G)) : G) *
          representationGroupAlgebraActionOf
            ((FDRep.ρ χ.rep).comp
              (Subgroup.centralizer ({t} : Set G)).subtype)
            (transportedOrdinaryPrimitiveIdempotentComplex t ψ)) =
      ordinarySectionInnerCoefficient χ t ψ * ψ.character v := by
  let Hpow := Subgroup.centralizer (Subgroup.zpowers t : Set G)
  let Hsingle := Subgroup.centralizer ({t} : Set G)
  let e : Hpow ≃* Hsingle := MulEquiv.subgroupCongr
    (centralizer_zpowers_eq_centralizer_singleton t)
  let ρpow := (FDRep.ρ χ.rep).comp Hpow.subtype
  let ρsingle := (FDRep.ρ χ.rep).comp Hsingle.subtype
  let primitive := complexifiedOrdinaryPrimitiveIdempotent ψ
  let a := MonoidAlgebra.single v 1 * primitive
  have hprimitive : transportedOrdinaryPrimitiveIdempotentComplex t ψ =
      MonoidAlgebra.domCongr ℂ ℂ e primitive :=
    transportedOrdinaryPrimitiveIdempotentComplex_eq_domCongr t ψ
  have hactionTransport : representationGroupAlgebraActionOf ρsingle
        (transportedOrdinaryPrimitiveIdempotentComplex t ψ) =
      representationGroupAlgebraActionOf ρpow primitive := by
    rw [hprimitive]
    exact ordinaryRepresentation_groupAlgebraAction_domCongr_centralizer χ t primitive
  have hsingle : representationGroupAlgebraActionOf ρpow
      (MonoidAlgebra.single v 1) = ρpow v := by
    simp [representationGroupAlgebraActionOf]
  have hgroup :
      (((ordinaryInvolutionCentralizerElement t) * e v : Hsingle) : G) =
        t * (v : G) := by
    rfl
  have hleft :
      (FDRep.ρ χ.rep)
          (((ordinaryInvolutionCentralizerElement t) * e v : Hsingle) : G) *
        representationGroupAlgebraActionOf ρsingle
          (transportedOrdinaryPrimitiveIdempotentComplex t ψ) =
      (FDRep.ρ χ.rep) t *
        representationGroupAlgebraActionOf ρpow a := by
    rw [hgroup, map_mul, hactionTransport]
    dsimp only [a]
    rw [map_mul, hsingle]
    exact mul_assoc _ _ _
  calc
    LinearMap.trace ℂ χ.rep
        ((FDRep.ρ χ.rep)
            (((ordinaryInvolutionCentralizerElement t) * e v : Hsingle) : G) *
          representationGroupAlgebraActionOf ρsingle
            (transportedOrdinaryPrimitiveIdempotentComplex t ψ)) =
      LinearMap.trace ℂ χ.rep
        ((FDRep.ρ χ.rep) t *
          representationGroupAlgebraActionOf ρpow a) :=
      congrArg (LinearMap.trace ℂ χ.rep) hleft
    _ = classFunctionGroupAlgebraPairing
        (ordinarySectionFullClassFunction χ t) a :=
      (ordinarySection_pairing_eq_involution_mul_action_trace χ t a).symm
    _ = Representation.classFunctionInner
          (ordinarySectionFullClassFunction χ t)
          (ordinaryIrrepFamily Hpow ψ) * ψ.character v :=
      classFunctionGroupAlgebraPairing_single_mul_primitive
        (ordinarySectionFullClassFunction χ t) ψ v
    _ = ordinarySectionInnerCoefficient χ t ψ * ψ.character v := rfl

end

end Submission
