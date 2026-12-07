import Submission.BrauerProjectiveRank
import Submission.OrdinaryCharacters
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Trace

namespace Submission
open CategoryTheory
noncomputable section

set_option synthInstance.maxHeartbeats 200000
attribute [local instance] Fintype.ofFinite
local instance {α : Type*} : DecidableEq α := Classical.decEq α
open scoped BigOperators

universe u v w t

noncomputable def brauerIrrepProjectiveClassFunction
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G) :
    Representation.ClassFunction G :=
  Representation.classFunctionOfInvariant
    (brauerIrrepProjectiveCharacter φ) (by
      intro g h
      calc
        brauerIrrepProjectiveCharacter φ (h * g * h⁻¹) =
            brauerIrrepProjectiveCharacter φ (h⁻¹ * (h * g)) := by
          simpa only [mul_assoc] using
            (brauerIrrepProjectiveCharacter_mul_comm φ (h * g) h⁻¹).symm
        _ = brauerIrrepProjectiveCharacter φ g := by simp)

@[simp]
theorem brauerIrrepProjectiveClassFunction_mk
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G) (g : G) :
    brauerIrrepProjectiveClassFunction φ (ConjClasses.mk g) =
      brauerIrrepProjectiveCharacter φ g :=
  rfl

noncomputable def brauerIrrepComplexProjectiveIdempotent
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G) :
    MonoidAlgebra ℂ G :=
  MonoidAlgebra.mapRingHom G brauerWittComplexEmbedding
    (brauerIrrepWittProjectiveIdempotent φ)

private theorem representationGroupAlgebraAction_trace
    {G : Type} [Group G] [Finite G] (V : FDRep ℂ G)
    (a : MonoidAlgebra ℂ G) :
    LinearMap.trace ℂ V (representationGroupAlgebraAction V a) =
      ∑ g : G, a.coeff g * V.character g := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
      classical
      simp only [MonoidAlgebra.of_apply, representationGroupAlgebraAction,
        Representation.asAlgebraHom_single, one_smul, FDRep.character,
        MonoidAlgebra.coeff_single, Finsupp.single_apply,
        ite_mul, one_mul, zero_mul,
        Fintype.sum_ite_eq]
  | add left right hleft hright =>
      rw [map_add, map_add, hleft, hright]
      simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul,
        Finset.sum_add_distrib]
  | smul r element helement =>
      rw [map_smul, map_smul]
      change r * (LinearMap.trace ℂ V)
          (representationGroupAlgebraAction V element) = _
      rw [helement, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      simp [smul_eq_mul, mul_assoc]

private theorem projective_inner_sum_reindex
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) (h : G) :
    ∑ g : G,
        brauerWittComplexEmbedding
            ((brauerIrrepWittProjectiveIdempotent φ).coeff
              (h⁻¹ * g⁻¹ * h)) *
          χ.character g⁻¹ =
      ∑ k : G,
        brauerWittComplexEmbedding
            ((brauerIrrepWittProjectiveIdempotent φ).coeff k) *
          χ.character k := by
  let e : G ≃ G := (Equiv.inv G).trans (MulAut.conj h⁻¹).toEquiv
  calc
    ∑ g : G,
        brauerWittComplexEmbedding
            ((brauerIrrepWittProjectiveIdempotent φ).coeff
              (h⁻¹ * g⁻¹ * h)) *
          χ.character g⁻¹ =
        ∑ g : G,
          brauerWittComplexEmbedding
              ((brauerIrrepWittProjectiveIdempotent φ).coeff (e g)) *
            χ.character (e g) := by
      apply Finset.sum_congr rfl
      intro g _
      dsimp only [e, Equiv.trans_apply, Equiv.inv_apply,
        MulEquiv.toEquiv_eq_coe]
      change brauerWittComplexEmbedding
          ((brauerIrrepWittProjectiveIdempotent φ).coeff
            (h⁻¹ * g⁻¹ * h)) * χ.character g⁻¹ =
        brauerWittComplexEmbedding
          ((brauerIrrepWittProjectiveIdempotent φ).coeff
            ((MulAut.conj h⁻¹) g⁻¹)) *
          χ.character ((MulAut.conj h⁻¹) g⁻¹)
      rw [MulAut.conj_apply, inv_inv]
      change _ * χ.rep.character g⁻¹ =
        _ * χ.rep.character (h⁻¹ * g⁻¹ * h)
      have hcharacter : χ.rep.character g⁻¹ =
          χ.rep.character (h⁻¹ * g⁻¹ * h) := by
        simpa using (FDRep.char_conj χ.rep g⁻¹ h⁻¹).symm
      exact congrArg
        (fun z => brauerWittComplexEmbedding
          ((brauerIrrepWittProjectiveIdempotent φ).coeff
            (h⁻¹ * g⁻¹ * h)) * z)
        hcharacter
    _ = ∑ k : G,
        brauerWittComplexEmbedding
            ((brauerIrrepWittProjectiveIdempotent φ).coeff k) *
          χ.character k :=
      Equiv.sum_comp e (fun k : G ↦
        brauerWittComplexEmbedding
            ((brauerIrrepWittProjectiveIdempotent φ).coeff k) *
          χ.character k)

private theorem brauerIrrepProjectiveClassFunction_inner_eq_coeff_sum
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) :
    Representation.classFunctionInner
        (brauerIrrepProjectiveClassFunction φ) (ordinaryIrrepFamily G χ) =
      ∑ k : G,
        brauerWittComplexEmbedding
            ((brauerIrrepWittProjectiveIdempotent φ).coeff k) *
          χ.character k := by
  classical
  rw [Representation.classFunctionInner]
  simp only [brauerIrrepProjectiveClassFunction_mk]
  simp_rw [← OrdinaryIrrep.character_eq_family χ]
  simp_rw [brauerIrrepProjectiveCharacter_apply]
  simp_rw [Finset.sum_mul]
  simp_rw [← ordinaryCharacter_inv χ]
  rw [Finset.sum_comm]
  simp_rw [projective_inner_sum_reindex χ φ]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    ← Nat.card_eq_fintype_card]
  have hcard : (Nat.card G : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := G)).ne'
  field_simp

private theorem brauerIrrepProjectiveClassFunction_inner_eq_trace
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) :
    Representation.classFunctionInner
        (brauerIrrepProjectiveClassFunction φ) (ordinaryIrrepFamily G χ) =
      LinearMap.trace ℂ χ.rep
        (representationGroupAlgebraAction χ.rep
          (brauerIrrepComplexProjectiveIdempotent φ)) := by
  rw [brauerIrrepProjectiveClassFunction_inner_eq_coeff_sum,
    representationGroupAlgebraAction_trace]
  apply Finset.sum_congr rfl
  intro g _
  rw [brauerIrrepComplexProjectiveIdempotent,
    MonoidAlgebra.coeff_mapRingHom]
  rfl


private theorem stableLatticeScalarExtensionEquiv_conj_groupAlgebraAction
    {R K V G : Type} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Group G]
    [AddCommGroup V] [Module K V] [Module R V]
    [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ)
    (a : MonoidAlgebra R G) :
    (stableLatticeScalarExtensionEquiv ρ L).conj
        ((stableLatticeGroupAlgebraAction ρ L a).baseChange K) =
      representationGroupAlgebraActionOf (linearEquivRepresentation ρ)
        (MonoidAlgebra.mapRingHom G (algebraMap R K) a) := by
  rw [← stableLatticeReduction_groupAlgebraAction_eq_baseChange]
  apply LinearMap.ext
  intro x
  induction a using MonoidAlgebra.induction_on with
  | of g =>
      simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mapRingHom_single,
        map_one, representationGroupAlgebraActionOf,
        Representation.asAlgebraHom_single, one_smul]
      change stableLatticeScalarExtensionEquiv ρ L
          (stableLatticeReductionEndRepresentation (k := K) ρ L g
            ((stableLatticeScalarExtensionEquiv ρ L).symm x)) = ρ g x
      calc
        stableLatticeScalarExtensionEquiv ρ L
            (stableLatticeReductionEndRepresentation (k := K) ρ L g
              ((stableLatticeScalarExtensionEquiv ρ L).symm x)) =
            stableLatticeScalarExtensionEquiv ρ L
              (stableLatticeReductionRepresentation (k := K) ρ L g
                ((stableLatticeScalarExtensionEquiv ρ L).symm x)) := rfl
        _ = ρ g (stableLatticeScalarExtensionEquiv ρ L
              ((stableLatticeScalarExtensionEquiv ρ L).symm x)) :=
          stableLatticeScalarExtensionEquiv_intertwines ρ L g _
        _ = ρ g x := by simp
  | add left right hleft hright =>
      simp only [map_add, LinearMap.add_apply, hleft, hright]
  | smul r element helement =>
      have hmap : MonoidAlgebra.mapRingHom G (algebraMap R K)
          (r • element) = algebraMap R K r •
            MonoidAlgebra.mapRingHom G (algebraMap R K) element := by
        ext g
        simp [Algebra.smul_def]
      rw [hmap, map_smul, map_smul, map_smul,
        LinearMap.smul_apply, LinearMap.smul_apply]
      exact congrArg (fun y => algebraMap R K r • y) helement

private theorem representationGroupAlgebraActionOf_trace_map
    {R S V W ι G : Type}
    [Field R] [Field S] [Group G]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module S W]
    [Fintype ι]
    (f : R →+* S) (ρ : Representation R G V)
    (σ : Representation S G W) (basisV : Module.Basis ι R V)
    (basisW : Module.Basis ι S W)
    (hmatrix : ∀ g,
      (LinearMap.toMatrix basisV basisV (ρ g)).map f =
        LinearMap.toMatrix basisW basisW (σ g))
    (a : MonoidAlgebra R G) :
    f (LinearMap.trace R V (representationGroupAlgebraActionOf ρ a)) =
      LinearMap.trace S W
        (representationGroupAlgebraActionOf σ
          (MonoidAlgebra.mapRingHom G f a)) := by
  rw [LinearMap.trace_eq_matrix_trace R basisV,
    LinearMap.trace_eq_matrix_trace S basisW]
  have haction := representationGroupAlgebraActionOf_toMatrix_map
    f ρ σ basisV basisW hmatrix a
  rw [← haction]
  simp [Matrix.trace, map_sum]

private theorem idempotent_trace_eq_finrank_range
    {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    [Module.Finite K M] (f : Module.End K M) (hf : IsIdempotentElem f) :
    LinearMap.trace K M f = (Module.finrank K (LinearMap.range f) : K) := by
  letI : Module.Free K (LinearMap.range f) :=
    @Module.Free.of_divisionRing K (LinearMap.range f)
      (inferInstance : DivisionRing K)
      (inferInstance : AddCommGroup (LinearMap.range f))
      (inferInstance : Module K (LinearMap.range f))
  letI : Module.Finite K (LinearMap.range f) :=
    Module.Finite.of_injective (LinearMap.range f).subtype
      (LinearMap.range f).injective_subtype
  letI : Module.Free K (LinearMap.ker f) :=
    @Module.Free.of_divisionRing K (LinearMap.ker f)
      (inferInstance : DivisionRing K)
      (inferInstance : AddCommGroup (LinearMap.ker f))
      (inferInstance : Module K (LinearMap.ker f))
  letI : Module.Finite K (LinearMap.ker f) :=
    Module.Finite.of_injective (LinearMap.ker f).subtype
      (LinearMap.ker f).injective_subtype
  have hprojection : LinearMap.IsProj (LinearMap.range f) f := by
    constructor
    · intro x
      exact ⟨x, rfl⟩
    · intro x hx
      obtain ⟨y, rfl⟩ := hx
      exact LinearMap.congr_fun hf y
  exact hprojection.trace

private noncomputable def ordinaryRepresentationFieldWittProjectiveIdempotent
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) :
    MonoidAlgebra (OrdinaryRepresentationField χ) G := by
  letI : Algebra (OrdinaryCoefficientRing χ)
      (OrdinaryRepresentationField χ) :=
    brauerRamifiedRing_algebra (OrdinaryRepresentationField χ)
  exact MonoidAlgebra.mapRingHom G
    (algebraMap (OrdinaryCoefficientRing χ)
      (OrdinaryRepresentationField χ))
    (ordinaryCoefficientRingWittProjectiveIdempotent χ φ)

private noncomputable def ordinaryRepresentationFieldProjectiveEndomorphism
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) :
    Module.End (OrdinaryRepresentationField χ) (OrdinaryDescendedSpace χ) :=
  representationGroupAlgebraActionOf
    (linearEquivRepresentation (ordinaryDescendedRepresentation χ))
    (ordinaryRepresentationFieldWittProjectiveIdempotent χ φ)

private noncomputable def ordinaryStableLatticeProjectiveFractionEndomorphism
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) := by
  letI : Algebra (OrdinaryCoefficientRing χ)
      (OrdinaryRepresentationField χ) :=
    brauerRamifiedRing_algebra (OrdinaryRepresentationField χ)
  exact (ordinaryStableLatticeProjectiveEndomorphism χ φ).baseChange
    (OrdinaryRepresentationField χ)

private theorem ordinaryStableLatticeProjectiveFractionEndomorphism_idempotent
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) :
    IsIdempotentElem
      (ordinaryStableLatticeProjectiveFractionEndomorphism χ φ) := by
  letI : Algebra (OrdinaryCoefficientRing χ)
      (OrdinaryRepresentationField χ) :=
    brauerRamifiedRing_algebra (OrdinaryRepresentationField χ)
  unfold ordinaryStableLatticeProjectiveFractionEndomorphism
  change ((ordinaryStableLatticeProjectiveEndomorphism χ φ).baseChange
      (OrdinaryRepresentationField χ)).comp
        ((ordinaryStableLatticeProjectiveEndomorphism χ φ).baseChange
          (OrdinaryRepresentationField χ)) = _
  rw [← LinearMap.baseChange_comp,
    ordinaryStableLatticeProjectiveEndomorphism_idempotent]

private theorem ordinaryStableLatticeProjectiveFractionEndomorphism_finrank
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) :
    Module.finrank (OrdinaryRepresentationField χ)
        (LinearMap.range
          (ordinaryStableLatticeProjectiveFractionEndomorphism χ φ)) =
      ordinaryStableLatticeProjectiveRank χ φ := by
  letI : Algebra (OrdinaryCoefficientRing χ)
      (OrdinaryRepresentationField χ) :=
    brauerRamifiedRing_algebra (OrdinaryRepresentationField χ)
  unfold ordinaryStableLatticeProjectiveFractionEndomorphism
  exact ordinaryStableLatticeProjectiveFractionRange_finrank χ φ

private theorem ordinaryStableLatticeProjectiveFractionEndomorphism_trace
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) :
    LinearMap.trace (OrdinaryRepresentationField χ) _
        (ordinaryStableLatticeProjectiveFractionEndomorphism χ φ) =
      (ordinaryStableLatticeProjectiveRank χ φ :
        OrdinaryRepresentationField χ) := by
  letI : Algebra (OrdinaryCoefficientRing χ)
      (OrdinaryRepresentationField χ) :=
    brauerRamifiedRing_algebra (OrdinaryRepresentationField χ)
  let scalarExtensionEquiv := stableLatticeScalarExtensionEquiv
    (ordinaryDescendedRepresentation χ) (ordinaryStableLattice χ)
  letI : Module.Finite (OrdinaryRepresentationField χ) _ :=
    Module.Finite.equiv scalarExtensionEquiv.symm
  rw [idempotent_trace_eq_finrank_range
      (ordinaryStableLatticeProjectiveFractionEndomorphism χ φ)
      (ordinaryStableLatticeProjectiveFractionEndomorphism_idempotent χ φ),
    ordinaryStableLatticeProjectiveFractionEndomorphism_finrank]

private theorem ordinaryRepresentationFieldProjectiveEndomorphism_eq_conj
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) :
    ordinaryRepresentationFieldProjectiveEndomorphism χ φ =
      (stableLatticeScalarExtensionEquiv
        (ordinaryDescendedRepresentation χ) (ordinaryStableLattice χ)).conj
        ((ordinaryStableLatticeProjectiveEndomorphism χ φ).baseChange
          (OrdinaryRepresentationField χ)) := by
  letI : Algebra (OrdinaryCoefficientRing χ)
      (OrdinaryRepresentationField χ) :=
    brauerRamifiedRing_algebra (OrdinaryRepresentationField χ)
  unfold ordinaryRepresentationFieldProjectiveEndomorphism
  exact (@stableLatticeScalarExtensionEquiv_conj_groupAlgebraAction
    (OrdinaryCoefficientRing χ) (OrdinaryRepresentationField χ)
    (OrdinaryDescendedSpace χ) G
    (inferInstance : CommRing (OrdinaryCoefficientRing χ))
    (inferInstance : IsDomain (OrdinaryCoefficientRing χ))
    (inferInstance : Field (OrdinaryRepresentationField χ))
    (brauerRamifiedRing_algebra (OrdinaryRepresentationField χ))
    (brauerRamifiedRing_isFractionRing (OrdinaryRepresentationField χ))
    (inferInstance : Group G)
    (inferInstance : AddCommGroup (OrdinaryDescendedSpace χ))
    (inferInstance : Module (OrdinaryRepresentationField χ)
      (OrdinaryDescendedSpace χ))
    (ordinaryDescendedSpace_module χ)
    (ordinaryDescendedSpace_scalarTower χ)
    (ordinaryDescendedRepresentation χ) (ordinaryStableLattice χ)
    (ordinaryCoefficientRingWittProjectiveIdempotent χ φ)).symm

private theorem ordinaryRepresentationField_projectiveAction_trace
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) :
    LinearMap.trace (OrdinaryRepresentationField χ) (OrdinaryDescendedSpace χ)
        (ordinaryRepresentationFieldProjectiveEndomorphism χ φ) =
      (ordinaryStableLatticeProjectiveRank χ φ :
        OrdinaryRepresentationField χ) := by
  letI : Algebra (OrdinaryCoefficientRing χ)
      (OrdinaryRepresentationField χ) :=
    brauerRamifiedRing_algebra (OrdinaryRepresentationField χ)
  calc
    LinearMap.trace (OrdinaryRepresentationField χ) (OrdinaryDescendedSpace χ)
        (ordinaryRepresentationFieldProjectiveEndomorphism χ φ) =
      LinearMap.trace (OrdinaryRepresentationField χ) (OrdinaryDescendedSpace χ)
        ((stableLatticeScalarExtensionEquiv
          (ordinaryDescendedRepresentation χ) (ordinaryStableLattice χ)).conj
          (ordinaryStableLatticeProjectiveFractionEndomorphism χ φ)) := by
      exact congrArg
        (LinearMap.trace (OrdinaryRepresentationField χ)
          (OrdinaryDescendedSpace χ))
        (ordinaryRepresentationFieldProjectiveEndomorphism_eq_conj χ φ)
    _ = LinearMap.trace (OrdinaryRepresentationField χ) _
        (ordinaryStableLatticeProjectiveFractionEndomorphism χ φ) :=
      LinearMap.trace_conj' _ _
    _ = (ordinaryStableLatticeProjectiveRank χ φ :
        OrdinaryRepresentationField χ) :=
      ordinaryStableLatticeProjectiveFractionEndomorphism_trace χ φ


private noncomputable def ordinaryAlgebraicClosureWittProjectiveIdempotent
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) :
    MonoidAlgebra BrauerWittAlgebraicClosure G :=
  MonoidAlgebra.mapRingHom G
    (algebraMap (OrdinaryRepresentationField χ)
      BrauerWittAlgebraicClosure)
    (ordinaryRepresentationFieldWittProjectiveIdempotent χ φ)

private noncomputable def ordinaryAlgebraicClosureProjectiveEndomorphism
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) :
    Module.End BrauerWittAlgebraicClosure
      (OrdinaryWittIndex χ → BrauerWittAlgebraicClosure) :=
  representationGroupAlgebraActionOf
    (linearEquivRepresentation (ordinaryWittRepresentation χ))
    (ordinaryAlgebraicClosureWittProjectiveIdempotent χ φ)

private theorem ordinaryAlgebraicClosure_projectiveAction_trace
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) :
    LinearMap.trace BrauerWittAlgebraicClosure
        (OrdinaryWittIndex χ → BrauerWittAlgebraicClosure)
        (ordinaryAlgebraicClosureProjectiveEndomorphism χ φ) =
      (ordinaryStableLatticeProjectiveRank χ φ :
        BrauerWittAlgebraicClosure) := by
  have htrace := representationGroupAlgebraActionOf_trace_map
    (algebraMap (OrdinaryRepresentationField χ)
      BrauerWittAlgebraicClosure)
    (linearEquivRepresentation (ordinaryDescendedRepresentation χ))
    (linearEquivRepresentation (ordinaryWittRepresentation χ))
    (Pi.basisFun (OrdinaryRepresentationField χ) (OrdinaryWittIndex χ))
    (Pi.basisFun BrauerWittAlgebraicClosure (OrdinaryWittIndex χ))
    (fun g ↦ by
      change (LinearMap.toMatrix
          (Pi.basisFun (OrdinaryRepresentationField χ) (OrdinaryWittIndex χ))
          (Pi.basisFun (OrdinaryRepresentationField χ) (OrdinaryWittIndex χ))
          (ordinaryDescendedRepresentation χ g).toLinearMap).map
            (algebraMap (OrdinaryRepresentationField χ)
              BrauerWittAlgebraicClosure) =
        LinearMap.toMatrix
          (Pi.basisFun BrauerWittAlgebraicClosure (OrdinaryWittIndex χ))
          (Pi.basisFun BrauerWittAlgebraicClosure (OrdinaryWittIndex χ))
          (ordinaryWittRepresentation χ g).toLinearMap
      exact descendedRepresentation_toMatrix_map
        (ordinaryWittRepresentation χ)
        (Pi.basisFun BrauerWittAlgebraicClosure (OrdinaryWittIndex χ)) g)
    (ordinaryRepresentationFieldWittProjectiveIdempotent χ φ)
  change algebraMap (OrdinaryRepresentationField χ)
      BrauerWittAlgebraicClosure
        (LinearMap.trace (OrdinaryRepresentationField χ)
          (OrdinaryDescendedSpace χ)
          (ordinaryRepresentationFieldProjectiveEndomorphism χ φ)) =
    LinearMap.trace BrauerWittAlgebraicClosure
      (OrdinaryWittIndex χ → BrauerWittAlgebraicClosure)
      (ordinaryAlgebraicClosureProjectiveEndomorphism χ φ) at htrace
  rw [ordinaryRepresentationField_projectiveAction_trace] at htrace
  simpa using htrace.symm


private noncomputable def ordinaryComplexWittProjectiveIdempotent
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) : MonoidAlgebra ℂ G :=
  MonoidAlgebra.mapRingHom G
    brauerWittAlgebraicClosureEquivComplex.toRingHom
    (ordinaryAlgebraicClosureWittProjectiveIdempotent χ φ)

private theorem ordinaryComplexWittProjectiveIdempotent_eq
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) :
    ordinaryComplexWittProjectiveIdempotent χ φ =
      brauerIrrepComplexProjectiveIdempotent φ := by
  ext g
  simp only [ordinaryComplexWittProjectiveIdempotent,
    ordinaryAlgebraicClosureWittProjectiveIdempotent,
    ordinaryRepresentationFieldWittProjectiveIdempotent,
    ordinaryCoefficientRingWittProjectiveIdempotent,
    brauerIrrepComplexProjectiveIdempotent,
    MonoidAlgebra.coeff_mapRingHom]
  change brauerRamifiedComplexEmbedding (OrdinaryRepresentationField χ)
      (algebraMap BrauerWittRing (OrdinaryCoefficientRing χ)
        ((brauerIrrepWittProjectiveIdempotent φ).coeff g)) =
    brauerWittComplexEmbedding
      ((brauerIrrepWittProjectiveIdempotent φ).coeff g)
  exact brauerRamifiedComplexEmbedding_algebraMap_witt
    (OrdinaryRepresentationField χ) _

private theorem ordinaryComplex_projectiveAction_trace
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) :
    LinearMap.trace ℂ χ.rep
        (representationGroupAlgebraAction χ.rep
          (brauerIrrepComplexProjectiveIdempotent φ)) =
      (ordinaryStableLatticeProjectiveRank χ φ : ℂ) := by
  have htrace := representationGroupAlgebraActionOf_trace_map
    brauerWittAlgebraicClosureEquivComplex.toRingHom
    (linearEquivRepresentation (ordinaryWittRepresentation χ))
    (FDRep.ρ χ.rep)
    (Pi.basisFun BrauerWittAlgebraicClosure (OrdinaryWittIndex χ))
    (ordinaryComplexBasis χ)
    (fun g ↦ by
      change (LinearMap.toMatrix
          (Pi.basisFun BrauerWittAlgebraicClosure (OrdinaryWittIndex χ))
          (Pi.basisFun BrauerWittAlgebraicClosure (OrdinaryWittIndex χ))
          (ordinaryWittRepresentation χ g).toLinearMap).map
            brauerWittAlgebraicClosureEquivComplex.toRingHom =
        LinearMap.toMatrix (ordinaryComplexBasis χ) (ordinaryComplexBasis χ)
          (FDRep.ρ χ.rep g)
      exact ordinaryWittRepresentation_matrix_compatible χ g)
    (ordinaryAlgebraicClosureWittProjectiveIdempotent χ φ)
  change brauerWittAlgebraicClosureEquivComplex
      (LinearMap.trace BrauerWittAlgebraicClosure
        (OrdinaryWittIndex χ → BrauerWittAlgebraicClosure)
        (ordinaryAlgebraicClosureProjectiveEndomorphism χ φ)) =
    LinearMap.trace ℂ χ.rep
      (representationGroupAlgebraAction χ.rep
        (ordinaryComplexWittProjectiveIdempotent χ φ)) at htrace
  rw [ordinaryAlgebraicClosure_projectiveAction_trace,
    ordinaryComplexWittProjectiveIdempotent_eq] at htrace
  simpa using htrace.symm


theorem brauerIrrepProjectiveClassFunction_inner
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) :
    Representation.classFunctionInner
        (brauerIrrepProjectiveClassFunction φ) (ordinaryIrrepFamily G χ) =
      decompositionNumberAtOne χ φ := by
  calc
    Representation.classFunctionInner
        (brauerIrrepProjectiveClassFunction φ) (ordinaryIrrepFamily G χ) =
      LinearMap.trace ℂ χ.rep
        (representationGroupAlgebraAction χ.rep
          (brauerIrrepComplexProjectiveIdempotent φ)) :=
      brauerIrrepProjectiveClassFunction_inner_eq_trace χ φ
    _ = (ordinaryStableLatticeProjectiveRank χ φ : ℂ) :=
      ordinaryComplex_projectiveAction_trace χ φ
    _ = (brauerCompositionMultiplicity
        (ordinaryReducedRepresentation χ) φ : ℂ) := by
      exact_mod_cast
        ordinaryStableLatticeProjectiveRank_eq_compositionMultiplicity χ φ
    _ = decompositionNumberAtOne χ φ :=
      (decompositionNumberAtOne_eq_compositionMultiplicity χ φ).symm

theorem brauerIrrepProjectiveClassFunction_eq_sum
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G) :
    brauerIrrepProjectiveClassFunction φ =
      ∑ χ : OrdinaryIrrep G,
        decompositionNumberAtOne χ φ • ordinaryIrrepFamily G χ := by
  apply funext
  intro c
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Representation.completeFamily_apply_eq_sum_inner
    (ordinaryIrrepFamily_complete G)
    (brauerIrrepProjectiveClassFunction φ) c]
  apply Finset.sum_congr rfl
  intro χ _
  rw [brauerIrrepProjectiveClassFunction_inner]

end
end Submission
