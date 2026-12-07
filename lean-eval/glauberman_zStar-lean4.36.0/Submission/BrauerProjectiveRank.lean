import Submission.BrauerProjectiveMultiplicity
import Submission.StableLatticeGroupAlgebra

namespace Submission
open CategoryTheory
noncomputable section
attribute [local instance] Fintype.ofFinite

universe u v w

set_option synthInstance.maxHeartbeats 400000

theorem idempotent_range_finrank_baseChange_of_basis
    {R : Type u} {k : Type v} {M : Type w} {ι : Type*}
    [CommSemiring R]
    [Field k] [Algebra R k] [AddCommGroup M] [Module R M]
    [Fintype ι] (f : M →ₗ[R] M) (hf : f.comp f = f)
    (basis : Module.Basis ι R (LinearMap.range f)) :
    Module.finrank k (LinearMap.range (f.baseChange k)) =
      Fintype.card ι := by
  let projection : M →ₗ[R] LinearMap.range f :=
    f.codRestrict (LinearMap.range f) (LinearMap.mem_range_self f)
  let inclusion : LinearMap.range f →ₗ[R] M :=
    (LinearMap.range f).subtype
  have hprojection_inclusion : projection.comp inclusion = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    obtain ⟨y, hy⟩ := x.property
    change f x = x
    rw [← hy]
    exact LinearMap.congr_fun hf y
  have hinclusion_projection : inclusion.comp projection = f := by
    rfl
  let projectionBaseChange := projection.baseChange k
  let inclusionBaseChange := inclusion.baseChange k
  have hprojectionBaseChange_inclusionBaseChange :
      projectionBaseChange.comp inclusionBaseChange = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hprojection_inclusion,
      LinearMap.baseChange_id]
  have hinclusionBaseChange_projectionBaseChange :
      inclusionBaseChange.comp projectionBaseChange = f.baseChange k := by
    rw [← LinearMap.baseChange_comp, hinclusion_projection]
  have hinclusionBaseChange_injective :
      Function.Injective inclusionBaseChange := by
    intro x y hxy
    have h := congrArg projectionBaseChange hxy
    simpa only [← LinearMap.comp_apply,
      hprojectionBaseChange_inclusionBaseChange, LinearMap.id_apply] using h
  have hrange : LinearMap.range (f.baseChange k) =
      LinearMap.range inclusionBaseChange := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      refine ⟨projectionBaseChange x, ?_⟩
      exact LinearMap.congr_fun
        hinclusionBaseChange_projectionBaseChange x
    · rintro _ ⟨x, rfl⟩
      refine ⟨inclusionBaseChange x, ?_⟩
      calc
        (f.baseChange k) (inclusionBaseChange x) =
            inclusionBaseChange (projectionBaseChange
              (inclusionBaseChange x)) := by
          exact LinearMap.congr_fun
            hinclusionBaseChange_projectionBaseChange
            (inclusionBaseChange x) |>.symm
        _ = inclusionBaseChange x := by
          exact congrArg inclusionBaseChange
            (LinearMap.congr_fun
              hprojectionBaseChange_inclusionBaseChange x)
  rw [hrange, ← (LinearEquiv.ofInjective inclusionBaseChange
    hinclusionBaseChange_injective).finrank_eq]
  exact Module.finrank_eq_card_basis (basis.baseChange k)

noncomputable def ordinaryCoefficientRingWittProjectiveIdempotent
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) :
    MonoidAlgebra (OrdinaryCoefficientRing χ) G :=
  MonoidAlgebra.mapRingHom G
    (algebraMap BrauerWittRing (OrdinaryCoefficientRing χ))
    (brauerIrrepWittProjectiveIdempotent φ)

noncomputable def ordinaryStableLatticeProjectiveEndomorphism
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) :
    Module.End (OrdinaryCoefficientRing χ) (ordinaryStableLattice χ).carrier :=
  stableLatticeGroupAlgebraAction
    (ordinaryDescendedRepresentation χ) (ordinaryStableLattice χ)
    (ordinaryCoefficientRingWittProjectiveIdempotent χ φ)

theorem ordinaryStableLatticeProjectiveEndomorphism_idempotent
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) :
    (ordinaryStableLatticeProjectiveEndomorphism χ φ).comp
        (ordinaryStableLatticeProjectiveEndomorphism χ φ) =
      ordinaryStableLatticeProjectiveEndomorphism χ φ := by
  unfold ordinaryStableLatticeProjectiveEndomorphism
  change stableLatticeGroupAlgebraAction
        (ordinaryDescendedRepresentation χ) (ordinaryStableLattice χ)
        (ordinaryCoefficientRingWittProjectiveIdempotent χ φ) *
      stableLatticeGroupAlgebraAction
        (ordinaryDescendedRepresentation χ) (ordinaryStableLattice χ)
        (ordinaryCoefficientRingWittProjectiveIdempotent χ φ) =
    stableLatticeGroupAlgebraAction
      (ordinaryDescendedRepresentation χ) (ordinaryStableLattice χ)
      (ordinaryCoefficientRingWittProjectiveIdempotent χ φ)
  rw [← map_mul]
  congr 1
  exact (brauerIrrepWittProjectiveIdempotent_isIdempotent φ).map
    (MonoidAlgebra.mapRingHom G
      (algebraMap BrauerWittRing (OrdinaryCoefficientRing χ))) |>.eq

theorem stableLatticeReduction_groupAlgebraAction_eq_baseChange
    {R K k V : Type u} {G : Type v} [CommRing R] [Nontrivial R]
    [Field K] [Field k] [Algebra R K] [Algebra R k] [Group G]
    [AddCommGroup V] [Module K V] [Module R V]
    [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ)
    (a : MonoidAlgebra R G) :
    representationGroupAlgebraActionOf
        (stableLatticeReductionEndRepresentation (k := k) ρ L)
        (MonoidAlgebra.mapRingHom G (algebraMap R k) a) =
      (stableLatticeGroupAlgebraAction ρ L a).baseChange k := by
  apply LinearMap.ext
  intro tensor
  induction tensor using TensorProduct.induction_on with
  | zero => simp
  | tmul b x =>
      rw [stableLatticeReduction_groupAlgebraAction_tmul,
        LinearMap.baseChange_tmul]
  | add left right hleft hright =>
      rw [map_add, map_add, hleft, hright]

private theorem ordinaryCoefficientRing_projectiveIdempotent_reduction
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) :
    MonoidAlgebra.mapRingHom G
        (algebraMap (OrdinaryCoefficientRing χ) BrauerField)
        (ordinaryCoefficientRingWittProjectiveIdempotent χ φ) =
      brauerIrrepProjectiveIdempotent φ := by
  rw [ordinaryCoefficientRingWittProjectiveIdempotent,
    brauerRamifiedGroupAlgebraReduction_map_witt]
  exact brauerIrrepWittProjectiveIdempotent_reduction φ

private theorem ordinaryReducedRepresentation_projectiveAction_eq_baseChange
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) :
    representationGroupAlgebraAction (ordinaryReducedRepresentation χ)
        (brauerIrrepProjectiveIdempotent φ) =
      (ordinaryStableLatticeProjectiveEndomorphism χ φ).baseChange
        BrauerField := by
  rw [← ordinaryCoefficientRing_projectiveIdempotent_reduction χ φ]
  exact stableLatticeReduction_groupAlgebraAction_eq_baseChange
    (ordinaryDescendedRepresentation χ) (ordinaryStableLattice χ)
    (ordinaryCoefficientRingWittProjectiveIdempotent χ φ)

private theorem representationGroupAlgebraAction_eq_distribSMul
    {G : Type} [Group G] [Finite G]
    (V : FDRep BrauerField G) (a : ModularGroupAlgebra G) :
    representationGroupAlgebraAction V a =
      DistribSMul.toLinearMap BrauerField
        ((forget₂ (FDRep BrauerField G) (Rep BrauerField G)).obj V).ρ.asModule a := by
  rfl

private noncomputable def ordinaryStableLatticeProjectiveRangeBasisData
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) :
    Σ n : ℕ, Module.Basis (Fin n) (OrdinaryCoefficientRing χ)
      (LinearMap.range
        (ordinaryStableLatticeProjectiveEndomorphism χ φ)) := by
  letI : Module.Free (OrdinaryCoefficientRing χ)
      (ordinaryStableLattice χ).carrier := (ordinaryStableLattice χ).free
  letI : Module.Finite (OrdinaryCoefficientRing χ)
      (ordinaryStableLattice χ).carrier :=
    Module.Finite.iff_fg.mpr (ordinaryStableLattice χ).fg
  let basis := Module.Free.chooseBasis (OrdinaryCoefficientRing χ)
    (ordinaryStableLattice χ).carrier
  letI : Finite (Module.Free.ChooseBasisIndex
      (OrdinaryCoefficientRing χ) (ordinaryStableLattice χ).carrier) :=
    Module.Finite.finite_basis basis
  exact Submodule.basisOfPid
    (R := OrdinaryCoefficientRing χ)
    (M := (ordinaryStableLattice χ).carrier) basis
    (LinearMap.range
      (ordinaryStableLatticeProjectiveEndomorphism χ φ))

noncomputable def ordinaryStableLatticeProjectiveRank
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) : ℕ :=
  (ordinaryStableLatticeProjectiveRangeBasisData χ φ).1

private noncomputable def ordinaryStableLatticeProjectiveRangeBasis
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) :
    Module.Basis (Fin (ordinaryStableLatticeProjectiveRank χ φ))
      (OrdinaryCoefficientRing χ)
      (LinearMap.range
        (ordinaryStableLatticeProjectiveEndomorphism χ φ)) :=
  (ordinaryStableLatticeProjectiveRangeBasisData χ φ).2

private theorem ordinaryStableLatticeProjectiveBaseChange_finrank
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) :
    Module.finrank BrauerField
        (LinearMap.range
          ((ordinaryStableLatticeProjectiveEndomorphism χ φ).baseChange
            BrauerField)) =
      ordinaryStableLatticeProjectiveRank χ φ := by
  calc
    Module.finrank BrauerField
        (LinearMap.range
          ((ordinaryStableLatticeProjectiveEndomorphism χ φ).baseChange
            BrauerField)) =
        Fintype.card (Fin (ordinaryStableLatticeProjectiveRank χ φ)) :=
      @idempotent_range_finrank_baseChange_of_basis
        (OrdinaryCoefficientRing χ) BrauerField
        (ordinaryStableLattice χ).carrier
        (Fin (ordinaryStableLatticeProjectiveRank χ φ))
        (inferInstance : CommSemiring (OrdinaryCoefficientRing χ))
        (inferInstance : Field BrauerField)
        (brauerRamifiedRing_brauerField_algebra
          (OrdinaryRepresentationField χ))
        (inferInstance : AddCommGroup (ordinaryStableLattice χ).carrier)
        (inferInstance : Module (OrdinaryCoefficientRing χ)
          (ordinaryStableLattice χ).carrier)
        (inferInstance : Fintype
          (Fin (ordinaryStableLatticeProjectiveRank χ φ)))
        (ordinaryStableLatticeProjectiveEndomorphism χ φ)
        (ordinaryStableLatticeProjectiveEndomorphism_idempotent χ φ)
        (ordinaryStableLatticeProjectiveRangeBasis χ φ)
    _ = ordinaryStableLatticeProjectiveRank χ φ := Fintype.card_fin _

theorem ordinaryStableLatticeProjectiveFractionRange_finrank
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) :
    Module.finrank (OrdinaryRepresentationField χ)
        (LinearMap.range
          ((ordinaryStableLatticeProjectiveEndomorphism χ φ).baseChange
            (OrdinaryRepresentationField χ))) =
      ordinaryStableLatticeProjectiveRank χ φ := by
  calc
    Module.finrank (OrdinaryRepresentationField χ)
        (LinearMap.range
          ((ordinaryStableLatticeProjectiveEndomorphism χ φ).baseChange
            (OrdinaryRepresentationField χ))) =
        Fintype.card (Fin (ordinaryStableLatticeProjectiveRank χ φ)) :=
      @idempotent_range_finrank_baseChange_of_basis
        (OrdinaryCoefficientRing χ) (OrdinaryRepresentationField χ)
        (ordinaryStableLattice χ).carrier
        (Fin (ordinaryStableLatticeProjectiveRank χ φ))
        (inferInstance : CommSemiring (OrdinaryCoefficientRing χ))
        (inferInstance : Field (OrdinaryRepresentationField χ))
        (brauerRamifiedRing_algebra (OrdinaryRepresentationField χ))
        (inferInstance : AddCommGroup (ordinaryStableLattice χ).carrier)
        (inferInstance : Module (OrdinaryCoefficientRing χ)
          (ordinaryStableLattice χ).carrier)
        (inferInstance : Fintype
          (Fin (ordinaryStableLatticeProjectiveRank χ φ)))
        (ordinaryStableLatticeProjectiveEndomorphism χ φ)
        (ordinaryStableLatticeProjectiveEndomorphism_idempotent χ φ)
        (ordinaryStableLatticeProjectiveRangeBasis χ φ)
    _ = ordinaryStableLatticeProjectiveRank χ φ := Fintype.card_fin _

theorem ordinaryReducedRepresentation_projectiveRange_finrank
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) :
    Module.finrank BrauerField
        (LinearMap.range (DistribSMul.toLinearMap BrauerField
          ((forget₂ (FDRep BrauerField G) (Rep BrauerField G)).obj
            (ordinaryReducedRepresentation χ)).ρ.asModule
          (brauerIrrepProjectiveIdempotent φ))) =
      ordinaryStableLatticeProjectiveRank χ φ := by
  rw [← representationGroupAlgebraAction_eq_distribSMul,
    ordinaryReducedRepresentation_projectiveAction_eq_baseChange]
  exact ordinaryStableLatticeProjectiveBaseChange_finrank χ φ

theorem ordinaryStableLatticeProjectiveRank_eq_compositionMultiplicity
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) :
    ordinaryStableLatticeProjectiveRank χ φ =
      brauerCompositionMultiplicity (ordinaryReducedRepresentation χ) φ := by
  calc
    ordinaryStableLatticeProjectiveRank χ φ =
        Module.finrank BrauerField
          (LinearMap.range (DistribSMul.toLinearMap BrauerField
            ((forget₂ (FDRep BrauerField G) (Rep BrauerField G)).obj
              (ordinaryReducedRepresentation χ)).ρ.asModule
            (brauerIrrepProjectiveIdempotent φ))) :=
      (ordinaryReducedRepresentation_projectiveRange_finrank χ φ).symm
    _ = brauerCompositionMultiplicity
        (ordinaryReducedRepresentation χ) φ := by
      rw [← (modularProjectiveEvaluationEquiv φ
        (ordinaryReducedRepresentation χ)).finrank_eq,
        modularProjectiveHom_finrank_eq_compositionMultiplicity]

end
end Submission
