import Submission.Helpers
import Mathlib.RepresentationTheory.FiniteIndex
import Mathlib.RepresentationTheory.Rep.Iso

set_option backward.isDefEq.respectTransparency false

namespace Submission.Projective

open CategoryTheory

universe u v

noncomputable def coindUnitValue
    {k : Type u} {G : Type v} [Field k] [Group G]
    (S : Subgroup G) (A : Rep.{max u v} k G) :
    A →ₗ[k] Representation.coindV S.subtype
      (A.ρ.comp S.subtype) where
  toFun x := ⟨fun g => A.ρ g x, by
    intro s g
    change A.ρ ((s : G) * g) x = A.ρ (s : G) (A.ρ g x)
    rw [map_mul]
    rfl⟩
  map_add' x y := by
    ext g
    exact map_add (A.ρ g) x y
  map_smul' r x := by
    ext g
    exact map_smul (A.ρ g) r x

noncomputable def restrictionInductionSection
    {k : Type u} {G : Type v} [Field k] [Group G]
    (S : Subgroup G) [S.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel S)]
    (A : Rep.{max u v} k G) :
    A ⟶ Rep.ind S.subtype (Rep.res S.subtype A) :=
  Rep.resCoindToHom S.subtype A (Rep.res S.subtype A) (𝟙 _) ≫
    (Rep.indCoindIso (Rep.res S.subtype A)).inv

noncomputable def restrictionInductionProjection
    {k : Type u} {G : Type v} [Field k] [Group G]
    (S : Subgroup G) (A : Rep.{max u v} k G) :
    Rep.ind S.subtype (Rep.res S.subtype A) ⟶ A :=
  (Rep.indResHomEquiv S.subtype (Rep.res S.subtype A) A).symm (𝟙 _)

theorem resCoindAdjunction_unit_apply
    {k : Type u} {G : Type v} [Field k] [Group G]
    (S : Subgroup G) (A : Rep.{max u v} k G) (x : A) :
    Rep.Hom.hom ((Rep.resCoindAdjunction k S.subtype).unit.app A) x =
      coindUnitValue S A x := by
  rfl

theorem resIndAdjunction_unit_apply
    {k : Type u} {G : Type v} [Field k] [Group G]
    (S : Subgroup G) [S.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel S)]
    (A : Rep.{max u v} k G) (x : A) :
    Rep.Hom.hom (restrictionInductionSection S A) x =
      Rep.coindToInd (Rep.res S.subtype A) (coindUnitValue S A x) := by
  rw [restrictionInductionSection, Rep.comp_apply]
  change (Rep.indCoindIso (Rep.res S.subtype A)).inv.hom
      (coindUnitValue S A x) = _
  exact Rep.mkIso_inv_hom_apply _ _

theorem indResAdjunction_counit_mk
    {k : Type u} {G : Type v} [Field k] [Group G]
    (S : Subgroup G) (A : Rep.{max u v} k G) (g : G)
    (x : Rep.res S.subtype A) :
    Rep.Hom.hom (restrictionInductionProjection S A)
        (Representation.IndV.mk S.subtype
          (Rep.res S.subtype A).ρ g x) =
      A.ρ g⁻¹ x := by
  have hbase :
      Rep.Hom.hom (restrictionInductionProjection S A)
          (Representation.IndV.mk S.subtype
            (Rep.res S.subtype A).ρ 1 x) = x := by
    change Rep.Hom.hom
      (Rep.indResHomEquiv S.subtype (Rep.res S.subtype A) A
        (restrictionInductionProjection S A)) x = x
    rw [restrictionInductionProjection, LinearEquiv.apply_symm_apply]
    rfl
  calc
    Rep.Hom.hom (restrictionInductionProjection S A)
        (Representation.IndV.mk S.subtype
          (Rep.res S.subtype A).ρ g x) =
      Rep.Hom.hom (restrictionInductionProjection S A)
        ((Rep.ind S.subtype (Rep.res S.subtype A)).ρ g⁻¹
          (Representation.IndV.mk S.subtype
            (Rep.res S.subtype A).ρ 1 x)) := by
        congr 1
        simp
    _ = A.ρ g⁻¹
        (Rep.Hom.hom (restrictionInductionProjection S A)
          (Representation.IndV.mk S.subtype
            (Rep.res S.subtype A).ρ 1 x)) :=
      Rep.hom_comm_apply (restrictionInductionProjection S A) g⁻¹ _
    _ = A.ρ g⁻¹ x := by rw [hbase]

noncomputable def restrictionInductionRetract
    {k : Type u} {G : Type v} [Field k] [Group G]
    (S : Subgroup G) [S.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel S)]
    (A : Rep.{max u v} k G) (hindex : (S.index : k) = 1) :
    Retract A (Rep.ind S.subtype (Rep.res S.subtype A)) where
  i := restrictionInductionSection S A
  r := restrictionInductionProjection S A
  retract := by
    classical
    letI : Fintype (G ⧸ S) := S.fintypeQuotientOfFiniteIndex
    letI : Fintype (Quotient (QuotientGroup.rightRel S)) :=
      Fintype.ofEquiv (G ⧸ S)
        (QuotientGroup.quotientRightRelEquivQuotientLeftRel S).symm
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change restrictionInductionProjection S A
      (restrictionInductionSection S A x) = x
    rw [resIndAdjunction_unit_apply]
    rw [Rep.coindToInd_apply, map_sum]
    calc
      _ = ∑ _ : Quotient (QuotientGroup.rightRel S), x := by
        apply Finset.sum_congr rfl
        intro q _
        induction q using Quotient.inductionOn with
        | h g =>
          change restrictionInductionProjection S A
            (Representation.IndV.mk S.subtype
              (Rep.res S.subtype A).ρ g (A.ρ g x)) = x
          rw [indResAdjunction_counit_mk]
          change A.ρ g⁻¹ (A.ρ g x) = x
          rw [← Module.End.mul_apply, ← map_mul]
          simp
      _ = x := by
        rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul k, Finset.card_univ]
        rw [Fintype.card_congr
          (QuotientGroup.quotientRightRelEquivQuotientLeftRel S)]
        rw [← Nat.card_eq_fintype_card, ← S.index_eq_card, hindex,
          one_smul]

theorem projective_of_restriction_projective
    {k : Type u} {G : Type v} [Field k] [Group G]
    (S : Subgroup G) [S.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel S)]
    (A : Rep.{max u v} k G) (hindex : (S.index : k) = 1)
    (hres : Projective (Rep.res S.subtype A)) : Projective A := by
  have hind : Projective (Rep.ind S.subtype (Rep.res S.subtype A)) :=
    (Rep.indResAdjunction k S.subtype).map_projective _ hres
  letI := hind
  exact (restrictionInductionRetract S A hindex).projective

noncomputable def permutationAugmentationKernelRep
    {G X : Type v} [Group G] [MulAction G X] : Rep.{v} (ZMod 2) G :=
  Rep.subrepresentation
    (Rep.of (Representation.ofMulAction (ZMod 2) G X) :
      Rep.{v} (ZMod 2) G)
    (Helpers.permutationAugmentationSubrepresentation
      (ZMod 2) G X).toSubmodule
    (Helpers.permutationAugmentationSubrepresentation
      (ZMod 2) G X).apply_mem_toSubmodule

noncomputable def permutationAugmentationKernelIsoFree
    {G X I : Type v} [Group G] [MulAction G X]
    (e : (Helpers.permutationAugmentationSubrepresentation
      (ZMod 2) G X).toRepresentation.Equiv
        (Representation.free (ZMod 2) G I)) :
    permutationAugmentationKernelRep (G := G) (X := X) ≅
      Rep.free (ZMod 2) G I :=
  Rep.mkIso <| Representation.Equiv.mk e.toLinearEquiv fun g =>
    e.toIntertwiningMap.2 g

noncomputable def restrictionPermutationAugmentationKernelIso
    {G X : Type v} [Group G] [MulAction G X] (S : Subgroup G) :
    Rep.res S.subtype
        (permutationAugmentationKernelRep (G := G) (X := X)) ≅
      permutationAugmentationKernelRep (G := S) (X := X) :=
  Iso.refl _

theorem permutationAugmentationKernel_projective_of_restriction_free
    {G X I : Type v} [Group G] [MulAction G X]
    (S : Subgroup G) [S.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel S)]
    (hindex : (S.index : ZMod 2) = 1)
    (e : (Helpers.permutationAugmentationSubrepresentation
      (ZMod 2) S X).toRepresentation.Equiv
        (Representation.free (ZMod 2) S I)) :
    Projective (permutationAugmentationKernelRep (G := G) (X := X)) := by
  apply projective_of_restriction_projective S _ hindex
  exact Projective.of_iso
    ((restrictionPermutationAugmentationKernelIso S).trans
      (permutationAugmentationKernelIsoFree e)).symm inferInstance

end Submission.Projective
