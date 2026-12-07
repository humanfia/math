import Submission.Lib.DominantDivisorFamily
import Submission.Obl.Mazur__smooth_of_generic_optimal_at_five.Identity
namespace Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Submission.Lib.PointedAlbanese Submission.Lib.GeometricDivisors
universe u
noncomputable section
private theorem smooth_surjection_algClosed {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {A B : AbelianScheme (Spec (.of K))} (q : A.group ⟶ B.group)
    [Surjective q.hom.hom.left] : Smooth q.hom.hom.left := by
  let f := q.hom.hom
  have := A.smooth
  have := A.proper
  have := B.proper
  have := Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme A
  have := Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme B
  have := GeometricallyIntegral.isIntegral_of_subsingleton A.group.X.hom
  have := GeometricallyIntegral.isIntegral_of_subsingleton B.group.X.hom
  have : IsLocallyNoetherian B.group.X.left := LocallyOfFiniteType.isLocallyNoetherian B.group.X.hom
  have : LocallyOfFiniteType (f.left ≫ B.group.X.hom) := f.w ▸ inferInstanceAs (LocallyOfFiniteType A.group.X.hom)
  have := locallyOfFiniteType_of_comp f.left B.group.X.hom
  let V := f.left.smoothLocus
  have hg : genericPoint A.group.X.left ∈ V :=
    Submission.Lib.DominantDivisorFamily.smooth_at_generic_of_dominant B.group.X.hom f.left
  have := LocallyOfFiniteType.jacobsonSpace A.group.X.hom
  obtain ⟨x, hx, hc⟩ := nonempty_inter_closedPoints (show (V : Set A.group.X.left).Nonempty from ⟨_, hg⟩)
    V.isOpen.isLocallyClosed
  let U : Over (Spec (.of K)) := Over.mk (V.ι ≫ A.group.X.hom)
  let j : U ⟶ A.group.X := Over.homMk V.ι
  let a : 𝟙_ _ ⟶ A.group.X := Over.homMk (pointOfClosedPoint A.group.X.hom x hc) (pointOfClosedPoint_comp ..)
  have hr : Set.range a.left ⊆ Set.range V.ι := by
    rw [V.range_ι]
    rintro _ ⟨s, rfl⟩
    change pointOfClosedPoint A.group.X.hom x hc s ∈ V
    exact (pointOfClosedPoint_apply A.group.X.hom x hc s).symm ▸ hx
  let e : 𝟙_ _ ⟶ U := Over.homMk (IsOpenImmersion.lift V.ι a.left hr) (by
    change _ ≫ V.ι ≫ A.group.X.hom = _
    rw [IsOpenImmersion.lift_fac_assoc, a.w])
  have he : e ≫ j = a := Over.OverMorphism.ext (IsOpenImmersion.lift_fac ..)
  let j' := j ≫ (GrpObj.mulRight a).inv
  have he' : e ≫ j' = η[A.group.X] := by
    dsimp only [j']
    rw [← Category.assoc, he, Iso.comp_inv_eq]
    simp [GrpObj.mulRight, comp_lift_assoc]
    change a = 1 * a
    exact (one_mul a).symm
  have : Smooth (j ≫ f).left := by
    change Smooth (V.ι ≫ f.left)
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun z _ ↦ z.2
  have hj' : j' ≫ f = (j ≫ f) ≫ (GrpObj.mulRight (a ≫ f)).inv := by
    simp [j', GrpObj.mulRight, comp_lift_assoc]
  have : Smooth (j' ≫ f).left := by
    rw [hj', Over.comp_left]
    infer_instance
  exact Submission.Obl.Mazur__smooth_of_generic_optimal_at_five.smooth_of_identity_family f j' e he'
/-- A surjective homomorphism of abelian varieties in characteristic zero is smooth.
Generic smoothness gives a smooth point over the algebraic closure. Translation
carries this neighborhood to the identity. -/
theorem smooth_surjection {K : Type u} [Field K] [CharZero K]
    {A B : AbelianScheme (Spec (.of K))} (q : A.group ⟶ B.group)
    [Surjective q.hom.hom.left] : Smooth q.hom.hom.left := by
  let i := geometricPoint K
  let sq := Submission.Lib.GroupHomExtension.base_change_square i q.hom.hom
  let q' : (baseChange i A).group ⟶ (baseChange i B).group := (Over.pullback i).mapGrp.map q
  have : Surjective q'.hom.hom.left := MorphismProperty.of_isPullback (P := @Surjective) sq.flip inferInstance
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) sq ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
    (smooth_surjection_algClosed (A := baseChange i A) (B := baseChange i B) q')
end
end Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient
