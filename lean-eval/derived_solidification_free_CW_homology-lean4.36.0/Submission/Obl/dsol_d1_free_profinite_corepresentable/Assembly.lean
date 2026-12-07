import Mathlib
import ChallengeDeps
import Submission.Seed.LeanCondensed.Projects.SolidProjectiveGenerator.InfiniteDifference
import Submission.Obl.dsol_d1_free_profinite_corepresentable.Retracts
import Submission.Obl.dsol_d1_free_profinite_corepresentable.Projective

noncomputable section

open CategoryTheory Opposite LightCondensed LightCondensed.Solid
open LightCondensed.Solid.ProjectiveGeneratorProof MonoidalCategory

namespace Submission.Obl.dsol_d1_free_profinite_corepresentable

/-- Derived maps out of a heart object, restricted to all solid derived targets. -/
def derivedHom : LightCondAbᵒᵖ ⥤ (DSolid ⥤ Type _) :=
  (DerivedCategory.singleFunctor LightCondAb 0).op ⋙ coyoneda ⋙
    (Functor.whiskeringLeft DSolid DLightCondAb (Type _)).obj derivedInclusion

/-- The one remaining derived computation for the direct proof. -/
def DifferenceInversion : Prop :=
  ∀ (S : LightProfinite.{0}) (E : DSolid),
    Function.Bijective (fun f :
        (DerivedCategory.singleFunctor LightCondAb 0).obj
          ((tensorRight ((LightCondensed.free ℤ).obj S.toCondensed)).obj P) ⟶
            derivedInclusion.obj E =>
      (DerivedCategory.singleFunctor LightCondAb 0).map
        ((tensorRight ((LightCondensed.free ℤ).obj S.toCondensed)).map oneMinusShift) ≫ f)

/-- Pointwise derived bijectivity gives an invertible natural transformation. -/
theorem difference_isIso (hInv : DifferenceInversion) (S : LightProfinite.{0}) :
    IsIso (derivedHom.map
      (((tensorRight ((LightCondensed.free ℤ).obj S.toCondensed)).map
        oneMinusShift).op)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro E
  exact (isIso_iff_bijective _).2 (hInv S E)

/-- For infinite profinite sets the seed square gives the desired natural retract. -/
def freeDerivedHomRetractInfinite (hInv : DifferenceInversion)
    (T : LightProfinite.{0}) [Infinite T] :
    Retract (derivedHom.obj (op ((LightCondensed.free ℤ).obj T.toCondensed)))
      (derivedHom.obj (op LightCondensed.P)) := by
  have := difference_isIso hInv T
  exact contravariantShiftRetract derivedHom
    ((tensorRight ((LightCondensed.free ℤ).obj T.toCondensed)).map oneMinusShift)
    (infiniteTailMap T) (infiniteDifferenceMap T) (infinitePToFree T)
    (infiniteTailSection T) (infiniteShiftRetract_comm T) (infiniteTailSection_fac T)

/-- Adding an infinite summand handles finite and empty profinite sets too. -/
def freeDerivedHomRetract (hInv : DifferenceInversion) (S : LightProfinite.{0}) :
    Retract (derivedHom.obj (op ((LightCondensed.free ℤ).obj S.toCondensed)))
      (derivedHom.obj (op LightCondensed.P)) :=
  ((freeRetractIntoInfinite S).op.map derivedHom).trans
    (freeDerivedHomRetractInfinite hInv (infiniteEnvelope S))

/-- A natural retract of a functor corepresented by a heart object is corepresentable.
The splitting is performed in the abelian heart, using full faithfulness of `singleFunctor`.
-/
theorem corepresentable_of_retract_single
    {F : DSolid ⥤ Type _} (Q : LightCondensed.Solid)
    (r : Retract F (coyoneda.obj
      (op ((DerivedCategory.singleFunctor LightCondensed.Solid 0).obj Q)))) :
    F.IsCorepresentable := by
  let J := (DerivedCategory.singleFunctor LightCondensed.Solid 0).op ⋙ coyoneda
  obtain ⟨Y, ⟨e⟩⟩ := retract_of_fullyFaithful J (X := op Q) r
  exact Functor.IsCorepresentable.mk' e


/-- The projective sequence object is corepresented by its abelian solidification.
Uses x0010's checked projective-source computation from commit 603d8ad. -/
def sequenceCorepresentableBy :
    (derivedHom.obj (op P)).CorepresentableBy
      ((DerivedCategory.singleFunctor LightCondensed.Solid 0).obj solidP) :=
  projectiveCorepresentableBy lcSolidificationAdjunction P

/-- Once the difference maps are inverted, the seed diagram finishes o005. -/
theorem freeProfiniteCorepresentable_of_difference (hInv : DifferenceInversion) :
    ∀ (S : LightProfinite.{0}),
      derivedInclusion.leftAdjointObjIsDefined
        ((DerivedCategory.singleFunctor LightCondAb 0).obj
          ((LightCondensed.free ℤ).obj S.toCondensed)) := by
  intro S
  exact corepresentable_of_retract_single solidP
    ((freeDerivedHomRetract hInv S).trans
      (Retract.ofIso sequenceCorepresentableBy.toIso.symm))

end Submission.Obl.dsol_d1_free_profinite_corepresentable
