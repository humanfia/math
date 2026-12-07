import Submission.Obl.hs304_reduced_stage_chain.CofinalityTransport
import Submission.Obl.hs304_reduced_stage_chain.Verdier.QuotientMap
import Submission.Obl.hs304_open_core_image_duality.SupportDuality

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option synthInstance.maxSize 1024

namespace Submission.Obl.hs304_reduced_stage_chain

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304PoleRowInputs
open Submission.Obl.hs304_open_core_image_duality

noncomputable section

variable {C B : Type 1} [Category.{1} C] [Category.{1} B]
  [Preadditive C] [Preadditive B] [HasShift C ℤ] [HasShift B ℤ]
  [HasZeroObject C] [HasZeroObject B]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated C] [Pretriangulated B] [IsTriangulated C] [IsTriangulated B]
  (D : Duality C) (hD : D.IsExact) (E : Duality B) (hE : E.IsExact)
  (P Q : ObjectProperty C) [P.IsTriangulated] [Q.IsTriangulated]
  [P.IsClosedUnderIsomorphisms]
  (R : ObjectProperty B) [R.IsTriangulated] [R.IsClosedUnderIsomorphisms]
  (hP : ∀ X, P X → P (D.obj X)) (hQ : ∀ X, Q X → Q (D.obj X))
  (hR : ∀ X, R X → R (E.obj X))
  (F : ExactDualityFunctor (SupportDuality.restrictedDuality D Q hQ) E)
  [F.functor.IsEquivalence] (I : ExactDualityFunctor E D)
  (hI : ∀ X, R X → P (I.functor.obj X))

/-- Use an equivalent direct source category as an arbitrary cover
localization model, retaining the prescribed exact quotient map. -/
theorem coverCofinal_direct_model (cofinality : CoverCofinal C P Q)
    (hPQ : P.inverseImage Q.ι = R.inverseImage F.functor)
    (c : DualityFunctor.CompatibleIso (F.toDualityFunctor.comp I.toDualityFunctor)
      (SupportDuality.restrictedExactInclusion D Q hQ).toDualityFunctor) :
    let G := Verdier.nativeQuotientMap R P E hE hR D hD hP I hI
    G.functor.Full ∧ G.functor.Faithful ∧
      ∀ Y, ∃ X, Nonempty (Retract Y (G.functor.obj X)) := by
  let G := Verdier.nativeQuotientMap R P E hE hR D hD hP I hI
  letI := F.commShift
  let e := F.functor.asEquivalence
  letI : e.functor.CommShift ℤ := by dsimp [e, Functor.asEquivalence]; exact F.commShift
  letI : e.functor.IsTriangulated := by dsimp [e, Functor.asEquivalence]; exact ⟨F.distinguished⟩
  let L := F.functor ⋙ R.trW.Q
  haveI : L.IsLocalization (P.inverseImage Q.ι).trW := by
    rw [hPQ]
    simpa only [e, Functor.asEquivalence_functor] using
      (isLocalization_precomp_equivalence R e R.trW.Q)
  let a : R.trW.Q ⋙ G.functor ≅ I.functor ⋙ P.trW.Q :=
    Verdier.nativeQuotientMapFac R P E hE hR D hD hP I hI
  let fac : L ⋙ G.functor ≅ Q.ι ⋙ P.trW.Q :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F.functor a ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight c.iso P.trW.Q
  exact cofinality R.trW.Localization P.trW.Localization L P.trW.Q G.functor
    inferInstance inferInstance ⟨fac⟩

end
end Submission.Obl.hs304_reduced_stage_chain
