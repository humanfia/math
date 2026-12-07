-- Copied for o258 from this LOT tree, obligation o252 (hs304_reduced_stage_chain),
-- branch x1223 (sessions x1223/x1298 and, for the files it merged, x1218), file
-- Submission/Obl/hs304_reduced_stage_chain/QuotientSquare.lean; only the namespace is renamed.
-- Adapted from this LOT tree, obligation o242, session x1074, branch x1074
-- at 9b45f530; source: Submission/Obl/hs304_translated_pole_localization_data/QuotientSquare.lean. Earlier credits are retained.
import Submission.Obl.hs304_hemisphere_two_region_base.NativeAssembly
import Submission.Obl.hs304_hemisphere_two_region_base.Verdier.QuotientComposition

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_hemisphere_two_region_base

open Submission.Lib.HS304PoleRowInputs (DenseDoubling)
open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterLattice

noncomputable section

variable {A B C E : Type 1}
  [Category.{1} A] [Category.{1} B] [Category.{1} C] [Category.{1} E]
  [Preadditive A] [Preadditive B] [Preadditive C] [Preadditive E]
  [HasShift A ℤ] [HasShift B ℤ] [HasShift C ℤ] [HasShift E ℤ]
  [HasZeroObject A] [HasZeroObject B] [HasZeroObject C] [HasZeroObject E]
  [∀ n : ℤ, (shiftFunctor A n).Additive]
  [∀ n : ℤ, (shiftFunctor B n).Additive]
  [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor E n).Additive]
  [Pretriangulated A] [Pretriangulated B] [Pretriangulated C] [Pretriangulated E]
  [IsTriangulated A] [IsTriangulated B] [IsTriangulated C] [IsTriangulated E]
  (PA : ObjectProperty A) [PA.IsTriangulated]
  (PB : ObjectProperty B) [PB.IsTriangulated]
  (PC : ObjectProperty C) [PC.IsTriangulated]
  (PE : ObjectProperty E) [PE.IsTriangulated]
  (DA : Duality A) (hA : DA.IsExact) (ha : ∀ X, PA X → PA (DA.obj X))
  (DB : Duality B) (hB : DB.IsExact) (hb : ∀ X, PB X → PB (DB.obj X))
  (DC : Duality C) (hC : DC.IsExact) (hc : ∀ X, PC X → PC (DC.obj X))
  (DE : Duality E) (hE : DE.IsExact) (he : ∀ X, PE X → PE (DE.obj X))
  (left : ExactDualityFunctor DA DB) (right : ExactDualityFunctor DC DE)
  (top : ExactDualityFunctor DA DC) (bottom : ExactDualityFunctor DB DE)
  (diagonal : ExactDualityFunctor DA DE)
  (hleft : ∀ X, PA X → PB (left.functor.obj X))
  (hright : ∀ X, PC X → PE (right.functor.obj X))
  (htop : ∀ X, PA X → PC (top.functor.obj X))
  (hbottom : ∀ X, PB X → PE (bottom.functor.obj X))
  (hdiagonal : ∀ X, PA X → PE (diagonal.functor.obj X))

/-- The native square of support quotients follows from the actual coherent
square of exact functors. Only the two horizontal quotient functors need
cofinality; their bounds are obtained from the supplied doubling assertion. -/
def nativeQuotientDenseSquare (doubling : DenseDoubling)
    (etop : DualityFunctor.CompositionComparison
      top.toDualityFunctor right.toDualityFunctor diagonal.toDualityFunctor)
    (ebottom : DualityFunctor.CompositionComparison
      left.toDualityFunctor bottom.toDualityFunctor diagonal.toDualityFunctor)
    (hcofinalTop :
      (Verdier.nativeQuotientMap PA PC DA hA ha DC hC hc top htop).functor.Full ∧
      (Verdier.nativeQuotientMap PA PC DA hA ha DC hC hc top htop).functor.Faithful ∧
      ∀ Y : PC.trW.Localization, ∃ X : PA.trW.Localization,
        Nonempty (Retract Y
          ((Verdier.nativeQuotientMap PA PC DA hA ha DC hC hc top htop).functor.obj X)))
    (hcofinalBottom :
      (Verdier.nativeQuotientMap PB PE DB hB hb DE hE he bottom hbottom).functor.Full ∧
      (Verdier.nativeQuotientMap PB PE DB hB hb DE hE he bottom hbottom).functor.Faithful ∧
      ∀ Y : PE.trW.Localization, ∃ X : PB.trW.Localization,
        Nonempty (Retract Y
          ((Verdier.nativeQuotientMap PB PE DB hB hb DE hE he bottom hbottom).functor.obj X))) :
    DenseSquare
      (nativeComparison (Verdier.nativeQuotientMap PA PB DA hA ha DB hB hb left hleft))
      (nativeComparison (Verdier.nativeQuotientMap PC PE DC hC hc DE hE he right hright)) := by
  obtain ⟨htFull, htFaithful, htDense⟩ := hcofinalTop
  obtain ⟨hbFull, hbFaithful, hbDense⟩ := hcofinalBottom
  exact nativeDenseSquare doubling
    (Verdier.nativeQuotientDuality_isExact PA DA hA ha)
    (Verdier.nativeQuotientDuality_isExact PB DB hB hb)
    (Verdier.nativeQuotientDuality_isExact PC DC hC hc)
    (Verdier.nativeQuotientDuality_isExact PE DE hE he)
    (Verdier.nativeQuotientMap PA PB DA hA ha DB hB hb left hleft)
    (Verdier.nativeQuotientMap PC PE DC hC hc DE hE he right hright)
    (Verdier.nativeQuotientMap PA PC DA hA ha DC hC hc top htop)
    (Verdier.nativeQuotientMap PB PE DB hB hb DE hE he bottom hbottom)
    (Verdier.nativeQuotientMap PA PE DA hA ha DE hE he diagonal hdiagonal)
    (Verdier.nativeQuotientMapComposition PA PC PE DA hA ha DC hC hc DE hE he
      top right diagonal htop hright hdiagonal etop)
    (Verdier.nativeQuotientMapComposition PA PB PE DA hA ha DB hB hb DE hE he
      left bottom diagonal hleft hbottom hdiagonal ebottom)
    htFull htFaithful htDense hbFull hbFaithful hbDense

end
end Submission.Obl.hs304_hemisphere_two_region_base
