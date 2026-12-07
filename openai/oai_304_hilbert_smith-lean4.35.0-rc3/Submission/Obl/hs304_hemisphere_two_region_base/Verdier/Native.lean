-- Copied for o258 from this LOT tree, obligation o252 (hs304_reduced_stage_chain),
-- branch x1223 (sessions x1223/x1298 and, for the files it merged, x1218), file
-- Submission/Obl/hs304_reduced_stage_chain/Verdier/Native.lean; only the namespace is renamed.
import Submission.Obl.hs304_semialgebraic_continuous_local_evaluation.Quotient
import Submission.Lib.HS304CharacterRefinement.DualityLift

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_hemisphere_two_region_base.Verdier

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CharacterRefinement

noncomputable section

variable {C : Type 1} [Category.{1} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [IsTriangulated C]
  (J : ObjectProperty C) [J.IsTriangulated]
  (D : Duality C) (hD : D.IsExact) (hJ : ∀ X, J X → J (D.obj X))

/-- The accepted exact duality on the literal native Verdier quotient. -/
abbrev nativeQuotientDuality : Duality J.trW.Localization :=
  Submission.Obl.hs304_semialgebraic_continuous_local_evaluation.localizedDuality D hD J hJ

theorem nativeQuotientDuality_isExact : (nativeQuotientDuality J D hD hJ).IsExact :=
  Submission.Obl.hs304_semialgebraic_continuous_local_evaluation.localizedDuality_exact D hD J hJ

/-- The accepted quotient projection, retaining its selected shift comparison. -/
abbrev nativeQuotientFunctor : ExactDualityFunctor D (nativeQuotientDuality J D hD hJ) :=
  Submission.Obl.hs304_semialgebraic_continuous_local_evaluation.localizedProjection D hD J hJ

local instance nativeProjectionLocalization :
    (nativeQuotientFunctor J D hD hJ).functor.IsLocalization J.trW := by
  change J.trW.Q.IsLocalization J.trW
  infer_instance

variable {B : Type 1} [Category.{1} B] [Preadditive B] [HasShift B ℤ]
  [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  (E : Duality B) (F : ExactDualityFunctor D E) (hF : J.trW.IsInvertedBy F.functor)

/-- Descend an exact native functor by the accepted general localization lift. -/
abbrev nativeLiftedExactFunctor : ExactDualityFunctor (nativeQuotientDuality J D hD hJ) E :=
  liftExactDualityFunctor (nativeQuotientFunctor J D hD hJ) F J.trW hF

abbrev nativeLiftedFunctorFac :
    J.trW.Q ⋙ (nativeLiftedExactFunctor J D hD hJ E F hF).functor ≅ F.functor :=
  liftFac (nativeQuotientFunctor J D hD hJ).toDualityFunctor F.toDualityFunctor J.trW hF

abbrev nativeLiftedCompositionComparison : DualityFunctor.CompositionComparison
    (nativeQuotientFunctor J D hD hJ).toDualityFunctor
    (nativeLiftedExactFunctor J D hD hJ E F hF).toDualityFunctor F.toDualityFunctor :=
  liftCompositionComparison (nativeQuotientFunctor J D hD hJ).toDualityFunctor
    F.toDualityFunctor J.trW hF

end
end Submission.Obl.hs304_hemisphere_two_region_base.Verdier
