-- Copied for o258 from this LOT tree, obligation o252 (hs304_reduced_stage_chain),
-- branch x1223 (sessions x1223/x1298 and, for the files it merged, x1218), file
-- Submission/Obl/hs304_reduced_stage_chain/Verdier/QuotientComposition.lean; only the namespace is renamed.
-- Adapted from this LOT tree, obligation o242, session x1074, branch x1074
-- at 9b45f530; source: Submission/Obl/hs304_translated_pole_localization_data/Verdier/QuotientComposition.lean. Earlier credits are retained.
import Submission.Obl.hs304_hemisphere_two_region_base.Verdier.QuotientMap

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_hemisphere_two_region_base.Verdier

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_open_core_image_duality

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type 1} [Category.{1} A] [Preadditive A] [HasShift A ℤ]
  [HasZeroObject A] [∀ n : ℤ, (shiftFunctor A n).Additive]
  [Pretriangulated A] [IsTriangulated A]
  {B : Type 1} [Category.{1} B] [Preadditive B] [HasShift B ℤ]
  [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated B] [IsTriangulated B]
  {C : Type 1} [Category.{1} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [IsTriangulated C]
  (P : ObjectProperty A) [P.IsTriangulated]
  (Q : ObjectProperty B) [Q.IsTriangulated]
  (R : ObjectProperty C) [R.IsTriangulated]
  (D : Duality A) (hD : D.IsExact) (hP : ∀ X, P X → P (D.obj X))
  (E : Duality B) (hE : E.IsExact) (hQ : ∀ X, Q X → Q (E.obj X))
  (H : Duality C) (hH : H.IsExact) (hR : ∀ X, R X → R (H.obj X))
  (F : ExactDualityFunctor D E) (G : ExactDualityFunctor E H)
  (K : ExactDualityFunctor D H)
  (hF : ∀ X, P X → Q (F.functor.obj X))
  (hG : ∀ X, Q X → R (G.functor.obj X))
  (hK : ∀ X, P X → R (K.functor.obj X))

/-- Coherent composition of the actual functors descends to coherent
composition on their native support quotients. -/
def nativeQuotientMapComposition
    (e : DualityFunctor.CompositionComparison
      F.toDualityFunctor G.toDualityFunctor K.toDualityFunctor) :
    DualityFunctor.CompositionComparison
      (nativeQuotientMap P Q D hD hP E hE hQ F hF).toDualityFunctor
      (nativeQuotientMap Q R E hE hQ H hH hR G hG).toDualityFunctor
      (nativeQuotientMap P R D hD hP H hH hR K hK).toDualityFunctor := by
  let qA := (nativeQuotientFunctor P D hD hP).toDualityFunctor
  let qB := (nativeQuotientFunctor Q E hE hQ).toDualityFunctor
  let qC := (nativeQuotientFunctor R H hH hR).toDualityFunctor
  let f := (nativeQuotientMap P Q D hD hP E hE hQ F hF).toDualityFunctor
  let g := (nativeQuotientMap Q R E hE hQ H hH hR G hG).toDualityFunctor
  let k := (nativeQuotientMap P R D hD hP H hH hR K hK).toDualityFunctor
  let cF := nativeQuotientMapComparison P Q D hD hP E hE hQ F hF
  let cG := nativeQuotientMapComparison Q R E hE hQ H hH hR G hG
  let cK := nativeQuotientMapComparison P R D hD hP H hH hR K hK
  let cFG : DualityFunctor.CompatibleIso
      (F.toDualityFunctor.comp G.toDualityFunctor) K.toDualityFunctor :=
    { iso := e.iso
      coherent := e.coherent }
  let c₁ := comparisonSymm (comparisonAssociator qA f g)
  let c₂ := comparisonPostcompose cF g
  let c₃ := comparisonAssociator F.toDualityFunctor qB g
  let c₄ := comparisonPrecompose F.toDualityFunctor cG
  let c₅ := comparisonSymm (comparisonAssociator F.toDualityFunctor G.toDualityFunctor qC)
  let c₆ := comparisonPostcompose cFG qC
  let c₇ := comparisonSymm cK
  let c := comparisonTrans c₁ (comparisonTrans c₂ (comparisonTrans c₃
    (comparisonTrans c₄ (comparisonTrans c₅ (comparisonTrans c₆ c₇)))))
  let a := quotientCompatibleIsoLift P D hD hP (nativeQuotientDuality R H hH hR)
    (f.comp g) k c
  exact { iso := a.iso, coherent := a.coherent }

end
end Submission.Obl.hs304_hemisphere_two_region_base.Verdier
