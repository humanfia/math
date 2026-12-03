-- Copied for o258 from this LOT tree, obligation o252 (hs304_reduced_stage_chain),
-- branch x1223 (sessions x1223/x1298 and, for the files it merged, x1218), file
-- Submission/Obl/hs304_reduced_stage_chain/Verdier/ComparisonDescent.lean; only the namespace is renamed.
-- Adapted from this LOT tree, obligation o242, session x1074, branch x1074
-- at 9b45f530; source: Submission/Obl/hs304_translated_pole_localization_data/Verdier/ComparisonDescent.lean. Earlier credits are retained.
-- Adapted from the same LOT tree, o194 session x0692, commit c99bb561c4b424bd91380ff6ebd591f4801f641c.
-- Source: Submission/Obl/hs304_geometric_pole_rows/Verdier/ComparisonDescent.lean.
import Submission.Obl.hs304_hemisphere_two_region_base.Verdier.Native

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_hemisphere_two_region_base.Verdier

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt

universe v u v' u'

variable {C : Type 1} [Category.{1} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (J : ObjectProperty C) [J.IsTriangulated]
  (D : Duality C) (hD : D.IsExact) (hJ : ∀ X, J X → J (D.obj X))
  {B : Type 1} [Category.{1} B] [HasShift B ℤ] [Preadditive B]
  (E : Duality B)
  (G₁ G₂ : DualityFunctor (nativeQuotientDuality J D hD hJ) E)
  (a : G₁.functor ≅ G₂.functor)

/-- Compatibility of an isomorphism of quotient functors is detected before
the actual Verdier projection, including the pairing comparison. -/
def quotientCompatibleIsoOfPrecomp
    (h : DualityFunctor.CompatibleIso
      ((nativeQuotientFunctor J D hD hJ).toDualityFunctor.comp G₁)
      ((nativeQuotientFunctor J D hD hJ).toDualityFunctor.comp G₂))
    (ha : h.iso = Functor.isoWhiskerLeft J.trW.Q a) :
    DualityFunctor.CompatibleIso G₁ G₂ where
  iso := a
  coherent Y := by
    obtain ⟨⟨X⟩⟩ := Y
    let Q := (nativeQuotientFunctor J D hD hJ).toDualityFunctor
    apply (cancel_epi (G₁.functor.map (Q.compare X).hom)).1
    have hn : G₁.functor.map (Q.compare X).hom ≫
        a.hom.app ((nativeQuotientDuality J D hD hJ).obj (J.trW.Q.obj X)) =
      a.hom.app (J.trW.Q.obj (D.obj X)) ≫ G₂.functor.map (Q.compare X).hom :=
      a.hom.naturality (Q.compare X).hom
    have hc := h.coherent X
    rw [ha] at hc
    change a.hom.app (J.trW.Q.obj (D.obj X)) ≫
        (G₂.functor.map (Q.compare X).hom ≫ (G₂.compare (J.trW.Q.obj X)).hom) ≫
        E.map (a.hom.app (J.trW.Q.obj X)) =
      G₁.functor.map (Q.compare X).hom ≫ (G₁.compare (J.trW.Q.obj X)).hom at hc
    change G₁.functor.map (Q.compare X).hom ≫
        (a.hom.app ((nativeQuotientDuality J D hD hJ).obj (J.trW.Q.obj X)) ≫
          (G₂.compare (J.trW.Q.obj X)).hom ≫ E.map (a.hom.app (J.trW.Q.obj X))) = _
    erw [reassoc_of% hn]
    dsimp only [Q, nativeQuotientFunctor, DualityFunctor.compare] at hc ⊢
    convert hc using 1
    all_goals first | rfl | simp only [Category.assoc]

/-- A compatible comparison before the Verdier projection uniquely supplies
one between the actual quotient functors. -/
noncomputable def quotientCompatibleIsoLift
    (h : DualityFunctor.CompatibleIso
      ((nativeQuotientFunctor J D hD hJ).toDualityFunctor.comp G₁)
      ((nativeQuotientFunctor J D hD hJ).toDualityFunctor.comp G₂)) :
    DualityFunctor.CompatibleIso G₁ G₂ := by
  let c : J.trW.Q ⋙ G₁.functor ≅ J.trW.Q ⋙ G₂.functor := h.iso
  let e : G₁.functor ≅ G₂.functor :=
    Localization.liftNatIso J.trW.Q J.trW (J.trW.Q ⋙ G₁.functor)
      (J.trW.Q ⋙ G₂.functor) G₁.functor G₂.functor c
  have he : h.iso = Functor.isoWhiskerLeft J.trW.Q e := by
    ext X
    change c.hom.app X =
      (Localization.liftNatTrans J.trW.Q J.trW (J.trW.Q ⋙ G₁.functor)
        (J.trW.Q ⋙ G₂.functor) G₁.functor G₂.functor c.hom).app (J.trW.Q.obj X)
    rw [Localization.liftNatTrans_app]
    simp [Localization.Lifting.iso]
  exact quotientCompatibleIsoOfPrecomp J D hD hJ E G₁ G₂ e h he

end Submission.Obl.hs304_hemisphere_two_region_base.Verdier
