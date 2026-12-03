import Mathlib
import Submission.Lib.HS304DerivedSheaves
import Submission.Lib.HS304SheafWitt.Basic

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_compact_form_lift

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

/-- Direct image of presheaves along an inducing map is fully faithful. -/
def presheafPushFullyFaithful {A : Type*} [Category* A]
    {X Y : TopCat.{0}} (f : X ⟶ Y) (hf : Topology.IsInducing f) :
    (TopCat.Presheaf.pushforward A f).FullyFaithful := by
  have (U : Opens X) : IsIso (hf.adjunction.counit.app U) := by
    have h : IsIso (eqToHom (hf.map_functorObj U)) := inferInstance
    convert h using 1 <;> rfl
  letI : IsIso hf.adjunction.counit := NatIso.isIso_of_isIso_app _
  let adj := hf.adjunction.op.whiskerLeft A
  have (P : (Opens X)ᵒᵖ ⥤ A) : IsIso (adj.unit.app P) := by
    have (U : (Opens X)ᵒᵖ) : IsIso ((adj.unit.app P).app U) := by
      dsimp only [adj]
      rw [Adjunction.whiskerLeft_unit_app_app]
      have : IsIso (hf.adjunction.op.unit.app U) := by
        change IsIso ((hf.adjunction.counit.app U.unop).op)
        infer_instance
      infer_instance
    exact NatIso.isIso_of_isIso_app _
  letI : IsIso adj.unit := NatIso.isIso_of_isIso_app _
  exact adj.fullyFaithfulLOfIsIsoUnit

/-- The same full faithfulness on actual sheaves. -/
def sheafPushFullyFaithful {A : Type*} [Category* A]
    {X Y : TopCat.{0}} (f : X ⟶ Y) (hf : Topology.IsInducing f) :
    (TopCat.Sheaf.pushforward A f).FullyFaithful := by
  have h : (TopCat.Sheaf.forget A X ⋙ TopCat.Presheaf.pushforward A f).FullyFaithful :=
    (Functor.FullyFaithful.ofFullyFaithful (TopCat.Sheaf.forget A X)).comp
      (presheafPushFullyFaithful f hf)
  exact Functor.FullyFaithful.ofCompFaithful
    (F := TopCat.Sheaf.pushforward A f) (G := TopCat.Sheaf.forget A Y) h

local instance embeddingDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- Exact inverse image lifts the fully faithful direct image to the derived categories. -/
def derivedPushFullyFaithful {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hf : Topology.IsInducing f) : (derivedPush f).FullyFaithful := by
  let h := sheafPushFullyFaithful (A := ModuleCat.{0} ℝ) f hf
  letI := h.full
  letI := h.faithful
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℝ) f
  let e : (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f ⋙
      TopCat.Sheaf.pullback (ModuleCat.{0} ℝ) f).rightDerivedFunctorPlus ≅
      𝟭 (Ambient X) :=
    derivedPlusNatIso (asIso adj.counit) ≪≫ derivedIdentityIso (RealSheaf X)
  exact (derivedPullbackPushforwardAdjunction (R := ℝ) f).fullyFaithfulROfCompIsoId
    ((derivedCompositionIsoOfExactRight _ _).symm ≪≫ e)

/-- An underlying direct-image comparison transfers full faithfulness to the core. -/
def corePushFullyFaithful {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hf : Topology.IsInducing f) (G : TestCategory X ⥤ TestCategory Y)
    (e : G ⋙ testInclusion Y ≅ testInclusion X ⋙ derivedPush f) : G.FullyFaithful :=
  Functor.FullyFaithful.ofCompFaithful (G := testInclusion Y)
    (((testObjects X).fullyFaithfulι.comp (derivedPushFullyFaithful f hf)).ofIso e.symm)

end
end Submission.Obl.hs304_compact_form_lift
