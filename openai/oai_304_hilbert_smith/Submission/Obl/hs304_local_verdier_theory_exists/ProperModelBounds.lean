import Submission.Obl.hs304_local_verdier_theory_exists.DerivedFlabbyPush
import Submission.Obl.hs304_local_verdier_theory_exists.ProperBoundedness
import Submission.Lib.HS304CompactSourceFunctors.TestTopology

/-! Actual ordinary proper image preserves the bounded flabby model class. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CompactSourceFunctors
open Submission.Obl.hs304_compact_source_bounded

noncomputable section

local instance properModelDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

local instance properModelPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).Additive where
  map_add := by intros; rfl

/-- The model used for proper comparison remains bounded in cohomology,
even when the terms of its flabby input are unbounded in both directions. -/
theorem properPush_model_bounded (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f)
    (I : CochainComplex (RealSheaf X.top) ℤ)
    (hfl : ∀ n : ℤ, (I.X n).IsFlasque)
    (hbound : DerivedCategory.TStructure.t.bounded (DerivedCategory.Q.obj I)) :
    DerivedCategory.TStructure.t.bounded
      (DerivedCategory.Q.obj
        (((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (TopCat.ofHom f)).mapHomologicalComplex
          (.up ℤ)).obj I)) := by
  letI : LocallyCompactSpace X.top := testSpace_locallyCompact X
  letI : SecondCountableTopology X.top := testSpace_secondCountable X
  obtain ⟨N, s, hs, ⟨e⟩⟩ := X.euclidean
  let c := PiLp.homeomorph (2 : ENNReal) (fun _ : Fin N => ℝ)
  let φ : X.top → (Fin N → ℝ) := fun x => c (e x).val
  have hφ : Continuous φ :=
    c.continuous.comp (continuous_subtype_val.comp e.continuous)
  have hinj : Function.Injective φ :=
    c.injective.comp (Subtype.val_injective.comp e.injective)
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hbound
  have hge : I.IsGE a := (DerivedCategory.isGE_Q_obj_iff I a).mp ha
  let A := derivedPlusOfCohomModel I a
  have hA : boundedAbove X.top A :=
    ⟨b, (DerivedCategory.Plus.isLE_ι_obj_iff A b).mp hb⟩
  let B := (derivedPush (TopCat.ofHom f)).obj A
  obtain ⟨d, hd⟩ := properPush_boundedAbove X Y f hf A hA
  obtain ⟨c, hc⟩ := B.property
  have hB : DerivedCategory.TStructure.t.bounded B.obj :=
    ⟨⟨c, hc⟩, ⟨d, (DerivedCategory.Plus.isLE_ι_obj_iff B d).mpr hd⟩⟩
  exact (DerivedCategory.TStructure.t.bounded).prop_of_iso
    (derivedPushOnCohomFlabbyIso N φ hφ hinj (TopCat.ofHom f) I a hfl) hB

end
end Submission.Obl.hs304_local_verdier_theory_exists
