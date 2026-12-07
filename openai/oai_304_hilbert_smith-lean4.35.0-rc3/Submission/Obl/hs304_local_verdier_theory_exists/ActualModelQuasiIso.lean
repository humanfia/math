import Submission.Obl.hs304_local_verdier_theory_exists.ActualCoefficientLinear
import Submission.Obl.hs304_local_verdier_theory_exists.QuotientOperation
import Submission.Obl.hs304_local_verdier_theory_exists.OrdinarySectionAcyclicity
import Submission.Lib.HS304TestTopology

/-! The actual termwise proper/open operations preserve native derived
denominators on all flabby coefficient models. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory Topology TopologicalSpace
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CompactSourceFunctors
noncomputable section
local instance modelOperationDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance modelOperationFlabbyPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (Geometric.flasquePushforward (K := ℝ) f).Additive := flasquePushforward_additive f
local instance modelOperationFlabbyOpenAdditive {X Y : TopCat.{0}}
    (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    (Geometric.flasqueOpenRestriction (K := ℝ) i hi).Additive :=
  flasqueOpenRestriction_additive i hi
local instance modelOperationSheafPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).Additive where
  map_add := by intros; rfl

/-- Native denominators are preserved by actual ordinary image, without
any bounds on the terms of the flabby complexes. -/
theorem actualFlabbyProperCochain_map_isIso (X Y : TestSpace)
    (f : C(X.top, Y.top))
    {I J : CochainComplex (Geometric.FlasqueSheaf ℝ X.top) ℤ} (g : I ⟶ J)
    (hg : IsIso (DerivedCategory.Q.map
      (((Geometric.flasqueSheaves ℝ X.top).ι.mapHomologicalComplex (.up ℤ)).map g))) :
    IsIso (DerivedCategory.Q.map
      (((Geometric.flasqueSheaves ℝ Y.top).ι.mapHomologicalComplex (.up ℤ)).map
        (((Geometric.flasquePushforward (K := ℝ) (TopCat.ofHom f)).mapHomologicalComplex
          (.up ℤ)).map g))) := by
  letI : LocallyCompactSpace X.top := testSpace_locallyCompact X
  letI : SecondCountableTopology X.top := testSpace_secondCountable X
  let P := Geometric.flasqueSheaves ℝ X.top
  let g' := (P.ι.mapHomologicalComplex (.up ℤ)).map g
  letI : QuasiIso g' := (DerivedCategory.isIso_Q_map_iff_quasiIso (RealSheaf X.top) _).mp hg
  obtain ⟨N, s, hs, ⟨e⟩⟩ := X.euclidean
  let c := PiLp.homeomorph (2 : ENNReal) (fun _ : Fin N => ℝ)
  let φ : X.top → (Fin N → ℝ) := fun x => c (e x).val
  have hφ : Continuous φ := c.continuous.comp (continuous_subtype_val.comp e.continuous)
  have hinj : Function.Injective φ := c.injective.comp (Subtype.val_injective.comp e.injective)
  letI := pushforward_complex_map_quasiIso N φ hφ hinj (TopCat.ofHom f) g'
    (fun n => (I.X n).property) (fun n => (J.X n).property)
  change IsIso (DerivedCategory.Q.map
    (((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (TopCat.ofHom f)).mapHomologicalComplex
      (.up ℤ)).map g'))
  infer_instance

/-- Exact ordinary open restriction preserves the same actual denominators. -/
theorem actualFlabbyOpenCochain_map_isIso (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : IsOpenEmbedding i)
    {I J : CochainComplex (Geometric.FlasqueSheaf ℝ X.top) ℤ} (g : I ⟶ J)
    (hg : IsIso (DerivedCategory.Q.map
      (((Geometric.flasqueSheaves ℝ X.top).ι.mapHomologicalComplex (.up ℤ)).map g))) :
    IsIso (DerivedCategory.Q.map
      (((Geometric.flasqueSheaves ℝ U.top).ι.mapHomologicalComplex (.up ℤ)).map
        (((Geometric.flasqueOpenRestriction (K := ℝ) (TopCat.ofHom i) hi).mapHomologicalComplex
          (.up ℤ)).map g))) := by
  let P := Geometric.flasqueSheaves ℝ X.top
  let g' := (P.ι.mapHomologicalComplex (.up ℤ)).map g
  letI : (openSheafRestriction i hi).Additive := openRestrictionAdditive i hi
  letI : (openSheafRestriction i hi).PreservesHomology :=
    Submission.Lib.HS304TestTopology.openRestriction_exact ℝ (TopCat.ofHom i) hi
  letI : QuasiIso g' := (DerivedCategory.isIso_Q_map_iff_quasiIso (RealSheaf X.top) _).mp hg
  change IsIso (DerivedCategory.Q.map
    (((openSheafRestriction i hi).mapHomologicalComplex (.up ℤ)).map g'))
  infer_instance

end
end Submission.Obl.hs304_local_verdier_theory_exists
