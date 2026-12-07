-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165 (hs304_concrete_sphere_lattice),
-- session x0610, commit 231100d, file Submission/Obl/hs304_concrete_sphere_lattice/CutoffPushRestriction.lean;
-- only the namespace was moved to Submission.Obl.hs304_compact_source_germ_calculus.Poly.
import Submission.Lib.HS304TestTopology.DerivedOpenBaseChange
import Submission.Lib.HS304SheafWitt.Basic

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_germ_calculus.Poly

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

local instance cutoffPushRestrictionDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance cutoffPushRestrictionPushAdditive {X Y : TopCat.{0}} (q : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) q).Additive where
  map_add := by intros; rfl
local instance cutoffPushRestrictionAdditive {X : TopCat.{0}} (U : Opens X) :
    (topologicalRestriction ℝ U).Additive where
  map_add := by intros; rfl
local instance cutoffPushSourceRestrictionAdditive {X Y : TopCat.{0}} (q : X ⟶ Y) (U : Opens Y) :
    (sourcePreimageRestriction ℝ q U).Additive where
  map_add := by intros; rfl

/-- Actual derived open base change transports an isomorphism on a source
preimage to an isomorphism on the corresponding direct-image restriction. -/
theorem derivedPush_isIso_on_open_of_source {X Y : TopCat.{0}} (q : X ⟶ Y) (U : Opens Y)
    {A B : Ambient X} (a : A ⟶ B)
    [IsIso ((sourcePreimageRestriction ℝ q U).rightDerivedFunctorPlus.map a)] :
    IsIso ((topologicalRestriction ℝ U).rightDerivedFunctorPlus.map ((derivedPush q).map a)) := by
  have h : IsIso (((sourcePreimageRestriction ℝ q U).rightDerivedFunctorPlus ⋙
      derivedPush (restrictedProjection q U)).map a) := by
    change IsIso ((derivedPush (restrictedProjection q U)).map
      ((sourcePreimageRestriction ℝ q U).rightDerivedFunctorPlus.map a))
    infer_instance
  exact (NatIso.isIso_map_iff (derivedPushforwardOpenRestrictionIso ℝ q U) a).mpr h

end

end Submission.Obl.hs304_compact_source_germ_calculus.Poly
