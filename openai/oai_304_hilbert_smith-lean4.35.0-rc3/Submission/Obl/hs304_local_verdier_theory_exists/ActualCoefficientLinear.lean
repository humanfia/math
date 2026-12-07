import Submission.Obl.hs304_local_verdier_theory_exists.ActualProperOpen

/-! The actual ordinary proper/open operations retain addition and scalar multiplication. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory Topology
open Geometric
noncomputable section
variable {K : Type} [Field K] {X Y : TopCat.{0}}

theorem flasquePushforward_additive (q : X ⟶ Y) :
    (flasquePushforward (K := K) q).Additive where
  map_add := by intros; apply ObjectProperty.hom_ext; rfl

theorem flasqueOpenRestriction_additive (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    (flasqueOpenRestriction (K := K) i hi).Additive where
  map_add := by intros; apply ObjectProperty.hom_ext; rfl

local instance coefficientLinearSheaf (Z : TopCat.{0}) :
    Linear ℝ (Submission.Lib.HS304SheafWitt.RealSheaf Z) :=
  Submission.Lib.HS304SheafWitt.realSheafLinear Z

theorem flasquePushforward_linear (q : X ⟶ Y) :
    Functor.Linear ℝ (flasquePushforward (K := ℝ) q) where
  map_smul := by intros; apply ObjectProperty.hom_ext; rfl

theorem flasqueOpenRestriction_linear (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    Functor.Linear ℝ (flasqueOpenRestriction (K := ℝ) i hi) where
  map_smul := by intros; apply ObjectProperty.hom_ext; rfl

end
end Submission.Obl.hs304_local_verdier_theory_exists
