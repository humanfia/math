-- Adapted from this LOT tree, o239 `hs304_native_orbit_generator_isometry`,
-- session x0994, commit f70e103f (branch x1000 at 207751e7),
-- Submission/Obl/hs304_native_orbit_generator_isometry/InvariantPush.lean.
-- Only the namespace was renamed into this obligation's namespace.
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Algebra.Category.ModuleCat.Basic

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_orbit_generator_eq_punctured_deck

open CategoryTheory

noncomputable section

/-- The literal direct-image endomorphism associated to an upstairs map over
the base and a sheaf map to its direct image. -/
def invariantPushEnd (R : Type) [Ring R] {X Y : TopCat.{0}}
    (q : X ⟶ Y) (g : X ⟶ X) (h : g ≫ q = q)
    {A : X.Sheaf (ModuleCat.{0} R)}
    (a : A ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{0} R) g).obj A) :
    End ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) q).obj A) :=
  (TopCat.Sheaf.pushforward (ModuleCat.{0} R) q).map a ≫
    (eqToIso (congrArg (fun f : X ⟶ Y =>
      TopCat.Sheaf.pushforward (ModuleCat.{0} R) f) h)).hom.app A

/-- A commuting square upstairs is carried to the exact endomorphisms over
an invariant base map, including the equality transport of that base map. -/
theorem invariantPushEnd_naturality (R : Type) [Ring R] {X Y : TopCat.{0}}
    (q : X ⟶ Y) (g : X ⟶ X) (h : g ≫ q = q)
    {A B : X.Sheaf (ModuleCat.{0} R)}
    (a : A ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{0} R) g).obj A)
    (b : B ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{0} R) g).obj B)
    (e : A ⟶ B)
    (he : a ≫ (TopCat.Sheaf.pushforward (ModuleCat.{0} R) g).map e = e ≫ b) :
    invariantPushEnd R q g h a ≫ (TopCat.Sheaf.pushforward (ModuleCat.{0} R) q).map e =
      (TopCat.Sheaf.pushforward (ModuleCat.{0} R) q).map e ≫ invariantPushEnd R q g h b := by
  let Q := TopCat.Sheaf.pushforward (ModuleCat.{0} R) q
  let G := TopCat.Sheaf.pushforward (ModuleCat.{0} R) g
  let β : G ⋙ Q ≅ Q := eqToIso (congrArg (fun f : X ⟶ Y =>
    TopCat.Sheaf.pushforward (ModuleCat.{0} R) f) h)
  have hn := β.hom.naturality e
  change Q.map (G.map e) ≫ β.hom.app B = β.hom.app A ≫ Q.map e at hn
  change (Q.map a ≫ β.hom.app A) ≫ Q.map e = Q.map e ≫ (Q.map b ≫ β.hom.app B)
  rw [Category.assoc, ← hn, ← Q.map_comp_assoc, he, Q.map_comp]
  exact Category.assoc _ _ _

end
end Submission.Obl.hs304_orbit_generator_eq_punctured_deck
