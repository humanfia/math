import Submission.Lib.HS304CoefficientSheaf.FiberStalk

/-!
# Naturality of compact-fiber coefficient base change

The actual stalk restriction commutes with coefficient linear maps and with
upstairs maps over the base. Thus the compact-fiber comparison retains the
coefficient operators and character action used by the decomposition.
-/

namespace Submission.Lib.HS304CoefficientSheaf

open CategoryTheory TopologicalSpace Opposite Set

set_option backward.isDefEq.respectTransparency false in
/-- The direct-image stalk restriction is natural in the coefficient module. -/
theorem fiberStalkRestriction_coefficientMap {R A B : Type} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (L : A →ₗ[R] B) {X Y : TopCat.{0}} (q : X ⟶ Y) (y : Y) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) y).map
        (((TopCat.Sheaf.pushforward (ModuleCat.{0} R) q).map
          (locallyConstantSheafMap L X)).hom) ≫ fiberStalkRestriction R B q y =
      fiberStalkRestriction R A q y ≫ ModuleCat.ofHom (LocallyConstant.mapₗ R L) := by
  apply TopCat.Presheaf.stalk_hom_ext (locallyConstantPushforward R A q).obj
  intro U hyU
  have hB := fiberStalkRestriction_germ R B q y U hyU
  dsimp only [locallyConstantPushforward] at hB
  rw [← Category.assoc, TopCat.Presheaf.stalkFunctor_map_germ, Category.assoc,
    hB, ← Category.assoc, fiberStalkRestriction_germ]
  ext s x
  rfl

/-- A map over the base restricts to every fiber. -/
def fiberEndomorphism {X Y : TopCat.{0}} (q : X ⟶ Y) (h : C(X, X))
    (hq : ∀ x : X, q (h x) = q x) (y : Y) : C(q ⁻¹' {y}, q ⁻¹' {y}) :=
  ⟨fun x => ⟨h x.1, by change q (h x.1) = y; rw [hq]; exact x.2⟩, by fun_prop⟩

set_option backward.isDefEq.respectTransparency false in
/-- Base change identifies the stalk action of an upstairs map with ordinary
precomposition by its restriction to the fiber. -/
theorem fiberStalkRestriction_precompose (R A : Type) [Ring R] [AddCommGroup A] [Module R A]
    {X Y : TopCat.{0}} (q : X ⟶ Y) (h : C(X, X)) (hq : ∀ x : X, q (h x) = q x) (y : Y) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) y).map
        (locallyConstantPushforwardPrecompose R A q h hq).hom ≫ fiberStalkRestriction R A q y =
      fiberStalkRestriction R A q y ≫
        ModuleCat.ofHom (LocallyConstant.comapₗ R (Z := A) (fiberEndomorphism q h hq y)) := by
  apply TopCat.Presheaf.stalk_hom_ext (locallyConstantPushforward R A q).obj
  intro U hyU
  rw [← Category.assoc, TopCat.Presheaf.stalkFunctor_map_germ, Category.assoc,
    fiberStalkRestriction_germ, ← Category.assoc, fiberStalkRestriction_germ]
  ext s x
  rfl

end Submission.Lib.HS304CoefficientSheaf
