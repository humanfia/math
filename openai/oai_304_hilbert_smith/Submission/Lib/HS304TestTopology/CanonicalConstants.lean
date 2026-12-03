-- Adapted from: here:o028
import Submission.Lib.HS304TestTopology.OpenExtension
import Mathlib.CategoryTheory.Sites.ConstantSheaf

/-!
Canonical constant-coefficient maps. The construction uses the actual
sheafification adjunction and fixes the coefficient one.

The normalization follows the shared-carrier construction on the same LOT
obligation, session x0254, Submission/Lib/HS304SheafWitt/Canonical.lean.
-/

namespace Submission.Lib.HS304TestTopology

open CategoryTheory TopologicalSpace Opposite

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

abbrev constantModuleSheaf (R : Type) [Ring R] (A : ModuleCat.{0} R) (X : TopCat.{0}) :
    X.Sheaf (ModuleCat.{0} R) :=
  (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} R)).obj A

def constantModuleUnit (R : Type) [Ring R] (A : ModuleCat.{0} R) (X : TopCat.{0}) :
    (Functor.const (Opens X)ᵒᵖ).obj A ⟶ (constantModuleSheaf R A X).obj :=
  (sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat.{0} R)).unit.app _

def constantModulePush (R : Type) [Ring R] (A : ModuleCat.{0} R)
    {X Y : TopCat.{0}} (f : X ⟶ Y) :
    constantModuleSheaf R A Y ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).obj (constantModuleSheaf R A X) :=
  ((sheafificationAdjunction (Opens.grothendieckTopology Y) (ModuleCat.{0} R)).homEquiv _ _).symm
    (Functor.whiskerLeft (Opens.map f).op (constantModuleUnit R A X))

/-- The coefficient map is normalized by the sheafification unit. -/
theorem constantModulePush_unit (R : Type) [Ring R] (A : ModuleCat.{0} R)
    {X Y : TopCat.{0}} (f : X ⟶ Y) :
    constantModuleUnit R A Y ≫ (constantModulePush R A f).hom =
      Functor.whiskerLeft (Opens.map f).op (constantModuleUnit R A X) := by
  exact (sheafificationAdjunction (Opens.grothendieckTopology Y)
    (ModuleCat.{0} R)).homEquiv
      ((Functor.const (Opens Y)ᵒᵖ).obj A)
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).obj (constantModuleSheaf R A X))
      |>.apply_symm_apply _

theorem constantModulePush_id (R : Type) [Ring R] (A : ModuleCat.{0} R) (X : TopCat.{0}) :
    constantModulePush R A (𝟙 X) = 𝟙 (constantModuleSheaf R A X) := by
  apply ((sheafificationAdjunction (Opens.grothendieckTopology X)
    (ModuleCat.{0} R)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  change constantModuleUnit R A X ≫ (constantModulePush R A (𝟙 X)).hom =
    constantModuleUnit R A X ≫ 𝟙 _
  rw [constantModulePush_unit, Category.comp_id]
  rfl

/-- Canonical coefficient maps respect composition without a scalar choice. -/
theorem constantModulePush_comp (R : Type) [Ring R] (A : ModuleCat.{0} R)
    {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    constantModulePush R A (f ≫ g) = constantModulePush R A g ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{0} R) g).map (constantModulePush R A f) := by
  apply ((sheafificationAdjunction (Opens.grothendieckTopology Z)
    (ModuleCat.{0} R)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  change constantModuleUnit R A Z ≫ (constantModulePush R A (f ≫ g)).hom =
    constantModuleUnit R A Z ≫ _
  rw [constantModulePush_unit]
  apply NatTrans.ext
  funext O
  change (constantModuleUnit R A X).app _ =
    (constantModuleUnit R A Z).app O ≫
      ((constantModulePush R A g).hom.app O ≫
        (constantModulePush R A f).hom.app (op ((Opens.map g).obj O.unop)))
  have hg := congr_app (constantModulePush_unit R A g) O
  change (constantModuleUnit R A Z).app O ≫ (constantModulePush R A g).hom.app O =
    (constantModuleUnit R A Y).app (op ((Opens.map g).obj O.unop)) at hg
  rw [← Category.assoc, hg]
  exact (congr_app (constantModulePush_unit R A f) (op ((Opens.map g).obj O.unop))).symm

theorem constantModulePush_congr (R : Type) [Ring R] (A : ModuleCat.{0} R)
    {X Y : TopCat.{0}} {f g : X ⟶ Y} (h : f = g) :
    constantModulePush R A f ≫ eqToHom
        (congrArg (fun k : X ⟶ Y =>
          (TopCat.Sheaf.pushforward (ModuleCat.{0} R) k).obj (constantModuleSheaf R A X)) h) =
      constantModulePush R A g := by
  cases h
  simp

/-- A retraction of spaces gives a retraction of its canonical coefficient map. -/
def constantModulePushRetraction (R : Type) [Ring R] (A : ModuleCat.{0} R)
    {X Y : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ X) (h : g ≫ f = 𝟙 Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).obj (constantModuleSheaf R A X) ⟶
      constantModuleSheaf R A Y :=
  (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).map (constantModulePush R A g) ≫
    eqToHom (congrArg (fun k : Y ⟶ Y =>
      (TopCat.Sheaf.pushforward (ModuleCat.{0} R) k).obj (constantModuleSheaf R A Y)) h)

def constantModulePushSplitMono (R : Type) [Ring R] (A : ModuleCat.{0} R)
    {X Y : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ X) (h : g ≫ f = 𝟙 Y) :
    SplitMono (constantModulePush R A f) where
  retraction := constantModulePushRetraction R A f g h
  id := by
    dsimp only [constantModulePushRetraction]
    rw [← Category.assoc, ← constantModulePush_comp]
    exact (constantModulePush_congr R A h).trans (constantModulePush_id R A Y)

/-- A homeomorphism induces an isomorphism by the canonical coefficient-one
map itself, with no choice of a scalar normalization. -/
theorem constantModulePush_isIso_of_iso (R : Type) [Ring R] (A : ModuleCat.{0} R)
    {X Y : TopCat.{0}} (e : X ≅ Y) : IsIso (constantModulePush R A e.hom) := by
  let b := constantModulePushRetraction R A e.hom e.inv e.inv_hom_id
  have hab : constantModulePush R A e.hom ≫ b = 𝟙 _ :=
    (constantModulePushSplitMono R A e.hom e.inv e.inv_hom_id).id
  haveI : Mono ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) e.hom).map
      (constantModulePush R A e.inv)) :=
    ((constantModulePushSplitMono R A e.inv e.hom e.hom_inv_id).map
      (TopCat.Sheaf.pushforward (ModuleCat.{0} R) e.hom)).mono
  haveI : Mono b := by
    dsimp [b, constantModulePushRetraction]
    infer_instance
  refine ⟨⟨b, hab, ?_⟩⟩
  apply (cancel_mono b).mp
  simp only [Category.assoc, hab, Category.comp_id, Category.id_comp]

/-- Direct image along a homeomorphism is the actual equivalence of module
sheaf categories, with inverse given by the inverse homeomorphism. -/
def moduleSheafPushforwardEquivalence (R : Type) [Ring R] {X Y : TopCat.{0}} (e : X ≅ Y) :
    X.Sheaf (ModuleCat.{0} R) ≌ Y.Sheaf (ModuleCat.{0} R) :=
  CategoryTheory.Equivalence.mk
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) e.hom)
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) e.inv)
    (eqToIso (congrArg (fun k : X ⟶ X => TopCat.Sheaf.pushforward (ModuleCat.{0} R) k)
      e.hom_inv_id)).symm
    (eqToIso (congrArg (fun k : Y ⟶ Y => TopCat.Sheaf.pushforward (ModuleCat.{0} R) k)
      e.inv_hom_id))

theorem moduleSheafPushforward_exact_of_iso (R : Type) [Ring R]
    {X Y : TopCat.{0}} (e : X ≅ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) e.hom).PreservesHomology := by
  letI : (TopCat.Sheaf.pushforward (ModuleCat.{0} R) e.hom).IsLeftAdjoint :=
    (moduleSheafPushforwardEquivalence R e).toAdjunction.isLeftAdjoint
  letI : (TopCat.Sheaf.pushforward (ModuleCat.{0} R) e.hom).Additive := ⟨by intros; rfl⟩
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

end

end Submission.Lib.HS304TestTopology
