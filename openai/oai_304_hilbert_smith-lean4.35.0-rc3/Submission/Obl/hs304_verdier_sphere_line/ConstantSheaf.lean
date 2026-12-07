import Mathlib
import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304SheafCharacters
import Submission.Lib.HS304TestTopology

/-!
# The real constant sheaf through its locally constant model

Maps out of the constant sheaf are determined by the image of the unit
section, every global section defines such a map, endomorphisms on a
preconnected space are scalars, and the naive pullback along an open
embedding is again the constant sheaf, compatibly with the unit section.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_verdier_sphere_line

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology
open Submission.Lib.HS304SheafWitt

noncomputable section

/-- Real locally constant functions, the concrete model of the constant sheaf. -/
abbrev lcSheaf (X : TopCat.{0}) : RealSheaf X :=
  Submission.Lib.HS304SheafCharacters.locallyConstantModuleSheaf ℝ X

/-- The actual constant sheaf is the locally constant model (accepted lib). -/
def realConstantIsoLC (X : TopCat.{0}) : realConstant X ≅ lcSheaf X :=
  Submission.Lib.HS304SheafCharacters.constantSheafLocallyConstantIso ℝ X

/-- The unit section of the locally constant model. -/
def lcOne (X : TopCat.{0}) : (lcSheaf X).obj.obj (op ⊤) :=
  (LocallyConstant.const _ (1 : ℝ) : LocallyConstant (⊤ : Opens X) ℝ)

/-- The value of a map out of the constant sheaf on the unit section. -/
def evalOne {X : TopCat.{0}} {G : RealSheaf X} (f : lcSheaf X ⟶ G) : G.obj.obj (op ⊤) :=
  (f.hom.app (op ⊤)).hom (lcOne X)

/-- The constant presheaf, whose sheafification is `realConstant`. -/
abbrev constPresheaf (X : TopCat.{0}) : (Opens X)ᵒᵖ ⥤ ModuleCat.{0} ℝ :=
  (Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of ℝ ℝ)

/-- A presheaf map out of the constant presheaf is fixed by its value on one
at the whole space. -/
theorem constPresheaf_hom_ext {X : TopCat.{0}} {P : (Opens X)ᵒᵖ ⥤ ModuleCat.{0} ℝ}
    (α β : constPresheaf X ⟶ P)
    (h : (α.app (op ⊤)).hom (1 : ℝ) = (β.app (op ⊤)).hom (1 : ℝ)) : α = β := by
  ext U : 2
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  have hα := congrArg (fun f => (f).hom (1 : ℝ))
    (α.naturality (homOfLE (le_top : U.unop ≤ ⊤)).op)
  have hβ := congrArg (fun f => (f).hom (1 : ℝ))
    (β.naturality (homOfLE (le_top : U.unop ≤ ⊤)).op)
  simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
    ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hα hβ
  rw [hα, hβ]
  congr 1

/-- The unit of sheafification followed by the comparison sends one to the
unit section. -/
theorem toSheafify_comp_isoLC (X : TopCat.{0}) :
    toSheafify (Opens.grothendieckTopology X) (constPresheaf X) ≫ (realConstantIsoLC X).hom.hom =
      Submission.Lib.HS304SheafCharacters.constantToLocallyConstant ℝ X :=
  toSheafify_sheafifyLift _ _ _

/-- Maps out of the constant sheaf are determined by the unit section. -/
theorem evalOne_injective {X : TopCat.{0}} {G : RealSheaf X} {f g : lcSheaf X ⟶ G}
    (h : evalOne f = evalOne g) : f = g := by
  have key : (realConstantIsoLC X).hom ≫ f = (realConstantIsoLC X).hom ≫ g := by
    apply ObjectProperty.hom_ext
    apply sheafify_hom_ext (Opens.grothendieckTopology X) _ _ G.property
    change toSheafify _ (constPresheaf X) ≫ (realConstantIsoLC X).hom.hom ≫ f.hom =
      toSheafify _ (constPresheaf X) ≫ (realConstantIsoLC X).hom.hom ≫ g.hom
    rw [← Category.assoc, ← Category.assoc, toSheafify_comp_isoLC]
    apply constPresheaf_hom_ext
    exact h
  simpa using congrArg (fun k => (realConstantIsoLC X).inv ≫ k) key

/-- The presheaf map out of the constant presheaf with a given value at the
whole space. -/
def constPresheafHom {X : TopCat.{0}} (G : RealSheaf X) (s : G.obj.obj (op ⊤)) :
    constPresheaf X ⟶ G.obj where
  app U := ModuleCat.ofHom (LinearMap.toSpanSingleton ℝ _
    ((G.obj.map (homOfLE (le_top : U.unop ≤ ⊤)).op).hom s))
  naturality := by
    intro U V i
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
      ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.toSpanSingleton_apply, one_smul]
    rw [← ModuleCat.comp_apply, ← G.obj.map_comp]
    rfl

/-- The map out of the constant sheaf with a given unit value. -/
def homOfSection {X : TopCat.{0}} (G : RealSheaf X) (s : G.obj.obj (op ⊤)) :
    lcSheaf X ⟶ G :=
  (realConstantIsoLC X).inv ≫
    ObjectProperty.homMk (sheafifyLift (Opens.grothendieckTopology X)
      (constPresheafHom G s) G.property)

theorem isoLC_inv_lcOne (X : TopCat.{0}) :
    ((realConstantIsoLC X).inv.hom.app (op ⊤)).hom (lcOne X) =
      ((toSheafify (Opens.grothendieckTopology X) (constPresheaf X)).app (op ⊤)).hom
        (1 : ℝ) := by
  have h := congrArg (fun k => ((k.app (op ⊤)).hom (1 : ℝ)))
    (toSheafify_comp_isoLC X)
  simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.coe_comp,
    Function.comp_apply] at h
  have hid : (realConstantIsoLC X).hom.hom ≫ (realConstantIsoLC X).inv.hom = 𝟙 _ := by
    rw [← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id]
    rfl
  have h2 := congrArg (fun k => ((k.app (op ⊤)).hom
    (((toSheafify (Opens.grothendieckTopology X) (constPresheaf X)).app (op ⊤)).hom (1 : ℝ)))) hid
  simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.coe_comp,
    Function.comp_apply, NatTrans.id_app, ModuleCat.hom_id, LinearMap.id_coe, id_eq] at h2
  rw [← h2]
  congr 1
  exact (h.trans rfl).symm

@[simp] theorem evalOne_homOfSection {X : TopCat.{0}} (G : RealSheaf X)
    (s : G.obj.obj (op ⊤)) : evalOne (homOfSection G s) = s := by
  unfold evalOne homOfSection
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ModuleCat.hom_comp,
    LinearMap.coe_comp, Function.comp_apply, isoLC_inv_lcOne]
  have h := congrArg (fun k => ((k.app (op ⊤)).hom (1 : ℝ)))
    (toSheafify_sheafifyLift (Opens.grothendieckTopology X) (constPresheafHom G s) G.property)
  simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.coe_comp,
    Function.comp_apply] at h
  change ((sheafifyLift _ (constPresheafHom G s) G.property).app (op ⊤)).hom _ = s
  rw [h]
  simp [constPresheafHom]

/-- Every global section is the unit value of a unique map. -/
theorem evalOne_surjective {X : TopCat.{0}} (G : RealSheaf X) :
    Function.Surjective (evalOne (G := G)) :=
  fun s => ⟨homOfSection G s, evalOne_homOfSection G s⟩

/-- Naturality of the unit value in the target. -/
theorem evalOne_comp {X : TopCat.{0}} {G H : RealSheaf X} (f : lcSheaf X ⟶ G) (g : G ⟶ H) :
    evalOne (f ≫ g) = (g.hom.app (op ⊤)).hom (evalOne f) := rfl


section Scalars

local instance realSheafLinearInst (X : TopCat.{0}) : Linear ℝ (RealSheaf X) :=
  realSheafLinear X

theorem evalOne_smul {X : TopCat.{0}} {G : RealSheaf X} (c : ℝ) (f : lcSheaf X ⟶ G) :
    evalOne (c • f) = c • evalOne f := rfl

theorem evalOne_id (X : TopCat.{0}) : evalOne (𝟙 (lcSheaf X)) = lcOne X := rfl

/-- On a preconnected space every endomorphism of the constant sheaf is a scalar. -/
theorem lc_endo_eq_smul (X : TopCat.{0}) [PreconnectedSpace X] (f : lcSheaf X ⟶ lcSheaf X) :
    ∃ c : ℝ, f = c • 𝟙 _ := by
  let v : LocallyConstant (⊤ : Opens X) ℝ := evalOne f
  have : PreconnectedSpace (⊤ : Opens X) :=
    Subtype.preconnectedSpace isPreconnected_univ
  by_cases hX : Nonempty (⊤ : Opens X)
  · obtain ⟨x⟩ := hX
    refine ⟨v x, evalOne_injective ?_⟩
    rw [evalOne_smul, evalOne_id]
    change v = v x • (LocallyConstant.const _ (1 : ℝ) : LocallyConstant (⊤ : Opens X) ℝ)
    ext y
    change v y = v x * 1
    rw [mul_one]
    exact v.isLocallyConstant.apply_eq_of_preconnectedSpace y x
  · refine ⟨0, evalOne_injective ?_⟩
    change v = _
    ext y
    exact (hX ⟨y⟩).elim

/-- The same for the actual constant sheaf. -/
theorem realConstant_endo_eq_smul (X : TopCat.{0}) [PreconnectedSpace X]
    (f : realConstant X ⟶ realConstant X) : ∃ c : ℝ, f = c • 𝟙 _ := by
  obtain ⟨c, hc⟩ := lc_endo_eq_smul X ((realConstantIsoLC X).inv ≫ f ≫ (realConstantIsoLC X).hom)
  refine ⟨c, ?_⟩
  have h := congrArg (fun k => (realConstantIsoLC X).hom ≫ k ≫ (realConstantIsoLC X).inv) hc
  simpa using h

end Scalars

section Pullback

variable {X U : TopCat.{0}} {ι : U ⟶ X} (hι : IsOpenEmbedding ι)

/-- Sections of the pulled back model over `W` are functions on `ι '' W`. -/
def pullbackLCSections (W : Opens U) :
    ((hι.sheafPullback (ModuleCat.{0} ℝ)).obj (lcSheaf X)).obj.obj (op W) ≅
      (lcSheaf U).obj.obj (op W) :=
  (Submission.Lib.HS304TestTopology.locallyConstantComapLinearEquiv ℝ ℝ
    (hι.toIsEmbedding.homeomorphImage (W : Set U))).toModuleIso

/-- The naive pullback of the constant model along an open embedding is the
constant model, by composing functions with the embedding. -/
def pullbackLC : (hι.sheafPullback (ModuleCat.{0} ℝ)).obj (lcSheaf X) ≅ lcSheaf U :=
  (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology U) (ModuleCat.{0} ℝ)).preimageIso
    (NatIso.ofComponents (fun W => pullbackLCSections hι W.unop)
      (by intro W W' i; ext f; rfl))

/-- The pullback comparison keeps the unit section. -/
theorem pullbackLC_inv_lcOne :
    (((pullbackLC hι).inv.hom.app (op ⊤)).hom (lcOne U)) =
      ((lcSheaf X).obj.map (homOfLE (le_top : hι.functor.obj ⊤ ≤ ⊤)).op).hom (lcOne X) :=
  rfl

/-- The unit value of a pulled back map is the restriction of the unit value. -/
theorem evalOne_pullback {G : RealSheaf X} (f : lcSheaf X ⟶ G) :
    evalOne ((pullbackLC hι).inv ≫ (hι.sheafPullback (ModuleCat.{0} ℝ)).map f) =
      (G.obj.map (homOfLE (le_top : hι.functor.obj ⊤ ≤ ⊤)).op).hom (evalOne f) := by
  change ((f.hom.app (op (hι.functor.obj ⊤))).hom
    (((pullbackLC hι).inv.hom.app (op ⊤)).hom (lcOne U))) = _
  rw [pullbackLC_inv_lcOne]
  unfold evalOne
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, f.hom.naturality]

end Pullback

end

end Submission.Obl.hs304_verdier_sphere_line
