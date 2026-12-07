import Submission.Obl.hs304_compact_cylinder_neutral.GermLemma
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.PullbackStalks
import Submission.Lib.HS304SheafCharacters.CompactSectionsCoproduct
import Submission.Lib.HS304CoefficientSheaf.CompactCoefficientExtension

/-!
# Stalks of a direct image along a closed map with compact fibres

For a closed map `f : W ⟶ Y` of a Hausdorff space with compact fibres, the stalk
of the direct image `f_* L` at `y` is the module of global sections of the
inverse image of `L` on the fibre `f⁻¹ y`. The comparison is the actual
inverse-image adjunction unit, restricted to the fibre. This is the sheaf-level
input of proper base change at a point.
-/

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set
open Submission.Lib.HS304SheafCharacters
open GermLemma

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {W Y : TopCat.{0}}

/-- The fibre of a map over a point, with its subspace topology. -/
abbrev fiberSpace (f : W ⟶ Y) (y : Y) : TopCat.{0} := TopCat.of (f ⁻¹' {y})

/-- The inclusion of a fibre. -/
def fiberInclusion (f : W ⟶ Y) (y : Y) : fiberSpace f y ⟶ W :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

theorem fiberInclusion_isInducing (f : W ⟶ Y) (y : Y) :
    Topology.IsInducing (fiberInclusion f y) :=
  Topology.IsInducing.subtypeVal

/-- The actual inverse-image adjunction unit along a fibre inclusion. -/
abbrev fiberUnit (f : W ⟶ Y) (y : Y) :
    𝟭 (TopCat.Sheaf (ModuleCat.{0} K) W) ⟶
      TopCat.Sheaf.pullback (ModuleCat.{0} K) (fiberInclusion f y) ⋙
        TopCat.Sheaf.pushforward (ModuleCat.{0} K) (fiberInclusion f y) :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} K) (fiberInclusion f y)).unit

theorem fiberInclusion_preimage_eq_top (f : W ⟶ Y) (y : Y) (U : Opens Y) (hy : y ∈ U) :
    (Opens.map (fiberInclusion f y)).obj ((Opens.map f).obj U) = ⊤ := by
  ext x
  simp only [Opens.coe_top, mem_univ, iff_true]
  change f x.1 ∈ U
  rw [show f x.1 = y from x.2]
  exact hy

/-- The unit at an open neighbourhood of a fibre, followed by the identification
of the inverse image of that neighbourhood with the whole fibre. -/
def fiberRestrict (f : W ⟶ Y) (y : Y) (L : TopCat.Sheaf (ModuleCat.{0} K) W)
    (U : Opens Y) (hy : y ∈ U) :
    L.presheaf.obj (op ((Opens.map f).obj U)) ⟶
      ((TopCat.Sheaf.pullback (ModuleCat.{0} K) (fiberInclusion f y)).obj L).presheaf.obj
        (op ⊤) :=
  ((fiberUnit (K := K) f y).app L).hom.app (op ((Opens.map f).obj U)) ≫
    ((TopCat.Sheaf.pullback (ModuleCat.{0} K) (fiberInclusion f y)).obj L).presheaf.map
      (eqToHom (fiberInclusion_preimage_eq_top f y U hy).symm).op

theorem fiberRestrict_res (f : W ⟶ Y) (y : Y) (L : TopCat.Sheaf (ModuleCat.{0} K) W)
    (U V : Opens Y) (hy : y ∈ V) (hVU : V ≤ U) :
    L.presheaf.map ((Opens.map f).map (homOfLE hVU)).op ≫ fiberRestrict f y L V hy =
      fiberRestrict f y L U (hVU hy) := by
  dsimp only [fiberRestrict]
  rw [← Category.assoc]
  erw [((fiberUnit (K := K) f y).app L).hom.naturality]
  rw [Category.assoc]
  congr 1
  change ((TopCat.Sheaf.pullback (ModuleCat.{0} K) (fiberInclusion f y)).obj L).presheaf.map _ ≫
      ((TopCat.Sheaf.pullback (ModuleCat.{0} K) (fiberInclusion f y)).obj L).presheaf.map _ =
    ((TopCat.Sheaf.pullback (ModuleCat.{0} K) (fiberInclusion f y)).obj L).presheaf.map _
  rw [← Functor.map_comp]
  rfl

/-- The comparison from the stalk of the direct image to the global sections
of the inverse image on the fibre. -/
def stalkToFiber (f : W ⟶ Y) (y : Y) (L : TopCat.Sheaf (ModuleCat.{0} K) W) :
    (sheafStalk (K := K) y).obj ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).obj L) ⟶
      (moduleSheafGlobalSections (K := K) (fiberSpace f y)).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{0} K) (fiberInclusion f y)).obj L) :=
  colimit.desc _
    { pt := _
      ι :=
        { app := fun U => fiberRestrict f y L U.unop.1 U.unop.2
          naturality := by
            intro U V i
            change L.presheaf.map ((Opens.map f).map i.unop).op ≫ fiberRestrict f y L _ _ =
              fiberRestrict f y L _ _ ≫ 𝟙 _
            rw [Category.comp_id]
            exact fiberRestrict_res f y L U.unop.1 V.unop.1 V.unop.2 (leOfHom i.unop) } }

theorem germ_stalkToFiber (f : W ⟶ Y) (y : Y) (L : TopCat.Sheaf (ModuleCat.{0} K) W)
    (U : Opens Y) (hy : y ∈ U) :
    ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).obj L).presheaf.germ U y hy ≫
      stalkToFiber f y L = fiberRestrict f y L U hy :=
  colimit.ι_desc _ _

theorem germ_stalkToFiber_apply (f : W ⟶ Y) (y : Y) (L : TopCat.Sheaf (ModuleCat.{0} K) W)
    (U : Opens Y) (hy : y ∈ U) (s : L.presheaf.obj (op ((Opens.map f).obj U))) :
    stalkToFiber f y L
        (((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).obj L).presheaf.germ U y hy s) =
      fiberRestrict f y L U hy s := by
  rw [← germ_stalkToFiber f y L U hy]
  rfl

/-- The comparison is natural in the sheaf. -/
def stalkToFiberNat (f : W ⟶ Y) (y : Y) :
    TopCat.Sheaf.pushforward (ModuleCat.{0} K) f ⋙ sheafStalk (K := K) y ⟶
      TopCat.Sheaf.pullback (ModuleCat.{0} K) (fiberInclusion f y) ⋙
        moduleSheafGlobalSections (K := K) (fiberSpace f y) where
  app L := stalkToFiber f y L
  naturality := by
    intro L L' a
    apply TopCat.Presheaf.stalk_hom_ext
    intro U hy
    change _ ≫ ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} K) y).map
        ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).map a).hom ≫ stalkToFiber f y L') =
      _ ≫ (stalkToFiber f y L ≫
        ((TopCat.Sheaf.pullback (ModuleCat.{0} K) (fiberInclusion f y)).map a).hom.app (op ⊤))
    rw [← Category.assoc, TopCat.Presheaf.stalkFunctor_map_germ, Category.assoc]
    erw [germ_stalkToFiber]
    rw [← Category.assoc]
    erw [germ_stalkToFiber]
    dsimp only [fiberRestrict]
    have hn := congrArg (fun k => k.hom.app (op ((Opens.map f).obj U)))
      ((fiberUnit (K := K) f y).naturality a)
    change a.hom.app (op ((Opens.map f).obj U)) ≫
        ((fiberUnit (K := K) f y).app L').hom.app (op ((Opens.map f).obj U)) =
      ((fiberUnit (K := K) f y).app L).hom.app (op ((Opens.map f).obj U)) ≫
        ((TopCat.Sheaf.pullback (ModuleCat.{0} K) (fiberInclusion f y)).map a).hom.app
          (op ((Opens.map (fiberInclusion f y)).obj ((Opens.map f).obj U))) at hn
    rw [← Category.assoc]
    erw [hn]
    simp only [Category.assoc]
    congr 1
    exact (((TopCat.Sheaf.pullback (ModuleCat.{0} K) (fiberInclusion f y)).map a).hom.naturality
      (eqToHom (fiberInclusion_preimage_eq_top f y U hy).symm).op).symm

variable [T2Space W]

/-- The fibre comparison is bijective for a closed map with compact fibres. -/
theorem stalkToFiber_bijective (f : W ⟶ Y) (hf : IsClosedMap f)
    (hK : ∀ y : Y, IsCompact (f ⁻¹' {y})) (y : Y) (L : TopCat.Sheaf (ModuleCat.{0} K) W) :
    Function.Bijective (stalkToFiber f y L) := by
  let ι := fiberInclusion f y
  let η : L ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{0} K) ι).obj
      ((TopCat.Sheaf.pullback (ModuleCat.{0} K) ι).obj L) := (fiberUnit (K := K) f y).app L
  have hbij : ∀ x ∈ f ⁻¹' {y}, Function.Bijective ((sheafStalk (K := K) x).map η) := by
    intro x hx
    have := Submission.Obl.hs304_open_core_image_duality.AmbientSupport.sheafPullback_unit_stalk_isIso_of_isInducing
      (K := K) ι (fiberInclusion_isInducing f y) L ⟨x, hx⟩
    exact (ConcreteCategory.isIso_iff_bijective _).mp this
  constructor
  · intro a b hab
    obtain ⟨U₁, hy₁, s₁, rfl⟩ := TopCat.Presheaf.exists_germ_eq
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).obj L).presheaf a
    obtain ⟨U₂, hy₂, s₂, rfl⟩ := TopCat.Presheaf.exists_germ_eq
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).obj L).presheaf b
    let U := U₁ ⊓ U₂
    have hyU : y ∈ U := ⟨hy₁, hy₂⟩
    let Q := (Opens.map f).obj U
    let a' := L.presheaf.map ((Opens.map f).map (homOfLE (inf_le_left : U ≤ U₁))).op s₁
    let b' := L.presheaf.map ((Opens.map f).map (homOfLE (inf_le_right : U ≤ U₂))).op s₂
    have hab' : fiberRestrict f y L U hyU a' = fiberRestrict f y L U hyU b' := by
      dsimp only [a', b']
      rw [← ConcreteCategory.comp_apply, fiberRestrict_res,
        ← ConcreteCategory.comp_apply, fiberRestrict_res]
      simpa only [germ_stalkToFiber_apply] using hab
    have hη : η.hom.app (op Q) (a' - b') = 0 := by
      let r := ((TopCat.Sheaf.pullback (ModuleCat.{0} K) ι).obj L).presheaf.map
        (eqToHom (fiberInclusion_preimage_eq_top f y U hyU).symm).op
      have hr : Function.Injective r :=
        ((ConcreteCategory.isIso_iff_bijective r).mp (by dsimp only [r]; infer_instance)).1
      apply hr
      change fiberRestrict f y L U hyU (a' - b') = r 0
      rw [map_sub, hab', sub_self, map_zero]
    have hCQ : f ⁻¹' {y} ⊆ Q := by
      intro x hx
      change f x ∈ U
      rw [hx]
      exact hyU
    obtain ⟨V, hVQ, hCV, hV⟩ := exists_eq_zero_near_of_map_eq_zero η _
      (fun x hx => (hbij x hx).1) Q hCQ (a' - b') hη
    obtain ⟨O, hO, hyO, hOV⟩ :=
      Submission.Lib.HS304CoefficientSheaf.closedMap_exists_open_preimage_subset
        f.hom hf y V V.isOpen hCV
    let T : Opens Y := ⟨O ∩ (U : Set Y), hO.inter U.isOpen⟩
    have hyT : y ∈ T := ⟨hyO, hyU⟩
    have hTU : T ≤ U := fun _ hx => hx.2
    have hTV : (Opens.map f).obj T ≤ V := fun _ hx => hOV hx.1
    have heq : L.presheaf.map ((Opens.map f).map (homOfLE hTU)).op a' =
        L.presheaf.map ((Opens.map f).map (homOfLE hTU)).op b' := by
      have h := congrArg (L.presheaf.map (homOfLE hTV).op) hV
      rw [map_zero, ← Functor.map_comp_apply] at h
      change L.presheaf.map ((Opens.map f).map (homOfLE hTU)).op (a' - b') = 0 at h
      simpa only [map_sub, sub_eq_zero] using h
    apply TopCat.Presheaf.germ_ext
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).obj L).presheaf T hyT
      (homOfLE (hTU.trans inf_le_left)) (homOfLE (hTU.trans inf_le_right))
    dsimp only [a', b'] at heq
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply] at heq
    exact heq
  · intro t
    let N := (TopCat.Sheaf.pushforward (ModuleCat.{0} K) ι).obj
      ((TopCat.Sheaf.pullback (ModuleCat.{0} K) ι).obj L)
    let t' : N.presheaf.obj (op ⊤) := t
    obtain ⟨V, hV, hCV, s, hs⟩ :=
      exists_lift_near_compact η (f ⁻¹' {y}) (hK y) hbij ⊤ (by simp) t'
    obtain ⟨O, hO, hyO, hOV⟩ :=
      Submission.Lib.HS304CoefficientSheaf.closedMap_exists_open_preimage_subset
        f.hom hf y V V.isOpen hCV
    let U : Opens Y := ⟨O, hO⟩
    have hUV : (Opens.map f).obj U ≤ V := hOV
    refine ⟨((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).obj L).presheaf.germ U y hyO
      (L.presheaf.map (homOfLE hUV).op s), ?_⟩
    rw [germ_stalkToFiber_apply]
    change ((TopCat.Sheaf.pullback (ModuleCat.{0} K) ι).obj L).presheaf.map _
      (η.hom.app _ (L.presheaf.map (homOfLE hUV).op s)) = t
    rw [map_res η, hs]
    change ((TopCat.Sheaf.pullback (ModuleCat.{0} K) ι).obj L).presheaf.map _
      (((TopCat.Sheaf.pullback (ModuleCat.{0} K) ι).obj L).presheaf.map _
        (((TopCat.Sheaf.pullback (ModuleCat.{0} K) ι).obj L).presheaf.map _ t)) = t
    simp only [← Functor.map_comp_apply]
    convert (Functor.map_id_apply
      ((TopCat.Sheaf.pullback (ModuleCat.{0} K) ι).obj L).presheaf (op ⊤) t) using 2

/-- Proper base change at a point, on ordinary module sheaves, uses the
canonical inverse-image unit rather than a chosen abstract isomorphism. -/
theorem stalkToFiber_isIso (f : W ⟶ Y) (hf : IsClosedMap f)
    (hK : ∀ y : Y, IsCompact (f ⁻¹' {y})) (y : Y)
    (L : TopCat.Sheaf (ModuleCat.{0} K) W) : IsIso (stalkToFiber f y L) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr (stalkToFiber_bijective f hf hK y L)

/-- The canonical compact-fibre comparison is a natural isomorphism. -/
def properStalkIso (f : W ⟶ Y) (hf : IsClosedMap f)
    (hK : ∀ y : Y, IsCompact (f ⁻¹' {y})) (y : Y) :
    TopCat.Sheaf.pushforward (ModuleCat.{0} K) f ⋙ sheafStalk (K := K) y ≅
      TopCat.Sheaf.pullback (ModuleCat.{0} K) (fiberInclusion f y) ⋙
        moduleSheafGlobalSections (K := K) (fiberSpace f y) :=
  NatIso.ofComponents (fun L => by
    have := stalkToFiber_isIso f hf hK y L
    exact asIso (stalkToFiber f y L)) (fun a => (stalkToFiberNat f y).naturality a)

end

end Submission.Obl.hs304_compact_cylinder_neutral
