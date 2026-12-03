-- Adapted from: here:o165
-- Point-category development by x0613 and x0723 in this LOT tree.
import Mathlib
import Submission.Lib.HS304SheafWitt.Basic

/-!
# Real sheaves on a space with at most one point

On a subsingleton space every open set is `⊥` or `⊤`, a sheaf vanishes on `⊥`, and
evaluation at `⊤` is faithful and full on sheaf morphisms. Consequently every real
sheaf on such a space is an injective object, a sheaf is zero when its global
sections are zero, and a nonzero sheaf receives a nonzero morphism from the real
constant sheaf. The statements are made for `Sheaf (Opens.grothendieckTopology X) _`,
which is definitionally `RealSheaf X`.
-/

set_option autoImplicit false

namespace Submission.Lib.HS304PointWitt

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Submission.Lib.HS304SheafWitt

namespace PointSheaf

/-- Real sheaves, as objects of the site sheaf category. -/
abbrev PSh (X : TopCat.{0}) := Sheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)

theorem hom_eq {X : TopCat.{0}} {U V : (Opens X)ᵒᵖ} (f g : U ⟶ V) : f = g :=
  Quiver.Hom.unop_inj (Subsingleton.elim _ _)

theorem eq_op_top {X : TopCat.{0}} {U : (Opens X)ᵒᵖ} (h : U.unop = ⊤) : U = op ⊤ := by
  rw [← h]

variable {X : TopCat.{0}} [Subsingleton X]

theorem opens_eq_bot_or_top (U : Opens X) : U = ⊥ ∨ U = ⊤ := by
  by_cases h : ∃ x, x ∈ U
  · right
    obtain ⟨x, hx⟩ := h
    ext y
    simp only [Opens.coe_top, Set.mem_univ, iff_true, SetLike.mem_coe]
    rw [Subsingleton.elim y x]
    exact hx
  · left
    ext y
    simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false, SetLike.mem_coe]
    exact fun hy => h ⟨y, hy⟩

theorem isZero_obj_of_ne_top (F : PSh X) (U : (Opens X)ᵒᵖ) (hU : U.unop ≠ ⊤) :
    IsZero (F.obj.obj U) := by
  rcases opens_eq_bot_or_top U.unop with h | h
  · have hU' : U = op ⊥ := by rw [← h]
    subst hU'
    exact (TopCat.Sheaf.isTerminalOfEmpty (X := X) F).isZero
  · exact absurd h hU

open Classical in
/-- The presheaf morphism with a prescribed component on global sections. -/
noncomputable def presheafHomOfTop (F G : PSh X)
    (u : F.obj.obj (op ⊤) ⟶ G.obj.obj (op ⊤)) : F.obj ⟶ G.obj where
  app U := if h : U.unop = ⊤ then
      F.obj.map (eqToHom (eq_op_top h)) ≫ u ≫ G.obj.map (eqToHom (eq_op_top h).symm)
    else 0
  naturality U V f := by
    by_cases hV : V.unop = ⊤
    · have hU : U.unop = ⊤ := top_le_iff.mp (hV ▸ leOfHom f.unop)
      rw [dif_pos hV, dif_pos hU]
      simp only [← Category.assoc, ← F.obj.map_comp]
      simp only [Category.assoc, ← G.obj.map_comp]
      rw [hom_eq (f ≫ eqToHom (eq_op_top hV)) (eqToHom (eq_op_top hU)),
        hom_eq (eqToHom (eq_op_top hU).symm ≫ f) (eqToHom (eq_op_top hV).symm)]
    · exact (isZero_obj_of_ne_top G V hV).eq_of_tgt _ _

/-- The sheaf morphism with a prescribed component on global sections. -/
noncomputable def homOfTop (F G : PSh X)
    (u : F.obj.obj (op ⊤) ⟶ G.obj.obj (op ⊤)) : F ⟶ G :=
  ObjectProperty.homMk (presheafHomOfTop F G u)

theorem homOfTop_app_top (F G : PSh X) (u : F.obj.obj (op ⊤) ⟶ G.obj.obj (op ⊤)) :
    (homOfTop F G u).hom.app (op ⊤) = u := by
  change (presheafHomOfTop F G u).app (op ⊤) = u
  simp [presheafHomOfTop]

/-- Morphisms of sheaves agreeing on global sections are equal. -/
theorem hom_ext_top {F G : PSh X} {f g : F ⟶ G}
    (h : f.hom.app (op ⊤) = g.hom.app (op ⊤)) : f = g := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  by_cases hU : U.unop = ⊤
  · obtain rfl := eq_op_top hU
    exact h
  · exact (isZero_obj_of_ne_top G U hU).eq_of_tgt _ _

theorem isZero_of_isZero_top (F : PSh X) (hF : IsZero (F.obj.obj (op ⊤))) : IsZero F := by
  rw [IsZero.iff_id_eq_zero]
  exact hom_ext_top (hF.eq_of_src _ _)

/-- Evaluation at the top open preserves monomorphisms. -/
theorem mono_app_top {F G : PSh X} (f : F ⟶ G) [Mono f] : Mono (f.hom.app (op ⊤)) := by
  let adj := constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)
    (isTerminalTop (α := Opens X))
  have := Functor.preservesMonomorphisms_of_adjunction adj
  exact Functor.map_mono ((sheafSections (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj
    (op ⊤)) f

theorem injective (G : PSh X) : Injective G where
  factors {A B} g f _ := by
    have hm : Mono (f.hom.app (op ⊤)) := mono_app_top f
    have : Module.Injective ℝ (G.obj.obj (op ⊤)) :=
      Module.injective_of_isSemisimpleRing ℝ _
    have : Injective (G.obj.obj (op ⊤)) :=
      Module.injective_object_of_injective_module ℝ (G.obj.obj (op ⊤))
    refine ⟨homOfTop B G (Injective.factorThru (g.hom.app (op ⊤)) (f.hom.app (op ⊤))), ?_⟩
    apply hom_ext_top
    rw [InducedCategory.comp_hom, NatTrans.comp_app, homOfTop_app_top,
      Injective.comp_factorThru]

/-- A nonzero sheaf receives a nonzero morphism from the real constant sheaf. -/
theorem exists_ne_zero_from_constant (G : PSh X) (hG : ¬ IsZero G) :
    ∃ f : (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj
      (ModuleCat.of ℝ ℝ) ⟶ G, f ≠ 0 := by
  have hG' : ¬ IsZero (G.obj.obj (op ⊤)) := fun h => hG (isZero_of_isZero_top G h)
  let adj := constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)
    (isTerminalTop (α := Opens X))
  obtain ⟨v, hv⟩ : ∃ v : G.obj.obj (op ⊤), v ≠ 0 := by
    by_contra h
    push Not at h
    have : Subsingleton (G.obj.obj (op ⊤)) := ⟨fun a b => (h a).trans (h b).symm⟩
    exact hG' (ModuleCat.isZero_of_subsingleton _)
  let u : ModuleCat.of ℝ ℝ ⟶ G.obj.obj (op ⊤) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℝ _ v)
  refine ⟨(adj.homEquiv _ _).symm u, fun h0 => hv ?_⟩
  have h1 : adj.homEquiv _ _ ((adj.homEquiv _ _).symm u) = adj.homEquiv _ _ 0 := by rw [h0]
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_apply, Functor.map_zero, comp_zero] at h1
  have := congrArg (fun φ : ModuleCat.of ℝ ℝ ⟶ G.obj.obj (op ⊤) => φ.hom (1 : ℝ)) h1
  simpa [u] using this

end PointSheaf

end Submission.Lib.HS304PointWitt
