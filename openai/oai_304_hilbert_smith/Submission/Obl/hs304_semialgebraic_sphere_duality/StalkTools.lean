import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_semialgebraic_sphere_duality

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite

noncomputable section

/-- An isomorphism on all sufficiently small open sets induces an isomorphism
on the stalk at the given point. -/
lemma stalk_map_isIso_of_local {R : Type} [Ring R] {X : TopCat.{0}}
    {F G : X.Presheaf (ModuleCat.{0} R)} (f : F ⟶ G)
    (x : X) (U : Opens X) (hx : x ∈ U)
    (h : ∀ V : Opens X, V ≤ U → IsIso (f.app (op V))) :
    IsIso ((Presheaf.stalkFunctor (ModuleCat R) x).map f) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  let φ := ((Presheaf.stalkFunctor (ModuleCat R) x).map f).hom
  have kill : ∀ a, φ a = 0 → a = 0 := by
    intro a ha
    obtain ⟨V, hxV, s, rfl⟩ := F.exists_germ_eq a
    have hs : (G.germ V x hxV).hom ((f.app (op V)).hom s) =
        (G.germ V x hxV).hom 0 := by
      simpa only [map_zero] using
        (Presheaf.stalkFunctor_map_germ_apply V x hxV f s).symm.trans ha
    obtain ⟨W, hxW, iV, _, hsW⟩ := G.germ_eq x hxV hxV _ _ hs
    let Z : Opens X := W ⊓ U
    let iW : Z ⟶ W := homOfLE inf_le_left
    let jV : Z ⟶ V := iW ≫ iV
    haveI : IsIso (f.app (op Z)) := h Z inf_le_right
    have hsZ : (f.app (op Z)).hom ((F.map jV.op).hom s) = 0 := by
      have hn := congrArg (fun k => k.hom s) (f.naturality jV.op)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hn
      have he : (G.map jV.op).hom ((f.app (op V)).hom s) = 0 := by
        simpa [jV, Functor.map_comp, map_zero] using
          congrArg (fun t => (G.map iW.op).hom t) hsW
      exact hn.trans he
    have hsz : (F.map jV.op).hom s = 0 :=
      ((ConcreteCategory.isIso_iff_bijective (f.app (op Z))).mp inferInstance).injective
        (by simpa only [map_zero] using hsZ)
    have hg := congrArg (fun k => k.hom s)
      (F.germ_res jV x (show x ∈ Z from ⟨hxW, hx⟩))
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, hsz, map_zero] using hg.symm
  constructor
  · intro a b hab
    apply sub_eq_zero.mp
    apply kill (a - b)
    rw [map_sub]
    exact sub_eq_zero.mpr hab
  · intro a
    obtain ⟨V, hxV, s, rfl⟩ := G.exists_germ_eq a
    let W : Opens X := V ⊓ U
    let jV : W ⟶ V := homOfLE inf_le_left
    haveI : IsIso (f.app (op W)) := h W inf_le_right
    obtain ⟨t, ht⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp
      (inferInstance : IsIso (f.app (op W)))).surjective ((G.map jV.op).hom s)
    refine ⟨(F.germ W x ⟨hxV, hx⟩).hom t, ?_⟩
    change φ _ = _
    rw [show φ ((F.germ W x ⟨hxV, hx⟩).hom t) =
      (G.germ W x ⟨hxV, hx⟩).hom ((f.app (op W)).hom t) from
        Presheaf.stalkFunctor_map_germ_apply W x ⟨hxV, hx⟩ f t, ht]
    exact congrArg (fun k => k.hom s) (G.germ_res jV x ⟨hxV, hx⟩)

/-- A presheaf whose sections near a point are all zero has zero stalk. -/
lemma stalk_isZero_of_sections {R : Type} [Ring R] {X : TopCat.{0}}
    (F : X.Presheaf (ModuleCat.{0} R)) (x : X)
    (h : ∀ (U : Opens X), x ∈ U → IsZero (F.obj (op U))) :
    IsZero (F.stalk x) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  have hz : ∀ a : F.stalk x, a = 0 := by
    intro a
    obtain ⟨U, hx, s, rfl⟩ := F.exists_germ_eq a
    haveI : Subsingleton (F.obj (op U)) := ModuleCat.isZero_iff_subsingleton.mp (h U hx)
    rw [Subsingleton.elim s 0]
    exact map_zero _
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

end
end Submission.Obl.hs304_semialgebraic_sphere_duality
