import Mathlib

/-! A fully faithful functor can lift a simplex after its vertices are chosen. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_aspherical_singular_group_homology

open CategoryTheory Opposite
open scoped Simplicial

/-- A fully faithful functor lifts a diagram with specified lifts of its objects. -/
def liftDiagram {C D J : Type} [SmallCategory C] [SmallCategory D] [SmallCategory J]
    (F : C ⥤ D) [F.Full] [F.Faithful] (t : J ⥤ D) (c : J → C)
    (hc : ∀ i, F.obj (c i) = t.obj i) : J ⥤ C where
  obj := c
  map {i j} f := F.preimage (eqToHom (hc i) ≫ t.map f ≫ eqToHom (hc j).symm)
  map_id i := by
    apply F.map_injective
    simp
  map_comp f g := by
    apply F.map_injective
    simp [Category.assoc]

theorem liftDiagram_comp {C D J : Type} [SmallCategory C] [SmallCategory D] [SmallCategory J]
    (F : C ⥤ D) [F.Full] [F.Faithful] (t : J ⥤ D) (c : J → C)
    (hc : ∀ i, F.obj (c i) = t.obj i) : liftDiagram F t c hc ⋙ F = t := by
  refine CategoryTheory.Functor.ext hc ?_
  intro i j f
  exact F.map_preimage _

/-- Faithfulness cancels equality of diagrams whose objects already agree. -/
theorem functor_eq_of_comp_eq {C D J : Type} [SmallCategory C] [SmallCategory D]
    [SmallCategory J] (F : C ⥤ D) [F.Faithful] {a b : J ⥤ C}
    (hobj : ∀ i, a.obj i = b.obj i) (h : a ⋙ F = b ⋙ F) : a = b := by
  refine CategoryTheory.Functor.ext hobj ?_
  intro i j f
  apply F.map_injective
  simpa only [F.map_comp, eqToHom_map, CategoryTheory.Functor.comp_map] using
    CategoryTheory.Functor.congr_hom h f

/-- Naturality reads the vertices of a simplex in a map to a nerve. -/
theorem nerve_vertex_naturality {C : Type} [SmallCategory C] {S : SSet.{0}}
    (a : S ⟶ nerve C) {n : ℕ} (z : S.obj (op ⦋n⦌)) (i : Fin (n + 1)) :
    (a.app _ z).obj i =
      nerveEquiv (a.app (op ⦋0⦌) (S.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op z)) := by
  have h := ConcreteCategory.congr_hom
    (a.naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op) z
  exact (congrArg nerveEquiv h).symm

theorem yoneda_nerve_vertex {C : Type} [SmallCategory C] {n : ℕ}
    (b : (Δ[n] : SSet.{0}) ⟶ nerve C) (i : Fin (n + 1)) :
    (SSet.yonedaEquiv b).obj i =
      nerveEquiv (b.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i)) := by
  exact nerve_vertex_naturality b (SSet.yonedaEquiv (𝟙 Δ[n])) i

/-- A faithful nerve map distinguishes maps once their vertex maps agree. -/
theorem nerveMap_cancel_of_vertices {C D : Type} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) [F.Faithful] {S : SSet.{0}} {a b : S ⟶ nerve C}
    (h₀ : ∀ z, a.app (op ⦋0⦌) z = b.app (op ⦋0⦌) z)
    (h : a ≫ nerveMap F = b ≫ nerveMap F) : a = b := by
  ext n z
  obtain ⟨⟨n⟩⟩ := n
  apply functor_eq_of_comp_eq F
  · intro i
    exact (nerve_vertex_naturality a z i).trans
      ((congrArg nerveEquiv (h₀ _)).trans (nerve_vertex_naturality b z i).symm)
  · exact congrArg (fun k : S ⟶ nerve D => k.app _ z) h

private def boundaryVertex (n : ℕ) (i : Fin (n + 2)) :
    (SSet.boundary (n + 1)).obj (op ⦋0⦌) :=
  ⟨SSet.stdSimplex.obj₀Equiv.symm i, by
    rw [SSet.boundary_obj_eq_univ 0 (n + 1) (by omega)]
    trivial⟩

/-- The nerve of a fully faithful functor surjective on objects lifts every boundary. -/
theorem nerveMap_boundary_lifting {C D : Type} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) [F.Full] [F.Faithful] (hF : Function.Surjective F.obj) (n : ℕ) :
    HasLiftingProperty (SSet.boundary n).ι (nerveMap F) := by
  cases n with
  | zero =>
    constructor
    intro a b sq
    let t := SSet.yonedaEquiv b
    obtain ⟨c, hc⟩ := hF (t.obj 0)
    let l : (Δ[0] : SSet.{0}) ⟶ nerve C := SSet.yonedaEquiv.symm (ComposableArrows.mk₀ c)
    have hl : (SSet.boundary 0).ι ≫ l = a := SSet.boundary.hom_ext₀
    have hr : l ≫ nerveMap F = b := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      simp only [l, Equiv.apply_symm_apply]
      apply ComposableArrows.ext₀
      exact hc
    exact CommSq.HasLift.mk' { l := l, fac_left := hl, fac_right := hr }
  | succ n =>
    constructor
    intro a b sq
    let t := SSet.yonedaEquiv b
    let c (i : Fin (n + 2)) := nerveEquiv (a.app (op ⦋0⦌) (boundaryVertex n i))
    have hc (i : Fin (n + 2)) : F.obj (c i) = t.obj i := by
      have h := congrArg (fun k : (SSet.boundary (n + 1) : SSet) ⟶ nerve D =>
        nerveEquiv (k.app (op ⦋0⦌) (boundaryVertex n i))) sq.w
      change F.obj (c i) =
        nerveEquiv (b.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i)) at h
      exact h.trans (yoneda_nerve_vertex b i).symm
    let L := liftDiagram F t c hc
    let l : (Δ[n + 1] : SSet.{0}) ⟶ nerve C := SSet.yonedaEquiv.symm L
    have hr : l ≫ nerveMap F = b := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      simp only [l, Equiv.apply_symm_apply]
      exact liftDiagram_comp F t c hc
    have hl : (SSet.boundary (n + 1)).ι ≫ l = a := by
      apply nerveMap_cancel_of_vertices F
      · rintro ⟨v, hv⟩
        obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
        apply nerveEquiv.injective
        change nerveEquiv (l.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i)) = c i
        rw [← yoneda_nerve_vertex]
        simp only [l, Equiv.apply_symm_apply]
        rfl
      · simpa only [Category.assoc, hr] using sq.w.symm
    exact CommSq.HasLift.mk' { l := l, fac_left := hl, fac_right := hr }

end Submission.Obl.hs304_aspherical_singular_group_homology
