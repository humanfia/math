import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.DeckKernel
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.PicardDescent
import Submission.Lib.AbelianTorsionPoints
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace PicardDescent
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open Submission.Lib.CurvePicard RelativePicard DeckAction FrameDescent
noncomputable section
universe u
variable {S : Scheme.{u}} {V T : Over S} (j : V ⟶ T) {G : Type*} [Group G] (A : DeckAction j.left G)
def deckHom (g : G) : V ⟶ V :=
  Over.homMk (A.hom g) (by rw [← j.w, ← Category.assoc, A.over])
@[simp] theorem deckHom_over (g : G) : deckHom j A g ≫ j = j := Over.OverMorphism.ext (A.over g)
variable (C : Over S)
abbrev curveAction : DeckAction (C ◁ j).left G := A.baseChange (whisker_square C j)
theorem curveAction_hom (g : G) : (curveAction j A C).hom g = (C ◁ deckHom j A g).left := by
  apply (whisker_square C j).hom_ext
  · rw [show (curveAction j A C).hom g = A.baseChangeHom (whisker_square C j) g from rfl,
      baseChangeHom_fst, proj, Over.whiskerLeft_left_snd]
    rfl
  · rw [show (curveAction j A C).hom g = A.baseChangeHom (whisker_square C j) g from rfl,
      baseChangeHom_snd, ← Over.comp_left, ← MonoidalCategory.whiskerLeft_comp, deckHom_over]
variable {C} (c : Over.mk (𝟙 S) ⟶ C)
theorem curveAction_mark (g : G) : (mark c V).left ≫ (curveAction j A C).hom g =
    A.hom g ≫ (mark c V).left := by
  rw [curveAction_hom]
  exact congrArg Over.Hom.left (mark_natural c (deckHom j A g))
variable [GeometricallyIntegral C.hom] [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom]
    [Fintype G] (torsor : A.FiniteTorsor)
    (hp : Mazur__abelian_hom_connected_finite_factor.IsoOnSections (proj C V))
include hp torsor in
theorem galois_pull_injective : Function.Injective (RelativePicard.pull c j) := by
  apply (injective_iff_map_eq_one _).mpr
  intro L h
  apply Subtype.ext
  apply (curveAction j A C).eq_one_of_marked_pull (torsor.baseChange A (whisker_square C j))
    (section_proj c T) (section_proj c V) (congrArg Over.Hom.left (mark_natural c j))
    A.hom (curveAction_mark j A c) hp L.val L.property.1
  exact congrArg Subtype.val h
include hp torsor in
theorem galois_glue (L : classes c V) (inv : ∀ g, RelativePicard.pull c (deckHom j A g) L = L) :
    ∃! M : classes c T, RelativePicard.pull c j M = L := by
  let D := curveAction j A C
  have hD := torsor.baseChange A (whisker_square C j)
  obtain ⟨E,he,-,-⟩ := exists_actionFrames (proj C V) (mark c V).left (section_proj c V) hp
    D.hom A.hom D.one D.mul (curveAction_mark j A c) L.val L.property.1 (fun g => by
      rw [show D.hom g = _ from curveAction_hom j A C g]
      exact congrArg Subtype.val (inv g))
  obtain ⟨l,hl⟩ := hD.descend D E
  let m := rigidify c l
  have lift : Picard.pull (C ◁ j).left m = L.val := by
    rw [show m = rigidify c l from rfl, rigidify_pull, hl, he, rigidify_eq c L.property.1]
  have := torsor.surjective
  have := torsor.finite
  have mem : m ∈ classes c T := by
    refine ⟨rigidify_mark c l, fun k _ _ t x => ?_⟩
    obtain ⟨z,rfl⟩ := Submission.Lib.AbelianTorsionPoints.lift_geometric_points_of_surjective j t x
    rw [MonoidalCategory.whiskerLeft_comp, Over.comp_left, Picard.pull_comp_apply, lift]
    exact L.property.2 k t z
  have lm : RelativePicard.pull c j ⟨m,mem⟩ = L := Subtype.ext lift
  exact ⟨⟨m,mem⟩,lm,fun _ h => galois_pull_injective j A c torsor hp (h.trans lm.symm)⟩
end
end PicardDescent
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
