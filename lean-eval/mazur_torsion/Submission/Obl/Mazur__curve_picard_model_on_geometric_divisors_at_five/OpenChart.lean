import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.TotalPresheaf
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open AlgebraicGeometry CategoryTheory Opposite Limits TotalPresheaf
universe u
noncomputable section
variable {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u)
structure OpenChart where
  space : Over S
  value : F.obj (op space)
  injective (T : Over S) : Function.Injective (fun f : T ⟶ space => F.map f.op value)
  locus {T : Over S} (a : F.obj (op T)) : T.left.Opens
  factors {T V : Over S} (g : V ⟶ T) (a : F.obj (op T)) :
    (∃ f : V ⟶ space, F.map f.op value = F.map g.op a) ↔ Set.range g.left ⊆ locus a
namespace OpenChart
variable {F} (H : OpenChart F)
abbrev universal := element F H.space H.value
def map : yoneda.obj H.space.left ⟶ TotalPresheaf.functor F := yonedaEquiv.symm H.universal
theorem restrict_injective (Y : Scheme.{u}) :
    Function.Injective (fun f : Y ⟶ H.space.left => restrict F f H.universal) := by
  intro f g h
  let T := Over.mk (f ≫ H.space.hom)
  let f' : T ⟶ H.space := Over.homMk f
  let g' : T ⟶ H.space := Over.homMk g (congrArg Element.base h).symm
  apply congrArg Over.Hom.left (a₁ := f') (a₂ := g')
  apply H.injective T
  apply element_inj F T
  exact (restrict_element F f' H.value).symm.trans (h.trans (restrict_element F g' H.value))
theorem restrict_factors {Y Z : Scheme.{u}} (g : Z ⟶ Y) (a : Element F Y) :
    (∃ f : Z ⟶ H.space.left, restrict F f H.universal = restrict F g a) ↔
      Set.range g ⊆ (H.locus a.value).1 := by
  let T := Over.mk a.base
  let V := Over.mk (g ≫ a.base)
  let g' : V ⟶ T := Over.homMk g
  rw [← show (∃ f : V ⟶ H.space, F.map f.op H.value = F.map g'.op a.value) ↔
    Set.range g ⊆ (H.locus a.value).1 from H.factors g' a.value]
  constructor
  · rintro ⟨f, hf⟩
    let f' : V ⟶ H.space := Over.homMk f (congrArg Element.base hf)
    refine ⟨f', element_inj F V ?_⟩
    exact (restrict_element F f' _).symm.trans (hf.trans (restrict_element F g' _))
  · rintro ⟨f, hf⟩
    exact ⟨f.left, (restrict_element F f _).trans
      ((congrArg (element F V) hf).trans (restrict_element F g' _).symm)⟩
theorem isOpenImmersion : IsOpenImmersion.presheaf H.map := by
  classical
  apply MorphismProperty.relative.of_exists
  intro Y g
  let a : Element F Y := yonedaEquiv g
  let U : Y.Opens := H.locus a.value
  obtain ⟨k, hk⟩ := (H.restrict_factors U.ι a).mpr (by simp [U])
  refine ⟨U, yoneda.map k, U.ι, ?_, inferInstance⟩
  have app {Z : Scheme.{u}} (f : Z ⟶ Y) : g.app (op Z) f = restrict F f a :=
    congr($(yonedaEquiv.symm_apply_apply g).app (op Z) f).symm
  apply IsPullback.of_forall_isPullback_app
  rintro ⟨Z⟩
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro z
    change restrict F (z ≫ k) H.universal = g.app (op Z) (z ≫ U.ι)
    rw [app, ← restrict_comp, hk, restrict_comp]
  · rintro x y ⟨_, h⟩
    exact (cancel_mono U.ι).mp h
  · rintro (x : Z ⟶ H.space.left) (y : Z ⟶ Y) h
    change restrict F x H.universal = g.app (op Z) y at h
    rw [app] at h
    have hy : Set.range y ⊆ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]
      exact (H.restrict_factors y a).mp ⟨x, h⟩
    let z := IsOpenImmersion.lift U.ι y hy
    have hz : z ≫ U.ι = y := IsOpenImmersion.lift_fac ..
    refine ⟨z, H.restrict_injective Z ?_, hz⟩
    change restrict F (z ≫ k) H.universal = restrict F x H.universal
    rw [← restrict_comp, hk, restrict_comp, hz, h]
end OpenChart
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
