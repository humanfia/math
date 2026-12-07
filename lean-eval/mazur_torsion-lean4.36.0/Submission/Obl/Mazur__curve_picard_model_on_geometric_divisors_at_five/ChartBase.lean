import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.TotalPresheaf
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.DeckBaseChange
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace TotalPresheaf
open AlgebraicGeometry CategoryTheory Opposite
universe u
noncomputable section
variable {S B X Y : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u) (q : B ⟶ S)
abbrev overFunctor := (Over.map q).op ⋙ F
def forgetBase (a : Element (overFunctor F q) X) : Element F X :=
  element F ((Over.map q).obj (Over.mk a.base)) a.value
def withBase (s : X ⟶ B) (a : Element F X) (h : a.base = s ≫ q) :
    Element (overFunctor F q) X :=
  ⟨s, ofBase F a h⟩
theorem forget_withBase (s : X ⟶ B) (a : Element F X) (h : a.base = s ≫ q) :
    forgetBase F q (withBase F q s a h) = a := element_ofBase F a h
theorem ext_over {a b : Element (overFunctor F q) X} (h : a.base = b.base)
    (e : forgetBase F q a = forgetBase F q b) : a = b := by
  obtain ⟨s,v⟩ := a
  obtain ⟨t,w⟩ := b
  change s = t at h
  subst t
  exact congrArg (Element.mk s) (element_inj F ((Over.map q).obj (Over.mk s)) e)
theorem forget_restrict (g : Y ⟶ X) (a : Element (overFunctor F q) X) :
    forgetBase F q (restrict (overFunctor F q) g a) = restrict F g (forgetBase F q a) := by
  let j : Over.mk (g ≫ a.base) ⟶ Over.mk a.base := Over.homMk g
  exact (restrict_element F ((Over.map q).map j) a.value).symm
variable {F q} {G : Type*} [Group G] (A : DeckAction q G)
def twist (g : G) (a : Element (overFunctor F q) X) : Element (overFunctor F q) X :=
  withBase F q (a.base ≫ A.hom g) (forgetBase F q a) (by
    change a.base ≫ q = (a.base ≫ A.hom g) ≫ q
    rw [Category.assoc, A.over])
theorem forget_twist (g : G) (a : Element (overFunctor F q) X) :
    forgetBase F q (twist A g a) = forgetBase F q a := forget_withBase ..
theorem twist_one (a : Element (overFunctor F q) X) : twist A 1 a = a :=
  ext_over F q (by change a.base ≫ A.hom 1 = _; rw [A.one, Category.comp_id]) (forget_twist ..)
theorem twist_mul (g k : G) (a : Element (overFunctor F q) X) :
    twist A k (twist A g a) = twist A (g*k) a :=
  ext_over F q (by change (a.base ≫ A.hom g) ≫ A.hom k = _; rw [Category.assoc, ← A.mul]; rfl)
    (by simp only [forget_twist])
theorem twist_restrict (g : G) (f : Y ⟶ X) (a : Element (overFunctor F q) X) :
    twist A g (restrict (overFunctor F q) f a) = restrict (overFunctor F q) f (twist A g a) :=
  ext_over F q (Category.assoc ..) (by simp only [forget_restrict, forget_twist])
end
end TotalPresheaf
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
