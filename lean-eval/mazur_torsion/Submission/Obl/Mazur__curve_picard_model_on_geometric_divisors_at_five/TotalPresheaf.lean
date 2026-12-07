import Mathlib.AlgebraicGeometry.Sites.Representability
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace TotalPresheaf
open AlgebraicGeometry CategoryTheory Opposite
universe u
noncomputable section
variable {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u)
structure Element (X : Scheme.{u}) where
  base : X ⟶ S
  value : F.obj (op (Over.mk base))
def element (T : Over S) (v : F.obj (op T)) : Element F T.left := ⟨T.hom, v⟩
theorem element_inj (T : Over S) {v w : F.obj (op T)} (h : element F T v = element F T w) : v = w := by
  cases h
  rfl
def restrict {X Y : Scheme.{u}} (f : X ⟶ Y) (a : Element F Y) : Element F X :=
  ⟨f ≫ a.base, F.map (Over.homMk f : Over.mk (f ≫ a.base) ⟶ Over.mk a.base).op a.value⟩
theorem restrict_element {T V : Over S} (f : V ⟶ T) (v : F.obj (op T)) :
    restrict F f.left (element F T v) = element F V (F.map f.op v) := by
  obtain ⟨X, t, rfl⟩ := V.mk_surjective
  obtain ⟨g, w, rfl⟩ := Over.homMk_surjective f
  change X ⟶ T.left at g
  change g ≫ T.hom = t at w
  subst t
  rfl
theorem restrict_id {X : Scheme.{u}} (a : Element F X) : restrict F (𝟙 X) a = a := by
  obtain ⟨t,v⟩ := a
  exact (restrict_element F (𝟙 (Over.mk t)) v).trans (by simp [element])
theorem restrict_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (a : Element F Z) :
    restrict F f (restrict F g a) = restrict F (f ≫ g) a := by
  obtain ⟨t,v⟩ := a
  let G : Over.mk (g ≫ t) ⟶ Over.mk t := Over.homMk g
  let H : Over.mk (f ≫ g ≫ t) ⟶ Over.mk (g ≫ t) := Over.homMk f
  change restrict F H.left (restrict F G.left (element F (Over.mk t) v)) =
    restrict F (H ≫ G).left (element F (Over.mk t) v)
  rw [restrict_element, restrict_element, restrict_element, op_comp, Functor.map_comp_apply]
abbrev functor : Scheme.{u}ᵒᵖ ⥤ Type u where
  obj X := Element F X.unop
  map f := ↾(restrict F f.unop)
  map_id _ := by apply ConcreteCategory.hom_ext; exact restrict_id F
  map_comp f g := by apply ConcreteCategory.hom_ext; exact fun a => (restrict_comp F g.unop f.unop a).symm
/-- Regard an absolute element with a specified base map as a relative section. -/
def ofBase {X : Scheme.{u}} (a : Element F X) {t : X ⟶ S} (h : a.base = t) :
    F.obj (op (Over.mk t)) := h ▸ a.value
theorem element_ofBase {X : Scheme.{u}} (a : Element F X) {t : X ⟶ S} (h : a.base = t) :
    element F (Over.mk t) (ofBase F a h) = a := by cases a; subst t; rfl
variable {F} {X : Scheme.{u}} (r : (functor F).RepresentableBy X)
def structureMap : X ⟶ S := (r.homEquiv (𝟙 X)).base
theorem base_homEquiv {Y : Scheme.{u}} (g : Y ⟶ X) : (r.homEquiv g).base = g ≫ structureMap r := by
  have h := r.homEquiv_comp g (𝟙 X)
  rw [Category.comp_id] at h
  exact congrArg Element.base h
/-- Representing the total presheaf amounts to representing the relative
presheaf by the same scheme with its universal structure map. -/
def relative : F.RepresentableBy (Over.mk (structureMap r)) where
  homEquiv {V} :=
    { toFun := fun f => ofBase F (r.homEquiv f.left) ((base_homEquiv r _).trans f.w)
      invFun := fun a => Over.homMk (r.homEquiv.symm (element F V a)) (by
        exact (base_homEquiv r _).symm.trans
          (congrArg Element.base (r.homEquiv.apply_symm_apply (element F V a))))
      left_inv := fun f => Over.OverMorphism.ext (r.homEquiv.injective (by
        change r.homEquiv (r.homEquiv.symm _) = _
        exact (r.homEquiv.apply_symm_apply _).trans (element_ofBase F _ _)))
      right_inv := fun a => element_inj F V (by
        exact (element_ofBase F _ _).trans (r.homEquiv.apply_symm_apply _)) }
  homEquiv_comp {U V} f g := by
    apply element_inj F U
    change element F U (ofBase F (r.homEquiv (f ≫ g).left) _) = element F U (F.map f.op _)
    exact (element_ofBase F _ _).trans ((r.homEquiv_comp f.left g.left).trans
      ((congrArg (restrict F f.left) (element_ofBase F _ _).symm).trans (restrict_element F f _)))
end
end TotalPresheaf
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
