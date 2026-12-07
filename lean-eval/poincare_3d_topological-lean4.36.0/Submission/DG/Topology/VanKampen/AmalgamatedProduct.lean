-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/VanKampen/RetractPushout.lean, DifferentialGeometry/Topology/VanKampen/Representative.lean, DifferentialGeometry/Topology/VanKampen/SelectedObjects.lean, DifferentialGeometry/Topology/VanKampen/Based.lean, DifferentialGeometry/Topology/Algebra/Group/AmalgamatedProduct.lean, DifferentialGeometry/Topology/VanKampen/AmalgamatedProduct.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.CategoryTheory.Groupoid.Subgroupoid
import Mathlib.Topology.Connected.PathConnected
import Submission.DG.Topology.VanKampen.FullGroupoid
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.Algebra.Group.PUnit
import Mathlib.GroupTheory.PushoutI

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/VanKampen/RetractPushout.lean ======
section


set_option autoImplicit false

open CategoryTheory

universe u v

namespace DifferentialGeometry.Topology.VanKampen

structure CommSqRetract {C : Type u} [Category.{v} C]
    {Z' X' Y' P' Z X Y P : C}
    (f' : Z' ⟶ X') (g' : Z' ⟶ Y') (inl' : X' ⟶ P') (inr' : Y' ⟶ P')
    (f : Z ⟶ X) (g : Z ⟶ Y) (inl : X ⟶ P) (inr : Y ⟶ P) where
  small : CommSq f' g' inl' inr'
  iZ : Z' ⟶ Z
  iX : X' ⟶ X
  iY : Y' ⟶ Y
  iP : P' ⟶ P
  rZ : Z ⟶ Z'
  rX : X ⟶ X'
  rY : Y ⟶ Y'
  rP : P ⟶ P'
  retract_z : iZ ≫ rZ = 𝟙 Z'
  retract_x : iX ≫ rX = 𝟙 X'
  retract_y : iY ≫ rY = 𝟙 Y'
  retract_p : iP ≫ rP = 𝟙 P'
  i_top : iZ ≫ f = f' ≫ iX
  i_left : iZ ≫ g = g' ≫ iY
  i_right : iX ≫ inl = inl' ≫ iP
  i_bottom : iY ≫ inr = inr' ≫ iP
  r_top : f ≫ rX = rZ ≫ f'
  r_left : g ≫ rY = rZ ≫ g'
  r_right : inl ≫ rP = rX ≫ inl'
  r_bottom : inr ≫ rP = rY ≫ inr'

theorem CommSqRetract.isPushout {C : Type u} [Category.{v} C]
    {Z' X' Y' P' Z X Y P : C}
    {f' : Z' ⟶ X'} {g' : Z' ⟶ Y'} {inl' : X' ⟶ P'} {inr' : Y' ⟶ P'}
    {f : Z ⟶ X} {g : Z ⟶ Y} {inl : X ⟶ P} {inr : Y ⟶ P}
    (R : CommSqRetract f' g' inl' inr' f g inl inr)
    (h : IsPushout f g inl inr) : IsPushout f' g' inl' inr' := by
  apply IsPushout.mk' R.small.w
  · intro T d e hd he
    rw [← Category.id_comp d, ← R.retract_p, Category.assoc]
    rw [← Category.id_comp e, ← R.retract_p, Category.assoc]
    congr 1
    apply h.hom_ext
    · calc
        inl ≫ (R.rP ≫ d) = (inl ≫ R.rP) ≫ d := by simp
        _ = (R.rX ≫ inl') ≫ d := by rw [R.r_right]
        _ = R.rX ≫ (inl' ≫ d) := by simp
        _ = R.rX ≫ (inl' ≫ e) := by rw [hd]
        _ = (R.rX ≫ inl') ≫ e := by simp
        _ = (inl ≫ R.rP) ≫ e := by rw [R.r_right]
        _ = inl ≫ (R.rP ≫ e) := by simp
    · calc
        inr ≫ (R.rP ≫ d) = (inr ≫ R.rP) ≫ d := by simp
        _ = (R.rY ≫ inr') ≫ d := by rw [R.r_bottom]
        _ = R.rY ≫ (inr' ≫ d) := by simp
        _ = R.rY ≫ (inr' ≫ e) := by rw [he]
        _ = (R.rY ≫ inr') ≫ e := by simp
        _ = (inr ≫ R.rP) ≫ e := by rw [R.r_bottom]
        _ = inr ≫ (R.rP ≫ e) := by simp
  · intro T a b hab
    have hcompat : f ≫ (R.rX ≫ a) = g ≫ (R.rY ≫ b) := by
      calc
        f ≫ (R.rX ≫ a) = (f ≫ R.rX) ≫ a := by simp
        _ = (R.rZ ≫ f') ≫ a := by rw [R.r_top]
        _ = R.rZ ≫ (f' ≫ a) := by simp
        _ = R.rZ ≫ (g' ≫ b) := by rw [hab]
        _ = (R.rZ ≫ g') ≫ b := by simp
        _ = (g ≫ R.rY) ≫ b := by rw [R.r_left]
        _ = g ≫ (R.rY ≫ b) := by simp
    let d : P ⟶ T := h.desc (R.rX ≫ a) (R.rY ≫ b) hcompat
    refine ⟨R.iP ≫ d, ?_, ?_⟩
    · calc
        inl' ≫ (R.iP ≫ d) = (inl' ≫ R.iP) ≫ d := by simp
        _ = (R.iX ≫ inl) ≫ d := by rw [R.i_right]
        _ = R.iX ≫ (inl ≫ d) := by simp
        _ = R.iX ≫ (R.rX ≫ a) := by rw [h.inl_desc]
        _ = (R.iX ≫ R.rX) ≫ a := by simp
        _ = a := by rw [R.retract_x]; simp
    · calc
        inr' ≫ (R.iP ≫ d) = (inr' ≫ R.iP) ≫ d := by simp
        _ = (R.iY ≫ inr) ≫ d := by rw [R.i_bottom]
        _ = R.iY ≫ (inr ≫ d) := by simp
        _ = R.iY ≫ (R.rY ≫ b) := by rw [h.inr_desc]
        _ = (R.iY ≫ R.rY) ≫ b := by simp
        _ = b := by rw [R.retract_y]; simp

end DifferentialGeometry.Topology.VanKampen
end
-- ====== end DifferentialGeometry/Topology/VanKampen/RetractPushout.lean ======

-- ====== begin DifferentialGeometry/Topology/VanKampen/Representative.lean ======
section


set_option autoImplicit false

open CategoryTheory

universe u v

namespace DifferentialGeometry.Topology.VanKampen

structure RepresentativeChoice (C : Type u) [Groupoid.{v} C] (D : Set C) where
  obj : C → C
  obj_mem : ∀ x, obj x ∈ D
  hom : ∀ x, obj x ⟶ x

namespace RepresentativeChoice

variable {C : Type u} [Groupoid.{v} C] {D : Set C} (d : RepresentativeChoice C D)

noncomputable def normalizedObj (x : C) : C := by
  classical
  exact if x ∈ D then x else d.obj x

@[simp]
theorem normalizedObj_of_mem {x : C} (hx : x ∈ D) : d.normalizedObj x = x := by
  simp [normalizedObj, hx]

theorem normalizedObj_mem (x : C) : d.normalizedObj x ∈ D := by
  classical
  by_cases hx : x ∈ D
  · simp [normalizedObj, hx]
  · simp [normalizedObj, hx, d.obj_mem]

noncomputable def normalizedHom (x : C) : d.normalizedObj x ⟶ x := by
  classical
  by_cases hx : x ∈ D
  · exact eqToHom (d.normalizedObj_of_mem hx)
  · exact eqToHom (by simp [normalizedObj, hx]) ≫ d.hom x

@[simp]
theorem normalizedHom_of_mem {x : C} (hx : x ∈ D) :
    d.normalizedHom x = eqToHom (d.normalizedObj_of_mem hx) := by
  classical
  simp [normalizedHom, normalizedObj, hx]

theorem normalizedHom_conjugation_heq {x y : C} (hx : x ∈ D) (hy : y ∈ D) (f : x ⟶ y) :
    d.normalizedHom x ≫ f ≫ inv (d.normalizedHom y) ≍ f := by
  apply (CategoryTheory.conj_eqToHom_iff_heq _ f
    (d.normalizedObj_of_mem hx) (d.normalizedObj_of_mem hy)).mp
  rw [d.normalizedHom_of_mem hx, d.normalizedHom_of_mem hy]
  simp

theorem normalizedHom_heq_id_of_mem {x : C} (hx : x ∈ D) :
    d.normalizedHom x ≍ 𝟙 x := by
  rw [d.normalizedHom_of_mem hx]
  exact CategoryTheory.eqToHom_heq_id_cod _ _ _

theorem normalizedHom_heq_hom_of_not_mem {x : C} (hx : x ∉ D) :
    d.normalizedHom x ≍ d.hom x := by
  classical
  unfold normalizedHom
  simp only [hx, ↓reduceDIte]
  exact CategoryTheory.eqToHom_comp_heq _ _

end RepresentativeChoice

theorem Functor.map_heq {C : Type u} [Category.{v} C] {E : Type*} [Category E]
    (F : C ⥤ E) {x y x' y' : C} {f : x ⟶ y} {g : x' ⟶ y'}
    (hx : x = x') (hy : y = y') (h : f ≍ g) :
    F.map f ≍ F.map g := by
  subst x'
  subst y'
  exact heq_of_eq (congrArg F.map (eq_of_heq h))

theorem Groupoid.inv_heq {C : Type u} [Groupoid.{v} C]
    {x y x' y' : C} {f : x ⟶ y} {g : x' ⟶ y'}
    (hx : x = x') (hy : y = y') (h : f ≍ g) :
    Groupoid.inv f ≍ Groupoid.inv g := by
  subst x'
  subst y'
  exact heq_of_eq (congrArg Groupoid.inv (eq_of_heq h))

theorem end_heq_iff_asHom_heq {C : Type u} [Category.{v} C] {x x' : C}
    (hx : x = x') {f : CategoryTheory.End x} {g : CategoryTheory.End x'} :
    f ≍ g ↔ f.asHom ≍ g.asHom := by
  subst x'
  exact ⟨fun h => heq_of_eq (congrArg CategoryTheory.End.asHom (eq_of_heq h)),
    fun h => heq_of_eq (CategoryTheory.End.ext (eq_of_heq h))⟩

noncomputable def representativeRetraction {C : Type u} [Groupoid.{v} C] {D : Set C}
    (d : RepresentativeChoice C D) : C ⥤ (CategoryTheory.Subgroupoid.full D).objs where
  obj x := ⟨d.normalizedObj x, by simpa using d.normalizedObj_mem x⟩
  map {x y} g :=
    ⟨d.normalizedHom x ≫ g ≫ inv (d.normalizedHom y),
      by exact ⟨d.normalizedObj_mem x, d.normalizedObj_mem y⟩⟩
  map_id x := by
    apply Subtype.ext
    change d.normalizedHom x ≫ 𝟙 x ≫ inv (d.normalizedHom x) = 𝟙 (d.normalizedObj x)
    simp
  map_comp f g := by
    apply Subtype.ext
    change d.normalizedHom _ ≫ (f ≫ g) ≫ inv (d.normalizedHom _) =
      (d.normalizedHom _ ≫ f ≫ inv (d.normalizedHom _)) ≫
        (d.normalizedHom _ ≫ g ≫ inv (d.normalizedHom _))
    simp [Category.assoc]

theorem inclusion_comp_representativeRetraction {C : Type u} [Groupoid.{v} C] {D : Set C}
    (d : RepresentativeChoice C D) :
    CategoryTheory.Subgroupoid.hom (CategoryTheory.Subgroupoid.full D) ⋙
      representativeRetraction d = 𝟭 (CategoryTheory.Subgroupoid.full D).objs := by
  apply Functor.hext
  · rintro ⟨x, hx⟩
    have hxD : x ∈ D := (CategoryTheory.Subgroupoid.mem_full_objs_iff D).mp hx
    apply Subtype.ext
    simp [CategoryTheory.Subgroupoid.hom, representativeRetraction,
      RepresentativeChoice.normalizedObj, hxD]
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨f, hf⟩
    have hxD : x ∈ D := (CategoryTheory.Subgroupoid.mem_full_objs_iff D).mp hx
    have hyD : y ∈ D := (CategoryTheory.Subgroupoid.mem_full_objs_iff D).mp hy
    dsimp only [Functor.comp_map, CategoryTheory.Subgroupoid.hom, representativeRetraction,
      Functor.id_map]
    congr 1
    · rw [d.normalizedObj_of_mem hxD, d.normalizedObj_of_mem hyD]
    · apply Function.hfunext
      · rw [d.normalizedObj_of_mem hxD, d.normalizedObj_of_mem hyD]
      · intro g g' hgg
        apply heq_of_eq
        apply propext
        simp [hxD, hyD]
    · exact d.normalizedHom_conjugation_heq hxD hyD f
    · exact proof_irrel_heq _ _

noncomputable def representativeRetractionCompInclusionIso
    {C : Type u} [Groupoid.{v} C] {D : Set C} (d : RepresentativeChoice C D) :
    representativeRetraction d ⋙ CategoryTheory.Subgroupoid.hom
        (CategoryTheory.Subgroupoid.full D) ≅ 𝟭 C :=
  NatIso.ofComponents (fun x =>
    { hom := d.normalizedHom x
      inv := Groupoid.inv (d.normalizedHom x)
      hom_inv_id := Groupoid.comp_inv _
      inv_hom_id := Groupoid.inv_comp _ }) (by
    intro x y f
    change (d.normalizedHom x ≫ f ≫ inv (d.normalizedHom y)) ≫
      d.normalizedHom y = d.normalizedHom x ≫ f
    simp)

noncomputable def representativeInclusionEquivalence
    {C : Type u} [Groupoid.{v} C] {D : Set C} (d : RepresentativeChoice C D) :
    (CategoryTheory.Subgroupoid.full D).objs ≌ C :=
  CategoryTheory.Equivalence.mk
    (CategoryTheory.Subgroupoid.hom (CategoryTheory.Subgroupoid.full D))
    (representativeRetraction d)
    (eqToIso (inclusion_comp_representativeRetraction d).symm)
    (representativeRetractionCompInclusionIso d)

def IsRepresentative {Y : Type u} [TopologicalSpace Y] (A : Set Y) : Prop :=
  ∀ y : Y, ∃ a ∈ A, Joined a y

noncomputable def representativeChoiceOfIsRepresentative {Y : Type u} [TopologicalSpace Y]
    {A : Set Y} (hA : IsRepresentative A) :
    RepresentativeChoice (FundamentalGroupoid Y) {x : FundamentalGroupoid Y | x.as ∈ A} where
  obj x := ⟨(hA x.as).choose⟩
  obj_mem x := (hA x.as).choose_spec.1
  hom x := Path.Homotopic.Quotient.mk (hA x.as).choose_spec.2.somePath

noncomputable def fundamentalGroupoidRepresentativeRetraction {Y : Type u} [TopologicalSpace Y]
    {A : Set Y} (hA : IsRepresentative A) :
    FundamentalGroupoid Y ⥤
      (CategoryTheory.Subgroupoid.full {x : FundamentalGroupoid Y | x.as ∈ A}).objs :=
  representativeRetraction (representativeChoiceOfIsRepresentative hA)

theorem fundamentalGroupoid_inclusion_comp_retraction {Y : Type u} [TopologicalSpace Y]
    {A : Set Y} (hA : IsRepresentative A) :
    CategoryTheory.Subgroupoid.hom
        (CategoryTheory.Subgroupoid.full {x : FundamentalGroupoid Y | x.as ∈ A}) ⋙
      fundamentalGroupoidRepresentativeRetraction hA =
        𝟭 (CategoryTheory.Subgroupoid.full {x : FundamentalGroupoid Y | x.as ∈ A}).objs :=
  inclusion_comp_representativeRetraction (representativeChoiceOfIsRepresentative hA)

end DifferentialGeometry.Topology.VanKampen
end
-- ====== end DifferentialGeometry/Topology/VanKampen/Representative.lean ======

-- ====== begin DifferentialGeometry/Topology/VanKampen/SelectedObjects.lean ======
section


set_option autoImplicit false

open CategoryTheory Set

universe u v

namespace DifferentialGeometry.Topology.VanKampen

noncomputable abbrev FundamentalGroupoidOn (Y : Type u) [TopologicalSpace Y] (A : Set Y) :=
  (CategoryTheory.Subgroupoid.full {z : FundamentalGroupoid Y | z.as ∈ A}).objs

def selectedIn {X : Type u} (A B : Set X) : Set B := {x | x.1 ∈ A}

def fundamentalGroupoidMapOn {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set Y} {B : Set Z} (f : C(Y, Z)) (hf : MapsTo f A B) :
    FundamentalGroupoidOn Y A ⥤ FundamentalGroupoidOn Z B where
  obj x := ⟨(FundamentalGroupoid.map f).obj x.1, by
    apply (CategoryTheory.Subgroupoid.mem_full_objs_iff _).2
    exact hf ((CategoryTheory.Subgroupoid.mem_full_objs_iff
      {z : FundamentalGroupoid Y | z.as ∈ A}).1 x.2)⟩
  map {x y} g := ⟨(FundamentalGroupoid.map f).map g.1, by
    apply (CategoryTheory.Subgroupoid.mem_full_iff _).2
    constructor
    · exact hf ((CategoryTheory.Subgroupoid.mem_full_objs_iff
        {z : FundamentalGroupoid Y | z.as ∈ A}).1 x.2)
    · exact hf ((CategoryTheory.Subgroupoid.mem_full_objs_iff
        {z : FundamentalGroupoid Y | z.as ∈ A}).1 y.2)⟩
  map_id x := by apply Subtype.ext; exact (FundamentalGroupoid.map f).map_id x.1
  map_comp g h := by apply Subtype.ext; exact (FundamentalGroupoid.map f).map_comp g.1 h.1

theorem fundamentalGroupoidMapOn_comp_inclusion
    {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set Y} {B : Set Z} (f : C(Y, Z)) (hf : MapsTo f A B) :
    fundamentalGroupoidMapOn f hf ⋙
        CategoryTheory.Subgroupoid.hom
          (CategoryTheory.Subgroupoid.full {z : FundamentalGroupoid Z | z.as ∈ B}) =
      CategoryTheory.Subgroupoid.hom
          (CategoryTheory.Subgroupoid.full {z : FundamentalGroupoid Y | z.as ∈ A}) ⋙
        FundamentalGroupoid.map f := by
  apply Functor.hext
  · intro x
    rfl
  · intro x y g
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem fundamentalGroupoidMap_comp_representativeRetraction
    {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set Y} {B : Set Z} (f : C(Y, Z)) (hf : MapsTo f A B)
    (dY : RepresentativeChoice (FundamentalGroupoid Y) {z | z.as ∈ A})
    (dZ : RepresentativeChoice (FundamentalGroupoid Z) {z | z.as ∈ B})
    (hobj : ∀ z, (FundamentalGroupoid.map f).obj (dY.normalizedObj z) =
      dZ.normalizedObj ((FundamentalGroupoid.map f).obj z))
    (hhom : ∀ z, (FundamentalGroupoid.map f).map (dY.normalizedHom z) ≍
      dZ.normalizedHom ((FundamentalGroupoid.map f).obj z)) :
    FundamentalGroupoid.map f ⋙ representativeRetraction dZ =
      representativeRetraction dY ⋙ fundamentalGroupoidMapOn f hf := by
  let J := FundamentalGroupoid.map f
  apply Functor.hext
  · intro z
    apply Subtype.ext
    exact (hobj z).symm
  · intro x y g
    have hxObj := hobj x
    have hyObj := hobj y
    have hxHom := hhom x
    have hyHom := hhom y
    have hyInv : J.map (inv (dY.normalizedHom y)) ≍
        inv (dZ.normalizedHom (J.obj y)) := by
      have hmapInv : J.map (inv (dY.normalizedHom y)) =
          inv (J.map (dY.normalizedHom y)) := by simp
      exact (heq_of_eq hmapInv).trans
        (by simpa only [Groupoid.inv_eq_inv] using
          Groupoid.inv_heq hyObj rfl hyHom)
    have hfirst : J.map (dY.normalizedHom x) ≫ J.map g ≍
        dZ.normalizedHom (J.obj x) ≫ J.map g :=
      CategoryTheory.heq_comp hxObj rfl rfl hxHom HEq.rfl
    have htotal : J.map (dY.normalizedHom x ≫ g ≫ inv (dY.normalizedHom y)) ≍
        dZ.normalizedHom (J.obj x) ≫ J.map g ≫
          inv (dZ.normalizedHom (J.obj y)) := by
      have hcomp := CategoryTheory.heq_comp hxObj rfl hyObj hfirst hyInv
      exact (heq_of_eq (by simp :
        J.map (dY.normalizedHom x ≫ g ≫ inv (dY.normalizedHom y)) =
          (J.map (dY.normalizedHom x) ≫ J.map g) ≫
            J.map (inv (dY.normalizedHom y)))).trans
        (hcomp.trans (heq_of_eq (Category.assoc _ _ _)))
    dsimp only [Functor.comp_map, representativeRetraction, fundamentalGroupoidMapOn]
    congr 1
    · exact congrArg₂ (fun a b : FundamentalGroupoid Z => a ⟶ b)
        hxObj.symm hyObj.symm
    · apply Function.hfunext
      · exact congrArg₂ (fun a b : FundamentalGroupoid Z => a ⟶ b)
          hxObj.symm hyObj.symm
      · intro q q' hq
        apply heq_of_eq
        apply propext
        simp only [CategoryTheory.Subgroupoid.mem_full_iff]
        exact iff_of_true
          ⟨dZ.normalizedObj_mem (J.obj x), dZ.normalizedObj_mem (J.obj y)⟩
          ⟨hf (dY.normalizedObj_mem x), hf (dY.normalizedObj_mem y)⟩
    · exact htotal.symm
    · exact proof_irrel_heq _ _

noncomputable def fundamentalGroupoidOnInclusionEquivalence
    {Y : Type u} [TopologicalSpace Y] {A : Set Y} (hA : IsRepresentative A) :
    FundamentalGroupoidOn Y A ≌ FundamentalGroupoid Y :=
  representativeInclusionEquivalence (representativeChoiceOfIsRepresentative hA)

def selectedInterToLeft {X : Type u} [TopologicalSpace X]
    (A U V : Set X) :
    FundamentalGroupoidOn (↑(U ∩ V)) (selectedIn A (U ∩ V)) ⥤
      FundamentalGroupoidOn U (selectedIn A U) :=
  fundamentalGroupoidMapOn (interToLeft U V) (fun _ hx => hx)

def selectedInterToRight {X : Type u} [TopologicalSpace X]
    (A U V : Set X) :
    FundamentalGroupoidOn (↑(U ∩ V)) (selectedIn A (U ∩ V)) ⥤
      FundamentalGroupoidOn V (selectedIn A V) :=
  fundamentalGroupoidMapOn (interToRight U V) (fun _ hx => hx)

def selectedLeftToAmbient {X : Type u} [TopologicalSpace X]
    (A U : Set X) : FundamentalGroupoidOn U (selectedIn A U) ⥤
      FundamentalGroupoidOn X A :=
  fundamentalGroupoidMapOn (subsetToAmbient U) (fun _ hx => hx)

def selectedRightToAmbient {X : Type u} [TopologicalSpace X]
    (A V : Set X) : FundamentalGroupoidOn V (selectedIn A V) ⥤
      FundamentalGroupoidOn X A :=
  fundamentalGroupoidMapOn (subsetToAmbient V) (fun _ hx => hx)

theorem selectedGroupoid_coverSquare_commutes
    {X : Type u} [TopologicalSpace X] (A U V : Set X) :
    selectedInterToLeft A U V ⋙ selectedLeftToAmbient A U =
      selectedInterToRight A U V ⋙ selectedRightToAmbient A V := by
  apply Functor.hext
  · intro z
    rfl
  · intro x y g
    apply heq_of_eq
    apply Subtype.ext
    change ((FundamentalGroupoid.map (interToLeft U V) ⋙
        FundamentalGroupoid.map (subsetToAmbient U)).map g.1) =
      ((FundamentalGroupoid.map (interToRight U V) ⋙
        FundamentalGroupoid.map (subsetToAmbient V)).map g.1)
    exact eq_of_heq
      (Functor.hcongr_hom (fundamentalGroupoid_coverSquare_commutes U V) g.1)

def selectedGroupoidSquareIsPushoutStatement
    {X : Type u} [TopologicalSpace X] (A U V : Set X) : Prop :=
  @IsPushout Grpd.{u, u} _
    (Grpd.of (FundamentalGroupoidOn (↑(U ∩ V)) (selectedIn A (U ∩ V))))
    (Grpd.of (FundamentalGroupoidOn U (selectedIn A U)))
    (Grpd.of (FundamentalGroupoidOn V (selectedIn A V)))
    (Grpd.of (FundamentalGroupoidOn X A))
    (selectedInterToLeft A U V)
    (selectedInterToRight A U V)
    (selectedLeftToAmbient A U)
    (selectedRightToAmbient A V)

theorem isRepresentative_of_cover {X : Type u} [TopologicalSpace X]
    {A U V : Set X} (hcover : U ∪ V = univ)
    (hAU : IsRepresentative (selectedIn A U))
    (hAV : IsRepresentative (selectedIn A V)) : IsRepresentative A := by
  intro x
  have hx : x ∈ U ∪ V := by rw [hcover]; trivial
  rcases hx with hxU | hxV
  · obtain ⟨a, haA, hax⟩ := hAU ⟨x, hxU⟩
    exact ⟨a.1, haA, hax.map continuous_subtype_val⟩
  · obtain ⟨a, haA, hax⟩ := hAV ⟨x, hxV⟩
    exact ⟨a.1, haA, hax.map continuous_subtype_val⟩

noncomputable def leftRepresentativeChoice {X : Type u} [TopologicalSpace X]
    (A U V : Set X) (hAU : IsRepresentative (selectedIn A U))
    (dW : RepresentativeChoice (FundamentalGroupoid (↑(U ∩ V)))
      {z | z.as ∈ selectedIn A (U ∩ V)}) :
    RepresentativeChoice (FundamentalGroupoid U) {z | z.as ∈ selectedIn A U} := by
  classical
  exact {
  obj z := if hzV : z.as.1 ∈ V then
      (FundamentalGroupoid.map (interToLeft U V)).obj
        (dW.obj ⟨⟨z.as.1, z.as.2, hzV⟩⟩)
    else
      (representativeChoiceOfIsRepresentative hAU).obj z
  obj_mem z := by
    classical
    by_cases hzV : z.as.1 ∈ V
    · simp only [hzV]
      change (dW.obj ⟨⟨z.as.1, z.as.2, hzV⟩⟩).as.1 ∈ A
      exact dW.obj_mem ⟨⟨z.as.1, z.as.2, hzV⟩⟩
    · simpa [hzV] using (representativeChoiceOfIsRepresentative hAU).obj_mem z
  hom z := by
    by_cases hzV : z.as.1 ∈ V
    · exact eqToHom (by simp [hzV]) ≫
        (FundamentalGroupoid.map (interToLeft U V)).map
          (dW.hom ⟨⟨z.as.1, z.as.2, hzV⟩⟩) ≫
        eqToHom (by apply FundamentalGroupoid.ext; rfl)
    · exact eqToHom (by simp [hzV]) ≫
        (representativeChoiceOfIsRepresentative hAU).hom z }

noncomputable def rightRepresentativeChoice {X : Type u} [TopologicalSpace X]
    (A U V : Set X) (hAV : IsRepresentative (selectedIn A V))
    (dW : RepresentativeChoice (FundamentalGroupoid (↑(U ∩ V)))
      {z | z.as ∈ selectedIn A (U ∩ V)}) :
    RepresentativeChoice (FundamentalGroupoid V) {z | z.as ∈ selectedIn A V} := by
  classical
  exact {
  obj z := if hzU : z.as.1 ∈ U then
      (FundamentalGroupoid.map (interToRight U V)).obj
        (dW.obj ⟨⟨z.as.1, hzU, z.as.2⟩⟩)
    else
      (representativeChoiceOfIsRepresentative hAV).obj z
  obj_mem z := by
    classical
    by_cases hzU : z.as.1 ∈ U
    · simp only [hzU]
      change (dW.obj ⟨⟨z.as.1, hzU, z.as.2⟩⟩).as.1 ∈ A
      exact dW.obj_mem ⟨⟨z.as.1, hzU, z.as.2⟩⟩
    · simpa [hzU] using (representativeChoiceOfIsRepresentative hAV).obj_mem z
  hom z := by
    by_cases hzU : z.as.1 ∈ U
    · exact eqToHom (by simp [hzU]) ≫
        (FundamentalGroupoid.map (interToRight U V)).map
          (dW.hom ⟨⟨z.as.1, hzU, z.as.2⟩⟩) ≫
        eqToHom (by apply FundamentalGroupoid.ext; rfl)
    · exact eqToHom (by simp [hzU]) ≫
        (representativeChoiceOfIsRepresentative hAV).hom z }

noncomputable def ambientRepresentativeChoice {X : Type u} [TopologicalSpace X]
    (A U V : Set X) (hcover : U ∪ V = univ)
    (dU : RepresentativeChoice (FundamentalGroupoid U) {z | z.as ∈ selectedIn A U})
    (dV : RepresentativeChoice (FundamentalGroupoid V) {z | z.as ∈ selectedIn A V}) :
    RepresentativeChoice (FundamentalGroupoid X) {z | z.as ∈ A} := by
  classical
  exact {
  obj z := if hzU : z.as ∈ U then
      (FundamentalGroupoid.map (subsetToAmbient U)).obj (dU.obj ⟨⟨z.as, hzU⟩⟩)
    else
      (FundamentalGroupoid.map (subsetToAmbient V)).obj
        (dV.obj ⟨⟨z.as, by
          have hz : z.as ∈ U ∪ V := by rw [hcover]; trivial
          exact hz.resolve_left hzU⟩⟩)
  obj_mem z := by
    classical
    by_cases hzU : z.as ∈ U
    · simp only [hzU]
      change (dU.obj ⟨⟨z.as, hzU⟩⟩).as.1 ∈ A
      exact dU.obj_mem ⟨⟨z.as, hzU⟩⟩
    · simp only [hzU]
      change (dV.obj ⟨⟨z.as, by
        have hz : z.as ∈ U ∪ V := by rw [hcover]; trivial
        exact hz.resolve_left hzU⟩⟩).as.1 ∈ A
      exact dV.obj_mem ⟨⟨z.as, by
        have hz : z.as ∈ U ∪ V := by rw [hcover]; trivial
        exact hz.resolve_left hzU⟩⟩
  hom z := by
    by_cases hzU : z.as ∈ U
    · exact eqToHom (by simp [hzU]) ≫
        (FundamentalGroupoid.map (subsetToAmbient U)).map (dU.hom ⟨⟨z.as, hzU⟩⟩) ≫
        eqToHom (by apply FundamentalGroupoid.ext; rfl)
    · exact eqToHom (by simp [hzU]) ≫
        (FundamentalGroupoid.map (subsetToAmbient V)).map (dV.hom ⟨⟨z.as, by
          have hz : z.as ∈ U ∪ V := by rw [hcover]; trivial
          exact hz.resolve_left hzU⟩⟩) ≫
        eqToHom (by apply FundamentalGroupoid.ext; rfl) }

set_option backward.isDefEq.respectTransparency false in
theorem interToLeft_map_normalizedObj_eq
    {X : Type u} [TopologicalSpace X] (A U V : Set X)
    (hAU : IsRepresentative (selectedIn A U))
    (dW : RepresentativeChoice (FundamentalGroupoid (↑(U ∩ V)))
      {z | z.as ∈ selectedIn A (U ∩ V)})
    (z : FundamentalGroupoid (↑(U ∩ V))) :
    (FundamentalGroupoid.map (interToLeft U V)).obj (dW.normalizedObj z) =
      (leftRepresentativeChoice A U V hAU dW).normalizedObj
        ((FundamentalGroupoid.map (interToLeft U V)).obj z) := by
  classical
  let J := FundamentalGroupoid.map (interToLeft U V)
  let dU := leftRepresentativeChoice A U V hAU dW
  have hzV : (J.obj z).as.1 ∈ V := z.as.2.2
  have hzV' : ((interToLeft U V) z.as).1 ∈ V := z.as.2.2
  have hzw : (⟨⟨(J.obj z).as.1, (J.obj z).as.2, hzV⟩⟩ :
      FundamentalGroupoid (↑(U ∩ V))) = z := by
    apply FundamentalGroupoid.ext
    apply Subtype.ext
    rfl
  have hzw' : (⟨⟨((interToLeft U V) z.as).1,
      ((interToLeft U V) z.as).2, hzV'⟩⟩ :
      FundamentalGroupoid (↑(U ∩ V))) = z := by
    apply FundamentalGroupoid.ext
    apply Subtype.ext
    rfl
  by_cases hzA : z.as.1 ∈ A
  · have hzW : z ∈ {q | q.as ∈ selectedIn A (U ∩ V)} := hzA
    have hzU : J.obj z ∈ {q | q.as ∈ selectedIn A U} := hzA
    rw [dW.normalizedObj_of_mem hzW, dU.normalizedObj_of_mem hzU]
  · have hzW : z ∉ {q | q.as ∈ selectedIn A (U ∩ V)} := hzA
    have hzU : J.obj z ∉ {q | q.as ∈ selectedIn A U} := hzA
    unfold RepresentativeChoice.normalizedObj
    rw [ite_eq_right hzW, ite_eq_right hzU]
    change J.obj (dW.obj z) = dU.obj (J.obj z)
    simp [dU, leftRepresentativeChoice, J, hzV', hzw']

set_option backward.isDefEq.respectTransparency false in
theorem interToLeft_map_normalizedHom_heq
    {X : Type u} [TopologicalSpace X] (A U V : Set X)
    (hAU : IsRepresentative (selectedIn A U))
    (dW : RepresentativeChoice (FundamentalGroupoid (↑(U ∩ V)))
      {z | z.as ∈ selectedIn A (U ∩ V)})
    (z : FundamentalGroupoid (↑(U ∩ V))) :
    (FundamentalGroupoid.map (interToLeft U V)).map (dW.normalizedHom z) ≍
      (leftRepresentativeChoice A U V hAU dW).normalizedHom
        ((FundamentalGroupoid.map (interToLeft U V)).obj z) := by
  classical
  let J := FundamentalGroupoid.map (interToLeft U V)
  let dU := leftRepresentativeChoice A U V hAU dW
  have hzV : (J.obj z).as.1 ∈ V := z.as.2.2
  have hzV' : ((interToLeft U V) z.as).1 ∈ V := z.as.2.2
  have hzw : (⟨⟨(J.obj z).as.1, (J.obj z).as.2, hzV⟩⟩ :
      FundamentalGroupoid (↑(U ∩ V))) = z := by
    apply FundamentalGroupoid.ext
    apply Subtype.ext
    rfl
  by_cases hzA : z.as.1 ∈ A
  · have hzW : z ∈ {q | q.as ∈ selectedIn A (U ∩ V)} := hzA
    have hzU : J.obj z ∈ {q | q.as ∈ selectedIn A U} := hzA
    have hmap := Functor.map_heq J (dW.normalizedObj_of_mem hzW) rfl
      (dW.normalizedHom_heq_id_of_mem hzW)
    exact hmap.trans ((heq_of_eq (J.map_id z)).trans
      (dU.normalizedHom_heq_id_of_mem hzU).symm)
  · have hzW : z ∉ {q | q.as ∈ selectedIn A (U ∩ V)} := hzA
    have hzU : J.obj z ∉ {q | q.as ∈ selectedIn A U} := hzA
    have hmap := Functor.map_heq J
      (by simp [RepresentativeChoice.normalizedObj, hzW]) rfl
      (dW.normalizedHom_heq_hom_of_not_mem hzW)
    have hraw : dU.hom (J.obj z) ≍ J.map (dW.hom z) := by
      have hhom : dW.hom
          (⟨⟨(J.obj z).as.1, (J.obj z).as.2, hzV⟩⟩ :
            FundamentalGroupoid (↑(U ∩ V))) ≍ dW.hom z := by
        cases hzw
        rfl
      have hmapraw := Functor.map_heq J (congrArg dW.obj hzw) hzw hhom
      simpa [dU, leftRepresentativeChoice, J, hzV'] using hmapraw
    exact hmap.trans (hraw.symm.trans
      (dU.normalizedHom_heq_hom_of_not_mem hzU).symm)

set_option backward.isDefEq.respectTransparency false in
theorem interToLeft_comp_representativeRetraction
    {X : Type u} [TopologicalSpace X] (A U V : Set X)
    (hAU : IsRepresentative (selectedIn A U))
    (dW : RepresentativeChoice (FundamentalGroupoid (↑(U ∩ V)))
      {z | z.as ∈ selectedIn A (U ∩ V)}) :
    FundamentalGroupoid.map (interToLeft U V) ⋙
        representativeRetraction (leftRepresentativeChoice A U V hAU dW) =
      representativeRetraction dW ⋙ selectedInterToLeft A U V := by
  apply fundamentalGroupoidMap_comp_representativeRetraction
  · exact interToLeft_map_normalizedObj_eq A U V hAU dW
  · exact interToLeft_map_normalizedHom_heq A U V hAU dW

set_option backward.isDefEq.respectTransparency false in
theorem interToRight_map_normalizedObj_eq
    {X : Type u} [TopologicalSpace X] (A U V : Set X)
    (hAV : IsRepresentative (selectedIn A V))
    (dW : RepresentativeChoice (FundamentalGroupoid (↑(U ∩ V)))
      {z | z.as ∈ selectedIn A (U ∩ V)})
    (z : FundamentalGroupoid (↑(U ∩ V))) :
    (FundamentalGroupoid.map (interToRight U V)).obj (dW.normalizedObj z) =
      (rightRepresentativeChoice A U V hAV dW).normalizedObj
        ((FundamentalGroupoid.map (interToRight U V)).obj z) := by
  classical
  let J := FundamentalGroupoid.map (interToRight U V)
  let dV := rightRepresentativeChoice A U V hAV dW
  have hzU : (J.obj z).as.1 ∈ U := z.as.2.1
  have hzU' : ((interToRight U V) z.as).1 ∈ U := z.as.2.1
  have hzw : (⟨⟨(J.obj z).as.1, hzU, (J.obj z).as.2⟩⟩ :
      FundamentalGroupoid (↑(U ∩ V))) = z := by
    apply FundamentalGroupoid.ext
    apply Subtype.ext
    rfl
  have hzw' : (⟨⟨((interToRight U V) z.as).1, hzU',
      ((interToRight U V) z.as).2⟩⟩ :
      FundamentalGroupoid (↑(U ∩ V))) = z := by
    apply FundamentalGroupoid.ext
    apply Subtype.ext
    rfl
  by_cases hzA : z.as.1 ∈ A
  · have hzW : z ∈ {q | q.as ∈ selectedIn A (U ∩ V)} := hzA
    have hzV : J.obj z ∈ {q | q.as ∈ selectedIn A V} := hzA
    rw [dW.normalizedObj_of_mem hzW, dV.normalizedObj_of_mem hzV]
  · have hzW : z ∉ {q | q.as ∈ selectedIn A (U ∩ V)} := hzA
    have hzV : J.obj z ∉ {q | q.as ∈ selectedIn A V} := hzA
    unfold RepresentativeChoice.normalizedObj
    rw [ite_eq_right hzW, ite_eq_right hzV]
    change J.obj (dW.obj z) = dV.obj (J.obj z)
    simp [dV, rightRepresentativeChoice, J, hzU', hzw']

set_option backward.isDefEq.respectTransparency false in
theorem interToRight_map_normalizedHom_heq
    {X : Type u} [TopologicalSpace X] (A U V : Set X)
    (hAV : IsRepresentative (selectedIn A V))
    (dW : RepresentativeChoice (FundamentalGroupoid (↑(U ∩ V)))
      {z | z.as ∈ selectedIn A (U ∩ V)})
    (z : FundamentalGroupoid (↑(U ∩ V))) :
    (FundamentalGroupoid.map (interToRight U V)).map (dW.normalizedHom z) ≍
      (rightRepresentativeChoice A U V hAV dW).normalizedHom
        ((FundamentalGroupoid.map (interToRight U V)).obj z) := by
  classical
  let J := FundamentalGroupoid.map (interToRight U V)
  let dV := rightRepresentativeChoice A U V hAV dW
  have hzU : (J.obj z).as.1 ∈ U := z.as.2.1
  have hzU' : ((interToRight U V) z.as).1 ∈ U := z.as.2.1
  have hzw : (⟨⟨(J.obj z).as.1, hzU, (J.obj z).as.2⟩⟩ :
      FundamentalGroupoid (↑(U ∩ V))) = z := by
    apply FundamentalGroupoid.ext
    apply Subtype.ext
    rfl
  by_cases hzA : z.as.1 ∈ A
  · have hzW : z ∈ {q | q.as ∈ selectedIn A (U ∩ V)} := hzA
    have hzV : J.obj z ∈ {q | q.as ∈ selectedIn A V} := hzA
    have hmap := Functor.map_heq J (dW.normalizedObj_of_mem hzW) rfl
      (dW.normalizedHom_heq_id_of_mem hzW)
    exact hmap.trans ((heq_of_eq (J.map_id z)).trans
      (dV.normalizedHom_heq_id_of_mem hzV).symm)
  · have hzW : z ∉ {q | q.as ∈ selectedIn A (U ∩ V)} := hzA
    have hzV : J.obj z ∉ {q | q.as ∈ selectedIn A V} := hzA
    have hmap := Functor.map_heq J
      (by simp [RepresentativeChoice.normalizedObj, hzW]) rfl
      (dW.normalizedHom_heq_hom_of_not_mem hzW)
    have hraw : dV.hom (J.obj z) ≍ J.map (dW.hom z) := by
      have hhom : dW.hom
          (⟨⟨(J.obj z).as.1, hzU, (J.obj z).as.2⟩⟩ :
            FundamentalGroupoid (↑(U ∩ V))) ≍ dW.hom z := by
        cases hzw
        rfl
      have hmapraw := Functor.map_heq J (congrArg dW.obj hzw) hzw hhom
      simpa [dV, rightRepresentativeChoice, J, hzU'] using hmapraw
    exact hmap.trans (hraw.symm.trans
      (dV.normalizedHom_heq_hom_of_not_mem hzV).symm)

theorem interToRight_comp_representativeRetraction
    {X : Type u} [TopologicalSpace X] (A U V : Set X)
    (hAV : IsRepresentative (selectedIn A V))
    (dW : RepresentativeChoice (FundamentalGroupoid (↑(U ∩ V)))
      {z | z.as ∈ selectedIn A (U ∩ V)}) :
    FundamentalGroupoid.map (interToRight U V) ⋙
        representativeRetraction (rightRepresentativeChoice A U V hAV dW) =
      representativeRetraction dW ⋙ selectedInterToRight A U V := by
  apply fundamentalGroupoidMap_comp_representativeRetraction
  · exact interToRight_map_normalizedObj_eq A U V hAV dW
  · exact interToRight_map_normalizedHom_heq A U V hAV dW

set_option backward.isDefEq.respectTransparency false in
theorem leftToAmbient_map_normalizedObj_eq
    {X : Type u} [TopologicalSpace X] (A U V : Set X) (hcover : U ∪ V = univ)
    (dU : RepresentativeChoice (FundamentalGroupoid U) {z | z.as ∈ selectedIn A U})
    (dV : RepresentativeChoice (FundamentalGroupoid V) {z | z.as ∈ selectedIn A V})
    (z : FundamentalGroupoid U) :
    (FundamentalGroupoid.map (subsetToAmbient U)).obj (dU.normalizedObj z) =
      (ambientRepresentativeChoice A U V hcover dU dV).normalizedObj
        ((FundamentalGroupoid.map (subsetToAmbient U)).obj z) := by
  classical
  let J := FundamentalGroupoid.map (subsetToAmbient U)
  let dX := ambientRepresentativeChoice A U V hcover dU dV
  have hzU : (J.obj z).as ∈ U := z.as.2
  have hzU' : (subsetToAmbient U z.as) ∈ U := z.as.2
  have hzu : (⟨⟨(J.obj z).as, hzU⟩⟩ : FundamentalGroupoid U) = z := by
    apply FundamentalGroupoid.ext
    apply Subtype.ext
    rfl
  have hzu' : (⟨⟨subsetToAmbient U z.as, hzU'⟩⟩ : FundamentalGroupoid U) = z := by
    apply FundamentalGroupoid.ext
    apply Subtype.ext
    rfl
  by_cases hzA : z.as.1 ∈ A
  · have hzSelU : z ∈ {q | q.as ∈ selectedIn A U} := hzA
    have hzSelX : J.obj z ∈ {q | q.as ∈ A} := hzA
    rw [dU.normalizedObj_of_mem hzSelU, dX.normalizedObj_of_mem hzSelX]
  · have hzSelU : z ∉ {q | q.as ∈ selectedIn A U} := hzA
    have hzSelX : J.obj z ∉ {q | q.as ∈ A} := hzA
    unfold RepresentativeChoice.normalizedObj
    rw [ite_eq_right hzSelU, ite_eq_right hzSelX]
    change J.obj (dU.obj z) = dX.obj (J.obj z)
    simp [dX, ambientRepresentativeChoice, J, hzU', hzu']

set_option backward.isDefEq.respectTransparency false in
theorem leftToAmbient_map_normalizedHom_heq
    {X : Type u} [TopologicalSpace X] (A U V : Set X) (hcover : U ∪ V = univ)
    (dU : RepresentativeChoice (FundamentalGroupoid U) {z | z.as ∈ selectedIn A U})
    (dV : RepresentativeChoice (FundamentalGroupoid V) {z | z.as ∈ selectedIn A V})
    (z : FundamentalGroupoid U) :
    (FundamentalGroupoid.map (subsetToAmbient U)).map (dU.normalizedHom z) ≍
      (ambientRepresentativeChoice A U V hcover dU dV).normalizedHom
        ((FundamentalGroupoid.map (subsetToAmbient U)).obj z) := by
  classical
  let J := FundamentalGroupoid.map (subsetToAmbient U)
  let dX := ambientRepresentativeChoice A U V hcover dU dV
  have hzU : (J.obj z).as ∈ U := z.as.2
  have hzU' : (subsetToAmbient U z.as) ∈ U := z.as.2
  have hzu : (⟨⟨(J.obj z).as, hzU⟩⟩ : FundamentalGroupoid U) = z := by
    apply FundamentalGroupoid.ext
    apply Subtype.ext
    rfl
  by_cases hzA : z.as.1 ∈ A
  · have hzSelU : z ∈ {q | q.as ∈ selectedIn A U} := hzA
    have hzSelX : J.obj z ∈ {q | q.as ∈ A} := hzA
    have hmap := Functor.map_heq J (dU.normalizedObj_of_mem hzSelU) rfl
      (dU.normalizedHom_heq_id_of_mem hzSelU)
    exact hmap.trans ((heq_of_eq (J.map_id z)).trans
      (dX.normalizedHom_heq_id_of_mem hzSelX).symm)
  · have hzSelU : z ∉ {q | q.as ∈ selectedIn A U} := hzA
    have hzSelX : J.obj z ∉ {q | q.as ∈ A} := hzA
    have hmap := Functor.map_heq J
      (by simp [RepresentativeChoice.normalizedObj, hzSelU]) rfl
      (dU.normalizedHom_heq_hom_of_not_mem hzSelU)
    have hraw : dX.hom (J.obj z) ≍ J.map (dU.hom z) := by
      have hhom : dU.hom (⟨⟨(J.obj z).as, hzU⟩⟩ : FundamentalGroupoid U) ≍
          dU.hom z := by
        cases hzu
        rfl
      have hmapraw := Functor.map_heq J (congrArg dU.obj hzu) hzu hhom
      simpa [dX, ambientRepresentativeChoice, J, hzU'] using hmapraw
    exact hmap.trans (hraw.symm.trans
      (dX.normalizedHom_heq_hom_of_not_mem hzSelX).symm)

theorem leftToAmbient_comp_representativeRetraction
    {X : Type u} [TopologicalSpace X] (A U V : Set X) (hcover : U ∪ V = univ)
    (dU : RepresentativeChoice (FundamentalGroupoid U) {z | z.as ∈ selectedIn A U})
    (dV : RepresentativeChoice (FundamentalGroupoid V) {z | z.as ∈ selectedIn A V}) :
    FundamentalGroupoid.map (subsetToAmbient U) ⋙
        representativeRetraction (ambientRepresentativeChoice A U V hcover dU dV) =
      representativeRetraction dU ⋙ selectedLeftToAmbient A U := by
  apply fundamentalGroupoidMap_comp_representativeRetraction
  · exact leftToAmbient_map_normalizedObj_eq A U V hcover dU dV
  · exact leftToAmbient_map_normalizedHom_heq A U V hcover dU dV

set_option backward.isDefEq.respectTransparency false in
theorem rightToAmbient_map_normalizedObj_eq
    {X : Type u} [TopologicalSpace X] (A U V : Set X) (hcover : U ∪ V = univ)
    (hAU : IsRepresentative (selectedIn A U))
    (hAV : IsRepresentative (selectedIn A V))
    (dW : RepresentativeChoice (FundamentalGroupoid (↑(U ∩ V)))
      {z | z.as ∈ selectedIn A (U ∩ V)})
    (z : FundamentalGroupoid V) :
    let dU := leftRepresentativeChoice A U V hAU dW
    let dV := rightRepresentativeChoice A U V hAV dW
    (FundamentalGroupoid.map (subsetToAmbient V)).obj (dV.normalizedObj z) =
      (ambientRepresentativeChoice A U V hcover dU dV).normalizedObj
        ((FundamentalGroupoid.map (subsetToAmbient V)).obj z) := by
  classical
  dsimp only
  let KWU := FundamentalGroupoid.map (interToLeft U V)
  let KWV := FundamentalGroupoid.map (interToRight U V)
  let JU := FundamentalGroupoid.map (subsetToAmbient U)
  let JV := FundamentalGroupoid.map (subsetToAmbient V)
  let dU := leftRepresentativeChoice A U V hAU dW
  let dV := rightRepresentativeChoice A U V hAV dW
  let dX := ambientRepresentativeChoice A U V hcover dU dV
  by_cases hzU : z.as.1 ∈ U
  · let w : FundamentalGroupoid (↑(U ∩ V)) := ⟨⟨z.as.1, hzU, z.as.2⟩⟩
    have hVz : KWV.obj w = z := by
      apply FundamentalGroupoid.ext
      apply Subtype.ext
      rfl
    have hSquare (q : FundamentalGroupoid (↑(U ∩ V))) :
        JU.obj (KWU.obj q) = JV.obj (KWV.obj q) :=
      Functor.congr_obj (fundamentalGroupoid_coverSquare_commutes U V) q
    calc
      JV.obj (dV.normalizedObj z) = JV.obj (dV.normalizedObj (KWV.obj w)) :=
        congrArg (fun q => JV.obj (dV.normalizedObj q)) hVz.symm
      _ = JV.obj (KWV.obj (dW.normalizedObj w)) :=
        congrArg JV.obj (interToRight_map_normalizedObj_eq A U V hAV dW w).symm
      _ = JU.obj (KWU.obj (dW.normalizedObj w)) := (hSquare _).symm
      _ = JU.obj (dU.normalizedObj (KWU.obj w)) :=
        congrArg JU.obj (interToLeft_map_normalizedObj_eq A U V hAU dW w)
      _ = dX.normalizedObj (JU.obj (KWU.obj w)) :=
        leftToAmbient_map_normalizedObj_eq A U V hcover dU dV (KWU.obj w)
      _ = dX.normalizedObj (JV.obj z) :=
        congrArg dX.normalizedObj ((hSquare w).trans (congrArg JV.obj hVz))
  · have hzU' : (JV.obj z).as ∉ U := hzU
    have hzU'' : subsetToAmbient V z.as ∉ U := hzU
    have hzV : (JV.obj z).as ∈ V := z.as.2
    have hzV' : subsetToAmbient V z.as ∈ V := z.as.2
    have hzv : (⟨⟨(JV.obj z).as, hzV⟩⟩ : FundamentalGroupoid V) = z := by
      apply FundamentalGroupoid.ext
      apply Subtype.ext
      rfl
    have hzv' : (⟨⟨subsetToAmbient V z.as, hzV'⟩⟩ : FundamentalGroupoid V) = z := by
      apply FundamentalGroupoid.ext
      apply Subtype.ext
      rfl
    by_cases hzA : z.as.1 ∈ A
    · have hzSelV : z ∈ {q | q.as ∈ selectedIn A V} := hzA
      have hzSelX : JV.obj z ∈ {q | q.as ∈ A} := hzA
      rw [dV.normalizedObj_of_mem hzSelV, dX.normalizedObj_of_mem hzSelX]
    · have hzSelV : z ∉ {q | q.as ∈ selectedIn A V} := hzA
      have hzSelX : JV.obj z ∉ {q | q.as ∈ A} := hzA
      unfold RepresentativeChoice.normalizedObj
      rw [ite_eq_right hzSelV, ite_eq_right hzSelX]
      change JV.obj (dV.obj z) = dX.obj (JV.obj z)
      simp [dX, ambientRepresentativeChoice, JV, hzU'', hzv']

set_option backward.isDefEq.respectTransparency false in
theorem rightToAmbient_map_normalizedHom_heq
    {X : Type u} [TopologicalSpace X] (A U V : Set X) (hcover : U ∪ V = univ)
    (hAU : IsRepresentative (selectedIn A U))
    (hAV : IsRepresentative (selectedIn A V))
    (dW : RepresentativeChoice (FundamentalGroupoid (↑(U ∩ V)))
      {z | z.as ∈ selectedIn A (U ∩ V)})
    (z : FundamentalGroupoid V) :
    let dU := leftRepresentativeChoice A U V hAU dW
    let dV := rightRepresentativeChoice A U V hAV dW
    (FundamentalGroupoid.map (subsetToAmbient V)).map (dV.normalizedHom z) ≍
      (ambientRepresentativeChoice A U V hcover dU dV).normalizedHom
        ((FundamentalGroupoid.map (subsetToAmbient V)).obj z) := by
  classical
  dsimp only
  let KWU := FundamentalGroupoid.map (interToLeft U V)
  let KWV := FundamentalGroupoid.map (interToRight U V)
  let JU := FundamentalGroupoid.map (subsetToAmbient U)
  let JV := FundamentalGroupoid.map (subsetToAmbient V)
  let dU := leftRepresentativeChoice A U V hAU dW
  let dV := rightRepresentativeChoice A U V hAV dW
  let dX := ambientRepresentativeChoice A U V hcover dU dV
  by_cases hzU : z.as.1 ∈ U
  · let w : FundamentalGroupoid (↑(U ∩ V)) := ⟨⟨z.as.1, hzU, z.as.2⟩⟩
    have hVz : KWV.obj w = z := by
      apply FundamentalGroupoid.ext
      apply Subtype.ext
      rfl
    have hSquareObj (q : FundamentalGroupoid (↑(U ∩ V))) :
        JU.obj (KWU.obj q) = JV.obj (KWV.obj q) :=
      Functor.congr_obj (fundamentalGroupoid_coverSquare_commutes U V) q
    have hStart : JV.map (dV.normalizedHom z) ≍
        JV.map (dV.normalizedHom (KWV.obj w)) := by
      have htransport : dV.normalizedHom z ≍ dV.normalizedHom (KWV.obj w) := by
        cases hVz
        rfl
      exact Functor.map_heq JV
        (congrArg dV.normalizedObj hVz.symm) hVz.symm htransport
    have hRight := interToRight_map_normalizedHom_heq A U V hAV dW w
    have hThroughRight : JV.map (dV.normalizedHom (KWV.obj w)) ≍
        JV.map (KWV.map (dW.normalizedHom w)) := by
      exact Functor.map_heq JV
        (interToRight_map_normalizedObj_eq A U V hAV dW w).symm rfl hRight.symm
    have hSquare := Functor.hcongr_hom
      (fundamentalGroupoid_coverSquare_commutes U V) (dW.normalizedHom w)
    have hThroughLeft : JU.map (KWU.map (dW.normalizedHom w)) ≍
        JU.map (dU.normalizedHom (KWU.obj w)) := by
      exact Functor.map_heq JU
        (interToLeft_map_normalizedObj_eq A U V hAU dW w) rfl
        (interToLeft_map_normalizedHom_heq A U V hAU dW w)
    have hAmbient := leftToAmbient_map_normalizedHom_heq
      A U V hcover dU dV (KWU.obj w)
    have hEndpoint : JU.obj (KWU.obj w) = JV.obj z :=
      (hSquareObj w).trans (congrArg JV.obj hVz)
    have hFinish : dX.normalizedHom (JU.obj (KWU.obj w)) ≍
        dX.normalizedHom (JV.obj z) := by
      cases hEndpoint
      rfl
    exact hStart.trans (hThroughRight.trans
      (hSquare.symm.trans (hThroughLeft.trans (hAmbient.trans hFinish))))
  · have hzU' : (JV.obj z).as ∉ U := hzU
    have hzU'' : subsetToAmbient V z.as ∉ U := hzU
    have hzV : (JV.obj z).as ∈ V := z.as.2
    have hzV' : subsetToAmbient V z.as ∈ V := z.as.2
    have hzv : (⟨⟨(JV.obj z).as, hzV⟩⟩ : FundamentalGroupoid V) = z := by
      apply FundamentalGroupoid.ext
      apply Subtype.ext
      rfl
    by_cases hzA : z.as.1 ∈ A
    · have hzSelV : z ∈ {q | q.as ∈ selectedIn A V} := hzA
      have hzSelX : JV.obj z ∈ {q | q.as ∈ A} := hzA
      have hmap := Functor.map_heq JV (dV.normalizedObj_of_mem hzSelV) rfl
        (dV.normalizedHom_heq_id_of_mem hzSelV)
      exact hmap.trans ((heq_of_eq (JV.map_id z)).trans
        (dX.normalizedHom_heq_id_of_mem hzSelX).symm)
    · have hzSelV : z ∉ {q | q.as ∈ selectedIn A V} := hzA
      have hzSelX : JV.obj z ∉ {q | q.as ∈ A} := hzA
      have hmap := Functor.map_heq JV
        (by simp [RepresentativeChoice.normalizedObj, hzSelV]) rfl
        (dV.normalizedHom_heq_hom_of_not_mem hzSelV)
      have hraw : dX.hom (JV.obj z) ≍ JV.map (dV.hom z) := by
        have hhom : dV.hom (⟨⟨(JV.obj z).as, hzV⟩⟩ : FundamentalGroupoid V) ≍
            dV.hom z := by
          cases hzv
          rfl
        have hmapraw := Functor.map_heq JV (congrArg dV.obj hzv) hzv hhom
        simpa [dX, ambientRepresentativeChoice, JV, hzU'', hzV'] using hmapraw
      exact hmap.trans (hraw.symm.trans
        (dX.normalizedHom_heq_hom_of_not_mem hzSelX).symm)

theorem rightToAmbient_comp_representativeRetraction
    {X : Type u} [TopologicalSpace X] (A U V : Set X) (hcover : U ∪ V = univ)
    (hAU : IsRepresentative (selectedIn A U))
    (hAV : IsRepresentative (selectedIn A V))
    (dW : RepresentativeChoice (FundamentalGroupoid (↑(U ∩ V)))
      {z | z.as ∈ selectedIn A (U ∩ V)}) :
    let dU := leftRepresentativeChoice A U V hAU dW
    let dV := rightRepresentativeChoice A U V hAV dW
    FundamentalGroupoid.map (subsetToAmbient V) ⋙
        representativeRetraction (ambientRepresentativeChoice A U V hcover dU dV) =
      representativeRetraction dV ⋙ selectedRightToAmbient A V := by
  dsimp only
  apply fundamentalGroupoidMap_comp_representativeRetraction
  · exact rightToAmbient_map_normalizedObj_eq A U V hcover hAU hAV dW
  · exact rightToAmbient_map_normalizedHom_heq A U V hcover hAU hAV dW

theorem seifertVanKampenOn {X : Type u} [TopologicalSpace X] (A U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (hAU : IsRepresentative (selectedIn A U))
    (hAV : IsRepresentative (selectedIn A V))
    (hAW : IsRepresentative (selectedIn A (U ∩ V))) :
    selectedGroupoidSquareIsPushoutStatement A U V := by
  let dW := representativeChoiceOfIsRepresentative hAW
  let dU := leftRepresentativeChoice A U V hAU dW
  let dV := rightRepresentativeChoice A U V hAV dW
  let dX := ambientRepresentativeChoice A U V hcover dU dV
  let iW := CategoryTheory.Subgroupoid.hom
    (CategoryTheory.Subgroupoid.full
      {z : FundamentalGroupoid (↑(U ∩ V)) | z.as ∈ selectedIn A (U ∩ V)})
  let iU := CategoryTheory.Subgroupoid.hom
    (CategoryTheory.Subgroupoid.full {z : FundamentalGroupoid U | z.as ∈ selectedIn A U})
  let iV := CategoryTheory.Subgroupoid.hom
    (CategoryTheory.Subgroupoid.full {z : FundamentalGroupoid V | z.as ∈ selectedIn A V})
  let iX := CategoryTheory.Subgroupoid.hom
    (CategoryTheory.Subgroupoid.full {z : FundamentalGroupoid X | z.as ∈ A})
  let R : @CommSqRetract Grpd.{u, u} _
      (Grpd.of (FundamentalGroupoidOn (↑(U ∩ V)) (selectedIn A (U ∩ V))))
      (Grpd.of (FundamentalGroupoidOn U (selectedIn A U)))
      (Grpd.of (FundamentalGroupoidOn V (selectedIn A V)))
      (Grpd.of (FundamentalGroupoidOn X A))
      (Grpd.of (FundamentalGroupoid (↑(U ∩ V))))
      (Grpd.of (FundamentalGroupoid U))
      (Grpd.of (FundamentalGroupoid V))
      (Grpd.of (FundamentalGroupoid X))
      (selectedInterToLeft A U V) (selectedInterToRight A U V)
      (selectedLeftToAmbient A U) (selectedRightToAmbient A V)
      (FundamentalGroupoid.map (interToLeft U V))
      (FundamentalGroupoid.map (interToRight U V))
      (FundamentalGroupoid.map (subsetToAmbient U))
      (FundamentalGroupoid.map (subsetToAmbient V)) := {
    small := { w := by exact selectedGroupoid_coverSquare_commutes A U V }
    iZ := iW
    iX := iU
    iY := iV
    iP := iX
    rZ := representativeRetraction dW
    rX := representativeRetraction dU
    rY := representativeRetraction dV
    rP := representativeRetraction dX
    retract_z := inclusion_comp_representativeRetraction dW
    retract_x := inclusion_comp_representativeRetraction dU
    retract_y := inclusion_comp_representativeRetraction dV
    retract_p := inclusion_comp_representativeRetraction dX
    i_top := (fundamentalGroupoidMapOn_comp_inclusion (interToLeft U V) _).symm
    i_left := (fundamentalGroupoidMapOn_comp_inclusion (interToRight U V) _).symm
    i_right := (fundamentalGroupoidMapOn_comp_inclusion (subsetToAmbient U) _).symm
    i_bottom := (fundamentalGroupoidMapOn_comp_inclusion (subsetToAmbient V) _).symm
    r_top := interToLeft_comp_representativeRetraction A U V hAU dW
    r_left := interToRight_comp_representativeRetraction A U V hAV dW
    r_right := leftToAmbient_comp_representativeRetraction A U V hcover dU dV
    r_bottom := rightToAmbient_comp_representativeRetraction A U V hcover hAU hAV dW }
  unfold selectedGroupoidSquareIsPushoutStatement
  exact R.isPushout (seifertVanKampen U V hU hV hcover)

end DifferentialGeometry.Topology.VanKampen
end
-- ====== end DifferentialGeometry/Topology/VanKampen/SelectedObjects.lean ======

-- ====== begin DifferentialGeometry/Topology/VanKampen/Based.lean ======
section


set_option autoImplicit false

open CategoryTheory Set

universe u v w t

namespace DifferentialGeometry.Topology.VanKampen

@[simp] theorem fullSubgroupoid_coe_id {C : Type u} [Groupoid C]
    (D : Set C) (x : (CategoryTheory.Subgroupoid.full D).objs) :
    (𝟙 x : x ⟶ x).1 = 𝟙 x.1 := rfl

@[simp] theorem fullSubgroupoid_coe_comp {C : Type u} [Groupoid C]
    (D : Set C) {x y z : (CategoryTheory.Subgroupoid.full D).objs}
    (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g : x ⟶ z).1 = f.1 ≫ g.1 := rfl

theorem fullSubgroupoid_coe_eqToHom {C : Type u} [Groupoid C]
    (D : Set C) {x y : (CategoryTheory.Subgroupoid.full D).objs} (h : x = y) :
    (eqToHom h : x ⟶ y).1 = eqToHom (congrArg Subtype.val h) := by
  exact eqToHom_map (CategoryTheory.Subgroupoid.hom
    (CategoryTheory.Subgroupoid.full D)) h

@[instance_reducible] def uliftGroupoid (C : Type t) [Groupoid.{v} C] :
    Groupoid.{v} (ULift.{w} C) where
  toCategory := CategoryTheory.uliftCategory C
  inv f := Groupoid.inv f
  inv_comp f := Groupoid.inv_comp f
  comp_inv f := Groupoid.comp_inv f

def pointedSelectedObject {Y : Type u} [TopologicalSpace Y]
    (A : Set Y) (y₀ : Y) (hy₀ : y₀ ∈ A) : FundamentalGroupoidOn Y A :=
  ⟨FundamentalGroupoid.mk y₀, by
    rw [CategoryTheory.Subgroupoid.mem_full_objs_iff]
    exact hy₀⟩

theorem selectedObject_eq_pointed {Y : Type u} [TopologicalSpace Y]
    (A : Set Y) (y₀ : Y) (hy₀ : y₀ ∈ A) (huniq : ∀ y ∈ A, y = y₀)
    (z : FundamentalGroupoidOn Y A) : z = pointedSelectedObject A y₀ hy₀ := by
  apply Subtype.ext
  apply FundamentalGroupoid.ext
  change z.1.as = y₀
  exact huniq z.1.as ((CategoryTheory.Subgroupoid.mem_full_objs_iff
    {z : FundamentalGroupoid Y | z.as ∈ A}).1 z.2)

noncomputable def pointedDeloopingFunctor {Y : Type u} [TopologicalSpace Y]
    (A : Set Y) (y₀ : Y) (hy₀ : y₀ ∈ A) (huniq : ∀ y ∈ A, y = y₀) :
    FundamentalGroupoidOn Y A ⥤ SingleObj (FundamentalGroup Y y₀) where
  obj _ := SingleObj.star _
  map {x y} f := CategoryTheory.End.of
    (eqToHom (selectedObject_eq_pointed A y₀ hy₀ huniq x).symm ≫ f ≫
      eqToHom (selectedObject_eq_pointed A y₀ hy₀ huniq y)).1
  map_id x := by
    have hx := selectedObject_eq_pointed A y₀ hy₀ huniq x
    subst x
    simp
    rfl
  map_comp {x y z} f g := by
    have hx := selectedObject_eq_pointed A y₀ hy₀ huniq x
    have hy := selectedObject_eq_pointed A y₀ hy₀ huniq y
    have hz := selectedObject_eq_pointed A y₀ hy₀ huniq z
    subst x
    subst y
    subst z
    simp
    rfl

noncomputable def pointedDeloopingInverse {Y : Type u} [TopologicalSpace Y]
    (A : Set Y) (y₀ : Y) (hy₀ : y₀ ∈ A) :
    SingleObj (FundamentalGroup Y y₀) ⥤ FundamentalGroupoidOn Y A where
  obj _ := pointedSelectedObject A y₀ hy₀
  map f := ⟨CategoryTheory.End.asHom f, by
    apply (CategoryTheory.Subgroupoid.mem_full_iff _).2
    constructor <;> exact hy₀⟩
  map_id _ := by
    apply Subtype.ext
    rfl
  map_comp f g := by
    apply Subtype.ext
    rfl

theorem pointedDelooping_inv_hom_id {Y : Type u} [TopologicalSpace Y]
    (A : Set Y) (y₀ : Y) (hy₀ : y₀ ∈ A) (huniq : ∀ y ∈ A, y = y₀) :
    pointedDeloopingInverse A y₀ hy₀ ⋙ pointedDeloopingFunctor A y₀ hy₀ huniq =
      𝟭 (SingleObj (FundamentalGroup Y y₀)) := by
  apply Functor.hext
  · intro z
    exact Subsingleton.elim _ _
  · intro x y f
    have hx : x = SingleObj.star _ := Subsingleton.elim _ _
    have hy : y = SingleObj.star _ := Subsingleton.elim _ _
    subst x
    subst y
    apply heq_of_eq
    change CategoryTheory.End.of
      (eqToHom (selectedObject_eq_pointed A y₀ hy₀ huniq
          (pointedSelectedObject A y₀ hy₀)).symm ≫
        (⟨CategoryTheory.End.asHom f, by
          apply (CategoryTheory.Subgroupoid.mem_full_iff _).2
          constructor <;> exact hy₀⟩ :
            pointedSelectedObject A y₀ hy₀ ⟶ pointedSelectedObject A y₀ hy₀) ≫
        eqToHom (selectedObject_eq_pointed A y₀ hy₀ huniq
          (pointedSelectedObject A y₀ hy₀))).1 = f
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl

theorem pointedDelooping_hom_inv_id {Y : Type u} [TopologicalSpace Y]
    (A : Set Y) (y₀ : Y) (hy₀ : y₀ ∈ A) (huniq : ∀ y ∈ A, y = y₀) :
    pointedDeloopingFunctor A y₀ hy₀ huniq ⋙ pointedDeloopingInverse A y₀ hy₀ =
      𝟭 (FundamentalGroupoidOn Y A) := by
  apply Functor.hext
  · intro z
    exact (selectedObject_eq_pointed A y₀ hy₀ huniq z).symm
  · intro x y f
    have hx := selectedObject_eq_pointed A y₀ hy₀ huniq x
    have hy := selectedObject_eq_pointed A y₀ hy₀ huniq y
    subst x
    subst y
    apply heq_of_eq
    apply Subtype.ext
    simp [pointedDeloopingFunctor, pointedDeloopingInverse]

theorem fundamentalGroupoidMapOn_comp_pointedDeloopingFunctor
    {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    (A : Set Y) (B : Set Z) (y₀ : Y) (hy₀ : y₀ ∈ A)
    (hAuniq : ∀ y ∈ A, y = y₀) (f : C(Y, Z)) (hf : MapsTo f A B)
    (hBuniq : ∀ z ∈ B, z = f y₀) :
    fundamentalGroupoidMapOn f hf ⋙
        pointedDeloopingFunctor B (f y₀) (hf hy₀) hBuniq =
      pointedDeloopingFunctor A y₀ hy₀ hAuniq ⋙
        (FundamentalGroup.map f y₀).toFunctor := by
  apply Functor.hext
  · intro z
    exact Subsingleton.elim _ _
  · intro x y g
    have hx := selectedObject_eq_pointed A y₀ hy₀ hAuniq x
    have hy := selectedObject_eq_pointed A y₀ hy₀ hAuniq y
    subst x
    subst y
    let pA := pointedSelectedObject A y₀ hy₀
    let pB := pointedSelectedObject B (f y₀) (hf hy₀)
    let J := fundamentalGroupoidMapOn f hf
    let iA := CategoryTheory.Subgroupoid.hom
      (CategoryTheory.Subgroupoid.full {z : FundamentalGroupoid Y | z.as ∈ A})
    let iB := CategoryTheory.Subgroupoid.hom
      (CategoryTheory.Subgroupoid.full {z : FundamentalGroupoid Z | z.as ∈ B})
    have q : J.obj pA = pB :=
      selectedObject_eq_pointed B (f y₀) (hf hy₀) hBuniq _
    have r : pA = pA := selectedObject_eq_pointed A y₀ hy₀ hAuniq pA
    have hBconj :
        (eqToHom q.symm ≫ J.map g ≫ eqToHom q) ≍ J.map g :=
      (conj_eqToHom_iff_heq' _ _ q.symm q).1 rfl
    have hBunder :
        iB.map (eqToHom q.symm ≫ J.map g ≫ eqToHom q) ≍ iB.map (J.map g) :=
      Functor.map_heq iB q.symm q.symm hBconj
    have hAconj :
        (eqToHom r.symm ≫ g ≫ eqToHom r) ≍ g :=
      (conj_eqToHom_iff_heq' _ _ r.symm r).1 rfl
    have hAunder :
        iA.map (eqToHom r.symm ≫ g ≫ eqToHom r) ≍ iA.map g :=
      Functor.map_heq iA r.symm r.symm hAconj
    have hAmap := Functor.map_heq (FundamentalGroupoid.map f)
      (congrArg iA.obj r.symm) (congrArg iA.obj r.symm) hAunder
    refine (end_heq_iff_asHom_heq rfl).2 ?_
    exact hBunder.trans hAmap.symm

theorem fundamentalGroupoidMapOn_comp_pointedDeloopingFunctorOfEq
    {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    (A : Set Y) (B : Set Z) (y₀ : Y) (hy₀ : y₀ ∈ A)
    (hAuniq : ∀ y ∈ A, y = y₀) (z₀ : Z) (hz₀ : z₀ ∈ B)
    (hBuniq : ∀ z ∈ B, z = z₀) (f : C(Y, Z)) (hf : MapsTo f A B)
    (hbase : f y₀ = z₀) :
    fundamentalGroupoidMapOn f hf ⋙ pointedDeloopingFunctor B z₀ hz₀ hBuniq =
      pointedDeloopingFunctor A y₀ hy₀ hAuniq ⋙
        (FundamentalGroup.mapOfEq f hbase).toFunctor := by
  apply Functor.hext
  · intro z
    exact Subsingleton.elim _ _
  · intro x y g
    have hx := selectedObject_eq_pointed A y₀ hy₀ hAuniq x
    have hy := selectedObject_eq_pointed A y₀ hy₀ hAuniq y
    subst x
    subst y
    let pA := pointedSelectedObject A y₀ hy₀
    let pB := pointedSelectedObject B z₀ hz₀
    let J := fundamentalGroupoidMapOn f hf
    let iA := CategoryTheory.Subgroupoid.hom
      (CategoryTheory.Subgroupoid.full {z : FundamentalGroupoid Y | z.as ∈ A})
    let iB := CategoryTheory.Subgroupoid.hom
      (CategoryTheory.Subgroupoid.full {z : FundamentalGroupoid Z | z.as ∈ B})
    have q : J.obj pA = pB := selectedObject_eq_pointed B z₀ hz₀ hBuniq _
    have r : pA = pA := selectedObject_eq_pointed A y₀ hy₀ hAuniq pA
    have hBconj : (eqToHom q.symm ≫ J.map g ≫ eqToHom q) ≍ J.map g :=
      (conj_eqToHom_iff_heq' _ _ q.symm q).1 rfl
    have hBunder :
        iB.map (eqToHom q.symm ≫ J.map g ≫ eqToHom q) ≍ iB.map (J.map g) :=
      Functor.map_heq iB q.symm q.symm hBconj
    have hAconj : (eqToHom r.symm ≫ g ≫ eqToHom r) ≍ g :=
      (conj_eqToHom_iff_heq' _ _ r.symm r).1 rfl
    have hAunder : iA.map (eqToHom r.symm ≫ g ≫ eqToHom r) ≍ iA.map g :=
      Functor.map_heq iA r.symm r.symm hAconj
    have hAmap := Functor.map_heq (FundamentalGroupoid.map f)
      (congrArg iA.obj r.symm) (congrArg iA.obj r.symm) hAunder
    have hcast (p : FundamentalGroup Y y₀) :
        FundamentalGroup.mapOfEq f hbase p ≍ FundamentalGroup.map f y₀ p := by
      rw [FundamentalGroup.mapOfEq_apply]
      refine (end_heq_iff_asHom_heq (congrArg FundamentalGroupoid.mk hbase.symm)).2 ?_
      exact Path.Homotopic.Quotient.cast_heq hbase.symm hbase.symm
    refine (end_heq_iff_asHom_heq rfl).2 ?_
    exact hBunder.trans
      (((end_heq_iff_asHom_heq (congrArg FundamentalGroupoid.mk hbase.symm)).1
        (hcast ((pointedDeloopingFunctor A y₀ hy₀ hAuniq).map g))).trans hAmap).symm

theorem fundamentalGroup_to_pointedDeloopingInverse_comp
    {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    (A : Set Y) (B : Set Z) (y₀ : Y) (hy₀ : y₀ ∈ A)
    (hAuniq : ∀ y ∈ A, y = y₀) (f : C(Y, Z)) (hf : MapsTo f A B)
    (hBuniq : ∀ z ∈ B, z = f y₀) :
    (FundamentalGroup.map f y₀).toFunctor ⋙
        pointedDeloopingInverse B (f y₀) (hf hy₀) =
      pointedDeloopingInverse A y₀ hy₀ ⋙ fundamentalGroupoidMapOn f hf := by
  let DA := pointedDeloopingFunctor A y₀ hy₀ hAuniq
  let DB := pointedDeloopingFunctor B (f y₀) (hf hy₀) hBuniq
  let EA := pointedDeloopingInverse A y₀ hy₀
  let EB := pointedDeloopingInverse B (f y₀) (hf hy₀)
  let J := fundamentalGroupoidMapOn f hf
  let m := (FundamentalGroup.map f y₀).toFunctor
  change m ⋙ EB = EA ⋙ J
  calc
    m ⋙ EB = (𝟭 _) ⋙ m ⋙ EB := rfl
    _ = (EA ⋙ DA) ⋙ m ⋙ EB := by
      rw [pointedDelooping_inv_hom_id A y₀ hy₀ hAuniq]
    _ = EA ⋙ (DA ⋙ m) ⋙ EB := rfl
    _ = EA ⋙ (J ⋙ DB) ⋙ EB := by
      rw [fundamentalGroupoidMapOn_comp_pointedDeloopingFunctor
        A B y₀ hy₀ hAuniq f hf hBuniq]
    _ = EA ⋙ J ⋙ (DB ⋙ EB) := rfl
    _ = EA ⋙ J ⋙ 𝟭 _ := by
      rw [pointedDelooping_hom_inv_id B (f y₀) (hf hy₀) hBuniq]
    _ = EA ⋙ J := rfl

theorem fundamentalGroupMapOfEq_to_pointedDeloopingInverse_comp
    {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    (A : Set Y) (B : Set Z) (y₀ : Y) (hy₀ : y₀ ∈ A)
    (hAuniq : ∀ y ∈ A, y = y₀) (z₀ : Z) (hz₀ : z₀ ∈ B)
    (hBuniq : ∀ z ∈ B, z = z₀) (f : C(Y, Z)) (hf : MapsTo f A B)
    (hbase : f y₀ = z₀) :
    (FundamentalGroup.mapOfEq f hbase).toFunctor ⋙
        pointedDeloopingInverse B z₀ hz₀ =
      pointedDeloopingInverse A y₀ hy₀ ⋙ fundamentalGroupoidMapOn f hf := by
  let DA := pointedDeloopingFunctor A y₀ hy₀ hAuniq
  let DB := pointedDeloopingFunctor B z₀ hz₀ hBuniq
  let EA := pointedDeloopingInverse A y₀ hy₀
  let EB := pointedDeloopingInverse B z₀ hz₀
  let J := fundamentalGroupoidMapOn f hf
  let m := (FundamentalGroup.mapOfEq f hbase).toFunctor
  change m ⋙ EB = EA ⋙ J
  calc
    m ⋙ EB = (𝟭 _) ⋙ m ⋙ EB := rfl
    _ = (EA ⋙ DA) ⋙ m ⋙ EB := by
      rw [pointedDelooping_inv_hom_id A y₀ hy₀ hAuniq]
    _ = EA ⋙ (DA ⋙ m) ⋙ EB := rfl
    _ = EA ⋙ (J ⋙ DB) ⋙ EB := by
      rw [fundamentalGroupoidMapOn_comp_pointedDeloopingFunctorOfEq
        A B y₀ hy₀ hAuniq z₀ hz₀ hBuniq f hf hbase]
    _ = EA ⋙ J ⋙ (DB ⋙ EB) := rfl
    _ = EA ⋙ J ⋙ 𝟭 _ := by
      rw [pointedDelooping_hom_inv_id B z₀ hz₀ hBuniq]
    _ = EA ⋙ J := rfl

abbrev overlapBasepoint {X : Type u} (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) : ↑(U ∩ V) :=
  ⟨x₀, hx₀⟩

abbrev leftBasepoint {X : Type u} (U : Set X) (x₀ : X) (hx₀ : x₀ ∈ U) : U := ⟨x₀, hx₀⟩

abbrev rightBasepoint {X : Type u} (V : Set X) (x₀ : X) (hx₀ : x₀ ∈ V) : V := ⟨x₀, hx₀⟩

theorem interToLeft_overlapBasepoint {X : Type u} [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) :
    (interToLeft U V) (overlapBasepoint U V x₀ hx₀) = leftBasepoint U x₀ hx₀.1 := rfl

theorem interToRight_overlapBasepoint {X : Type u} [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) :
    (interToRight U V) (overlapBasepoint U V x₀ hx₀) = rightBasepoint V x₀ hx₀.2 := rfl

theorem leftBasepoint_toAmbient {X : Type u} [TopologicalSpace X]
    (U : Set X) (x₀ : X) (hx₀ : x₀ ∈ U) :
    (subsetToAmbient U) (leftBasepoint U x₀ hx₀) = x₀ := rfl

theorem rightBasepoint_toAmbient {X : Type u} [TopologicalSpace X]
    (V : Set X) (x₀ : X) (hx₀ : x₀ ∈ V) :
    (subsetToAmbient V) (rightBasepoint V x₀ hx₀) = x₀ := rfl

theorem fundamentalGroup_mapOfEq_heq_map
    {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y, Z)) (y₀ : Y) (z₀ : Z) (hbase : f y₀ = z₀)
    (p : FundamentalGroup Y y₀) :
    FundamentalGroup.mapOfEq f hbase p ≍ FundamentalGroup.map f y₀ p := by
  rw [FundamentalGroup.mapOfEq_apply]
  refine (end_heq_iff_asHom_heq (congrArg FundamentalGroupoid.mk hbase.symm)).2 ?_
  exact Path.Homotopic.Quotient.cast_heq hbase.symm hbase.symm

noncomputable def fundamentalGroupInterToLeft {X : Type u} [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) :
    GrpCat.of (FundamentalGroup (↑(U ∩ V)) (overlapBasepoint U V x₀ hx₀)) ⟶
      GrpCat.of (FundamentalGroup U (leftBasepoint U x₀ hx₀.1)) :=
  GrpCat.ofHom (FundamentalGroup.mapOfEq (interToLeft U V)
    (interToLeft_overlapBasepoint U V x₀ hx₀))

noncomputable def fundamentalGroupInterToRight {X : Type u} [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) :
    GrpCat.of (FundamentalGroup (↑(U ∩ V)) (overlapBasepoint U V x₀ hx₀)) ⟶
      GrpCat.of (FundamentalGroup V (rightBasepoint V x₀ hx₀.2)) :=
  GrpCat.ofHom (FundamentalGroup.mapOfEq (interToRight U V)
    (interToRight_overlapBasepoint U V x₀ hx₀))

noncomputable def fundamentalGroupLeftToAmbient {X : Type u} [TopologicalSpace X]
    (U : Set X) (x₀ : X) (hx₀ : x₀ ∈ U) :
    GrpCat.of (FundamentalGroup U (leftBasepoint U x₀ hx₀)) ⟶
      GrpCat.of (FundamentalGroup X x₀) :=
  GrpCat.ofHom (FundamentalGroup.mapOfEq (subsetToAmbient U)
    (leftBasepoint_toAmbient U x₀ hx₀))

noncomputable def fundamentalGroupRightToAmbient {X : Type u} [TopologicalSpace X]
    (V : Set X) (x₀ : X) (hx₀ : x₀ ∈ V) :
    GrpCat.of (FundamentalGroup V (rightBasepoint V x₀ hx₀)) ⟶
      GrpCat.of (FundamentalGroup X x₀) :=
  GrpCat.ofHom (FundamentalGroup.mapOfEq (subsetToAmbient V)
    (rightBasepoint_toAmbient V x₀ hx₀))

theorem fundamentalGroup_coverSquare_commutes {X : Type u} [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) :
    fundamentalGroupInterToLeft U V x₀ hx₀ ≫
        fundamentalGroupLeftToAmbient U x₀ hx₀.1 =
      fundamentalGroupInterToRight U V x₀ hx₀ ≫
        fundamentalGroupRightToAmbient V x₀ hx₀.2 := by
  apply GrpCat.ext
  intro p
  let hLU := interToLeft_overlapBasepoint U V x₀ hx₀
  let hRV := interToRight_overlapBasepoint U V x₀ hx₀
  let hUX := leftBasepoint_toAmbient U x₀ hx₀.1
  let hVX := rightBasepoint_toAmbient V x₀ hx₀.2
  have hInterL := fundamentalGroup_mapOfEq_heq_map
    (interToLeft U V) (overlapBasepoint U V x₀ hx₀)
      (leftBasepoint U x₀ hx₀.1) hLU p
  have hLeft := (end_heq_iff_asHom_heq (congrArg FundamentalGroupoid.mk hUX.symm)).1
    (fundamentalGroup_mapOfEq_heq_map
    (subsetToAmbient U) (leftBasepoint U x₀ hx₀.1) x₀ hUX
      (FundamentalGroup.mapOfEq (interToLeft U V) hLU p))
  have hLeftMap := Functor.map_heq (FundamentalGroupoid.map (subsetToAmbient U))
    (congrArg FundamentalGroupoid.mk hLU.symm)
    (congrArg FundamentalGroupoid.mk hLU.symm)
    ((end_heq_iff_asHom_heq (congrArg FundamentalGroupoid.mk hLU.symm)).1 hInterL)
  have hInterR := fundamentalGroup_mapOfEq_heq_map
    (interToRight U V) (overlapBasepoint U V x₀ hx₀)
      (rightBasepoint V x₀ hx₀.2) hRV p
  have hRight := (end_heq_iff_asHom_heq (congrArg FundamentalGroupoid.mk hVX.symm)).1
    (fundamentalGroup_mapOfEq_heq_map
    (subsetToAmbient V) (rightBasepoint V x₀ hx₀.2) x₀ hVX
      (FundamentalGroup.mapOfEq (interToRight U V) hRV p))
  have hRightMap := Functor.map_heq (FundamentalGroupoid.map (subsetToAmbient V))
    (congrArg FundamentalGroupoid.mk hRV.symm)
    (congrArg FundamentalGroupoid.mk hRV.symm)
    ((end_heq_iff_asHom_heq (congrArg FundamentalGroupoid.mk hRV.symm)).1 hInterR)
  have hSquare := Functor.hcongr_hom (fundamentalGroupoid_coverSquare_commutes U V)
    (CategoryTheory.End.asHom p)
  exact CategoryTheory.End.ext
    (eq_of_heq ((hLeft.trans hLeftMap).trans (hSquare.trans (hRight.trans hRightMap).symm)))

def basedGroupSquareIsPushoutStatement {X : Type u} [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) : Prop :=
  IsPushout
    (fundamentalGroupInterToLeft U V x₀ hx₀)
    (fundamentalGroupInterToRight U V x₀ hx₀)
    (fundamentalGroupLeftToAmbient U x₀ hx₀.1)
    (fundamentalGroupRightToAmbient V x₀ hx₀.2)

theorem selectedIn_singleton_mem {X : Type u} (B : Set X) (x₀ : X) (hx₀ : x₀ ∈ B) :
    leftBasepoint B x₀ hx₀ ∈ selectedIn ({x₀} : Set X) B := by
  rfl

theorem eq_basepoint_of_mem_selectedIn_singleton {X : Type u}
    (B : Set X) (x₀ : X) (hx₀ : x₀ ∈ B) (y : B)
    (hy : y ∈ selectedIn ({x₀} : Set X) B) : y = leftBasepoint B x₀ hx₀ := by
  apply Subtype.ext
  exact hy

theorem selectedIn_singleton_isRepresentative {X : Type u} [TopologicalSpace X]
    (B : Set X) [PathConnectedSpace B] (x₀ : X) (hx₀ : x₀ ∈ B) :
    IsRepresentative (selectedIn ({x₀} : Set X) B) := by
  intro y
  exact ⟨leftBasepoint B x₀ hx₀, selectedIn_singleton_mem B x₀ hx₀,
    PathConnectedSpace.joined _ _⟩

theorem selectedInterToLeft_comp_pointedDelooping {X : Type u} [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) :
    selectedInterToLeft ({x₀} : Set X) U V ⋙
        pointedDeloopingFunctor (selectedIn ({x₀} : Set X) U)
          (leftBasepoint U x₀ hx₀.1) (selectedIn_singleton_mem U x₀ hx₀.1)
          (fun y hy => eq_basepoint_of_mem_selectedIn_singleton U x₀ hx₀.1 y hy) =
      pointedDeloopingFunctor (selectedIn ({x₀} : Set X) (U ∩ V))
          (overlapBasepoint U V x₀ hx₀) (selectedIn_singleton_mem (U ∩ V) x₀ hx₀)
          (fun y hy => eq_basepoint_of_mem_selectedIn_singleton
            (U ∩ V) x₀ hx₀ y hy) ⋙
        (FundamentalGroup.mapOfEq (interToLeft U V)
          (interToLeft_overlapBasepoint U V x₀ hx₀)).toFunctor := by
  exact fundamentalGroupoidMapOn_comp_pointedDeloopingFunctorOfEq
    (selectedIn ({x₀} : Set X) (U ∩ V)) (selectedIn ({x₀} : Set X) U)
    (overlapBasepoint U V x₀ hx₀) (selectedIn_singleton_mem (U ∩ V) x₀ hx₀)
    (fun y hy => eq_basepoint_of_mem_selectedIn_singleton (U ∩ V) x₀ hx₀ y hy)
    (leftBasepoint U x₀ hx₀.1) (selectedIn_singleton_mem U x₀ hx₀.1)
    (fun y hy => eq_basepoint_of_mem_selectedIn_singleton U x₀ hx₀.1 y hy)
    (interToLeft U V) (fun _ h => h) (interToLeft_overlapBasepoint U V x₀ hx₀)

theorem selectedInterToRight_comp_pointedDelooping {X : Type u} [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) :
    selectedInterToRight ({x₀} : Set X) U V ⋙
        pointedDeloopingFunctor (selectedIn ({x₀} : Set X) V)
          (rightBasepoint V x₀ hx₀.2) (selectedIn_singleton_mem V x₀ hx₀.2)
          (fun y hy => eq_basepoint_of_mem_selectedIn_singleton V x₀ hx₀.2 y hy) =
      pointedDeloopingFunctor (selectedIn ({x₀} : Set X) (U ∩ V))
          (overlapBasepoint U V x₀ hx₀) (selectedIn_singleton_mem (U ∩ V) x₀ hx₀)
          (fun y hy => eq_basepoint_of_mem_selectedIn_singleton
            (U ∩ V) x₀ hx₀ y hy) ⋙
        (FundamentalGroup.mapOfEq (interToRight U V)
          (interToRight_overlapBasepoint U V x₀ hx₀)).toFunctor := by
  exact fundamentalGroupoidMapOn_comp_pointedDeloopingFunctorOfEq
    (selectedIn ({x₀} : Set X) (U ∩ V)) (selectedIn ({x₀} : Set X) V)
    (overlapBasepoint U V x₀ hx₀) (selectedIn_singleton_mem (U ∩ V) x₀ hx₀)
    (fun y hy => eq_basepoint_of_mem_selectedIn_singleton (U ∩ V) x₀ hx₀ y hy)
    (rightBasepoint V x₀ hx₀.2) (selectedIn_singleton_mem V x₀ hx₀.2)
    (fun y hy => eq_basepoint_of_mem_selectedIn_singleton V x₀ hx₀.2 y hy)
    (interToRight U V) (fun _ h => h) (interToRight_overlapBasepoint U V x₀ hx₀)

theorem selectedLeftToAmbient_comp_pointedDelooping {X : Type u} [TopologicalSpace X]
    (U : Set X) (x₀ : X) (hx₀ : x₀ ∈ U) :
    selectedLeftToAmbient ({x₀} : Set X) U ⋙
        pointedDeloopingFunctor ({x₀} : Set X) x₀ (Set.mem_singleton x₀)
          (fun _ hy => hy) =
      pointedDeloopingFunctor (selectedIn ({x₀} : Set X) U)
          (leftBasepoint U x₀ hx₀) (selectedIn_singleton_mem U x₀ hx₀)
          (fun y hy => eq_basepoint_of_mem_selectedIn_singleton U x₀ hx₀ y hy) ⋙
        (FundamentalGroup.mapOfEq (subsetToAmbient U)
          (leftBasepoint_toAmbient U x₀ hx₀)).toFunctor := by
  exact fundamentalGroupoidMapOn_comp_pointedDeloopingFunctorOfEq
    (selectedIn ({x₀} : Set X) U) ({x₀} : Set X)
    (leftBasepoint U x₀ hx₀) (selectedIn_singleton_mem U x₀ hx₀)
    (fun y hy => eq_basepoint_of_mem_selectedIn_singleton U x₀ hx₀ y hy)
    x₀ (Set.mem_singleton x₀) (fun _ hy => hy)
    (subsetToAmbient U) (fun _ h => h) (leftBasepoint_toAmbient U x₀ hx₀)

theorem selectedRightToAmbient_comp_pointedDelooping {X : Type u} [TopologicalSpace X]
    (V : Set X) (x₀ : X) (hx₀ : x₀ ∈ V) :
    selectedRightToAmbient ({x₀} : Set X) V ⋙
        pointedDeloopingFunctor ({x₀} : Set X) x₀ (Set.mem_singleton x₀)
          (fun _ hy => hy) =
      pointedDeloopingFunctor (selectedIn ({x₀} : Set X) V)
          (rightBasepoint V x₀ hx₀) (selectedIn_singleton_mem V x₀ hx₀)
          (fun y hy => eq_basepoint_of_mem_selectedIn_singleton V x₀ hx₀ y hy) ⋙
        (FundamentalGroup.mapOfEq (subsetToAmbient V)
          (rightBasepoint_toAmbient V x₀ hx₀)).toFunctor := by
  exact fundamentalGroupoidMapOn_comp_pointedDeloopingFunctorOfEq
    (selectedIn ({x₀} : Set X) V) ({x₀} : Set X)
    (rightBasepoint V x₀ hx₀) (selectedIn_singleton_mem V x₀ hx₀)
    (fun y hy => eq_basepoint_of_mem_selectedIn_singleton V x₀ hx₀ y hy)
    x₀ (Set.mem_singleton x₀) (fun _ hy => hy)
    (subsetToAmbient V) (fun _ h => h) (rightBasepoint_toAmbient V x₀ hx₀)

theorem fundamentalGroupLeftToAmbient_comp_pointedDeloopingInverse
    {X : Type u} [TopologicalSpace X] (U : Set X) (x₀ : X) (hx₀ : x₀ ∈ U) :
    (FundamentalGroup.mapOfEq (subsetToAmbient U)
        (leftBasepoint_toAmbient U x₀ hx₀)).toFunctor ⋙
        pointedDeloopingInverse ({x₀} : Set X) x₀ (Set.mem_singleton x₀) =
      pointedDeloopingInverse (selectedIn ({x₀} : Set X) U)
          (leftBasepoint U x₀ hx₀) (selectedIn_singleton_mem U x₀ hx₀) ⋙
        selectedLeftToAmbient ({x₀} : Set X) U := by
  exact fundamentalGroupMapOfEq_to_pointedDeloopingInverse_comp
    (selectedIn ({x₀} : Set X) U) ({x₀} : Set X)
    (leftBasepoint U x₀ hx₀) (selectedIn_singleton_mem U x₀ hx₀)
    (fun y hy => eq_basepoint_of_mem_selectedIn_singleton U x₀ hx₀ y hy)
    x₀ (Set.mem_singleton x₀) (fun _ hy => hy)
    (subsetToAmbient U) (fun _ h => h) (leftBasepoint_toAmbient U x₀ hx₀)

theorem fundamentalGroupRightToAmbient_comp_pointedDeloopingInverse
    {X : Type u} [TopologicalSpace X] (V : Set X) (x₀ : X) (hx₀ : x₀ ∈ V) :
    (FundamentalGroup.mapOfEq (subsetToAmbient V)
        (rightBasepoint_toAmbient V x₀ hx₀)).toFunctor ⋙
        pointedDeloopingInverse ({x₀} : Set X) x₀ (Set.mem_singleton x₀) =
      pointedDeloopingInverse (selectedIn ({x₀} : Set X) V)
          (rightBasepoint V x₀ hx₀) (selectedIn_singleton_mem V x₀ hx₀) ⋙
        selectedRightToAmbient ({x₀} : Set X) V := by
  exact fundamentalGroupMapOfEq_to_pointedDeloopingInverse_comp
    (selectedIn ({x₀} : Set X) V) ({x₀} : Set X)
    (rightBasepoint V x₀ hx₀) (selectedIn_singleton_mem V x₀ hx₀)
    (fun y hy => eq_basepoint_of_mem_selectedIn_singleton V x₀ hx₀ y hy)
    x₀ (Set.mem_singleton x₀) (fun _ hy => hy)
    (subsetToAmbient V) (fun _ h => h) (rightBasepoint_toAmbient V x₀ hx₀)

theorem fundamentalGroup_isPushout {X : Type u} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    [PathConnectedSpace U] [PathConnectedSpace V] [PathConnectedSpace (↑(U ∩ V))] :
    basedGroupSquareIsPushoutStatement U V x₀ hx₀ := by
  let AW := selectedIn ({x₀} : Set X) (U ∩ V)
  let AU := selectedIn ({x₀} : Set X) U
  let AV := selectedIn ({x₀} : Set X) V
  let AX : Set X := {x₀}
  let w₀ := overlapBasepoint U V x₀ hx₀
  let u₀ := leftBasepoint U x₀ hx₀.1
  let v₀ := rightBasepoint V x₀ hx₀.2
  have hw₀ : w₀ ∈ AW := selectedIn_singleton_mem (U ∩ V) x₀ hx₀
  have hu₀ : u₀ ∈ AU := selectedIn_singleton_mem U x₀ hx₀.1
  have hv₀ : v₀ ∈ AV := selectedIn_singleton_mem V x₀ hx₀.2
  have hx₀A : x₀ ∈ AX := Set.mem_singleton x₀
  have hWuniq : ∀ y ∈ AW, y = w₀ := fun y hy =>
    eq_basepoint_of_mem_selectedIn_singleton (U ∩ V) x₀ hx₀ y hy
  have hUuniq : ∀ y ∈ AU, y = u₀ := fun y hy =>
    eq_basepoint_of_mem_selectedIn_singleton U x₀ hx₀.1 y hy
  have hVuniq : ∀ y ∈ AV, y = v₀ := fun y hy =>
    eq_basepoint_of_mem_selectedIn_singleton V x₀ hx₀.2 y hy
  have hXuniq : ∀ y ∈ AX, y = x₀ := fun _ hy => hy
  let DW := pointedDeloopingFunctor AW w₀ hw₀ hWuniq
  let DU := pointedDeloopingFunctor AU u₀ hu₀ hUuniq
  let DV := pointedDeloopingFunctor AV v₀ hv₀ hVuniq
  let DX := pointedDeloopingFunctor AX x₀ hx₀A hXuniq
  let EU := pointedDeloopingInverse AU u₀ hu₀
  let EV := pointedDeloopingInverse AV v₀ hv₀
  let EX := pointedDeloopingInverse AX x₀ hx₀A
  let mWU := (FundamentalGroup.mapOfEq (interToLeft U V)
    (interToLeft_overlapBasepoint U V x₀ hx₀)).toFunctor
  let mWV := (FundamentalGroup.mapOfEq (interToRight U V)
    (interToRight_overlapBasepoint U V x₀ hx₀)).toFunctor
  let mUX := (FundamentalGroup.mapOfEq (subsetToAmbient U)
    (leftBasepoint_toAmbient U x₀ hx₀.1)).toFunctor
  let mVX := (FundamentalGroup.mapOfEq (subsetToAmbient V)
    (rightBasepoint_toAmbient V x₀ hx₀.2)).toFunctor
  have hselected := seifertVanKampenOn ({x₀} : Set X) U V hU hV hcover
    (selectedIn_singleton_isRepresentative U x₀ hx₀.1)
    (selectedIn_singleton_isRepresentative V x₀ hx₀.2)
    (selectedIn_singleton_isRepresentative (U ∩ V) x₀ hx₀)
  unfold basedGroupSquareIsPushoutStatement
  apply IsPushout.mk' (fundamentalGroup_coverSquare_commutes U V x₀ hx₀)
  · intro T φ φ' hφU hφV
    let _ : Groupoid (ULift.{u} (SingleObj T)) := uliftGroupoid (SingleObj T)
    let upT : SingleObj T ⥤ ULift.{u} (SingleObj T) := ULift.upFunctor
    let Pφ := DX ⋙ φ.hom.toFunctor ⋙ upT
    let Pφ' := DX ⋙ φ'.hom.toFunctor ⋙ upT
    have hUfun : mUX ⋙ φ.hom.toFunctor = mUX ⋙ φ'.hom.toFunctor := by
      simpa only [mUX, fundamentalGroupLeftToAmbient, GrpCat.hom_ofHom,
        GrpCat.hom_comp, MonoidHom.comp_toFunctor] using
        congrArg (fun k => k.hom.toFunctor) hφU
    have hVfun : mVX ⋙ φ.hom.toFunctor = mVX ⋙ φ'.hom.toFunctor := by
      simpa only [mVX, fundamentalGroupRightToAmbient, GrpCat.hom_ofHom,
        GrpCat.hom_comp, MonoidHom.comp_toFunctor] using
        congrArg (fun k => k.hom.toFunctor) hφV
    have hleft :
        selectedLeftToAmbient ({x₀} : Set X) U ⋙ Pφ =
          selectedLeftToAmbient ({x₀} : Set X) U ⋙ Pφ' := by
      calc
        selectedLeftToAmbient ({x₀} : Set X) U ⋙ Pφ =
            (selectedLeftToAmbient ({x₀} : Set X) U ⋙ DX) ⋙
              φ.hom.toFunctor ⋙ upT := rfl
        _ = (DU ⋙ mUX) ⋙ φ.hom.toFunctor ⋙ upT := by
          rw [selectedLeftToAmbient_comp_pointedDelooping U x₀ hx₀.1]
        _ = DU ⋙ (mUX ⋙ φ.hom.toFunctor) ⋙ upT := rfl
        _ = DU ⋙ (mUX ⋙ φ'.hom.toFunctor) ⋙ upT := by rw [hUfun]
        _ = (DU ⋙ mUX) ⋙ φ'.hom.toFunctor ⋙ upT := rfl
        _ = (selectedLeftToAmbient ({x₀} : Set X) U ⋙ DX) ⋙
              φ'.hom.toFunctor ⋙ upT := by
          rw [selectedLeftToAmbient_comp_pointedDelooping U x₀ hx₀.1]
        _ = selectedLeftToAmbient ({x₀} : Set X) U ⋙ Pφ' := rfl
    have hright :
        selectedRightToAmbient ({x₀} : Set X) V ⋙ Pφ =
          selectedRightToAmbient ({x₀} : Set X) V ⋙ Pφ' := by
      calc
        selectedRightToAmbient ({x₀} : Set X) V ⋙ Pφ =
            (selectedRightToAmbient ({x₀} : Set X) V ⋙ DX) ⋙
              φ.hom.toFunctor ⋙ upT := rfl
        _ = (DV ⋙ mVX) ⋙ φ.hom.toFunctor ⋙ upT := by
          rw [selectedRightToAmbient_comp_pointedDelooping V x₀ hx₀.2]
        _ = DV ⋙ (mVX ⋙ φ.hom.toFunctor) ⋙ upT := rfl
        _ = DV ⋙ (mVX ⋙ φ'.hom.toFunctor) ⋙ upT := by rw [hVfun]
        _ = (DV ⋙ mVX) ⋙ φ'.hom.toFunctor ⋙ upT := rfl
        _ = (selectedRightToAmbient ({x₀} : Set X) V ⋙ DX) ⋙
              φ'.hom.toFunctor ⋙ upT := by
          rw [selectedRightToAmbient_comp_pointedDelooping V x₀ hx₀.2]
        _ = selectedRightToAmbient ({x₀} : Set X) V ⋙ Pφ' := rfl
    have hP : Pφ = Pφ' := hselected.hom_ext
      (W := Grpd.of (ULift.{u} (SingleObj T))) hleft hright
    have hup : φ.hom.toFunctor ⋙ upT = φ'.hom.toFunctor ⋙ upT := by
      calc
        φ.hom.toFunctor ⋙ upT = (𝟭 _) ⋙ φ.hom.toFunctor ⋙ upT := rfl
        _ = (EX ⋙ DX) ⋙ φ.hom.toFunctor ⋙ upT := by
          rw [pointedDelooping_inv_hom_id AX x₀ hx₀A hXuniq]
        _ = EX ⋙ Pφ := rfl
        _ = EX ⋙ Pφ' := by rw [hP]
        _ = (EX ⋙ DX) ⋙ φ'.hom.toFunctor ⋙ upT := rfl
        _ = (𝟭 _) ⋙ φ'.hom.toFunctor ⋙ upT := by
          rw [pointedDelooping_inv_hom_id AX x₀ hx₀A hXuniq]
        _ = φ'.hom.toFunctor ⋙ upT := rfl
    have hdown := congrArg (fun F => F ⋙ ULift.downFunctor) hup
    have hsingle : φ.hom.toFunctor = φ'.hom.toFunctor := by
      change φ.hom.toFunctor = φ'.hom.toFunctor at hdown
      exact hdown
    apply GrpCat.hom_ext
    exact (SingleObj.mapHom _ _).injective hsingle
  · intro T a b hab
    let _ : Groupoid (ULift.{u} (SingleObj T)) := uliftGroupoid (SingleObj T)
    let upT : SingleObj T ⥤ ULift.{u} (SingleObj T) := ULift.upFunctor
    let FU := DU ⋙ a.hom.toFunctor ⋙ upT
    let FV := DV ⋙ b.hom.toFunctor ⋙ upT
    have habfun : mWU ⋙ a.hom.toFunctor = mWV ⋙ b.hom.toFunctor := by
      simpa only [mWU, mWV, fundamentalGroupInterToLeft,
        fundamentalGroupInterToRight, GrpCat.hom_ofHom,
        GrpCat.hom_comp, MonoidHom.comp_toFunctor] using
        congrArg (fun k => k.hom.toFunctor) hab
    have hcompat :
        selectedInterToLeft ({x₀} : Set X) U V ⋙ FU =
          selectedInterToRight ({x₀} : Set X) U V ⋙ FV := by
      calc
        selectedInterToLeft ({x₀} : Set X) U V ⋙ FU =
            (selectedInterToLeft ({x₀} : Set X) U V ⋙ DU) ⋙
              a.hom.toFunctor ⋙ upT := rfl
        _ = (DW ⋙ mWU) ⋙ a.hom.toFunctor ⋙ upT := by
          rw [selectedInterToLeft_comp_pointedDelooping U V x₀ hx₀]
        _ = DW ⋙ (mWU ⋙ a.hom.toFunctor) ⋙ upT := rfl
        _ = DW ⋙ (mWV ⋙ b.hom.toFunctor) ⋙ upT := by rw [habfun]
        _ = (DW ⋙ mWV) ⋙ b.hom.toFunctor ⋙ upT := rfl
        _ = (selectedInterToRight ({x₀} : Set X) U V ⋙ DV) ⋙
              b.hom.toFunctor ⋙ upT := by
          rw [selectedInterToRight_comp_pointedDelooping U V x₀ hx₀]
        _ = selectedInterToRight ({x₀} : Set X) U V ⋙ FV := rfl
    obtain ⟨L, hUL, hVL⟩ := hselected.exists_desc
      (W := Grpd.of (ULift.{u} (SingleObj T))) FU FV hcompat
    change selectedLeftToAmbient ({x₀} : Set X) U ⋙ L = FU at hUL
    change selectedRightToAmbient ({x₀} : Set X) V ⋙ L = FV at hVL
    let L₀ := EX ⋙ L ⋙ ULift.downFunctor
    let lhom := (SingleObj.mapHom _ _).symm L₀
    let l : GrpCat.of (FundamentalGroup X x₀) ⟶ T := GrpCat.ofHom lhom
    have hupdown : upT ⋙ ULift.downFunctor = 𝟭 (SingleObj T) := rfl
    have hUfactorFun : mUX ⋙ L₀ = a.hom.toFunctor := by
      calc
        mUX ⋙ L₀ = (mUX ⋙ EX) ⋙ L ⋙ ULift.downFunctor := rfl
        _ = (EU ⋙ selectedLeftToAmbient ({x₀} : Set X) U) ⋙ L ⋙
              ULift.downFunctor := by
          rw [fundamentalGroupLeftToAmbient_comp_pointedDeloopingInverse U x₀ hx₀.1]
        _ = EU ⋙ (selectedLeftToAmbient ({x₀} : Set X) U ⋙ L) ⋙
              ULift.downFunctor := rfl
        _ = EU ⋙ FU ⋙ ULift.downFunctor :=
          congrArg (fun F => EU ⋙ F ⋙ ULift.downFunctor) hUL
        _ = (EU ⋙ DU) ⋙ a.hom.toFunctor ⋙ (upT ⋙ ULift.downFunctor) := rfl
        _ = (𝟭 _) ⋙ a.hom.toFunctor ⋙ 𝟭 _ := by
          rw [pointedDelooping_inv_hom_id AU u₀ hu₀ hUuniq, hupdown]
        _ = a.hom.toFunctor := rfl
    have hVfactorFun : mVX ⋙ L₀ = b.hom.toFunctor := by
      calc
        mVX ⋙ L₀ = (mVX ⋙ EX) ⋙ L ⋙ ULift.downFunctor := rfl
        _ = (EV ⋙ selectedRightToAmbient ({x₀} : Set X) V) ⋙ L ⋙
              ULift.downFunctor := by
          rw [fundamentalGroupRightToAmbient_comp_pointedDeloopingInverse V x₀ hx₀.2]
        _ = EV ⋙ (selectedRightToAmbient ({x₀} : Set X) V ⋙ L) ⋙
              ULift.downFunctor := rfl
        _ = EV ⋙ FV ⋙ ULift.downFunctor :=
          congrArg (fun F => EV ⋙ F ⋙ ULift.downFunctor) hVL
        _ = (EV ⋙ DV) ⋙ b.hom.toFunctor ⋙ (upT ⋙ ULift.downFunctor) := rfl
        _ = (𝟭 _) ⋙ b.hom.toFunctor ⋙ 𝟭 _ := by
          rw [pointedDelooping_inv_hom_id AV v₀ hv₀ hVuniq, hupdown]
        _ = b.hom.toFunctor := rfl
    refine ⟨l, ?_, ?_⟩
    · apply GrpCat.hom_ext
      apply (SingleObj.mapHom _ _).injective
      simpa only [mUX, fundamentalGroupLeftToAmbient, l, lhom,
        GrpCat.hom_comp, GrpCat.hom_ofHom,
        MonoidHom.comp_toFunctor, Equiv.apply_symm_apply] using hUfactorFun
    · apply GrpCat.hom_ext
      apply (SingleObj.mapHom _ _).injective
      simpa only [mVX, fundamentalGroupRightToAmbient, l, lhom,
        GrpCat.hom_comp, GrpCat.hom_ofHom,
        MonoidHom.comp_toFunctor, Equiv.apply_symm_apply] using hVfactorFun

end DifferentialGeometry.Topology.VanKampen
end
-- ====== end DifferentialGeometry/Topology/VanKampen/Based.lean ======

-- ====== begin DifferentialGeometry/Topology/Algebra/Group/AmalgamatedProduct.lean ======
section


set_option autoImplicit false

universe u v w

namespace DifferentialGeometry.Algebra.Group

theorem pushoutI_existsUnique_lift {ι : Type u} [Nonempty ι]
    (G : ι → Type v) (H : Type w) [∀ i, Group (G i)] [Group H]
    (φ : ∀ i, H →* G i) {K : Type*} [Group K]
    (f : ∀ i, G i →* K) (k : H →* K) (hf : ∀ i, (f i).comp (φ i) = k) :
    ∃! F : Monoid.PushoutI φ →* K,
      ∀ i, F.comp (Monoid.PushoutI.of i) = f i := by
  refine ⟨Monoid.PushoutI.lift f k hf, ?_, ?_⟩
  · intro i
    ext g
    simp
  · intro F hF
    apply Monoid.PushoutI.hom_ext_nonempty
    intro i
    rw [hF i]
    ext g
    simp

theorem pushoutI_subsingleton_of_factors {ι : Type u} [Nonempty ι]
    (G : ι → Type v) (H : Type w) [∀ i, Group (G i)] [Group H]
    (φ : ∀ i, H →* G i) [∀ i, Subsingleton (G i)] :
    Subsingleton (Monoid.PushoutI φ) := by
  constructor
  intro x y
  suffices htrivial : ∀ z : Monoid.PushoutI φ, z = 1 by
    exact (htrivial x).trans (htrivial y).symm
  intro z
  induction z using Monoid.PushoutI.induction_on with
  | of i g =>
      rw [Subsingleton.elim g 1, map_one]
  | base h =>
      let i : ι := Classical.choice inferInstance
      rw [← Monoid.PushoutI.of_apply_eq_base φ i h]
      rw [Subsingleton.elim (φ i h) 1, map_one]
  | mul a b ha hb =>
      rw [ha, hb, mul_one]

namespace PushoutIdentities

abbrev factor : Bool → Type
  | false => PUnit
  | true => Multiplicative ℤ

instance factorGroup (i : Bool) : Group (factor i) := by
  cases i <;> simp only [factor] <;> infer_instance

def diagram : ∀ i : Bool, Multiplicative ℤ →* factor i
  | false => 1
  | true => MonoidHom.id _

theorem of_true_eq_one (h : Multiplicative ℤ) :
    Monoid.PushoutI.of true h = (1 : Monoid.PushoutI diagram) := by
  calc
    Monoid.PushoutI.of true h = Monoid.PushoutI.base diagram h := by
      simpa [diagram] using Monoid.PushoutI.of_apply_eq_base diagram true h
    _ = Monoid.PushoutI.of false (1 : PUnit) := by
      simpa [diagram] using (Monoid.PushoutI.of_apply_eq_base diagram false h).symm
    _ = 1 := map_one _

theorem of_true_not_injective :
    ¬ Function.Injective
      (Monoid.PushoutI.of (φ := diagram) true :
        Multiplicative ℤ →* Monoid.PushoutI diagram) := by
  intro hinj
  have hEq : Multiplicative.ofAdd (1 : ℤ) = 1 := hinj <| by
    rw [of_true_eq_one]
    exact (map_one _).symm
  have hEq' := congrArg Multiplicative.toAdd hEq
  change (1 : ℤ) = 0 at hEq'
  exact one_ne_zero hEq'

end PushoutIdentities

end DifferentialGeometry.Algebra.Group
end
-- ====== end DifferentialGeometry/Topology/Algebra/Group/AmalgamatedProduct.lean ======

-- ====== begin DifferentialGeometry/Topology/VanKampen/AmalgamatedProduct.lean ======
section


set_option autoImplicit false

open CategoryTheory Set

universe u

namespace DifferentialGeometry.Topology.VanKampen

abbrev fundamentalGroupFactor {X : Type u} [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) : Bool → Type u
  | false => FundamentalGroup U (leftBasepoint U x₀ hx₀.1)
  | true => FundamentalGroup V (rightBasepoint V x₀ hx₀.2)

noncomputable instance fundamentalGroupFactorGroup {X : Type u} [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) (i : Bool) :
    Group (fundamentalGroupFactor U V x₀ hx₀ i) := by
  cases i <;> simp only [fundamentalGroupFactor] <;> infer_instance

noncomputable def fundamentalGroupAmalgamation {X : Type u} [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) :
    ∀ i, FundamentalGroup (↑(U ∩ V)) (overlapBasepoint U V x₀ hx₀) →*
      fundamentalGroupFactor U V x₀ hx₀ i
  | false => (fundamentalGroupInterToLeft U V x₀ hx₀).hom
  | true => (fundamentalGroupInterToRight U V x₀ hx₀).hom

abbrev fundamentalGroupAmalgamatedProduct {X : Type u} [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) :=
  Monoid.PushoutI (fundamentalGroupAmalgamation U V x₀ hx₀)

noncomputable def fundamentalGroupAmalgamatedProductLeft {X : Type u} [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) :
    GrpCat.of (FundamentalGroup U (leftBasepoint U x₀ hx₀.1)) ⟶
      GrpCat.of (fundamentalGroupAmalgamatedProduct U V x₀ hx₀) :=
  GrpCat.ofHom (Monoid.PushoutI.of
    (φ := fundamentalGroupAmalgamation U V x₀ hx₀) false)

noncomputable def fundamentalGroupAmalgamatedProductRight {X : Type u} [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) :
    GrpCat.of (FundamentalGroup V (rightBasepoint V x₀ hx₀.2)) ⟶
      GrpCat.of (fundamentalGroupAmalgamatedProduct U V x₀ hx₀) :=
  GrpCat.ofHom (Monoid.PushoutI.of
    (φ := fundamentalGroupAmalgamation U V x₀ hx₀) true)

theorem fundamentalGroupAmalgamatedProduct_coverSquare_commutes
    {X : Type u} [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) :
    fundamentalGroupInterToLeft U V x₀ hx₀ ≫
        fundamentalGroupAmalgamatedProductLeft U V x₀ hx₀ =
      fundamentalGroupInterToRight U V x₀ hx₀ ≫
        fundamentalGroupAmalgamatedProductRight U V x₀ hx₀ := by
  apply GrpCat.ext
  intro w
  change Monoid.PushoutI.of false (fundamentalGroupAmalgamation U V x₀ hx₀ false w) =
    Monoid.PushoutI.of true (fundamentalGroupAmalgamation U V x₀ hx₀ true w)
  rw [Monoid.PushoutI.of_apply_eq_base, Monoid.PushoutI.of_apply_eq_base]

noncomputable def fundamentalGroupFactorToAmbient {X : Type u} [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) :
    ∀ i, fundamentalGroupFactor U V x₀ hx₀ i →* FundamentalGroup X x₀
  | false => (fundamentalGroupLeftToAmbient U x₀ hx₀.1).hom
  | true => (fundamentalGroupRightToAmbient V x₀ hx₀.2).hom

theorem fundamentalGroupFactorToAmbient_compatible {X : Type u} [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    (i : Bool) :
    (fundamentalGroupFactorToAmbient U V x₀ hx₀ i).comp
        (fundamentalGroupAmalgamation U V x₀ hx₀ i) =
      (fundamentalGroupLeftToAmbient U x₀ hx₀.1).hom.comp
        (fundamentalGroupInterToLeft U V x₀ hx₀).hom := by
  cases i with
  | false => rfl
  | true =>
      have h := congrArg GrpCat.Hom.hom
        (fundamentalGroup_coverSquare_commutes U V x₀ hx₀)
      simpa only [fundamentalGroupFactorToAmbient, fundamentalGroupAmalgamation,
        GrpCat.hom_comp] using h.symm

noncomputable def amalgamatedProductToFundamentalGroup {X : Type u} [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) :
    GrpCat.of (fundamentalGroupAmalgamatedProduct U V x₀ hx₀) ⟶
      GrpCat.of (FundamentalGroup X x₀) :=
  GrpCat.ofHom <| Monoid.PushoutI.lift
    (fundamentalGroupFactorToAmbient U V x₀ hx₀)
    ((fundamentalGroupLeftToAmbient U x₀ hx₀.1).hom.comp
      (fundamentalGroupInterToLeft U V x₀ hx₀).hom)
    (fundamentalGroupFactorToAmbient_compatible U V x₀ hx₀)

theorem fundamentalGroupAmalgamatedProductLeft_toFundamentalGroup
    {X : Type u} [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) :
    fundamentalGroupAmalgamatedProductLeft U V x₀ hx₀ ≫
        amalgamatedProductToFundamentalGroup U V x₀ hx₀ =
      fundamentalGroupLeftToAmbient U x₀ hx₀.1 := by
  apply GrpCat.ext
  intro g
  change (Monoid.PushoutI.lift
      (fundamentalGroupFactorToAmbient U V x₀ hx₀)
      ((fundamentalGroupLeftToAmbient U x₀ hx₀.1).hom.comp
        (fundamentalGroupInterToLeft U V x₀ hx₀).hom)
      (fundamentalGroupFactorToAmbient_compatible U V x₀ hx₀))
      (Monoid.PushoutI.of
        (φ := fundamentalGroupAmalgamation U V x₀ hx₀) false g) =
    (fundamentalGroupLeftToAmbient U x₀ hx₀.1).hom g
  rw [Monoid.PushoutI.lift_of]
  rfl

theorem fundamentalGroupAmalgamatedProductRight_toFundamentalGroup
    {X : Type u} [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) :
    fundamentalGroupAmalgamatedProductRight U V x₀ hx₀ ≫
        amalgamatedProductToFundamentalGroup U V x₀ hx₀ =
      fundamentalGroupRightToAmbient V x₀ hx₀.2 := by
  apply GrpCat.ext
  intro g
  change (Monoid.PushoutI.lift
      (fundamentalGroupFactorToAmbient U V x₀ hx₀)
      ((fundamentalGroupLeftToAmbient U x₀ hx₀.1).hom.comp
        (fundamentalGroupInterToLeft U V x₀ hx₀).hom)
      (fundamentalGroupFactorToAmbient_compatible U V x₀ hx₀))
      (Monoid.PushoutI.of
        (φ := fundamentalGroupAmalgamation U V x₀ hx₀) true g) =
    (fundamentalGroupRightToAmbient V x₀ hx₀.2).hom g
  rw [Monoid.PushoutI.lift_of]
  rfl

noncomputable def fundamentalGroupToAmalgamatedProduct
    {X : Type u} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    [PathConnectedSpace U] [PathConnectedSpace V] [PathConnectedSpace (↑(U ∩ V))] :
    GrpCat.of (FundamentalGroup X x₀) ⟶
      GrpCat.of (fundamentalGroupAmalgamatedProduct U V x₀ hx₀) :=
  (fundamentalGroup_isPushout U V hU hV hcover x₀ hx₀).desc
    (fundamentalGroupAmalgamatedProductLeft U V x₀ hx₀)
    (fundamentalGroupAmalgamatedProductRight U V x₀ hx₀)
    (fundamentalGroupAmalgamatedProduct_coverSquare_commutes U V x₀ hx₀)

theorem fundamentalGroupLeftToAmbient_toAmalgamatedProduct
    {X : Type u} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    [PathConnectedSpace U] [PathConnectedSpace V] [PathConnectedSpace (↑(U ∩ V))] :
    fundamentalGroupLeftToAmbient U x₀ hx₀.1 ≫
        fundamentalGroupToAmalgamatedProduct U V hU hV hcover x₀ hx₀ =
      fundamentalGroupAmalgamatedProductLeft U V x₀ hx₀ := by
  apply (fundamentalGroup_isPushout U V hU hV hcover x₀ hx₀).inl_desc

theorem fundamentalGroupRightToAmbient_toAmalgamatedProduct
    {X : Type u} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    [PathConnectedSpace U] [PathConnectedSpace V] [PathConnectedSpace (↑(U ∩ V))] :
    fundamentalGroupRightToAmbient V x₀ hx₀.2 ≫
        fundamentalGroupToAmalgamatedProduct U V hU hV hcover x₀ hx₀ =
      fundamentalGroupAmalgamatedProductRight U V x₀ hx₀ := by
  apply (fundamentalGroup_isPushout U V hU hV hcover x₀ hx₀).inr_desc

theorem canonicalMaps_forward_inverse
    {X : Type u} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    [PathConnectedSpace U] [PathConnectedSpace V] [PathConnectedSpace (↑(U ∩ V))] :
    fundamentalGroupToAmalgamatedProduct U V hU hV hcover x₀ hx₀ ≫
        amalgamatedProductToFundamentalGroup U V x₀ hx₀ =
      𝟙 (GrpCat.of (FundamentalGroup X x₀)) := by
  apply (fundamentalGroup_isPushout U V hU hV hcover x₀ hx₀).hom_ext
  · rw [← Category.assoc, fundamentalGroupLeftToAmbient_toAmalgamatedProduct,
      fundamentalGroupAmalgamatedProductLeft_toFundamentalGroup, Category.comp_id]
  · rw [← Category.assoc, fundamentalGroupRightToAmbient_toAmalgamatedProduct,
      fundamentalGroupAmalgamatedProductRight_toFundamentalGroup, Category.comp_id]

theorem canonicalMaps_inverse_forward
    {X : Type u} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    [PathConnectedSpace U] [PathConnectedSpace V] [PathConnectedSpace (↑(U ∩ V))] :
    amalgamatedProductToFundamentalGroup U V x₀ hx₀ ≫
        fundamentalGroupToAmalgamatedProduct U V hU hV hcover x₀ hx₀ =
      𝟙 (GrpCat.of (fundamentalGroupAmalgamatedProduct U V x₀ hx₀)) := by
  apply GrpCat.hom_ext
  apply Monoid.PushoutI.hom_ext_nonempty
  intro i
  cases i with
  | false =>
      have hleft : fundamentalGroupAmalgamatedProductLeft U V x₀ hx₀ ≫
            (amalgamatedProductToFundamentalGroup U V x₀ hx₀ ≫
              fundamentalGroupToAmalgamatedProduct U V hU hV hcover x₀ hx₀) =
          fundamentalGroupAmalgamatedProductLeft U V x₀ hx₀ ≫ 𝟙 _ := by
        rw [← Category.assoc, fundamentalGroupAmalgamatedProductLeft_toFundamentalGroup,
          fundamentalGroupLeftToAmbient_toAmalgamatedProduct, Category.comp_id]
      simpa only [fundamentalGroupAmalgamatedProductLeft, GrpCat.hom_comp,
        GrpCat.hom_id, GrpCat.hom_ofHom] using congrArg GrpCat.Hom.hom hleft
  | true =>
      have hright : fundamentalGroupAmalgamatedProductRight U V x₀ hx₀ ≫
            (amalgamatedProductToFundamentalGroup U V x₀ hx₀ ≫
              fundamentalGroupToAmalgamatedProduct U V hU hV hcover x₀ hx₀) =
          fundamentalGroupAmalgamatedProductRight U V x₀ hx₀ ≫ 𝟙 _ := by
        rw [← Category.assoc, fundamentalGroupAmalgamatedProductRight_toFundamentalGroup,
          fundamentalGroupRightToAmbient_toAmalgamatedProduct, Category.comp_id]
      simpa only [fundamentalGroupAmalgamatedProductRight, GrpCat.hom_comp,
        GrpCat.hom_id, GrpCat.hom_ofHom] using congrArg GrpCat.Hom.hom hright

noncomputable def fundamentalGroupEquivAmalgamatedProduct
    {X : Type u} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    [PathConnectedSpace U] [PathConnectedSpace V] [PathConnectedSpace (↑(U ∩ V))] :
    fundamentalGroupAmalgamatedProduct U V x₀ hx₀ ≃* FundamentalGroup X x₀ :=
  MonoidHom.toMulEquiv
    (amalgamatedProductToFundamentalGroup U V x₀ hx₀).hom
    (fundamentalGroupToAmalgamatedProduct U V hU hV hcover x₀ hx₀).hom
    (congrArg GrpCat.Hom.hom <|
      canonicalMaps_inverse_forward U V hU hV hcover x₀ hx₀)
    (congrArg GrpCat.Hom.hom <|
      canonicalMaps_forward_inverse U V hU hV hcover x₀ hx₀)

theorem fundamentalGroupEquivAmalgamatedProduct_comp_left
    {X : Type u} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    [PathConnectedSpace U] [PathConnectedSpace V] [PathConnectedSpace (↑(U ∩ V))] :
    (fundamentalGroupEquivAmalgamatedProduct U V hU hV hcover x₀ hx₀).toMonoidHom.comp
        (fundamentalGroupAmalgamatedProductLeft U V x₀ hx₀).hom =
      (fundamentalGroupLeftToAmbient U x₀ hx₀.1).hom := by
  exact congrArg GrpCat.Hom.hom
    (fundamentalGroupAmalgamatedProductLeft_toFundamentalGroup U V x₀ hx₀)

theorem fundamentalGroupEquivAmalgamatedProduct_comp_right
    {X : Type u} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x₀ : X) (hx₀ : x₀ ∈ U ∩ V)
    [PathConnectedSpace U] [PathConnectedSpace V] [PathConnectedSpace (↑(U ∩ V))] :
    (fundamentalGroupEquivAmalgamatedProduct U V hU hV hcover x₀ hx₀).toMonoidHom.comp
        (fundamentalGroupAmalgamatedProductRight U V x₀ hx₀).hom =
      (fundamentalGroupRightToAmbient V x₀ hx₀.2).hom := by
  exact congrArg GrpCat.Hom.hom
    (fundamentalGroupAmalgamatedProductRight_toFundamentalGroup U V x₀ hx₀)

end DifferentialGeometry.Topology.VanKampen
end
-- ====== end DifferentialGeometry/Topology/VanKampen/AmalgamatedProduct.lean ======
