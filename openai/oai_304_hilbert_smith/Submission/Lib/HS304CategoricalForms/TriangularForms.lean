-- Adapted from: here:o004
import Submission.Lib.HS304CategoricalForms.ProjectorClasses
import Mathlib.CategoryTheory.Triangulated.Opposite.Triangulated
import Mathlib.CategoryTheory.Triangulated.Functor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-!
# Neutral relations from symmetric distinguished triangles

A lagrangian includes the compatibility of the connecting morphism with
the chosen duality and its shift comparison. The resulting quotient keeps
the integral projector identities. No localization theorem is assumed here.
-/

namespace Submission.Lib.HS304CategoricalForms

open scoped Submission.Lib.HS304CategoricalForms.Duality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite

universe v u

variable {C : Type u} [Category.{v} C] [HasShift C ℤ]

namespace Duality

variable (D : Duality C) [D.functor.CommShift ℤ]

/-- Apply the duality to the opposite triangle, using its chosen shift comparison. -/
noncomputable def dualTriangle (T : Triangle C) : Triangle C :=
  D.functor.mapTriangle.obj ((triangleOpEquivalence C).functor.obj (op T))

@[simp] theorem dualTriangle_obj₁ (T : Triangle C) : (D.dualTriangle T).obj₁ = D.obj T.obj₃ := rfl
@[simp] theorem dualTriangle_obj₂ (T : Triangle C) : (D.dualTriangle T).obj₂ = D.obj T.obj₂ := rfl
@[simp] theorem dualTriangle_obj₃ (T : Triangle C) : (D.dualTriangle T).obj₃ = D.obj T.obj₁ := rfl
@[simp] theorem dualTriangle_mor₁ (T : Triangle C) :
    (D.dualTriangle T).mor₁ = D.map T.mor₂ := rfl
@[simp] theorem dualTriangle_mor₂ (T : Triangle C) :
    (D.dualTriangle T).mor₂ = D.map T.mor₁ := rfl

section Triangulated

variable [HasZeroObject C] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Exactness of the duality and compatibility of natural biduality with
the connecting morphisms of triangles. The chosen shift comparison carries
the signs of a translated duality. -/
class Exact : Prop where
  triangulated : D.functor.IsTriangulated
  bidual : ∀ T : Triangle C,
    T.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map (D.eta T.obj₁).hom =
      (D.eta T.obj₃).hom ≫ (D.dualTriangle (D.dualTriangle T)).mor₃

scoped instance [hD : D.Exact] : D.functor.IsTriangulated := hD.triangulated

noncomputable def bidualTriangleIso [D.Exact] (T : Triangle C) :
    T ≅ D.dualTriangle (D.dualTriangle T) :=
  Triangle.isoMk _ _ (D.eta T.obj₁) (D.eta T.obj₂) (D.eta T.obj₃)
    (D.bidual_naturality T.mor₁) (D.bidual_naturality T.mor₂) (Exact.bidual T)

theorem dualTriangle_distinguished [D.functor.IsTriangulated] (T : Triangle C)
    (hT : T ∈ distTriang C) : D.dualTriangle T ∈ distTriang C :=
  D.functor.map_distinguished _ (Pretriangulated.op_distinguished T hT)

namespace Form

variable {D} (A : D.Form)

abbrev lagrangianTriangle (L : C) (i : L ⟶ A.obj) (δ : D.obj L ⟶ L⟦(1 : ℤ)⟧) : Triangle C :=
  Triangle.mk i (A.pairing.hom ≫ D.map i) δ

/-- A triangular lagrangian, including the last square of the self-duality diagram. -/
structure Lagrangian where
  obj : C
  inclusion : obj ⟶ A.obj
  connecting : D.obj obj ⟶ obj⟦(1 : ℤ)⟧
  distinguished : A.lagrangianTriangle obj inclusion connecting ∈ distTriang C
  selfdual : connecting ≫ (shiftFunctor C (1 : ℤ)).map (D.eta obj).hom =
    (D.dualTriangle (A.lagrangianTriangle obj inclusion connecting)).mor₃

abbrev Lagrangian.triangle (L : A.Lagrangian) : Triangle C :=
  A.lagrangianTriangle L.obj L.inclusion L.connecting

/-- The first two squares follow from symmetry and natural biduality; the
connecting square is part of the lagrangian data. -/
noncomputable def Lagrangian.selfdualIso (L : A.Lagrangian) :
    L.triangle ≅ D.dualTriangle L.triangle :=
  Triangle.isoMk _ _ (D.eta L.obj) A.pairing (Iso.refl _) (by
    change L.inclusion ≫ A.pairing.hom =
      (D.eta L.obj).hom ≫ D.map (A.pairing.hom ≫ D.map L.inclusion)
    rw [D.map_comp, ← Category.assoc, ← D.bidual_naturality L.inclusion,
      Category.assoc, ← A.symmetric]) (by simp) (by
    change L.connecting ≫ (shiftFunctor C (1 : ℤ)).map (D.eta L.obj).hom =
      (𝟙 (D.obj L.obj)) ≫
        (D.dualTriangle (A.lagrangianTriangle L.obj L.inclusion L.connecting)).mor₃
    exact L.selfdual.trans (Category.id_comp _).symm)

/-- A form is neutral when it admits a compatible distinguished lagrangian triangle. -/
def IsNeutral : Prop := Nonempty A.Lagrangian

/-- Transport a lagrangian along an isometry of its middle form. -/
noncomputable def Lagrangian.mapIsometry {B : D.Form} (L : A.Lagrangian)
    (f : A.Isometry B) : B.Lagrangian where
  obj := L.obj
  inclusion := L.inclusion ≫ f.iso.hom
  connecting := L.connecting
  distinguished := by
    let e : L.triangle ≅ B.lagrangianTriangle L.obj (L.inclusion ≫ f.iso.hom) L.connecting :=
      Triangle.isoMk _ _ (Iso.refl _) f.iso (Iso.refl _) (by simp) (by
        change (A.pairing.hom ≫ D.map L.inclusion) ≫ 𝟙 _ =
          f.iso.hom ≫ B.pairing.hom ≫ D.map (L.inclusion ≫ f.iso.hom)
        rw [D.map_comp, Category.comp_id]
        simpa only [Category.assoc] using
          congrArg (fun z => z ≫ D.map L.inclusion) f.preserves.symm) (by simp)
    exact Pretriangulated.isomorphic_distinguished _ L.distinguished _ e.symm
  selfdual := L.selfdual

theorem isNeutral_of_isometry {B : D.Form} (f : A.Isometry B) (hA : A.IsNeutral) :
    B.IsNeutral := by
  obtain ⟨L⟩ := hA
  exact ⟨L.mapIsometry A f⟩

end Form
end Triangulated
end Duality

variable [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasBinaryBiproducts C]
  (D : Duality C) [D.functor.Additive] [D.functor.CommShift ℤ]

/-- The subgroup generated by neutral form classes, with the connecting-square
condition retained in the generators. -/
def neutralRelations : AddSubgroup (FormGroup D) :=
  AddSubgroup.closure (formClass D '' {A : D.Form | A.IsNeutral})

-- Retain exactness in the public quotient API, including its elementary group lemmas.
set_option linter.unusedSectionVars false

variable [hDexact : D.Exact]
include hDexact

/-- The group of symmetric forms modulo distinguished lagrangian triangles. -/
abbrev WittGroup := FormGroup D ⧸ neutralRelations D

def formToWitt : FormGroup D →+ WittGroup D := QuotientAddGroup.mk' (neutralRelations D)

def wittClass (A : D.Form) : WittGroup D := formToWitt D (formClass D A)

theorem wittClass_neutral (A : D.Form) (hA : A.IsNeutral) : wittClass D A = 0 := by
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact AddSubgroup.subset_closure ⟨A, hA, rfl⟩

theorem wittClass_isometry {A B : D.Form} (f : A.Isometry B) :
    wittClass D A = wittClass D B := by
  exact congrArg (formToWitt D) (formClass_isometry D f)

theorem wittClass_orthogonal (A B : D.Form) :
    wittClass D (A.orthogonalSum B) = wittClass D A + wittClass D B := by
  simp only [wittClass, formClass_orthogonal, map_add]

theorem wittClass_negative (A : D.Form) : wittClass D A.neg = -wittClass D A := by
  simp only [wittClass, formClass_negative, map_neg]

/-- The universal property of imposing the actual neutral relations. -/
noncomputable def liftWittGroup {G : Type*} [AddCommGroup G] (f : FormGroup D →+ G)
    (h : ∀ A : D.Form, A.IsNeutral → f (formClass D A) = 0) : WittGroup D →+ G :=
  QuotientAddGroup.lift (neutralRelations D) f (by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨A, hA, rfl⟩
    exact h A hA)

@[simp] theorem liftWittGroup_wittClass {G : Type*} [AddCommGroup G]
    (f : FormGroup D →+ G) (h : ∀ A : D.Form, A.IsNeutral → f (formClass D A) = 0)
    (A : D.Form) : liftWittGroup D f h (wittClass D A) = f (formClass D A) := rfl

@[ext] theorem wittGroup_hom_ext {G : Type*} [AddCommGroup G]
    (f g : WittGroup D →+ G) (h : ∀ A : D.Form, f (wittClass D A) = g (wittClass D A)) :
    f = g := by
  have hf : f.comp (formToWitt D) = g.comp (formToWitt D) := formGroup_hom_ext D _ _ h
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (neutralRelations D) x
  exact DFunLike.congr_fun hf a

def wittProjectorClass (A : D.Form) (e : A.obj ⟶ A.obj) (he : e ≫ e = e)
    (hs : A.SelfAdjoint e) : WittGroup D := formToWitt D (projectorClass D A e he hs)

theorem wittProjectorClass_conjugate {A B : D.Form} (f : A.Isometry B)
    (e : A.obj ⟶ A.obj) (he : e ≫ e = e) (hs : A.SelfAdjoint e)
    (e' : B.obj ⟶ B.obj) (he' : e' ≫ e' = e') (hs' : B.SelfAdjoint e')
    (hcomm : e ≫ f.iso.hom = f.iso.hom ≫ e') :
    wittProjectorClass D A e he hs = wittProjectorClass D B e' he' hs' :=
  congrArg (formToWitt D) (projectorClass_conjugate D f e he hs e' he' hs' hcomm)

/-- The finite projector-class sum remains an integral identity in the
triangular quotient. -/
theorem sum_wittProjectorClass (A : D.Form) {ι : Type*} [Fintype ι]
    (e : ι → (A.obj ⟶ A.obj)) (he : ∀ i, e i ≫ e i = e i)
    (hs : ∀ i, A.SelfAdjoint (e i))
    (ho : Pairwise fun i j => e i ≫ e j = 0) (ht : ∑ i, e i = 𝟙 A.obj) :
    (∑ i, wittProjectorClass D A (e i) (he i) (hs i)) = 2 • wittClass D A := by
  simpa only [wittProjectorClass, map_sum, map_nsmul, wittClass] using
    congrArg (formToWitt D) (sum_projectorClass D A e he hs ho ht)

end Submission.Lib.HS304CategoricalForms
