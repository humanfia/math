-- Adapted from: here:o028
-- Packaged from the o028 HS304SheafWitt development; original parent-source credit follows.
-- The duality, form, functor-composition and self-dual triangle definitions are adapted
-- from session x0111, commit c55e966, Submission/Lib/HS304CategoricalForms/
-- {Duality,DualityFunctor,TriangularForms}.lean, in this same LOT tree.
-- The simultaneous free-abelian presentation below is written here.
import Mathlib
import Mathlib.CategoryTheory.Triangulated.Opposite.Triangulated
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Preadditive.Biproducts

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Lib.HS304SheafWitt

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite

universe v u

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasShift C ℤ]

/-- An additive contravariant involution, with specified shift signs. -/
structure Duality where
  functor : Cᵒᵖ ⥤ C
  bidual : 𝟭 C ≅ functor.rightOp ⋙ functor
  coherence : ∀ X : C,
    (bidual.app (functor.obj (op X))).hom ≫
      functor.map (bidual.app X).hom.op = 𝟙 _
  additive : functor.Additive
  commShift : functor.CommShift ℤ

variable {C}

namespace Duality

variable (D : Duality C)

abbrev obj (X : C) : C := D.functor.obj (op X)
abbrev eta (X : C) : X ≅ D.obj (D.obj X) := D.bidual.app X
abbrev map {X Y : C} (f : X ⟶ Y) : D.obj Y ⟶ D.obj X := D.functor.map f.op

@[simp] theorem map_id (X : C) : D.map (𝟙 X) = 𝟙 (D.obj X) := by
  simp [map]

@[reassoc (attr := simp)] theorem map_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    D.map (f ≫ g) = D.map g ≫ D.map f := by
  simp [map]

/-- Apply the opposite-triangle duality, with its specified shift comparison. -/
noncomputable def dualTriangle (T : Triangle C) : Triangle C :=
  letI := D.commShift
  D.functor.mapTriangle.obj ((triangleOpEquivalence C).functor.obj (op T))

/-- A nonsingular symmetric form, including its actual pairing isomorphism. -/
structure Form where
  obj : C
  pairing : obj ≅ D.obj obj
  symmetric : pairing.hom = (D.eta obj).hom ≫ D.map pairing.hom

namespace Form

variable {D} (A B E : D.Form)

/-- An actual isometry of symmetric forms. -/
structure Isometry where
  iso : A.obj ≅ B.obj
  preserves : iso.hom ≫ B.pairing.hom ≫ D.map iso.hom = A.pairing.hom

/-- A form is the orthogonal sum of two forms when this block pairing is carried
by an actual isomorphism to its pairing. -/
def IsOrthogonalSum [HasBinaryBiproducts C] : Prop :=
  ∃ f : E.obj ≅ A.obj ⊞ B.obj,
    f.hom ≫ ((biprod.fst ≫ A.pairing.hom ≫ D.map biprod.fst) +
      (biprod.snd ≫ B.pairing.hom ≫ D.map biprod.snd)) ≫ D.map f.hom = E.pairing.hom

/-- An actual isomorphism identifies one pairing with the negative of the other. -/
def IsOpposite : Prop :=
  ∃ f : A.obj ≅ B.obj,
    f.hom ≫ B.pairing.hom ≫ D.map f.hom = -A.pairing.hom

section Triangulated

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

abbrev lagrangianTriangle (L : C) (i : L ⟶ A.obj)
    (δ : D.obj L ⟶ L⟦(1 : ℤ)⟧) : Triangle C :=
  Triangle.mk i (A.pairing.hom ≫ D.map i) δ

/-- A distinguished lagrangian triangle, including its connecting square. -/
structure Lagrangian where
  obj : C
  inclusion : obj ⟶ A.obj
  connecting : D.obj obj ⟶ obj⟦(1 : ℤ)⟧
  distinguished : A.lagrangianTriangle obj inclusion connecting ∈ distTriang C
  selfdual : connecting ≫ (shiftFunctor C (1 : ℤ)).map (D.eta obj).hom =
    (D.dualTriangle (A.lagrangianTriangle obj inclusion connecting)).mor₃

/-- Neutrality is witnessed by a self-dual distinguished triangle. -/
def IsNeutral : Prop := Nonempty A.Lagrangian

end Triangulated
end Form

section Exact

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Exactness and the bidual connecting-square identity. -/
def IsExact : Prop :=
  (∀ T : Triangle C, T ∈ distTriang C → D.dualTriangle T ∈ distTriang C) ∧
  ∀ T : Triangle C,
    T.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map (D.eta T.obj₁).hom =
      (D.eta T.obj₃).hom ≫ (D.dualTriangle (D.dualTriangle T)).mor₃

end Exact
end Duality

section WittGroup

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasBinaryBiproducts C] (D : Duality C)

/-- The actual isometry, orthogonal sum, opposite and neutral generators of
triangular Witt relations. No relation mentions a chart or a character. -/
inductive WittRelation : FreeAbelianGroup D.Form → Prop
  | isometry (A B : D.Form) (f : A.Isometry B) :
      WittRelation (FreeAbelianGroup.of A - FreeAbelianGroup.of B)
  | orthogonal (A B E : D.Form) (h : A.IsOrthogonalSum B E) :
      WittRelation (FreeAbelianGroup.of E - FreeAbelianGroup.of A - FreeAbelianGroup.of B)
  | opposite (A B : D.Form) (h : A.IsOpposite B) :
      WittRelation (FreeAbelianGroup.of A + FreeAbelianGroup.of B)
  | neutral (A : D.Form) (h : A.IsNeutral) : WittRelation (FreeAbelianGroup.of A)

/-- The subgroup generated by the finite geometric Witt relations. -/
def wittRelations : AddSubgroup (FreeAbelianGroup D.Form) :=
  AddSubgroup.closure {x | WittRelation D x}

/-- The concrete quotient of symmetric forms by the actual Witt relations. -/
abbrev WittGroup := FreeAbelianGroup D.Form ⧸ wittRelations D

/-- The integral class of a nonsingular symmetric form. -/
def wittClass (A : D.Form) : WittGroup D :=
  QuotientAddGroup.mk' (wittRelations D) (FreeAbelianGroup.of A)

end WittGroup

section PushForms

variable {B : Type*} [Category* B] [Preadditive B] [HasShift B ℤ]

/-- A functor preserving duality and the actual biduality comparison. -/
structure DualityFunctor (D : Duality C) (E : Duality B) where
  functor : C ⥤ B
  comparison : D.functor ⋙ functor ≅ functor.op ⋙ E.functor
  coherent : ∀ X : C,
    functor.map (D.eta X).hom ≫ (comparison.app (op (D.obj X))).hom =
      (E.eta (functor.obj X)).hom ≫ E.map (comparison.app (op X)).hom

namespace DualityFunctor

variable {D : Duality C} {E : Duality B} (F : DualityFunctor D E)

abbrev compare (X : C) : F.functor.obj (D.obj X) ≅ E.obj (F.functor.obj X) :=
  F.comparison.app (op X)

theorem naturality {X Y : C} (f : X ⟶ Y) :
    F.functor.map (D.map f) ≫ (F.compare X).hom =
      (F.compare Y).hom ≫ E.map (F.functor.map f) :=
  F.comparison.hom.naturality f.op

/-- The pairing obtained by the specified proper-duality comparison. -/
def mapForm (A : D.Form) : E.Form where
  obj := F.functor.obj A.obj
  pairing := F.functor.mapIso A.pairing ≪≫ F.compare A.obj
  symmetric := by
    change F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom =
      (E.eta (F.functor.obj A.obj)).hom ≫
        E.map (F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom)
    calc
      _ = F.functor.map ((D.eta A.obj).hom ≫ D.map A.pairing.hom) ≫
          (F.compare A.obj).hom :=
        congrArg (fun z => F.functor.map z ≫ (F.compare A.obj).hom) A.symmetric
      _ = F.functor.map (D.eta A.obj).hom ≫ F.functor.map (D.map A.pairing.hom) ≫
          (F.compare A.obj).hom := by rw [F.functor.map_comp, Category.assoc]
      _ = F.functor.map (D.eta A.obj).hom ≫ (F.compare (D.obj A.obj)).hom ≫
          E.map (F.functor.map A.pairing.hom) := by rw [F.naturality A.pairing.hom]
      _ = (E.eta (F.functor.obj A.obj)).hom ≫ E.map (F.compare A.obj).hom ≫
          E.map (F.functor.map A.pairing.hom) := by
        simpa only [Category.assoc] using
          congrArg (fun z => z ≫ E.map (F.functor.map A.pairing.hom)) (F.coherent A.obj)
      _ = _ := by
        simp only [Duality.map, Functor.map_comp, op_comp]

/-- An identity comparison preserves the actual duality comparison. -/
structure IdentityComparison (F : DualityFunctor D D) where
  iso : F.functor ≅ 𝟭 C
  coherent : ∀ X : C,
    (iso.app (D.obj X)).hom ≫ D.map (iso.app X).hom = (F.compare X).hom

universe v₃ u₃
variable {C₃ : Type u₃} [Category.{v₃} C₃] [Preadditive C₃] [HasShift C₃ ℤ]
  {H : Duality C₃}

/-- Composition is coherent on the form pairings, not only on abstract group maps. -/
structure CompositionComparison (G : DualityFunctor E H) (K : DualityFunctor D H) where
  iso : F.functor ⋙ G.functor ≅ K.functor
  coherent : ∀ X : C,
    (iso.app (D.obj X)).hom ≫ (K.compare X).hom ≫ H.map (iso.app X).hom =
      G.functor.map (F.compare X).hom ≫ (G.compare (F.functor.obj X)).hom

/-- A comparison of two duality-preserving functors respects their pairings. -/
structure CompatibleIso (G : DualityFunctor D E) where
  iso : F.functor ≅ G.functor
  coherent : ∀ X : C,
    (iso.app (D.obj X)).hom ≫ (G.compare X).hom ≫ E.map (iso.app X).hom =
      (F.compare X).hom

theorem composition_naturality (G : DualityFunctor E H) {X Y : C} (f : X ⟶ Y) :
    G.functor.map (F.functor.map (D.map f)) ≫
        (G.functor.map (F.compare X).hom ≫ (G.compare (F.functor.obj X)).hom) =
      (G.functor.map (F.compare Y).hom ≫ (G.compare (F.functor.obj Y)).hom) ≫
        H.map (G.functor.map (F.functor.map f)) := by
  calc
    _ = G.functor.map (F.functor.map (D.map f) ≫ (F.compare X).hom) ≫
        (G.compare (F.functor.obj X)).hom := by rw [G.functor.map_comp, Category.assoc]
    _ = G.functor.map ((F.compare Y).hom ≫ E.map (F.functor.map f)) ≫
        (G.compare (F.functor.obj X)).hom := by rw [F.naturality f]
    _ = _ := by rw [G.functor.map_comp, Category.assoc, G.naturality]; simp only [Category.assoc]

/-- Composition uses the composite of the two duality comparisons. -/
def comp (G : DualityFunctor E H) : DualityFunctor D H where
  functor := F.functor ⋙ G.functor
  comparison := NatIso.ofComponents
    (fun X => G.functor.mapIso (F.compare X.unop) ≪≫ G.compare (F.functor.obj X.unop)) (by
      intro X Y f
      exact F.composition_naturality G f.unop)
  coherent := by
    intro X
    change G.functor.map (F.functor.map (D.eta X).hom) ≫
        (G.functor.map (F.compare (D.obj X)).hom ≫ (G.compare (F.functor.obj (D.obj X))).hom) =
      (H.eta (G.functor.obj (F.functor.obj X))).hom ≫
        H.map (G.functor.map (F.compare X).hom ≫ (G.compare (F.functor.obj X)).hom)
    calc
      _ = G.functor.map (F.functor.map (D.eta X).hom ≫ (F.compare (D.obj X)).hom) ≫
          (G.compare (F.functor.obj (D.obj X))).hom := by
        rw [G.functor.map_comp, Category.assoc]
      _ = G.functor.map ((E.eta (F.functor.obj X)).hom ≫ E.map (F.compare X).hom) ≫
          (G.compare (F.functor.obj (D.obj X))).hom := by rw [F.coherent X]
      _ = G.functor.map (E.eta (F.functor.obj X)).hom ≫
          (G.compare (E.obj (F.functor.obj X))).hom ≫ H.map (G.functor.map (F.compare X).hom) := by
        rw [G.functor.map_comp, Category.assoc, G.naturality (F.compare X).hom]
      _ = (H.eta (G.functor.obj (F.functor.obj X))).hom ≫
          H.map (G.compare (F.functor.obj X)).hom ≫ H.map (G.functor.map (F.compare X).hom) := by
        simpa only [Category.assoc] using congrArg
          (fun z => z ≫ H.map (G.functor.map (F.compare X).hom)) (G.coherent (F.functor.obj X))
      _ = _ := by rw [H.map_comp]

end DualityFunctor
section ExactFunctor

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]

/-- An exact duality-preserving functor with its shift compatibility. -/
structure ExactDualityFunctor (D : Duality C) (E : Duality B) extends DualityFunctor D E where
  additive : functor.Additive
  commShift : functor.CommShift ℤ
  distinguished : letI := commShift
    ∀ T : Triangle C, T ∈ distTriang C → functor.mapTriangle.obj T ∈ distTriang B
  comparisonShift : letI := D.commShift
    letI := E.commShift
    letI := commShift
    NatTrans.CommShift comparison.hom ℤ

end ExactFunctor

end PushForms
end Submission.Lib.HS304SheafWitt
