-- Adapted from: here:o208
-- Session x0748, commit d72a096; form transport uses the accepted categorical library.
import Submission.Lib.HS304FiniteLineExtension.ConstantLinear
import Submission.Lib.HS304FiniteLineExtension.FiniteMembership
import Submission.Lib.HS304FiniteLineExtension.FiniteLine
import Submission.Lib.HS304FiniteCoefficientForms.ReflectForm

/-! Actual local finite constants, normalized by a symmetric real constant form. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.HS304FiniteLineExtension

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance localFiniteDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance localFiniteAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X
local instance localFiniteTriangulated {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated := L.triangulated
local instance localFiniteRetracts {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsStableUnderRetracts := L.retracts

/-- The literal finite coefficient constant-complex functor in the ambient category. -/
def ambientFiniteConstants (X : TopCat.{0}) : FGModuleCat.{0} ℝ ⥤ Ambient X :=
  forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ) ⋙ constantComplexFunctor X

local instance ambientFiniteConstants_additive (X : TopCat.{0}) :
    (ambientFiniteConstants X).Additive := by
  letI := constantComplexFunctor_additive X
  dsimp [ambientFiniteConstants]
  infer_instance

local instance ambientFiniteConstants_linear (X : TopCat.{0}) :
    (ambientFiniteConstants X).Linear ℝ := by
  letI := constantComplexFunctor_linear X
  dsimp [ambientFiniteConstants]
  infer_instance

variable {X : TestSpace} (L : LocalCategoryData X)

/-- The local thick class contains all finite constants once it contains the real line. -/
theorem finiteConstants_mem (h : L.objects (realConstantComplex X.top))
    (V : FGModuleCat.{0} ℝ) : L.objects ((ambientFiniteConstants X.top).obj V) := by
  exact finiteCoefficients_mem_of_line (ambientFiniteConstants X.top) L.objects h V

/-- Lift the actual finite constant complexes through the actual full local inclusion. -/
def localFiniteConstants (h : L.objects (realConstantComplex X.top)) :
    FGModuleCat.{0} ℝ ⥤ LocalCategory L :=
  L.objects.lift (ambientFiniteConstants X.top) (finiteConstants_mem L h)

local instance localFiniteConstants_additive (h : L.objects (realConstantComplex X.top)) :
    (localFiniteConstants L h).Additive := by dsimp [localFiniteConstants]; infer_instance

local instance localFiniteConstants_linear (h : L.objects (realConstantComplex X.top)) :
    (localFiniteConstants L h).Linear ℝ where
  map_smul f r := by
    apply ObjectProperty.hom_ext
    exact (ambientFiniteConstants X.top).map_smul r f

/-- All four finite-coefficient fields for one fixed local duality. -/
structure LocalFiniteConstantData (D : Duality (LocalCategory L)) where
  functor : FGModuleCat.{0} ℝ ⥤ LocalCategory L
  underlying : functor ⋙ localInclusion L ≅ ambientFiniteConstants X.top
  comparison : finiteVectorDual ⋙ functor ≅ functor.op ⋙ D.functor
  coherent : ∀ V : FGModuleCat.{0} ℝ,
    functor.map (finiteVectorBidual.app V).hom ≫
        (comparison.app (op (finiteVectorDual.obj (op V)))).hom =
      (D.eta (functor.obj V)).hom ≫ D.map (comparison.app (op V)).hom

/-- A symmetric form whose actual ambient object is the real constant complex
supplies the normalized finite-coefficient fields, preserving the given duality. -/
def localFiniteConstantDataOfLine (D : Duality (LocalCategory L))
    (hD : ∀ (A B : LocalCategory L) (r : ℝ) (f : A ⟶ B),
      D.map (r • f) = r • D.map f)
    (A : D.Form) (e : (localInclusion L).obj A.obj ≅ realConstantComplex X.top) :
    LocalFiniteConstantData L D := by
  have h : L.objects (realConstantComplex X.top) := L.objects.prop_of_iso e A.obj.property
  let F := localFiniteConstants L h
  let E : Submission.Lib.HS304CategoricalForms.Duality (LocalCategory L) :=
    { functor := D.functor
      bidual := D.bidual
      coherence := D.coherence }
  let A' : E.Form := { obj := A.obj, pairing := A.pairing, symmetric := A.symmetric }
  let q := Submission.Lib.HS304FiniteCoefficientForms.pullbackCoefficientForm A'
    (ObjectProperty.isoMk L.objects e.symm : F.obj realLine ≅ A.obj)
  letI : Linear ℝ (LocalCategory L)ᵒᵖ := oppositeLinear ℝ
  letI : E.functor.Additive := D.additive
  letI : E.functor.Linear ℝ :=
    { map_smul f r := by
        change D.map (r • f.unop) = r • D.map f.unop
        exact hD _ _ r f.unop }
  letI : F.Additive := localFiniteConstants_additive L h
  letI : F.Linear ℝ := localFiniteConstants_linear L h
  exact
    { functor := F
      underlying := Iso.refl _
      comparison := finiteComparisonOfLine E F q.pairing
      coherent := finiteComparisonOfLine_coherent E F q.pairing q.symmetric }

end

end Submission.Lib.HS304FiniteLineExtension
