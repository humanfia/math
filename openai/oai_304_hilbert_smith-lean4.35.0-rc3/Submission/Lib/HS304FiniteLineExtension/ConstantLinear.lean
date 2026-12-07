-- Adapted from: here:o208
-- Session x0748, commit d72a096; original proof developed in this LOT tree.
import Submission.Lib.HS304SheafWitt
import Mathlib.Algebra.Homology.DerivedCategory.Linear

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.HS304FiniteLineExtension
open CategoryTheory
open Submission.Lib.HS304SheafWitt
noncomputable section

universe v u v' u'
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℝ C]
 {B : Type u'} [Category.{v'} B] [Preadditive B] [Linear ℝ B]

theorem leftAdjoint_linear {F : C ⥤ B} {G : B ⥤ C} (adj : F ⊣ G) [G.Linear ℝ] :
 F.Linear ℝ := by
 constructor
 intro X Y f r
 apply (adj.homEquiv X (F.obj Y)).injective
 simp only [adj.homEquiv_unit, G.map_smul, Linear.comp_smul]
 have h := adj.unit.naturality (r • f)
 have h' := adj.unit.naturality f
 dsimp at h h'
 rw [← h, ← h', Linear.smul_comp]

local instance constantLinearDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance constantLinearSheaf (X : TopCat.{0}) : Linear ℝ (RealSheaf X) := realSheafLinear X
local instance constantLinearAmbient (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X

theorem constantSheaf_linear (X : TopCat.{0}) :
 (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).Linear ℝ := by
 let J := Opens.grothendieckTopology X
 haveI : (Functor.const (TopologicalSpace.Opens X)ᵒᵖ :
   ModuleCat.{0} ℝ ⥤ ((TopologicalSpace.Opens X)ᵒᵖ ⥤ ModuleCat.{0} ℝ)).Linear ℝ :=
   ⟨by intros; rfl⟩
 haveI : (presheafToSheaf J (ModuleCat.{0} ℝ)).Linear ℝ :=
   leftAdjoint_linear (sheafificationAdjunction J (ModuleCat.{0} ℝ))
 dsimp [constantSheaf]
 infer_instance

theorem plusSingleFunctor_linear (X : TopCat.{0}) (n : ℤ) :
 (DerivedCategory.Plus.singleFunctor (RealSheaf X) n).Linear ℝ := by
 constructor
 intro A B f r
 apply ObjectProperty.hom_ext
 change (DerivedCategory.singleFunctor (RealSheaf X) n).map (r • f) =
   r • (DerivedCategory.singleFunctor (RealSheaf X) n).map f
 exact (DerivedCategory.singleFunctor (RealSheaf X) n).map_smul r f

theorem constantComplexFunctor_linear (X : TopCat.{0}) :
 (constantComplexFunctor X).Linear ℝ := by
 constructor
 intro A B f r
 let C := constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)
 let Q := DerivedCategory.Plus.singleFunctor (RealSheaf X) 0
 letI : C.Linear ℝ := constantSheaf_linear X
 letI : Q.Linear ℝ := plusSingleFunctor_linear X 0
 exact (congrArg Q.map (C.map_smul r f)).trans (Q.map_smul r (C.map f))

theorem constantComplexFunctor_additive (X : TopCat.{0}) :
 (constantComplexFunctor X).Additive := by
 constructor
 intro A B f g
 let C := constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)
 let Q := DerivedCategory.Plus.singleFunctor (RealSheaf X) 0
 have hC : C.map (f + g) = C.map f + C.map g := Functor.map_add C
 have hQ : Q.map (C.map f + C.map g) = Q.map (C.map f) + Q.map (C.map g) := Functor.map_add Q
 exact (congrArg Q.map hC).trans hQ
end
end Submission.Lib.HS304FiniteLineExtension
