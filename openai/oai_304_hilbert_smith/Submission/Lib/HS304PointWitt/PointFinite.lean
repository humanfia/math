-- Adapted from: here:o165
-- Point-category development by x0613 and x0723 in this LOT tree.
import Submission.Lib.HS304PointWitt.PointMiddle
import Submission.Lib.HS304SheafCharacters.ConstantSheafComparison

/-!
# Linear point duality and finite middle forms
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.HS304PointWitt

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Triangulated
open Submission.Lib.HS304SheafWitt

noncomputable section

section LinearDuality

universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [CategoryTheory.Linear ℝ C]

/-- Transposition is a linear equivalence, with no finiteness assumption. -/
def dualityHomLinearEquiv (D : Duality C)
    (hlinear : ∀ {A B : C} (r : ℝ) (f : A ⟶ B), D.map (r • f) = r • D.map f)
    (A B : C) : (A ⟶ D.obj B) ≃ₗ[ℝ] (B ⟶ D.obj A) where
  toFun f := (D.eta B).hom ≫ D.map f
  invFun g := (D.eta A).hom ≫ D.map g
  left_inv f := (duality_hom_eq D f).symm
  right_inv g := (duality_hom_eq D g).symm
  map_add' f g := by rw [duality_map_add, Preadditive.comp_add]
  map_smul' r f := by simp only [hlinear, Linear.comp_smul, RingHom.id_apply]

/-- A self-dual line exchanges vectors and covectors of any self-dual object. -/
def selfDualHomLinearEquiv (D : Duality C)
    (hlinear : ∀ {A B : C} (r : ℝ) (f : A ⟶ B), D.map (r • f) = r • D.map f)
    (L A : C) (eL : D.obj L ≅ L) (eA : A ≅ D.obj A) :
    (L ⟶ A) ≃ₗ[ℝ] (A ⟶ L) :=
  (Linear.homCongr ℝ (Iso.refl L) eA).trans
    ((dualityHomLinearEquiv D hlinear L A).trans
      (Linear.homCongr ℝ (Iso.refl A) eL))

/-- The actual map of a full faithful linear functor is a linear equivalence. -/
def fullyFaithfulHomLinearEquiv {B : Type*} [Category* B] [Preadditive B]
    [CategoryTheory.Linear ℝ B] (F : C ⥤ B) [F.Linear ℝ] [F.Additive]
    [F.Full] [F.Faithful] (X Y : C) : (X ⟶ Y) ≃ₗ[ℝ] (F.obj X ⟶ F.obj Y) :=
  LinearEquiv.ofBijective (F.mapLinearMap ℝ) ⟨F.map_injective, F.map_surjective⟩

end LinearDuality

local instance pfDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance pfTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance pfSheafLinear (X : TopCat.{0}) : CategoryTheory.Linear ℝ (RealSheaf X) :=
  realSheafLinear X
local instance pfTestLinear (X : TopCat.{0}) : CategoryTheory.Linear ℝ (TestCategory X) :=
  testLinear X

variable {X : TopCat.{0}} [Subsingleton X]

/-- Evaluation on the unique nonempty open gives the entire linear hom space. -/
def pointSheafTopHomLinearEquiv (F G : RealSheaf X) : (F ⟶ G) ≃ₗ[ℝ]
    (F.obj.obj (op ⊤) ⟶ G.obj.obj (op ⊤)) where
  toFun f := f.hom.app (op ⊤)
  invFun f := PointSheaf.homOfTop F G f
  left_inv _ := PointSheaf.hom_ext_top (PointSheaf.homOfTop_app_top _ _ _)
  right_inv f := PointSheaf.homOfTop_app_top _ _ f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The constant line has exactly its scalar coefficient on a nonempty point. -/
def pointConstantTopLinearEquiv (x : X) :
    (realConstant X).obj.obj (op ⊤) ≃ₗ[ℝ] ℝ := by
  let S := (sheafSections (Opens.grothendieckTopology X)
    (ModuleCat.{0} ℝ)).obj (op ⊤)
  let e : (realConstant X).obj.obj (op ⊤) ≃ₗ[ℝ]
      LocallyConstant (⊤ : TopologicalSpace.Opens X) ℝ :=
    (S.mapIso (Submission.Lib.HS304SheafCharacters.constantSheafLocallyConstantIso ℝ X)).toLinearEquiv
  refine e.trans
    { toFun := fun f => f ⟨x, Set.mem_univ x⟩
      invFun := LocallyConstant.const _
      left_inv := ?_
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  intro f
  ext y
  exact congrArg f (Subsingleton.elim _ _)

/-- Two point objects presented as single complexes have precisely the
linear maps of their coefficient modules. -/
def pointSingleHomLinearEquiv (A B : TestCategory X) (F G : RealSheaf X) (k : ℤ)
    (eA : (testToDerived X).obj A ≅ (DerivedCategory.singleFunctor (RealSheaf X) k).obj F)
    (eB : (testToDerived X).obj B ≅ (DerivedCategory.singleFunctor (RealSheaf X) k).obj G) :
    (A ⟶ B) ≃ₗ[ℝ] (F.obj.obj (op ⊤) ⟶ G.obj.obj (op ⊤)) :=
  (fullyFaithfulHomLinearEquiv (testToDerived X) A B).trans
    ((Linear.homCongr ℝ eA eB).trans
      ((fullyFaithfulHomLinearEquiv (DerivedCategory.singleFunctor (RealSheaf X) k) F G).symm.trans
        (pointSheafTopHomLinearEquiv F G)))

/-- A vector in a point coefficient module is a morphism from the scalar line. -/
def pointVectorHomLinearEquiv (G : RealSheaf X) (x : X) :
    (realConstant X ⟶ G) ≃ₗ[ℝ] G.obj.obj (op ⊤) :=
  (pointSheafTopHomLinearEquiv (realConstant X) G).trans
    ((Linear.homCongr ℝ (pointConstantTopLinearEquiv x).toModuleIso (Iso.refl _)).trans
      (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf ℝ ℝ _)))

/-- Morphisms to the scalar line are the full algebraic dual. -/
def pointCovectorHomLinearEquiv (G : RealSheaf X) (x : X) :
    (G ⟶ realConstant X) ≃ₗ[ℝ] Module.Dual ℝ (G.obj.obj (op ⊤)) :=
  (pointSheafTopHomLinearEquiv G (realConstant X)).trans
    ((Linear.homCongr ℝ (Iso.refl _) (pointConstantTopLinearEquiv x).toModuleIso).trans
      ModuleCat.homLinearEquiv)

/-- Any self-dual middle object has finite-dimensional coefficients: its
actual duality identifies its vector space with its full algebraic dual.
No cohomology calculation for its polyhedral sources is needed. -/
theorem point_selfDual_middle_finite (D : Duality (TestCategory X))
    (hlinear : ∀ {A B : TestCategory X} (r : ℝ) (f : A ⟶ B),
      D.map (r • f) = r • D.map f)
    (P : TestCategory X) (eP : (testInclusion X).obj P ≅ realConstantComplex X)
    (k : ℤ) (eD : D.obj P ≅ P⟦-(2 * k)⟧) (A : TestCategory X)
    (eSelf : A ≅ D.obj A) (V : RealSheaf X)
    (eA : (testToDerived X).obj A ≅ (DerivedCategory.singleFunctor (RealSheaf X) k).obj V)
    (x : X) : Module.Finite ℝ (V.obj.obj (op ⊤)) := by
  let L := P⟦-k⟧
  let eL := shiftSingleIso P eP (-k) k (by omega)
  have eDL : D.obj L ≅ L := by
    have h : -(2 * k) + -(-k) = -k := by omega
    exact dualShiftIso D P (2 * k) eD (-k) ≪≫ eqToIso (by rw [h])
  let u : (L ⟶ A) ≃ₗ[ℝ] (realConstant X ⟶ V) :=
    (fullyFaithfulHomLinearEquiv (testToDerived X) L A).trans
      ((Linear.homCongr ℝ eL eA).trans
        (fullyFaithfulHomLinearEquiv (DerivedCategory.singleFunctor (RealSheaf X) k)
          (realConstant X) V).symm)
  let v : (A ⟶ L) ≃ₗ[ℝ] (V ⟶ realConstant X) :=
    (fullyFaithfulHomLinearEquiv (testToDerived X) A L).trans
      ((Linear.homCongr ℝ eA eL).trans
        (fullyFaithfulHomLinearEquiv (DerivedCategory.singleFunctor (RealSheaf X) k)
          V (realConstant X)).symm)
  let vectors := u.trans (pointVectorHomLinearEquiv V x)
  let covectors := v.trans (pointCovectorHomLinearEquiv V x)
  exact Basis.linearEquiv_dual_iff_finiteDimensional.mp
    ⟨vectors.symm.trans ((selfDualHomLinearEquiv D hlinear L A eDL eSelf).trans covectors)⟩

/-- The actual middle cohomology module of a point form is finite. -/
theorem point_form_middle_cohomology_finite (D : Duality (TestCategory X))
    (hlinear : ∀ {A B : TestCategory X} (r : ℝ) (f : A ⟶ B),
      D.map (r • f) = r • D.map f)
    (P : TestCategory X) (eP : (testInclusion X).obj P ≅ realConstantComplex X)
    (k : ℤ) (eD : D.obj P ≅ P⟦-(2 * k)⟧) (A : D.Form)
    [((testToDerived X).obj A.obj).IsGE k]
    [((testToDerived X).obj A.obj).IsLE k] (x : X) :
    Module.Finite ℝ (((DerivedCategory.homologyFunctor (RealSheaf X) k).obj
      ((testToDerived X).obj A.obj)).obj.obj (op ⊤)) := by
  obtain ⟨V, ⟨eA⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE
    ((testToDerived X).obj A.obj) k
  let S := (sheafSections (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj (op ⊤)
  let e := S.mapIso ((DerivedCategory.homologyFunctor (RealSheaf X) k).mapIso eA ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso (RealSheaf X) k).app V)
  letI : Module.Finite ℝ (S.obj ((𝟭 (RealSheaf X)).obj V)) := by
    change Module.Finite ℝ (V.obj.obj (op ⊤))
    exact point_selfDual_middle_finite D hlinear P eP k eD A.obj A.pairing V eA x
  exact Module.Finite.equiv e.toLinearEquiv.symm

/-- Each even point form class has an actual finite middle representative. -/
theorem point_form_wittClass_eq_finite_middle (D : Duality (TestCategory X))
    (hlinear : ∀ {A B : TestCategory X} (r : ℝ) (f : A ⟶ B),
      D.map (r • f) = r • D.map f)
    (P : TestCategory X) (eP : (testInclusion X).obj P ≅ realConstantComplex X)
    (k : ℤ) (eD : D.obj P ≅ P⟦-(2 * k)⟧) (A : D.Form) (x : X) :
    ∃ B : D.Form, ((testToDerived X).obj B.obj).IsGE k ∧
      ((testToDerived X).obj B.obj).IsLE k ∧
      Module.Finite ℝ (((DerivedCategory.homologyFunctor (RealSheaf X) k).obj
        ((testToDerived X).obj B.obj)).obj.obj (op ⊤)) ∧
      wittClass D A = wittClass D B := by
  obtain ⟨B, hge, hle, hclass⟩ := point_form_wittClass_eq_middle D P eP k eD A
  letI := hge
  letI := hle
  exact ⟨B, hge, hle, point_form_middle_cohomology_finite D hlinear P eP k eD B x, hclass⟩

end
end Submission.Lib.HS304PointWitt
