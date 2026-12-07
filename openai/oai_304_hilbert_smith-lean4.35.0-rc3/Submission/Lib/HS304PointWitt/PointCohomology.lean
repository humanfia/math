-- Adapted from: here:o165
-- Point-category development by x0613 and x0723 in this LOT tree.
import Submission.Lib.HS304PointWitt.PointFinite

/-!
# Finite cohomology forced by linear point duality

A duality on the actual full point category identifies the coefficient space
of a pure object with the dual coefficient space of its dual. In both
directions this forces finite dimension. Splitting off one cohomological
degree then gives finite cohomology for every point test object, without a
sheaf/singular comparison for its compact polyhedral sources.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.HS304PointWitt

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Triangulated
open Submission.Lib.HS304SheafWitt

noncomputable section

/-- Even an abstract linear isomorphism with the double algebraic dual
forces finite dimension. -/
theorem finite_of_biddualEquiv (V : Type) [AddCommGroup V] [Module ℝ V]
    (e : V ≃ₗ[ℝ] Module.Dual ℝ (Module.Dual ℝ V)) : Module.Finite ℝ V := by
  by_contra h
  have hV : Cardinal.aleph0 ≤ Module.rank ℝ V := by
    rw [← not_lt, Module.rank_lt_aleph0_iff]
    exact h
  have hD : ¬ Module.Finite ℝ (Module.Dual ℝ V) := fun h' =>
    h ((Module.finite_dual_iff ℝ).mp h')
  have hVD : Cardinal.aleph0 ≤ Module.rank ℝ (Module.Dual ℝ V) := by
    rw [← not_lt, Module.rank_lt_aleph0_iff]
    exact hD
  have h₁ := lift_rank_lt_rank_dual hV
  have h₂ := lift_rank_lt_rank_dual hVD
  simp only [Cardinal.lift_id] at h₁ h₂
  exact (lt_trans h₁ h₂).ne e.rank_eq

section LinearDuality

universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [CategoryTheory.Linear ℝ C]

/-- The contravariant involution reverses actual linear hom spaces. -/
def dualityReverseHomLinearEquiv (D : Duality C)
    (hlinear : ∀ {A B : C} (r : ℝ) (f : A ⟶ B), D.map (r • f) = r • D.map f)
    (A B : C) : (A ⟶ B) ≃ₗ[ℝ] (D.obj B ⟶ D.obj A) :=
  (Linear.homCongr ℝ (Iso.refl A) (D.eta B)).trans
    (dualityHomLinearEquiv D hlinear A (D.obj B))

end LinearDuality

local instance pcDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance pcTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance pcSheafLinear (X : TopCat.{0}) : CategoryTheory.Linear ℝ (RealSheaf X) :=
  realSheafLinear X
local instance pcTestLinear (X : TopCat.{0}) : CategoryTheory.Linear ℝ (TestCategory X) :=
  testLinear X

variable {X : TopCat.{0}} [Subsingleton X]

/-- A sheaf-level version of the actual single-complex hom comparison. -/
def pointSingleSheafHomLinearEquiv (A B : TestCategory X) (F G : RealSheaf X) (k : ℤ)
    (eA : (testToDerived X).obj A ≅ (DerivedCategory.singleFunctor (RealSheaf X) k).obj F)
    (eB : (testToDerived X).obj B ≅ (DerivedCategory.singleFunctor (RealSheaf X) k).obj G) :
    (A ⟶ B) ≃ₗ[ℝ] (F ⟶ G) :=
  (pointSingleHomLinearEquiv A B F G k eA eB).trans (pointSheafTopHomLinearEquiv F G).symm

/-- Pure point test objects have finite coefficient spaces in every degree.
The duality's own degree need not be even. -/
theorem point_pure_single_finite (D : Duality (TestCategory X))
    (hlinear : ∀ {A B : TestCategory X} (r : ℝ) (f : A ⟶ B),
      D.map (r • f) = r • D.map f)
    (P : TestCategory X) (eP : (testInclusion X).obj P ≅ realConstantComplex X)
    (r : ℤ) (eD : D.obj P ≅ P⟦-r⟧) (A : TestCategory X)
    (V : RealSheaf X) (i : ℤ)
    (eA : (testToDerived X).obj A ≅ (DerivedCategory.singleFunctor (RealSheaf X) i).obj V)
    (x : X) : Module.Finite ℝ (V.obj.obj (op ⊤)) := by
  letI : ((testToDerived X).obj A).IsGE i :=
    DerivedCategory.TStructure.t.isGE_of_iso eA.symm i
  letI : ((testToDerived X).obj A).IsLE i :=
    DerivedCategory.TStructure.t.isLE_of_iso eA.symm i
  letI := point_dual_isGE_of_isLE D P eP r eD A i
  letI := point_dual_isLE_of_isGE D P eP r eD A i
  obtain ⟨W, ⟨eDA⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE
    ((testToDerived X).obj (D.obj A)) (r - i)
  let L := P⟦-i⟧
  let eL := shiftSingleIso P eP (-i) i (by omega)
  let eDL : (testToDerived X).obj (D.obj L) ≅
      (DerivedCategory.singleFunctor (RealSheaf X) (r - i)).obj (realConstant X) :=
    (testToDerived X).mapIso (dualShiftIso D P r eD (-i)) ≪≫
      shiftSingleIso P eP (-r + -(-i)) (r - i) (by omega)
  let vectors :=
    (pointSingleSheafHomLinearEquiv L A (realConstant X) V i eL eA).trans
      (pointVectorHomLinearEquiv V x)
  let covectors :=
    (pointSingleSheafHomLinearEquiv A L V (realConstant X) i eA eL).trans
      (pointCovectorHomLinearEquiv V x)
  let dualVectors :=
    (pointSingleSheafHomLinearEquiv (D.obj L) (D.obj A) (realConstant X) W
      (r - i) eDL eDA).trans (pointVectorHomLinearEquiv W x)
  let dualCovectors :=
    (pointSingleSheafHomLinearEquiv (D.obj A) (D.obj L) W (realConstant X)
      (r - i) eDA eDL).trans (pointCovectorHomLinearEquiv W x)
  let v : V.obj.obj (op ⊤) ≃ₗ[ℝ] Module.Dual ℝ (W.obj.obj (op ⊤)) :=
    vectors.symm.trans ((dualityReverseHomLinearEquiv D hlinear L A).trans dualCovectors)
  let w : W.obj.obj (op ⊤) ≃ₗ[ℝ] Module.Dual ℝ (V.obj.obj (op ⊤)) :=
    dualVectors.symm.trans ((dualityReverseHomLinearEquiv D hlinear A L).symm.trans covectors)
  exact finite_of_biddualEquiv _ (v.trans w.symm.dualMap)

/-- The actual cohomology of a pure point test object is finite. -/
theorem point_pure_cohomology_finite (D : Duality (TestCategory X))
    (hlinear : ∀ {A B : TestCategory X} (r : ℝ) (f : A ⟶ B),
      D.map (r • f) = r • D.map f)
    (P : TestCategory X) (eP : (testInclusion X).obj P ≅ realConstantComplex X)
    (r : ℤ) (eD : D.obj P ≅ P⟦-r⟧) (A : TestCategory X) (i : ℤ)
    [((testToDerived X).obj A).IsGE i] [((testToDerived X).obj A).IsLE i] (x : X) :
    Module.Finite ℝ (((DerivedCategory.homologyFunctor (RealSheaf X) i).obj
      ((testToDerived X).obj A)).obj.obj (op ⊤)) := by
  obtain ⟨V, ⟨eA⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE
    ((testToDerived X).obj A) i
  let S := (sheafSections (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj (op ⊤)
  let e := S.mapIso ((DerivedCategory.homologyFunctor (RealSheaf X) i).mapIso eA ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso (RealSheaf X) i).app V)
  letI : Module.Finite ℝ (S.obj ((𝟭 (RealSheaf X)).obj V)) := by
    change Module.Finite ℝ (V.obj.obj (op ⊤))
    exact point_pure_single_finite D hlinear P eP r eD A V i eA x
  exact Module.Finite.equiv e.toLinearEquiv.symm

/-- All point cohomology is finite, forced by the actual linear duality.
No bound on the cohomology of a compact source is a premise. -/
theorem point_test_cohomology_finite (D : Duality (TestCategory X))
    (hlinear : ∀ {A B : TestCategory X} (r : ℝ) (f : A ⟶ B),
      D.map (r • f) = r • D.map f)
    (P : TestCategory X) (eP : (testInclusion X).obj P ≅ realConstantComplex X)
    (r : ℤ) (eD : D.obj P ≅ P⟦-r⟧) (A : TestCategory X) (i : ℤ) (x : X) :
    Module.Finite ℝ (((DerivedCategory.homologyFunctor (RealSheaf X) i).obj
      ((testToDerived X).obj A)).obj.obj (op ⊤)) := by
  obtain ⟨H, L, M, e, hHge, hHle, hL, hM⟩ := point_split_middle A i
  letI := hHge
  letI := hHle
  letI := hL
  letI := hM
  let S := (sheafSections (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj (op ⊤)
  letI : S.Additive := { map_add := by intro Y Z f g; rfl }
  let F := testToDerived X ⋙ DerivedCategory.homologyFunctor (RealSheaf X) i ⋙ S
  letI : Module.Finite ℝ (F.obj H) := point_pure_cohomology_finite D hlinear P eP r eD H i x
  have hzL : IsZero (F.obj L) := S.map_isZero
    (DerivedCategory.isZero_of_isLE ((testToDerived X).obj L) (i - 1) i (by omega))
  have hzM : IsZero (F.obj M) := S.map_isZero
    (DerivedCategory.isZero_of_isGE ((testToDerived X).obj M) (i + 1) i (by omega))
  have hzN : IsZero (F.obj (L ⊞ M)) := by
    apply (IsZero.iff_id_eq_zero _).2
    calc
      _ = F.map ((biprod.fst : L ⊞ M ⟶ L) ≫ biprod.inl +
          (biprod.snd : L ⊞ M ⟶ M) ≫ biprod.inr) := by rw [biprod.total, F.map_id]
      _ = 0 := by
        rw [F.map_add, F.map_comp, F.map_comp, hzL.eq_of_tgt (F.map biprod.fst) 0,
          hzM.eq_of_tgt (F.map biprod.snd) 0]
        simp
  let inc : H ⟶ A := biprod.inl ≫ e.inv
  let proj : A ⟶ H := e.hom ≫ biprod.fst
  let incN : L ⊞ M ⟶ A := biprod.inr ≫ e.inv
  let projN : A ⟶ L ⊞ M := e.hom ≫ biprod.snd
  have hsum : proj ≫ inc + projN ≫ incN = 𝟙 A := by
    calc
      _ = e.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ e.inv := by
        simp only [proj, inc, projN, incN, Category.assoc,
          Preadditive.add_comp, Preadditive.comp_add]
      _ = _ := by rw [biprod.total, Category.id_comp, Iso.hom_inv_id]
  have hleft : F.map proj ≫ F.map inc = 𝟙 (F.obj A) := by
    have h := congrArg F.map hsum
    simpa only [F.map_add, F.map_comp, F.map_id, hzN.eq_of_tgt (F.map projN) 0,
      zero_comp, add_zero] using h
  have hinj : Function.Injective (F.map proj).hom := by
    have hl : Function.LeftInverse (F.map inc) (F.map proj) := by
      intro v
      exact congrArg (fun f : F.obj A ⟶ F.obj A => f v) hleft
    exact hl.injective
  exact Module.Finite.of_injective (F.map proj).hom hinj

omit [Subsingleton X] in
/-- In the supplied geometry, every actual point cohomology group is finite. -/
theorem geometry_point_cohomology_finite {j : ℕ} (T : Geometry j)
    (A : TestCategory TestSpace.point.top) (i : ℤ) :
    Module.Finite ℝ ((cohomologySheaf TestSpace.point.top A.obj i).obj.obj (op ⊤)) := by
  letI := point_subsingleton
  exact point_test_cohomology_finite (T.duality TestSpace.point)
    (fun {A B} r f => T.linear TestSpace.point A B r f) T.pointObject T.pointObjectIso
    (2 * j + 3 : ℤ) T.pointDual A i ⟨0, Set.mem_singleton 0⟩

end
end Submission.Lib.HS304PointWitt
