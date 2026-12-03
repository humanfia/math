-- Adapted from: here:o165
-- Point-category development by x0613 and x0723 in this LOT tree.
import Mathlib
import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304PointWitt.SplitNeutral
import Submission.Lib.HS304PointWitt.PointSheaf
import Submission.Lib.HS304PointWitt.SemisimpleDerived

/-!
# The point calculation in odd degree

Let `X` be a test space with at most one point, and `D` an arbitrary duality on its
compact-source test category with `D P ≅ P⟦-r⟧` for the real constant object `P`
and `r` odd. Then every symmetric form is neutral, so the Witt group vanishes.

Write `r = 2k + 1`. A test object `A` splits as `τ≤k A ⊞ τ≥k+1 A`, because over a
point every sheaf is injective. Morphisms from shifted copies of `P` compute the
cohomology; by duality they show that `D` sends objects `≤ k` to objects `≥ k + 1`
and objects `≥ k + 1` to objects `≤ k`. Thus neither summand pairs with itself, and
the first summand is a lagrangian. No cohomology of polyhedra is used.
-/

set_option autoImplicit false

namespace Submission.Lib.HS304PointWitt

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite CategoryTheory.Triangulated
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance pwDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance pwTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

theorem testObjects_isStableUnderRetracts (X : TopCat.{0}) :
    (testObjects X).IsStableUnderRetracts := by
  unfold testObjects
  infer_instance

theorem point_subsingleton : Subsingleton TestSpace.point.top :=
  ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩

/-- All morphisms between two objects are zero. -/
def HomZero {C : Type*} [Category C] [HasZeroMorphisms C] (X Y : C) : Prop :=
  ∀ f : X ⟶ Y, f = 0

section HomZero

variable {C : Type*} [Category C] [HasZeroMorphisms C]

theorem HomZero.of_iso {X X' Y Y' : C} (eX : X ≅ X') (eY : Y ≅ Y') (h : HomZero X' Y') :
    HomZero X Y := fun f => by
  have := h (eX.inv ≫ f ≫ eY.hom)
  rw [← cancel_epi eX.inv, ← cancel_mono eY.hom]
  simpa only [comp_zero, zero_comp, Category.assoc] using this

theorem HomZero.of_map {D : Type*} [Category D] [HasZeroMorphisms D] (F : C ⥤ D)
    [F.Faithful] [F.PreservesZeroMorphisms] {X Y : C} (h : HomZero (F.obj X) (F.obj Y)) :
    HomZero X Y := fun f => F.map_injective (by rw [h (F.map f), F.map_zero])

theorem HomZero.map {D : Type*} [Category D] [HasZeroMorphisms D] (F : C ⥤ D)
    [F.Full] [F.PreservesZeroMorphisms] {X Y : C} (h : HomZero X Y) :
    HomZero (F.obj X) (F.obj Y) := fun g => by
  rw [← F.map_preimage g, h (F.preimage g), F.map_zero]

end HomZero

section DualityTransfer

variable {C : Type*} [Category C] [Preadditive C] [HasShift C ℤ]

/-- Every morphism into a dual is determined by its transpose. -/
theorem duality_hom_eq (D : Duality C) {X Y : C} (f : X ⟶ D.obj Y) :
    f = (D.eta X).hom ≫ D.map ((D.eta Y).hom ≫ D.map f) := by
  rw [D.map_comp]
  have hnat := D.bidual.hom.naturality f
  have hcoh := D.coherence Y
  simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.rightOp_obj,
    Functor.comp_map, Functor.rightOp_map] at hnat
  replace hnat : (D.eta X).hom ≫ D.functor.map (D.functor.map f.op).op =
      f ≫ (D.eta (D.obj Y)).hom := hnat.symm
  rw [← Category.assoc]
  change f = ((D.eta X).hom ≫ D.functor.map (D.functor.map f.op).op) ≫ D.map (D.eta Y).hom
  rw [hnat, Category.assoc]
  change f = f ≫ (D.bidual.app (D.functor.obj (op Y))).hom ≫
    D.functor.map (D.bidual.app Y).hom.op
  rw [hcoh]
  exact (Category.comp_id f).symm

theorem HomZero.dual (D : Duality C) {X Y : C} (h : HomZero Y (D.obj X)) :
    HomZero X (D.obj Y) := fun f => by
  rw [duality_hom_eq D f, h ((D.eta Y).hom ≫ D.map f), duality_map_zero D, comp_zero]

end DualityTransfer

section Point

variable (X : TopCat.{0})

/-- The composite inclusion of test objects into the derived category. -/
abbrev testToDerived : TestCategory X ⥤ DerivedCategory (RealSheaf X) :=
  testInclusion X ⋙ DerivedCategory.Plus.ι

variable {X}

theorem testToDerived_isGE (x : TestCategory X) :
    ∃ c : ℤ, ((testToDerived X).obj x).IsGE c :=
  (testInclusion X).obj x |>.property

/-- Shifted constant test objects are single complexes. -/
def shiftSingleIso (P : TestCategory X) (eP : (testInclusion X).obj P ≅ realConstantComplex X)
    (n m : ℤ) (h : n + m = 0) :
    (testToDerived X).obj (P⟦n⟧) ≅
      (DerivedCategory.singleFunctor (RealSheaf X) m).obj (realConstant X) :=
  DerivedCategory.Plus.ι.mapIso
    (((testObjects X).ι.commShiftIso n).app P ≪≫ (shiftFunctor _ n).mapIso eP ≪≫
      ((DerivedCategory.Plus.singleFunctors (RealSheaf X)).shiftIso n m 0 h).app
        (realConstant X)) ≪≫
    (DerivedCategory.Plus.singleFunctorιIso (RealSheaf X) m).app _

/-- The dual of a shifted constant object. -/
def dualShiftIso (D : Duality (TestCategory X)) (P : TestCategory X) (r : ℤ)
    (eD : D.obj P ≅ P⟦-r⟧) (m : ℤ) : D.obj (P⟦m⟧) ≅ P⟦-r + -m⟧ := by
  letI := D.commShift
  exact D.functor.mapIso ((shiftFunctorOpIso (TestCategory X) (-m) m (by omega)).app (op P)).symm ≪≫
    (D.functor.commShiftIso (-m)).app (op P) ≪≫ (shiftFunctor _ (-m)).mapIso eD ≪≫
    ((shiftFunctorAdd' (TestCategory X) (-r) (-m) (-r + -m) rfl).app P).symm

end Point

section Main

variable {X : TopCat.{0}} [Subsingleton X]

theorem realSheaf_injective (G : RealSheaf X) : Injective G := PointSheaf.injective G

theorem realConstant_detects (H : RealSheaf X) (hH : ¬ IsZero H) :
    ∃ φ : realConstant X ⟶ H, φ ≠ 0 :=
  PointSheaf.exists_ne_zero_from_constant H hH

omit [Subsingleton X] in
theorem shift_isGE (P : TestCategory X) (eP : (testInclusion X).obj P ≅ realConstantComplex X)
    (n : ℤ) : ((testToDerived X).obj (P⟦n⟧)).IsGE (-n) :=
  DerivedCategory.TStructure.t.isGE_of_iso (shiftSingleIso P eP n (-n) (by omega)).symm (-n)

omit [Subsingleton X] in
theorem shift_isLE (P : TestCategory X) (eP : (testInclusion X).obj P ≅ realConstantComplex X)
    (n : ℤ) : ((testToDerived X).obj (P⟦n⟧)).IsLE (-n) :=
  DerivedCategory.TStructure.t.isLE_of_iso (shiftSingleIso P eP n (-n) (by omega)).symm (-n)

omit [Subsingleton X] in
/-- Morphisms from a shifted constant into a dual are transposes of morphisms into a
shifted constant. -/
theorem homZero_single_dual (D : Duality (TestCategory X)) (P : TestCategory X)
    (eP : (testInclusion X).obj P ≅ realConstantComplex X) (r : ℤ) (eD : D.obj P ≅ P⟦-r⟧)
    (x : TestCategory X) (m : ℤ) (h : HomZero x (P⟦m - r⟧)) :
    HomZero ((DerivedCategory.singleFunctor (RealSheaf X) m).obj (realConstant X))
      ((testToDerived X).obj (D.obj x)) := by
  refine HomZero.of_iso (shiftSingleIso P eP (-m) m (by omega)).symm (Iso.refl _) ?_
  apply HomZero.map (testToDerived X)
  apply HomZero.dual D
  refine HomZero.of_iso (Iso.refl _) (dualShiftIso D P r eD (-m)) ?_
  have hm : -r + -(-m) = m - r := by ring
  rw [hm]
  exact h

/-- Every symmetric form for an odd shifted duality on a point is neutral. -/
theorem form_isNeutral (D : Duality (TestCategory X)) (P : TestCategory X)
    (eP : (testInclusion X).obj P ≅ realConstantComplex X) (r : ℤ) (eD : D.obj P ≅ P⟦-r⟧)
    (hr : Odd r) (A : D.Form) : A.IsNeutral := by
  obtain ⟨k, hk⟩ := hr
  have hret := testObjects_isStableUnderRetracts X
  let t := DerivedCategory.Plus.TStructure.t (C := RealSheaf X)
  let t' := DerivedCategory.TStructure.t (C := RealSheaf X)
  let Y := (testInclusion X).obj A.obj
  let T := (t.triangleLTGE (k + 1)).obj Y
  have hT : T ∈ distTriang _ := t.triangleLTGE_distinguished (k + 1) Y
  have h1le : t.IsLE T.obj₁ k := by
    have : t.IsLE T.obj₁ (k + 1 - 1) := by dsimp [T]; infer_instance
    simpa using this
  have h3ge : t.IsGE T.obj₃ (k + 1) := by dsimp [T]; infer_instance
  -- the truncation triangle splits
  have hmor₃ : T.mor₃ = 0 := by
    apply DerivedCategory.Plus.ι.map_injective
    rw [Functor.map_zero]
    obtain ⟨c, hc⟩ := (T.obj₁⟦(1 : ℤ)⟧).property
    have : (DerivedCategory.Plus.ι.obj T.obj₃).IsGE (k + 1) :=
      (DerivedCategory.Plus.isGE_ι_obj_iff _ _).2 h3ge
    have : t.IsLE (T.obj₁⟦(1 : ℤ)⟧) (k - 1) := t.isLE_shift T.obj₁ k 1 (k - 1) (by omega)
    have : (DerivedCategory.Plus.ι.obj (T.obj₁⟦(1 : ℤ)⟧)).IsLE (k - 1) :=
      (DerivedCategory.Plus.isLE_ι_obj_iff _ _).2 this
    have : (DerivedCategory.Plus.ι.obj (T.obj₁⟦(1 : ℤ)⟧)).IsGE c := hc
    exact SemisimpleDerived.hom_eq_zero_of_isGE_of_isLE realSheaf_injective (k + 1) (k - 1) c
      (by omega) _
  obtain ⟨e, he1, he2⟩ := exists_iso_binaryBiproduct_of_distTriang T hT hmor₃
  have hY : testObjects X Y := A.obj.property
  have hL : testObjects X T.obj₁ := ObjectProperty.prop_of_retract _
    ⟨T.mor₁, e.hom ≫ biprod.fst, by rw [← Category.assoc, he1, biprod.inl_fst]⟩ hY
  have hM : testObjects X T.obj₃ := ObjectProperty.prop_of_retract _
    ⟨biprod.inr ≫ e.inv, T.mor₂, by rw [he2]; simp⟩ hY
  let L0 : TestCategory X := ⟨T.obj₁, hL⟩
  let M0 : TestCategory X := ⟨T.obj₃, hM⟩
  have := preservesBinaryBiproducts_of_preservesBiproducts (testInclusion X)
  let eiso : A.obj ≅ L0 ⊞ M0 :=
    (testInclusion X).preimageIso (e ≪≫ ((testInclusion X).mapBiprod L0 M0).symm)
  have hLle : ((testToDerived X).obj L0).IsLE k :=
    (DerivedCategory.Plus.isLE_ι_obj_iff _ _).2 h1le
  have hMge : ((testToDerived X).obj M0).IsGE (k + 1) :=
    (DerivedCategory.Plus.isGE_ι_obj_iff _ _).2 h3ge
  refine isNeutral_of_split D A eiso ?_ ?_
  · -- the dual of the low part is high
    refine HomZero.of_map (testToDerived X) ?_
    have hDge : ((testToDerived X).obj (D.obj L0)).IsGE (k + 1) := by
      rw [DerivedCategory.isGE_iff]
      intro i hi
      obtain ⟨c, hc⟩ := testToDerived_isGE (D.obj L0)
      apply SemisimpleDerived.isZero_homology_of_hom_eq_zero realSheaf_injective
        (realConstant X) realConstant_detects _ c i
      apply homZero_single_dual D P eP r eD L0 i
      refine HomZero.of_map (testToDerived X) ?_
      intro g
      have := shift_isGE P eP (i - r)
      have : ((testToDerived X).obj (P⟦i - r⟧)).IsGE (k + 1) :=
        t'.isGE_of_ge _ (k + 1) (-(i - r)) (by omega)
      exact t'.zero g k (k + 1) (by omega)
    intro f
    exact t'.zero f k (k + 1) (by omega)
  · -- the dual of the high part is low
    refine HomZero.of_map (testToDerived X) ?_
    obtain ⟨c, hc⟩ := testToDerived_isGE (D.obj M0)
    have hDle : ((testToDerived X).obj (D.obj M0)).IsLE k := by
      rw [DerivedCategory.isLE_iff]
      intro i hi
      obtain ⟨c', hc'⟩ := testToDerived_isGE (D.obj M0)
      apply SemisimpleDerived.isZero_homology_of_hom_eq_zero realSheaf_injective
        (realConstant X) realConstant_detects _ c' i
      apply homZero_single_dual D P eP r eD M0 i
      refine HomZero.of_map (testToDerived X) ?_
      intro g
      have := shift_isGE P eP (i - r)
      have := shift_isLE P eP (i - r)
      exact SemisimpleDerived.hom_eq_zero_of_isGE_of_isLE realSheaf_injective (k + 1)
        (-(i - r)) (-(i - r)) (by omega) g
    intro f
    exact SemisimpleDerived.hom_eq_zero_of_isGE_of_isLE realSheaf_injective (k + 1) k c
      (by omega) f

/-- The Witt group of an odd shifted duality on a point vanishes. -/
theorem wittGroup_eq_zero (D : Duality (TestCategory X)) (P : TestCategory X)
    (eP : (testInclusion X).obj P ≅ realConstantComplex X) (r : ℤ) (eD : D.obj P ≅ P⟦-r⟧)
    (hr : Odd r) (x : WittGroup D) : x = 0 :=
  wittGroup_eq_zero_of_forall_neutral D (form_isNeutral D P eP r eD hr) x

end Main

/-- **The point calculation** (odd degree): in every geometric theory the integral
Witt group of the point vanishes. -/
theorem geometry_point_wittGroup_eq_zero {j : ℕ} (T : Geometry j)
    (x : WittGroup (T.duality TestSpace.point)) : x = 0 := by
  have := point_subsingleton
  exact wittGroup_eq_zero (T.duality TestSpace.point) T.pointObject T.pointObjectIso
    (2 * j + 3 : ℤ) T.pointDual ⟨j + 1, by ring⟩ x

end

end Submission.Lib.HS304PointWitt
