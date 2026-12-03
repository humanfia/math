-- Adapted from: here:o165
-- Point-category development by x0613 and x0723 in this LOT tree.
import Submission.Lib.HS304PointWitt.PointWitt

/-!
# Cohomological reflection for arbitrary translated point dualities

The calculation uses only the image of the constant line under duality. It
applies in every degree and does not assume homotopy invariance in that degree.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Lib.HS304PointWitt

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Triangulated
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance pdDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance pdTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

variable {X : TopCat.{0}} [Subsingleton X]

/-- At a point duality reflects an upper cohomological bound about its
specified translation degree. -/
theorem point_dual_isGE_of_isLE (D : Duality (TestCategory X)) (P : TestCategory X)
    (eP : (testInclusion X).obj P ≅ realConstantComplex X) (r : ℤ)
    (eD : D.obj P ≅ P⟦-r⟧) (A : TestCategory X) (a : ℤ)
    [((testToDerived X).obj A).IsLE a] :
    ((testToDerived X).obj (D.obj A)).IsGE (r - a) := by
  rw [DerivedCategory.isGE_iff]
  intro i hi
  obtain ⟨c, hc⟩ := testToDerived_isGE (D.obj A)
  apply SemisimpleDerived.isZero_homology_of_hom_eq_zero realSheaf_injective
    (realConstant X) realConstant_detects _ c i
  apply homZero_single_dual D P eP r eD A i
  refine HomZero.of_map (testToDerived X) ?_
  intro f
  have := shift_isGE P eP (i - r)
  have : ((testToDerived X).obj (P⟦i - r⟧)).IsGE (a + 1) :=
    DerivedCategory.TStructure.t.isGE_of_ge _ (a + 1) (-(i - r)) (by omega)
  exact DerivedCategory.TStructure.t.zero f a (a + 1) (by omega)

/-- The opposite bound reflects as well, since sheaves on a point have no
positive extension groups. -/
theorem point_dual_isLE_of_isGE (D : Duality (TestCategory X)) (P : TestCategory X)
    (eP : (testInclusion X).obj P ≅ realConstantComplex X) (r : ℤ)
    (eD : D.obj P ≅ P⟦-r⟧) (A : TestCategory X) (a : ℤ)
    [((testToDerived X).obj A).IsGE a] :
    ((testToDerived X).obj (D.obj A)).IsLE (r - a) := by
  rw [DerivedCategory.isLE_iff]
  intro i hi
  obtain ⟨c, hc⟩ := testToDerived_isGE (D.obj A)
  apply SemisimpleDerived.isZero_homology_of_hom_eq_zero realSheaf_injective
    (realConstant X) realConstant_detects _ c i
  apply homZero_single_dual D P eP r eD A i
  refine HomZero.of_map (testToDerived X) ?_
  intro f
  have := shift_isGE P eP (i - r)
  have := shift_isLE P eP (i - r)
  exact SemisimpleDerived.hom_eq_zero_of_isGE_of_isLE realSheaf_injective a
    (-(i - r)) (-(i - r)) (by omega) f

/-- Every truncation of a point test object is again a test object: the
truncation triangle splits in the ambient bounded-below category. -/
theorem point_split_at (A : TestCategory X) (k : ℤ) :
    ∃ (L M : TestCategory X) (_e : A ≅ L ⊞ M),
      ((testToDerived X).obj L).IsLE (k - 1) ∧
      ((testToDerived X).obj M).IsGE k := by
  have := testObjects_isStableUnderRetracts X
  let t := DerivedCategory.Plus.TStructure.t (C := RealSheaf X)
  let Y := (testInclusion X).obj A
  let T := (t.triangleLTGE k).obj Y
  have hT : T ∈ distTriang _ := t.triangleLTGE_distinguished k Y
  have hL : t.IsLE T.obj₁ (k - 1) := by dsimp [T]; infer_instance
  have hM : t.IsGE T.obj₃ k := by dsimp [T]; infer_instance
  have hδ : T.mor₃ = 0 := by
    apply DerivedCategory.Plus.ι.map_injective
    rw [Functor.map_zero]
    obtain ⟨c, hc⟩ := (T.obj₁⟦(1 : ℤ)⟧).property
    have : (DerivedCategory.Plus.ι.obj T.obj₃).IsGE k :=
      (DerivedCategory.Plus.isGE_ι_obj_iff _ _).2 hM
    have : t.IsLE (T.obj₁⟦(1 : ℤ)⟧) (k - 2) :=
      t.isLE_shift T.obj₁ (k - 1) 1 (k - 2) (by omega)
    have : (DerivedCategory.Plus.ι.obj (T.obj₁⟦(1 : ℤ)⟧)).IsLE (k - 2) :=
      (DerivedCategory.Plus.isLE_ι_obj_iff _ _).2 this
    have : (DerivedCategory.Plus.ι.obj (T.obj₁⟦(1 : ℤ)⟧)).IsGE c := hc
    exact SemisimpleDerived.hom_eq_zero_of_isGE_of_isLE realSheaf_injective k
      (k - 2) c (by omega) _
  obtain ⟨e, he₁, he₂⟩ := exists_iso_binaryBiproduct_of_distTriang T hT hδ
  have hY : testObjects X Y := A.property
  have hLtest : testObjects X T.obj₁ := ObjectProperty.prop_of_retract _
    ⟨T.mor₁, e.hom ≫ biprod.fst, by rw [← Category.assoc, he₁, biprod.inl_fst]⟩ hY
  have hMtest : testObjects X T.obj₃ := ObjectProperty.prop_of_retract _
    ⟨biprod.inr ≫ e.inv, T.mor₂, by rw [he₂]; simp⟩ hY
  let L : TestCategory X := ⟨T.obj₁, hLtest⟩
  let M : TestCategory X := ⟨T.obj₃, hMtest⟩
  have := preservesBinaryBiproducts_of_preservesBiproducts (testInclusion X)
  refine ⟨L, M, (testInclusion X).preimageIso
    (e ≪≫ ((testInclusion X).mapBiprod L M).symm), ?_, ?_⟩
  · exact (DerivedCategory.Plus.isLE_ι_obj_iff _ _).2 hL
  · exact (DerivedCategory.Plus.isGE_ι_obj_iff _ _).2 hM

omit [Subsingleton X] in
/-- Lower bounds are inherited by a split summand. -/
theorem point_isGE_of_retract {A B : TestCategory X} (s : Retract A B) (a : ℤ)
    [((testToDerived X).obj B).IsGE a] :
    ((testToDerived X).obj A).IsGE a := by
  rw [DerivedCategory.isGE_iff]
  intro i hi
  let H := testToDerived X ⋙ DerivedCategory.homologyFunctor (RealSheaf X) i
  have hz := DerivedCategory.isZero_of_isGE ((testToDerived X).obj B) a i hi
  change IsZero (H.obj A)
  change IsZero (H.obj B) at hz
  apply (IsZero.iff_id_eq_zero _).2
  calc
    _ = H.map s.i ≫ H.map s.r := by rw [← H.map_comp, s.retract, H.map_id]
    _ = 0 := by rw [hz.eq_of_tgt (H.map s.i) 0, zero_comp]

omit [Subsingleton X] in
/-- Upper bounds are inherited by a split summand. -/
theorem point_isLE_of_retract {A B : TestCategory X} (s : Retract A B) (a : ℤ)
    [((testToDerived X).obj B).IsLE a] :
    ((testToDerived X).obj A).IsLE a := by
  rw [DerivedCategory.isLE_iff]
  intro i hi
  let H := testToDerived X ⋙ DerivedCategory.homologyFunctor (RealSheaf X) i
  have hz := DerivedCategory.isZero_of_isLE ((testToDerived X).obj B) a i hi
  change IsZero (H.obj A)
  change IsZero (H.obj B) at hz
  apply (IsZero.iff_id_eq_zero _).2
  calc
    _ = H.map s.i ≫ H.map s.r := by rw [← H.map_comp, s.retract, H.map_id]
    _ = 0 := by rw [hz.eq_of_tgt (H.map s.i) 0, zero_comp]

/-- The middle cohomology of a point test object is represented by an actual
test summand, with the lower and upper terms separated. -/
theorem point_split_middle (A : TestCategory X) (k : ℤ) :
    ∃ (H L M : TestCategory X) (_e : A ≅ H ⊞ (L ⊞ M)),
      ((testToDerived X).obj H).IsGE k ∧
      ((testToDerived X).obj H).IsLE k ∧
      ((testToDerived X).obj L).IsLE (k - 1) ∧
      ((testToDerived X).obj M).IsGE (k + 1) := by
  obtain ⟨L, B, e₁, hL, hB⟩ := point_split_at A k
  letI := hL
  letI := hB
  obtain ⟨H, M, e₂, hH, hM⟩ := point_split_at B (k + 1)
  have hHge : ((testToDerived X).obj H).IsGE k :=
    point_isGE_of_retract
      ⟨biprod.inl ≫ e₂.inv, e₂.hom ≫ biprod.fst, by simp⟩ k
  refine ⟨H, L, M,
    e₁ ≪≫ biprod.mapIso (Iso.refl L) e₂ ≪≫ (biprod.associator L H M).symm ≪≫
      biprod.mapIso (biprod.braiding L H) (Iso.refl M) ≪≫ biprod.associator H L M,
    hHge, ?_, hL, hM⟩
  simpa only [add_sub_cancel_right] using hH

end
end Submission.Lib.HS304PointWitt
