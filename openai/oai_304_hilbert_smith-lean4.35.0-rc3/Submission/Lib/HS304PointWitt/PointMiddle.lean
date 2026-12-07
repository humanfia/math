-- Adapted from: here:o165
-- Point-category development by x0613 and x0723 in this LOT tree.
import Submission.Lib.HS304PointWitt.PointDevissage
import Submission.Lib.HS304PointWitt.SummandForms

/-!
# Reduction of even point forms to their middle summands

For a point duality in degree `2k`, every integral form class has a
representative concentrated in degree `k`. The complement has an actual split
lagrangian; no finite-dimensionality or homotopy invariance is assumed here.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Lib.HS304PointWitt

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Triangulated
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304SemialgebraicWitt

noncomputable section

local instance pmDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance pmTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

variable {X : TopCat.{0}} [Subsingleton X]

/-- The two non-middle point summands have no self-pairing. -/
theorem point_outer_form_isNeutral (D : Duality (TestCategory X)) (P : TestCategory X)
    (eP : (testInclusion X).obj P ≅ realConstantComplex X) (k : ℤ)
    (eD : D.obj P ≅ P⟦-(2 * k)⟧) (A : D.Form) (L M : TestCategory X)
    (e : A.obj ≅ L ⊞ M)
    [((testToDerived X).obj L).IsLE (k - 1)]
    [((testToDerived X).obj M).IsGE (k + 1)] : A.IsNeutral := by
  have hDL : ((testToDerived X).obj (D.obj L)).IsGE (k + 1) := by
    convert point_dual_isGE_of_isLE D P eP (2 * k) eD L (k - 1) using 1 <;> omega
  have hDM : ((testToDerived X).obj (D.obj M)).IsLE (k - 1) := by
    convert point_dual_isLE_of_isGE D P eP (2 * k) eD M (k + 1) using 1 <;> omega
  letI := hDL
  letI := hDM
  refine isNeutral_of_split D A e ?_ ?_
  · refine HomZero.of_map (testToDerived X) ?_
    intro f
    exact DerivedCategory.TStructure.t.zero f (k - 1) (k + 1) (by omega)
  · refine HomZero.of_map (testToDerived X) ?_
    intro f
    obtain ⟨c, hc⟩ := testToDerived_isGE (D.obj M)
    exact SemisimpleDerived.hom_eq_zero_of_isGE_of_isLE realSheaf_injective
      (k + 1) (k - 1) c (by omega) f

/-- Middle and outer point summands are automatically orthogonal. -/
theorem point_middle_outer_homZero (D : Duality (TestCategory X)) (P : TestCategory X)
    (eP : (testInclusion X).obj P ≅ realConstantComplex X) (k : ℤ)
    (eD : D.obj P ≅ P⟦-(2 * k)⟧) (H L M : TestCategory X)
    [((testToDerived X).obj H).IsGE k]
    [((testToDerived X).obj H).IsLE k]
    [((testToDerived X).obj L).IsLE (k - 1)]
    [((testToDerived X).obj M).IsGE (k + 1)] : HomZero H (D.obj (L ⊞ M)) := by
  have hDHge : ((testToDerived X).obj (D.obj H)).IsGE k := by
    convert point_dual_isGE_of_isLE D P eP (2 * k) eD H k using 1 <;> omega
  have hDHle : ((testToDerived X).obj (D.obj H)).IsLE k := by
    convert point_dual_isLE_of_isGE D P eP (2 * k) eD H k using 1 <;> omega
  letI := hDHge
  letI := hDHle
  apply HomZero.dual D
  intro f
  apply biprod.hom_ext'
  · apply (testToDerived X).map_injective
    rw [comp_zero, Functor.map_zero]
    exact DerivedCategory.TStructure.t.zero ((testToDerived X).map (biprod.inl ≫ f))
      (k - 1) k (by omega)
  · apply (testToDerived X).map_injective
    rw [comp_zero, Functor.map_zero]
    exact SemisimpleDerived.hom_eq_zero_of_isGE_of_isLE realSheaf_injective
      (k + 1) k k (by omega) ((testToDerived X).map (biprod.inr ≫ f))

/-- The even-degree point calculation reduces each actual integral form to
an actual nonsingular symmetric form on its middle cohomological summand. -/
theorem point_form_wittClass_eq_middle (D : Duality (TestCategory X)) (P : TestCategory X)
    (eP : (testInclusion X).obj P ≅ realConstantComplex X) (k : ℤ)
    (eD : D.obj P ≅ P⟦-(2 * k)⟧) (A : D.Form) :
    ∃ B : D.Form, ((testToDerived X).obj B.obj).IsGE k ∧
      ((testToDerived X).obj B.obj).IsLE k ∧ wittClass D A = wittClass D B := by
  obtain ⟨H, L, M, e, hHge, hHle, hL, hM⟩ := point_split_middle A.obj k
  letI := hHge
  letI := hHle
  letI := hL
  letI := hM
  obtain ⟨B, E, eB, eE, hsum⟩ := forms_of_orthogonal_biprod D A e
    (point_middle_outer_homZero D P eP k eD H L M _)
  have hE : E.IsNeutral := point_outer_form_isNeutral D P eP k eD E L M eE
  refine ⟨B, ?_, ?_, ?_⟩
  · exact DerivedCategory.TStructure.t.isGE_of_iso ((testToDerived X).mapIso eB.symm) k
  · exact DerivedCategory.TStructure.t.isLE_of_iso ((testToDerived X).mapIso eB.symm) k
  · rw [nativeWittClass_orthogonal D hsum, nativeWittClass_neutral D hE, add_zero]

end
end Submission.Lib.HS304PointWitt
