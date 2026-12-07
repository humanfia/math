import Submission.Obl.hs304_local_verdier_theory_exists.RawCohomBounds
import Mathlib.CategoryTheory.Whiskering

/-! Apply the geometric bounds to a coefficient-model duality.
Only its specified underlying comparison to the actual raw sheaf functor
is used; evaluation remains the one supplied by the coefficient model.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open CompactSectionModels

noncomputable section

variable {X : TopCat.{0}} [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

local instance coefficientBoundsDerivedChoice : HasDerivedCategory (RealSheaf X) := derivedChoice X

local instance coefficientBoundsRawAdditive :
    (rawCompactDualFunctor (K := ℝ) (X := X)).Additive := rawCompactDualFunctor_additive

variable (P : ObjectProperty (RealSheaf X))
    (D : P.FullSubcategoryᵒᵖ ⥤ P.FullSubcategory) [D.Additive]
    (e : D ⋙ P.ι ≅ P.ι.op ⋙ rawCompactDualFunctor)

/-- The specified ordinary coefficient comparison gives a natural
comparison of the SAME opposite-degree cochain operations. -/
def coefficientModelDualComplexIso :
    contravariantComplexFunctor D ⋙ P.ι.mapHomologicalComplex (.up ℤ) ≅
      (P.ι.mapHomologicalComplex (.up ℤ)).op ⋙
        contravariantComplexFunctor rawCompactDualFunctor :=
  NatIso.ofComponents (fun K =>
    HomologicalComplex.Hom.isoOfComponents
      (fun n => e.app (op (K.unop.X (-n)))) (by
        intro i j hij
        exact (e.hom.naturality (K.unop.d (-j) (-i)).op).symm)) (by
    intro K L f
    ext n
    exact e.hom.naturality (f.unop.f (-n)).op)

variable (hfl : ∀ A : P.FullSubcategory, A.obj.IsFlasque)
    (N : ℕ) (φ : X → (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)

include e hfl N φ hφ hinj

/-- Any additive coefficient operation with the actual raw-dual comparison
preserves bounded cohomology on its flabby models, regardless of term bounds. -/
theorem coefficientModelDual_bounded
    (K : CochainComplex P.FullSubcategory ℤ)
    (hK : DerivedCategory.TStructure.t.bounded
      (DerivedCategory.Q.obj ((P.ι.mapHomologicalComplex (.up ℤ)).obj K))) :
    DerivedCategory.TStructure.t.bounded
      (DerivedCategory.Q.obj ((P.ι.mapHomologicalComplex (.up ℤ)).obj
        ((contravariantComplexFunctor D).obj (op K)))) := by
  let I := (P.ι.mapHomologicalComplex (.up ℤ)).obj K
  have hI (n : ℤ) : (I.X n).IsFlasque := hfl (K.X n)
  exact (DerivedCategory.TStructure.t.bounded).prop_of_iso
    (DerivedCategory.Q.mapIso ((coefficientModelDualComplexIso P D e).app (op K))).symm
    (rawCompactDualComplex_Q_bounded_of_bounded N φ hφ hinj I hI hK)

/-- Denominators for actual derived sheaves remain denominators under
the same coefficient-model operation. -/
theorem coefficientModelDual_inverts_denominators
    {K L : CochainComplex P.FullSubcategory ℤ} (f : K ⟶ L)
    (hf : IsIso (DerivedCategory.Q.map
      ((P.ι.mapHomologicalComplex (.up ℤ)).map f))) :
    IsIso (DerivedCategory.Q.map ((P.ι.mapHomologicalComplex (.up ℤ)).map
      ((contravariantComplexFunctor D).map f.op))) := by
  have hq : QuasiIso ((P.ι.mapHomologicalComplex (.up ℤ)).map f) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (RealSheaf X) _).mp hf
  have hK (n : ℤ) :
      (((P.ι.mapHomologicalComplex (.up ℤ)).obj K).X n).IsFlasque := hfl (K.X n)
  have hL (n : ℤ) :
      (((P.ι.mapHomologicalComplex (.up ℤ)).obj L).X n).IsFlasque := hfl (L.X n)
  have hraw := rawCompactDualComplex_map_quasiIso N φ hφ hinj
    ((P.ι.mapHomologicalComplex (.up ℤ)).map f) hK hL
  have hrawQ : IsIso (((P.ι.mapHomologicalComplex (.up ℤ)).op ⋙
      contravariantComplexFunctor rawCompactDualFunctor ⋙ DerivedCategory.Q).map f.op) := by
    dsimp
    infer_instance
  exact (NatIso.isIso_map_iff
    (Functor.isoWhiskerRight (coefficientModelDualComplexIso P D e) DerivedCategory.Q)
    f.op).mpr hrawQ

end
end Submission.Obl.hs304_local_verdier_theory_exists
