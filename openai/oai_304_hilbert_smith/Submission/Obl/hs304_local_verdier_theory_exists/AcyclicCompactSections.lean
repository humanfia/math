-- Adapted from this LOT tree, o180, session x0660, commit
-- 14b55e2317c5203dac93e6e253d5756baf8bd198,
-- Submission/Obl/hs304_local_verdier_construction/AcyclicCompactSections.lean.
import Submission.Obl.hs304_local_verdier_theory_exists.CompactSectionDimension

/-! Compact sections preserve acyclicity of flabby complexes with arbitrary bounds. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt
open CompactSectionModels

noncomputable section

variable {X : TopCat.{0}}

local instance acyclicCompactSectionsAdditive (U : Opens X) :
    (compactSectionsFunctor (R := ℝ) U).Additive := compactSectionsFunctor_additive U

/-- Finite dimension removes every boundedness restriction from the
acyclicity-preservation assertion on flabby complexes. -/
theorem compactSections_map_acyclic
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (N : ℕ) (φ : X → (Fin N → ℝ)) (hφ : Continuous φ) (hinj : Function.Injective φ)
    (I : CochainComplex (RealSheaf X) ℤ)
    (hfl : ∀ n : ℤ, (I.X n).IsFlasque) (hI : I.Acyclic) (U : Opens X) :
    (((compactSectionsFunctor (R := ℝ) U).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I).Acyclic := by
  let F := (compactSectionsFunctor (R := ℝ) U).mapHomologicalComplex (ComplexShape.up ℤ)
  intro r
  let q : ℤ := (N : ℤ) + 3
  let a : ℤ := r - q
  have hfl' : ∀ i : ℤ, ((I⟦a⟧).X i).IsFlasque := by
    intro i
    change (I.X (i + a)).IsFlasque
    exact hfl (i + a)
  have hI' : (I⟦a⟧).Acyclic := by
    intro i
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact (hI (a + i)).isZero_homology.of_iso
      (((HomologicalComplex.homologyFunctor (RealSheaf X) (ComplexShape.up ℤ) 0).shiftIso
        a i (a + i) rfl).app I)
  have hq : (F.obj (I⟦a⟧)).ExactAt q :=
    compactSections_complex_exactAt N φ hφ hinj (I⟦a⟧) hfl'
      (fun i _ => hI' i) q (by dsimp [q]; omega) U
  let e₁ := (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℝ) (ComplexShape.up ℤ) q).mapIso
    ((F.commShiftIso a).app I)
  let e₂ := ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℝ) (ComplexShape.up ℤ) 0).shiftIso
    a q r (by dsimp [a]; omega)).app (F.obj I)
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
    (hq.isZero_homology.of_iso (e₁ ≪≫ e₂).symm)

end
end Submission.Obl.hs304_local_verdier_theory_exists
