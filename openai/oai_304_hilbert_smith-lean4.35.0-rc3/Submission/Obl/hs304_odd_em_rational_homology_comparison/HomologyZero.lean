import Mathlib
import ChallengeDeps

/-!
# The homology comparison in degree zero

The augmentation is natural and invertible on path connected spaces. It
follows that every continuous map between such spaces induces an isomorphism
in degree zero, for any coefficients in a category with homology.
-/

namespace Submission.Obl.hs304_odd_em_rational_homology_comparison

open CategoryTheory AlgebraicTopology
open scoped Simplicial

universe w v u

variable {C : Type u} [Category.{v} C] [Limits.HasCoproducts.{w} C]
  [Preadditive C] [CategoryWithHomology C]

/-- Naturality of the augmentation of simplicial homology in degree zero. -/
theorem simplicialHomology_zero_augmentation_naturality {X Y : SSet.{w}}
    (f : X ⟶ Y) (R : C) :
    SSet.homologyMap f R 0 ≫ Y.homology₀ε R = X.homology₀ε R := by
  let K := X.chainComplex R
  let a := K.liftCycles (i := 0) (𝟙 _) 0 (by simp) (by simp)
  have ha : a ≫ K.iCycles 0 = 𝟙 _ := by simp [a]
  have ha' : a = inv (K.iCycles 0) := by
    apply (cancel_mono (K.iCycles 0)).mp
    simpa using ha
  have : Epi a := by rw [ha']; infer_instance
  rw [← cancel_epi (K.homologyπ 0), ← cancel_epi a]
  dsimp only [a, K]
  rw [HomologicalComplex.homologyπ_naturality_assoc]
  rw [HomologicalComplex.liftCycles_comp_cyclesMap_assoc]
  apply SSet.chainComplex_hom_ext
  intro x
  simp only [HomologicalComplex.comp_liftCycles_assoc, Category.comp_id, Category.id_comp,
    SSet.ι_chainComplexMap_f, SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε]

/-- Naturality of the augmentation of singular homology in degree zero. -/
theorem singularHomology_zero_augmentation_naturality {X Y : TopCat.{w}}
    (f : X ⟶ Y) (R : C) :
    ((singularHomologyFunctor C 0).obj R).map f ≫ Y.singularHomology₀ε R =
      X.singularHomology₀ε R :=
  simplicialHomology_zero_augmentation_naturality (TopCat.toSSet.map f) R

/-- A map between path connected spaces induces an isomorphism on `H₀`. -/
theorem singularHomology_zero_map_isIso {X Y : TopCat.{w}}
    [PathConnectedSpace X] [PathConnectedSpace Y] (f : X ⟶ Y) (R : C) :
    IsIso (((singularHomologyFunctor C 0).obj R).map f) := by
  rw [← isIso_comp_right_iff _ (Y.singularHomology₀ε R),
    singularHomology_zero_augmentation_naturality f R]
  infer_instance

end Submission.Obl.hs304_odd_em_rational_homology_comparison
