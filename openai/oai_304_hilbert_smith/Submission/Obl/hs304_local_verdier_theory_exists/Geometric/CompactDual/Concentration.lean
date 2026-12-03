-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/Concentration.lean.
-- Original source attributions are retained below.
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits

noncomputable section

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- Mathlib's full-derived single-degree recognition, with its surviving
cohomology object retained as the coefficient object. -/
def derivedConcentratedIsoSingle (A : DerivedCategory C) (r : ℤ)
    (h : ∀ s : ℤ, s ≠ r → IsZero ((DerivedCategory.homologyFunctor C s).obj A)) :
    A ≅ (DerivedCategory.singleFunctor C r).obj ((DerivedCategory.homologyFunctor C r).obj A) := by
  apply Classical.choice
  have : A.IsGE r := by
    rw [DerivedCategory.isGE_iff]
    intro s hs
    exact h s (by omega)
  have : A.IsLE r := by
    rw [DerivedCategory.isLE_iff]
    intro s hs
    exact h s (by omega)
  obtain ⟨F, ⟨eF⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE A r
  let eH := (DerivedCategory.homologyFunctor C r).mapIso eF ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso C r).app F
  exact ⟨eF ≪≫ (DerivedCategory.singleFunctor C r).mapIso eH.symm⟩

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
