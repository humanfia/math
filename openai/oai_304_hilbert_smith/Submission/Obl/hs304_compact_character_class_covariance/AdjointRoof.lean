-- Adapted from o166/x0611, commit 9a49fc9, Submission/Obl/hs304_concrete_character_measures/AdjointRoof.lean.
import Mathlib.CategoryTheory.Adjunction.Basic

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory

noncomputable section

/-- A source roof lifts a target class through the same denominator.
The map into the roof target is arbitrary, so no fixed source vector
or normalization of that vector is required. -/
theorem targetClass_of_sourceRoof
    {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {P : C} {A B M : D} (g : P ⟶ R.obj A)
    (p : L.obj P ⟶ B) (a : B ⟶ A)
    (hgp : (adj.homEquiv P A).symm g = p ≫ a)
    (s : M ⟶ B) (t : M ⟶ A) [IsIso s] (hts : t = s ≫ a) :
    ∃ v : P ⟶ R.obj M,
      v ≫ R.map t = g ∧ v ≫ R.map s = adj.homEquiv P B p := by
  have ht : (p ≫ inv s) ≫ t = (adj.homEquiv P A).symm g := by
    rw [hts]
    simpa only [Category.assoc, IsIso.inv_hom_id_assoc] using hgp.symm
  refine ⟨adj.homEquiv P M (p ≫ inv s), ?_, ?_⟩
  · rw [← adj.homEquiv_naturality_right, ht, Equiv.apply_symm_apply]
  · rw [← adj.homEquiv_naturality_right]
    simp

end
end Submission.Obl.hs304_compact_character_class_covariance
