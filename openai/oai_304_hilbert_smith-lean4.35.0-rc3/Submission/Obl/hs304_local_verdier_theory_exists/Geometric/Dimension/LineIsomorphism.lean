-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/LineIsomorphism.lean.
-- Original source attributions are retained below.
import Mathlib.Algebra.Category.ModuleCat.Basic
import Submission.Lib.HS304CategoricalForms.ScalarForms

/-! A nonzero map between two actual real lines is an isomorphism. -/

set_option autoImplicit false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open CategoryTheory CategoryTheory.Limits

noncomputable section

/-- This uses the given identifications of the actual source and target
with the real line, so it applies to the actual compact-cohomology modules. -/
theorem moduleLine_isIso_of_ne_zero {A B : ModuleCat.{0} ℝ}
    (a : A ≅ ModuleCat.of ℝ ℝ) (b : B ≅ ModuleCat.of ℝ ℝ) (f : A ⟶ B) (hf : f ≠ 0) :
    IsIso f := by
  let g := a.inv ≫ f ≫ b.hom
  have hg : g ≠ 0 := by
    intro h
    apply hf
    have he := congrArg (fun k => a.hom ≫ k ≫ b.inv) h
    simpa only [g, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
      Category.comp_id, comp_zero, zero_comp] using he
  let r : ℝ := g 1
  have he : g = r • 𝟙 (ModuleCat.of ℝ ℝ) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change g x = r * x
    calc
      g x = g (x • (1 : ℝ)) := by simp
      _ = x • g 1 := map_smul g.hom x (1 : ℝ)
      _ = r * x := mul_comm x r
  have hr : r ≠ 0 := by
    intro h
    apply hg
    rw [he, h, zero_smul]
  letI : IsIso g := by
    rw [he]
    change IsIso (Submission.Lib.HS304CategoricalForms.Duality.scalarIso r hr (ModuleCat.of ℝ ℝ)).hom
    infer_instance
  have hfg : a.hom ≫ g ≫ b.inv = f := by
    simp only [g, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← hfg]
  infer_instance

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
