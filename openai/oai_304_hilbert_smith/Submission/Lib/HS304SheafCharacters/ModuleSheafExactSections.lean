-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.SheafCharacters
import Mathlib.Topology.Sheaves.Limits
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Left exactness on concrete module-sheaf sections

A short exact sheaf sequence gives the expected kernel/image equality
on sections over any open set. Surjectivity on the last section module
is not asserted; this is the lifting fact for differences of local lifts.
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {X : TopCat.{0}}

/-- A section in the middle kernel lifts through the first map of a left-exact
module-sheaf sequence. -/
theorem moduleSheaf_sections_exact_of_left_exact
    {S : ShortComplex (TopCat.Sheaf (ModuleCat.{0} K) X)}
    (hS : S.Exact) (hf : Mono S.f) (U : Opens X) (s : S.X₂.obj.obj (op U))
    (h : S.g.hom.app (op U) s = 0) :
    ∃ t : S.X₁.obj.obj (op U), S.f.hom.app (op U) t = s := by
  let E : TopCat.Sheaf (ModuleCat.{0} K) X ⥤ ModuleCat.{0} K :=
    sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K) ⋙
      (evaluation (Opens X)ᵒᵖ (ModuleCat.{0} K)).obj (op U)
  have : E.Additive := ⟨rfl⟩
  have : PreservesLimitsOfSize.{0, 0}
      (sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)) := by infer_instance
  have : PreservesLimitsOfSize.{0, 0}
      ((evaluation (Opens X)ᵒᵖ (ModuleCat.{0} K)).obj (op U)) := by infer_instance
  have : PreservesLimitsOfSize.{0, 0} E := comp_preservesLimits _ _
  have : PreservesFiniteLimits E := by infer_instance
  have he : (S.map E).Exact :=
    ((((Functor.preservesFiniteLimits_tfae E).out 2 4 rfl rfl).mpr
      (inferInstance : PreservesFiniteLimits E)) S ⟨hS, hf⟩).left
  exact (ShortComplex.moduleCat_exact_iff (S.map E)).mp he s h

end

end Submission.Lib.HS304SheafCharacters
