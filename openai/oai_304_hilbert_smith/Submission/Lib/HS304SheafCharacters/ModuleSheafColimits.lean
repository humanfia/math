-- Adapted from: here:o004
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Topology.Sheaves.Limits

/-!
# Sheafification and colimits for module-valued sheaves

We supply the shape-wise instances explicitly before invoking Mathlib's
sheafification construction. This avoids repeatedly constructing the
underlying module limits while searching under universal quantifiers.
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

variable {K : Type} [Ring K] {X : TopCat.{0}}

scoped instance moduleSheaf_hasSheafify :
    HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} K) := by
  let J := Opens.grothendieckTopology X
  have : ∀ (P : (Opens X)ᵒᵖ ⥤ ModuleCat.{0} K) (U : Opens X) (S : J.Cover U),
      HasMultiequalizer (S.index P) := fun P U S =>
    @HasLimitsOfShape.has_limit _ _ _ _ (HasLimitsOfSize.has_limits_of_shape _) _
  have : ∀ U : Opens X, HasColimitsOfShape (J.Cover U)ᵒᵖ (ModuleCat.{0} K) :=
    fun U => HasColimitsOfSize.has_colimits_of_shape _
  have : ∀ U : Opens X,
      PreservesColimitsOfShape (J.Cover U)ᵒᵖ (forget (ModuleCat.{0} K)) := by
    intro U
    infer_instance
  have : ∀ {U : Opens X} (S : J.Cover U),
      PreservesLimitsOfShape (WalkingMulticospan S.shape) (forget (ModuleCat.{0} K)) := by
    intro U S
    infer_instance
  change HasSheafify J (ModuleCat.{0} K)
  infer_instance

scoped instance moduleSheaf_hasColimits : HasColimits (TopCat.Sheaf (ModuleCat.{0} K) X) :=
  inferInstanceAs (HasColimits
    (CategoryTheory.Sheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)))

end

end Submission.Lib.HS304SheafCharacters
