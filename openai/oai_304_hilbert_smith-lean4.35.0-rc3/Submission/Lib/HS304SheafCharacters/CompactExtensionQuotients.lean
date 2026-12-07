-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.CompactKernelLifts

/-!
# Quotients of sheaves with compact section extension

A section of a quotient lifts near a compact set when the kernel extends
compact sections. Extending that lift proves the quotient has the same
extension property.
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {X : TopCat.{0}} [T2Space X]

/-- Compact section extension passes to the quotient of an extending
sheaf by an extending kernel. -/
theorem hasCompactSectionExtension_of_shortExact
    (S : ShortComplex (TopCat.Sheaf (ModuleCat.{0} K) X)) (hS : S.ShortExact)
    (h₁ : HasCompactSectionExtension S.X₁)
    (h₂ : HasCompactSectionExtension S.X₂) : HasCompactSectionExtension S.X₃ := by
  intro U t C hC hCU
  obtain ⟨V, hVU, hCV, s, hs⟩ :=
    sheaf_lift_near_compact_of_kernel_extension S hS h₁ U t C hC hCU
  obtain ⟨a, W, hWV, hCW, ha⟩ := h₂ V s C hC hCV
  refine ⟨S.g.hom.app (op ⊤) a, W, hWV.trans hVU, hCW, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← S.g.hom.naturality,
    ConcreteCategory.comp_apply, ha]
  rw [← ConcreteCategory.comp_apply, S.g.hom.naturality,
    ConcreteCategory.comp_apply, hs]
  rw [← ConcreteCategory.comp_apply, ← S.X₃.obj.map_comp]
  rfl

end

end Submission.Lib.HS304SheafCharacters
