import Submission.Obl.hs304_sheet_projector_conjugacy.RestrictedOrbit

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory TopologicalSpace Opposite
open Submission.Lib.HS304TestTopology

noncomputable section

/-- Equality of phases on an open set gives equality of the actual
restricted coefficient maps, with their original section domains. -/
theorem coefficientMultiplier_eq_on_open {X : TopCat.{0}}
    (u v : LocallyConstant X Circle) (U : Opens X)
    (h : ∀ x : X, x ∈ U → u x = v x) :
    (coefficientRestriction ℂ U).map (complexCoefficientMultiplier X u).hom =
      (coefficientRestriction ℂ U).map (complexCoefficientMultiplier X v).hom := by
  apply (TopCat.Sheaf.forget (ModuleCat.{0} ℂ) (TopCat.of U)).map_injective
  ext O s
  change LocallyConstant ((openInclusion_isOpenEmbedding U).functor.obj O) ℂ at s
  apply LocallyConstant.ext
  intro x
  change (u x.1 : ℂ) * s x = (v x.1 : ℂ) * s x
  rw [h x.1 (by
    obtain ⟨y, hy, he⟩ := x.2
    change (y : X) = x.1 at he
    exact he ▸ y.2)]

/-- A locally constant coefficient multiplier is locally the exact
constant circle multiplier, ready for degree-zero isometry gluing. -/
theorem coefficientMultiplier_locally_constant {X : TopCat.{0}}
    (u : LocallyConstant X Circle) (x : X) :
    ∃ U : Opens X, x ∈ U ∧
      (coefficientRestriction ℂ U).map (complexCoefficientMultiplier X u).hom =
        (coefficientRestriction ℂ U).map
          (complexCoefficientMultiplier X (LocallyConstant.const X (u x))).hom := by
  obtain ⟨V, hV, hxV, huV⟩ := u.isLocallyConstant.exists_open x
  refine ⟨⟨V, hV⟩, hxV, coefficientMultiplier_eq_on_open u _ ⟨V, hV⟩ ?_⟩
  intro y hy
  exact huV y hy

end
end Submission.Obl.hs304_sheet_projector_conjugacy
