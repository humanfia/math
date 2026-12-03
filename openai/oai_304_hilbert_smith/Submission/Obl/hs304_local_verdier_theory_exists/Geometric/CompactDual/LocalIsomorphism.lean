-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/LocalIsomorphism.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.Stalks
import Mathlib.CategoryTheory.Sites.ConstantSheaf

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section

variable {K : Type} [Field K] {X : TopCat.{0}}

/-- A presheaf map invertible on arbitrarily small neighborhoods at every
point is invertible on all stalks. The good neighborhoods need not contain
every smaller open set. -/
theorem presheafStalkMap_isIso_of_neighborhood_isIso
    {P Q : X.Presheaf (ModuleCat.{0} K)} (α : P ⟶ Q)
    (h : ∀ (x : X) (V : Opens X), x ∈ V → ∃ U : Opens X, x ∈ U ∧ U ≤ V ∧
      IsIso (α.app (op U))) (x : X) :
    IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} K) x).map α) := by
  let B : Set (Opens X) := {U | IsIso (α.app (op U))}
  have hB : Opens.IsBasis B := by
    rw [Opens.isBasis_iff_nbhd]
    intro V x hxV
    obtain ⟨U, hxU, hUV, hU⟩ := h x V hxV
    exact ⟨U, hU, hxU, hUV⟩
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨TopCat.Presheaf.stalkFunctor_map_injective_of_isBasis hB
    (fun U hU => (ConcreteCategory.isIso_iff_bijective _).mp hU |>.1) x, ?_⟩
  intro t
  obtain ⟨U, hxU, hU, s, rfl⟩ := Q.exists_mem_germ_eq_of_isBasis hB x t
  obtain ⟨v, hv⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp hU).2 s
  refine ⟨P.germ U x hxU v, ?_⟩
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, hv]

/-- The same cofinal local criterion makes the actual sheafification map
invertible, through the actual sheafification-unit stalk isomorphisms. -/
theorem sheafificationMap_isIso_of_neighborhood_isIso
    {P Q : X.Presheaf (ModuleCat.{0} K)} (α : P ⟶ Q)
    (h : ∀ (x : X) (V : Opens X), x ∈ V → ∃ U : Opens X, x ∈ U ∧ U ≤ V ∧
      IsIso (α.app (op U))) :
    IsIso ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)).map α) := by
  have hs : ∀ x : X, IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} K) x).map
      ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)).map α).hom) := by
    intro x
    let S := TopCat.Presheaf.stalkFunctor (ModuleCat.{0} K) x
    let J := Opens.grothendieckTopology X
    have := presheafStalkMap_isIso_of_neighborhood_isIso α h x
    have := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{0} K) P
    have := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{0} K) Q
    have he : S.map (toSheafify J P) ≫ S.map (sheafifyMap J α) =
        S.map α ≫ S.map (toSheafify J Q) := by
      rw [← S.map_comp, ← S.map_comp, toSheafify_naturality]
    have : IsIso (S.map (toSheafify J P) ≫ S.map (sheafifyMap J α)) := by
      rw [he]
      infer_instance
    exact IsIso.of_isIso_comp_left (S.map (toSheafify J P)) _
  exact TopCat.Presheaf.isIso_of_stalkFunctor_map_iso _

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
