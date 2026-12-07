-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/FlabbyComplex.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.Acyclic
import Submission.Lib.HS304SheafCharacters.DerivedExtensionClass
import Submission.Lib.HS304SheafCharacters.SheafProductSections

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

variable {K : Type} [Field K] {X : TopCat.{0}}

theorem sheaf_isFlasque_biprod (F G : X.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] [TopCat.Sheaf.IsFlasque G] :
    TopCat.Sheaf.IsFlasque (F ⊞ G) := by
  let H : Bool → X.Sheaf (ModuleCat.{0} K) := fun b => if b then G else F
  letI : TopCat.Sheaf.IsFlasque (∏ᶜ H) :=
    Submission.Lib.HS304SheafCharacters.sheafProduct_isFlasque H (by
      intro b
      cases b <;> dsimp [H] <;> infer_instance)
  let i : F ⊞ G ⟶ ∏ᶜ H := Pi.lift (fun b => match b with
    | false => biprod.fst
    | true => biprod.snd)
  let r : ∏ᶜ H ⟶ F ⊞ G := biprod.lift (Pi.π H false) (Pi.π H true)
  exact sheaf_isFlasque_of_retract i r (by
    apply biprod.hom_ext <;> simp [i, r])

variable [T2Space X]

local instance compactFlabbyComplexAdditive (U : Opens X) :
    (compactSectionsFunctor (R := K) U).Additive := compactSectionsFunctor_additive U

/-- Compact sections preserve bounded below acyclic complexes of flabby sheaves. -/
theorem compactSections_map_bounded_acyclic
    (U : Opens X) (L : CochainComplex (X.Sheaf (ModuleCat.{0} K)) ℤ)
    (b : ℤ) [L.IsStrictlyGE b] (hL : L.Acyclic)
    (hF : ∀ n : ℤ, TopCat.Sheaf.IsFlasque (L.X n)) :
    (((compactSectionsFunctor U).mapHomologicalComplex (.up ℤ)).obj L).Acyclic := by
  apply Submission.Lib.HS304SheafCharacters.map_bounded_acyclic_of_extensionClass
    (compactSectionsFunctor U) TopCat.Sheaf.IsFlasque
    (fun A hA => by letI := hA.injective; exact injectiveSheaf_isFlasque A)
    (fun S hS h₁ h₂ => by
      letI := h₁
      letI := h₂
      exact moduleSheaf_quotient_isFlasque hS)
    (fun S hS h₁ => by
      letI := h₁
      exact compactSections_shortExact_of_flabby_kernel hS U) L b hL hF

/-- The actual compact-section right-derived unit is invertible on flabby complexes. -/
theorem compactDerivedSectionsUnit_flabby_isIso
    [HasDerivedCategory (X.Sheaf (ModuleCat.{0} K))] [HasDerivedCategory (ModuleCat.{0} K)]
    (U : Opens X) (L : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} K)))
    (hL : ∀ n : ℤ, TopCat.Sheaf.IsFlasque (L.obj.X n)) :
    IsIso ((compactDerivedSectionsUnit U).app L) := by
  apply Submission.Lib.HS304SheafCharacters.rightDerivedFunctorPlusUnit_isIso_of_extensionClass
    (compactSectionsFunctor U) TopCat.Sheaf.IsFlasque
    (fun e h => by
      letI := h
      exact sheaf_isFlasque_of_retract e.inv e.hom e.inv_hom_id)
    (fun A hA => by letI := hA; exact injectiveSheaf_isFlasque A)
    (fun A B hA hB => by
      letI := hA
      letI := hB
      exact sheaf_isFlasque_biprod A B)
    (fun S hS h₁ h₂ => by
      letI := h₁
      letI := h₂
      exact moduleSheaf_quotient_isFlasque hS)
    (fun S hS h₁ => by
      letI := h₁
      exact compactSections_shortExact_of_flabby_kernel hS U) L hL

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
