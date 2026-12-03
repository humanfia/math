-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/OpenExtensionSoft.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.OpenSoft
import Submission.Lib.HS304TestTopology.OpenRestriction
import Submission.Obl.hs304_compact_source_germ_calculus.Extension
import Submission.Obl.hs304_compact_source_bounded.LocalExactness

/-! Actual open extension by zero of a flabby real sheaf has compact section extension. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters
open Submission.Lib.HS304TestTopology

noncomputable section

variable {X : TopCat.{0}}

/-- Flabbiness of the actual sectionwise restriction gives every
restriction map from the corresponding ambient open. -/
theorem openRestriction_section_surjective (F : RealSheaf X) (U : Opens X)
    [hR : TopCat.Sheaf.IsFlasque ((coefficientRestriction ℝ U).obj F)]
    (W : Opens X) (hWU : W ≤ U) :
    Function.Surjective (F.obj.map (homOfLE hWU).op) := by
  let i := openInclusion U
  let hi := openInclusion_isOpenEmbedding U
  let P : Opens (TopCat.of U) := (Opens.map i).obj W
  have ht : hi.functor.obj ⊤ = U := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact y.property
    · intro hx; exact ⟨⟨x, hx⟩, trivial, rfl⟩
  have hP : hi.functor.obj P = W := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hWU hx⟩, hx, rfl⟩
  have he : Epi (((coefficientRestriction ℝ U).obj F).obj.map
      (homOfLE (le_top : P ≤ ⊤)).op) := hR.epi _
  change Epi (F.obj.map (hi.functor.map (homOfLE (le_top : P ≤ ⊤))).op) at he
  letI := he
  have he' : Epi (F.obj.map (eqToHom ht).op ≫
      F.obj.map (hi.functor.map (homOfLE (le_top : P ≤ ⊤))).op ≫
      F.obj.map (eqToHom hP.symm).op) := inferInstance
  have hcomp : F.obj.map (eqToHom ht).op ≫
      F.obj.map (hi.functor.map (homOfLE (le_top : P ≤ ⊤))).op ≫
      F.obj.map (eqToHom hP.symm).op = F.obj.map (homOfLE hWU).op := by
    rw [← F.obj.map_comp, ← F.obj.map_comp]
    congr 1
  apply (ModuleCat.epi_iff_surjective _).mp
  rw [hcomp] at he'
  exact he'

variable [T2Space X] [LocallyCompactSpace X]

/-- A sheaf flabby on an open set and zero on its complement is compact-extending. -/
theorem hasCompactSectionExtension_of_flasque_restriction (F : RealSheaf X) (U : Opens X)
    [TopCat.Sheaf.IsFlasque ((coefficientRestriction ℝ U).obj F)]
    (hzero : ∀ x : X, x ∉ U → IsZero (sheafStalk X F x)) :
    HasCompactSectionExtension F :=
  hasCompactSectionExtension_of_openFlabby F U (openRestriction_section_surjective F U) hzero

/-- Actual extension by zero of a flabby sheaf is compact-extending. -/
theorem openExtensionByZero_hasCompactSectionExtension (U : Opens X)
    (G : RealSheaf (TopCat.of U)) [TopCat.Sheaf.IsFlasque G] :
    HasCompactSectionExtension
      ((openExtensionByZero ℝ (openInclusion U) (openInclusion_isOpenEmbedding U)).obj G) := by
  let i := openInclusion U
  let hi := openInclusion_isOpenEmbedding U
  let E := openExtensionByZero ℝ i hi
  let adj := openExtensionRestrictionAdjunction ℝ i hi
  letI := Submission.Obl.hs304_compact_source_germ_calculus.extensionSh_unit_isIso i hi
  let e : G ≅ (coefficientRestriction ℝ U).obj (E.obj G) := asIso (adj.unit.app G)
  letI : TopCat.Sheaf.IsFlasque ((coefficientRestriction ℝ U).obj (E.obj G)) :=
    Submission.Obl.hs304_compact_source_bounded.moduleSheaf_isFlasque_of_retract
      (Retract.ofIso e.symm)
  apply hasCompactSectionExtension_of_flasque_restriction (E.obj G) U
  intro x hx
  exact Submission.Obl.hs304_compact_source_germ_calculus.extensionSh_stalk_isZero i hi G x
    (by rintro ⟨u, hu⟩; exact hx (hu ▸ u.property))

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
