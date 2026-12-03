-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/ModuleFlasqueExactness.lean.
-- Original provenance comments are retained below.
import Submission.Lib.HS304SheafCharacters.ModuleSheafExactSections
import Mathlib.CategoryTheory.Sites.Whiskering
import Mathlib.Topology.Sheaves.Flasque

/-! Apply Mathlib's flasque-section theorem to module sheaves by forgetting scalars. -/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Submission.Lib.HS304SheafCharacters

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable (K : Type) [Field K] (X : TopCat.{0})

def moduleSheafForgetAdd : TopCat.Sheaf (ModuleCat.{0} K) X ⥤
    TopCat.Sheaf AddCommGrpCat.{0} X :=
  sheafCompose (Opens.grothendieckTopology X) (forget₂ (ModuleCat.{0} K) AddCommGrpCat.{0})

scoped instance moduleSheafForgetAdd_additive : (moduleSheafForgetAdd K X).Additive where
  map_add := rfl

/-- Forgetting scalars preserves left exact sheaf sequences, since all
the underlying limits are calculated sectionwise. -/
theorem moduleSheafForgetAdd_preservesFiniteLimits :
    PreservesFiniteLimits (moduleSheafForgetAdd K X) := by
  let F := moduleSheafForgetAdd K X
  let G := sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}
  have : G.Full := (fullyFaithfulSheafToPresheaf _ _).full
  have : G.Faithful := (fullyFaithfulSheafToPresheaf _ _).faithful
  have : PreservesLimitsOfSize.{0, 0}
      (sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)) := by infer_instance
  have : PreservesLimitsOfSize.{0, 0} (F ⋙ G) :=
    inferInstanceAs (PreservesLimitsOfSize.{0, 0}
      (sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K) ⋙
        (Functor.whiskeringRight (Opens X)ᵒᵖ (ModuleCat.{0} K) AddCommGrpCat.{0}).obj
          (forget₂ (ModuleCat.{0} K) AddCommGrpCat.{0})))
  have : PreservesLimitsOfSize.{0, 0} F :=
    preservesLimits_of_reflects_of_preserves F G
  infer_instance

theorem moduleSheafForgetAdd_shortExact
    (S : ShortComplex (TopCat.Sheaf (ModuleCat.{0} K) X)) (hS : S.ShortExact) :
    (S.map (moduleSheafForgetAdd K X)).ShortExact := by
  let F := moduleSheafForgetAdd K X
  have : F.Additive := moduleSheafForgetAdd_additive K X
  have : PreservesFiniteLimits F := moduleSheafForgetAdd_preservesFiniteLimits K X
  have hg : TopCat.Presheaf.IsLocallySurjective S.g.hom :=
    (TopCat.Sheaf.isLocallySurjective_iff_epi _).mpr hS.epi_g
  have hg' : TopCat.Presheaf.IsLocallySurjective (F.map S.g).hom := by
    apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
    intro U t x hx
    obtain ⟨V, hVU, ⟨s, hs⟩, hxV⟩ :=
      (TopCat.Presheaf.isLocallySurjective_iff _).mp hg U t x hx
    exact ⟨V, hVU, ⟨s, hs⟩, hxV⟩
  have hleft := (((Functor.preservesFiniteLimits_tfae F).out 2 4 rfl rfl).mpr
    (inferInstance : PreservesFiniteLimits F)) S ⟨hS.exact, hS.mono_f⟩
  exact
    { exact := hleft.1
      mono_f := hleft.2
      epi_g := (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp hg' }

theorem moduleSheaf_isFlasque_iff_forgetAdd (F : TopCat.Sheaf (ModuleCat.{0} K) X) :
    TopCat.Sheaf.IsFlasque F ↔
      TopCat.Sheaf.IsFlasque ((moduleSheafForgetAdd K X).obj F) := by
  constructor
  · intro h
    refine ⟨fun {U V} i => ?_⟩
    exact (AddCommGrpCat.epi_iff_surjective _).mpr
      ((ModuleCat.epi_iff_surjective _).mp (h.epi i))
  · intro h
    refine ⟨fun {U V} i => ?_⟩
    exact (ModuleCat.epi_iff_surjective _).mpr
      ((AddCommGrpCat.epi_iff_surjective _).mp (h.epi i))

/-- Mathlib's flasque-kernel theorem gives surjectivity on every module
of sections, on arbitrary spaces. -/
theorem moduleSheaf_epi_sections_of_flasque_kernel
    (S : ShortComplex (TopCat.Sheaf (ModuleCat.{0} K) X)) (hS : S.ShortExact)
    [TopCat.Sheaf.IsFlasque S.X₁] (U : Opens X) : Epi (S.g.hom.app (op U)) := by
  let T := S.map (moduleSheafForgetAdd K X)
  have : TopCat.Sheaf.IsFlasque T.X₁ :=
    (moduleSheaf_isFlasque_iff_forgetAdd K X _).mp inferInstance
  have hg : Epi (T.g.hom.app (op U)) :=
    TopCat.Sheaf.IsFlasque.epi_of_shortExact (moduleSheafForgetAdd_shortExact K X S hS)
  exact (ModuleCat.epi_iff_surjective _).mpr
    ((AddCommGrpCat.epi_iff_surjective _).mp hg)

theorem moduleSheaf_isFlasque_of_shortExact
    (S : ShortComplex (TopCat.Sheaf (ModuleCat.{0} K) X)) (hS : S.ShortExact)
    [TopCat.Sheaf.IsFlasque S.X₁] [TopCat.Sheaf.IsFlasque S.X₂] :
    TopCat.Sheaf.IsFlasque S.X₃ := by
  let T := S.map (moduleSheafForgetAdd K X)
  have : TopCat.Sheaf.IsFlasque T.X₁ :=
    (moduleSheaf_isFlasque_iff_forgetAdd K X _).mp inferInstance
  have : TopCat.Sheaf.IsFlasque T.X₂ :=
    (moduleSheaf_isFlasque_iff_forgetAdd K X _).mp inferInstance
  exact (moduleSheaf_isFlasque_iff_forgetAdd K X _).mpr
    (TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂
      (moduleSheafForgetAdd_shortExact K X S hS))

end

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
