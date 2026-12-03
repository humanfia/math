-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/ModuleFlabbyExact.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.LeftExact
import Mathlib.Topology.Sheaves.Flasque

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section

variable {K : Type} [Field K] {X : TopCat.{0}}

def moduleSheafForgetAdd : X.Sheaf (ModuleCat.{0} K) ⥤ X.Sheaf AddCommGrpCat.{0} :=
  sheafCompose (Opens.grothendieckTopology X) (forget₂ (ModuleCat.{0} K) AddCommGrpCat.{0})

local instance moduleFlabbyForgetAdditive : (moduleSheafForgetAdd (K := K) (X := X)).Additive where
  map_add := by intro F G a b; rfl

theorem moduleSheafForgetAdd_preservesFiniteLimits :
    PreservesFiniteLimits (moduleSheafForgetAdd (K := K) (X := X)) := by
  let H := moduleSheafForgetAdd (K := K) (X := X)
  let G := sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}
  have : ReflectsFiniteLimits G := by dsimp [G]; infer_instance
  have : PreservesFiniteLimits (H ⋙ G) := by
    change PreservesFiniteLimits (sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K) ⋙
      (Functor.whiskeringRight (Opens X)ᵒᵖ (ModuleCat.{0} K) AddCommGrpCat.{0}).obj
        (forget₂ (ModuleCat.{0} K) AddCommGrpCat.{0}))
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves H G

theorem moduleSheafForgetAdd_preservesEpimorphisms :
    (moduleSheafForgetAdd (K := K) (X := X)).PreservesEpimorphisms where
  preserves g := by
    intro hg
    apply (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
    have h := (TopCat.Presheaf.isLocallySurjective_iff g.hom).mp
      ((TopCat.Sheaf.isLocallySurjective_iff_epi g).mpr inferInstance)
    apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
    intro U s x hx
    obtain ⟨V, hVU, ⟨t, ht⟩, hxV⟩ := h U s x hx
    exact ⟨V, hVU, ⟨t, ht⟩, hxV⟩

theorem moduleSheafForgetAdd_shortExact {S : ShortComplex (X.Sheaf (ModuleCat.{0} K))}
    (hS : S.ShortExact) : (S.map moduleSheafForgetAdd).ShortExact := by
  have hlim := moduleSheafForgetAdd_preservesFiniteLimits (K := K) (X := X)
  letI := moduleSheafForgetAdd_preservesEpimorphisms (K := K) (X := X)
  have he := ((Functor.preservesFiniteLimits_tfae
    (moduleSheafForgetAdd (K := K) (X := X))).out 4 1 rfl rfl).mp hlim S hS
  have : Epi S.g := hS.epi_g
  refine { exact := he.1, mono_f := he.2, epi_g := ?_ }
  change Epi ((moduleSheafForgetAdd (K := K) (X := X)).map S.g)
  infer_instance

theorem moduleSheafForgetAdd_isFlasque (F : X.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] : TopCat.Sheaf.IsFlasque (moduleSheafForgetAdd.obj F) where
  epi e := by
    apply (AddCommGrpCat.epi_iff_surjective _).mpr
    exact (ModuleCat.epi_iff_surjective (F.obj.map e)).mp
      (TopCat.Presheaf.IsFlasque.epi (F := F.obj) e)

theorem moduleSheaf_isFlasque_of_forgetAdd (F : X.Sheaf (ModuleCat.{0} K))
    (hF : TopCat.Sheaf.IsFlasque (moduleSheafForgetAdd.obj F)) : TopCat.Sheaf.IsFlasque F where
  epi e := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    exact (AddCommGrpCat.epi_iff_surjective
      ((moduleSheafForgetAdd.obj F).obj.map e)).mp
        (TopCat.Presheaf.IsFlasque.epi (F := (moduleSheafForgetAdd.obj F).obj) e)

/-- A flabby kernel makes ordinary module-sheaf sections right exact. -/
theorem moduleSheaf_sections_surjective_of_flabby_kernel
    {S : ShortComplex (X.Sheaf (ModuleCat.{0} K))} (hS : S.ShortExact)
    [TopCat.Sheaf.IsFlasque S.X₁] (U : Opens X) : Function.Surjective (S.g.hom.app (op U)) := by
  let T := S.map moduleSheafForgetAdd
  have hT : T.ShortExact := moduleSheafForgetAdd_shortExact hS
  letI : TopCat.Sheaf.IsFlasque T.X₁ := moduleSheafForgetAdd_isFlasque S.X₁
  have he : Epi (T.g.hom.app (op U)) := TopCat.Sheaf.IsFlasque.epi_of_shortExact (U := U) hT
  intro s
  obtain ⟨t, ht⟩ := (AddCommGrpCat.epi_iff_surjective _).mp he s
  exact ⟨t, ht⟩

theorem moduleSheaf_quotient_isFlasque {S : ShortComplex (X.Sheaf (ModuleCat.{0} K))}
    (hS : S.ShortExact) [TopCat.Sheaf.IsFlasque S.X₁] [TopCat.Sheaf.IsFlasque S.X₂] :
    TopCat.Sheaf.IsFlasque S.X₃ := by
  let T := S.map moduleSheafForgetAdd
  have hT : T.ShortExact := moduleSheafForgetAdd_shortExact hS
  letI : TopCat.Sheaf.IsFlasque T.X₁ := moduleSheafForgetAdd_isFlasque S.X₁
  letI : TopCat.Sheaf.IsFlasque T.X₂ := moduleSheafForgetAdd_isFlasque S.X₂
  apply moduleSheaf_isFlasque_of_forgetAdd S.X₃
  exact TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ hT

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
