-- Adapted from this LOT tree, o164, session x0609, commit
-- 33954bf9a009ec7e607466f4a4f89aff5526a621,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/Flasque.lean.
-- Shared source pending HS304CompactSections acceptance; retain its original source comments.
import Submission.Lib.HS304SheafCharacters.GodementFlasque
import Submission.Obl.hs304_compact_source_bounded.LocalExactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory Opposite TopologicalSpace

noncomputable section

variable {R : Type} [Ring R] {X : TopCat.{0}}

theorem sheaf_isFlasque_of_retract {F G : X.Sheaf (ModuleCat.{0} R)}
    (i : F ⟶ G) (r : G ⟶ F) (hir : i ≫ r = 𝟙 F) [TopCat.Sheaf.IsFlasque G] :
    TopCat.Sheaf.IsFlasque F where
  epi {U V} e := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro s
    have he : Epi (G.obj.map e) := TopCat.Presheaf.IsFlasque.epi (F := G.obj) e
    obtain ⟨t, ht⟩ := (ModuleCat.epi_iff_surjective (G.obj.map e)).mp he (i.hom.app V s)
    refine ⟨r.hom.app U t, ?_⟩
    calc
      F.obj.map e (r.hom.app U t) = r.hom.app V (G.obj.map e t) :=
        (ConcreteCategory.congr_hom (r.hom.naturality e) t).symm
      _ = r.hom.app V (i.hom.app V s) := congrArg (r.hom.app V) ht
      _ = s := by
        have h := congrArg (fun a : F ⟶ F => a.hom.app V s) hir
        exact h

/-- Injective module sheaves are flabby, using the accepted Godement presentation. -/
theorem injectiveSheaf_isFlasque {K : Type} [Field K]
    (F : X.Sheaf (ModuleCat.{0} K)) [Injective F] : TopCat.Sheaf.IsFlasque F :=
  Submission.Obl.hs304_compact_source_bounded.injective_moduleSheaf_isFlasque F

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
