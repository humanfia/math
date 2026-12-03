-- Adapted from this LOT tree, o164, session x0609, commit
-- 33954bf9a009ec7e607466f4a4f89aff5526a621,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/Sheaf.lean.
-- Shared source pending HS304CompactSections acceptance; retain its original source comments.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.Gluing
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.Proper

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory Opposite TopologicalSpace

noncomputable section

variable {K : Type} [Field K] {X : TopCat.{0}} [T2Space X] [LocallyCompactSpace X]

/-- For a flabby sheaf, the compact-section dual presheaf satisfies actual sheaf gluing. -/
theorem compactDualPresheaf_isSheaf (F : X.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] : TopCat.Presheaf.IsSheaf (compactDualPresheaf F) := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (compactDualPresheaf F)).mpr
  intro ι U sf hsf
  have hcompatible (i j : ι) :
      (sf i).comp (compactCorestrict F (show U i ⊓ U j ≤ U i from inf_le_left)) =
      (sf j).comp (compactCorestrict F (show U i ⊓ U j ≤ U j from inf_le_right)) := hsf i j
  obtain ⟨φ, hφ, huniq⟩ := compactDual_gluing F (iSup U) U (le_iSup U) le_rfl sf hcompatible
  exact ⟨φ, hφ, fun ψ hψ => huniq ψ hψ⟩

/-- The actual compact-dual sheaf of a flabby coefficient sheaf. -/
def compactDualSheaf (F : X.Sheaf (ModuleCat.{0} K)) [TopCat.Sheaf.IsFlasque F] :
    X.Sheaf (ModuleCat.{0} K) := ⟨compactDualPresheaf F, compactDualPresheaf_isSheaf F⟩

theorem compactDualSheaf_isFlasque (F : X.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] : TopCat.Sheaf.IsFlasque (compactDualSheaf F) where
  epi {U V} i := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    exact compactDualPresheaf_restriction_surjective F i.unop.le

variable {Y : TopCat.{0}} [T2Space Y] [LocallyCompactSpace Y]

/-- The proper comparison is an isomorphism of actual sheaves. -/
def compactDualSheafProperIso (F : X.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] (q : X ⟶ Y) (hq : IsProperMap q) :
    letI : TopCat.Sheaf.IsFlasque ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).obj F) :=
      TopCat.Presheaf.IsFlasque.pushforward_isFlasque F.obj q
    compactDualSheaf ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).obj F) ≅
      (TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).obj (compactDualSheaf F) := by
  letI : TopCat.Sheaf.IsFlasque ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).obj F) :=
    TopCat.Presheaf.IsFlasque.pushforward_isFlasque F.obj q
  exact ObjectProperty.isoMk _ (compactDualPresheafProperIso F q hq)

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
