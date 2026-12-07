-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/OpenCorestriction.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.DerivedDiagram
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.DerivedCochainSupport
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.DerivedComparisons
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.DerivedCompositionNaturality

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

variable {K : Type} [Field K] {X Y : TopCat.{0}} [T2Space X] [T2Space Y]

local instance openCorestrictionAdditive {Z : TopCat.{0}} (U : Opens Z) :
    (compactSectionsFunctor (R := K) U).Additive := compactSectionsFunctor_additive U

local instance openCorestrictionRestrictionAdditive (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    (hi.sheafPullback (ModuleCat.{0} K)).Additive := ⟨rfl⟩

/-- The actual ordinary open restriction comparisons commute with actual
compact corestriction, naturally in the coefficient sheaf. -/
theorem openRestrictionCompactSectionsNatIso_corestrict (i : X ⟶ Y) (hi : IsOpenEmbedding i)
    {U V : Opens X} (hUV : U ≤ V) :
    (openRestrictionCompactSectionsNatIso (R := K) i hi U).hom ≫
        compactCorestrictNat (hi.functor.map (homOfLE hUV)).le =
      Functor.whiskerLeft (hi.sheafPullback (ModuleCat.{0} K)) (compactCorestrictNat hUV) ≫
        (openRestrictionCompactSectionsNatIso i hi V).hom := by
  apply NatTrans.ext
  funext F
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  exact (openRestrictionCompactSections_corestrict i hi F hUV s).symm

theorem openRestrictionCompactSectionsNatIso_inv_corestrict (i : X ⟶ Y)
    (hi : IsOpenEmbedding i) {U V : Opens X} (hUV : U ≤ V) :
    (openRestrictionCompactSectionsNatIso (R := K) i hi U).inv ≫
        Functor.whiskerLeft (hi.sheafPullback (ModuleCat.{0} K)) (compactCorestrictNat hUV) =
      compactCorestrictNat (hi.functor.map (homOfLE hUV)).le ≫
        (openRestrictionCompactSectionsNatIso i hi V).inv := by
  apply (cancel_mono (openRestrictionCompactSectionsNatIso (R := K) i hi V).hom).mp
  apply (cancel_epi (openRestrictionCompactSectionsNatIso (R := K) i hi U).hom).mp
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact (openRestrictionCompactSectionsNatIso_corestrict i hi hUV).symm

variable [HasDerivedCategory (X.Sheaf (ModuleCat.{0} K))]
    [HasDerivedCategory (Y.Sheaf (ModuleCat.{0} K))]
    [HasDerivedCategory (ModuleCat.{0} K)]

/-- The specified native derived open comparison commutes with the
specified native derived compact corestriction maps. -/
theorem compactDerivedOpenRestrictionIso_corestrict (i : X ⟶ Y) (hi : IsOpenEmbedding i)
    {U V : Opens X} (hUV : U ≤ V) :
    (compactDerivedOpenRestrictionIso (R := K) i hi U).hom ≫
        Functor.whiskerLeft (hi.sheafPullback (ModuleCat.{0} K)).rightDerivedFunctorPlus
          (compactDerivedCorestrict hUV) =
      compactDerivedCorestrict (hi.functor.map (homOfLE hUV)).le ≫
        (compactDerivedOpenRestrictionIso i hi V).hom := by
  let R := hi.sheafPullback (ModuleCat.{0} K)
  letI := openRestriction_preservesInjectiveObjects K i hi
  let η := compactCorestrictNat (R := K) hUV
  let eU := openRestrictionCompactSectionsNatIso (R := K) i hi U
  let eV := openRestrictionCompactSectionsNatIso (R := K) i hi V
  have hd := derivedCompositionIso_naturality_second R
    (compactSectionsFunctor U) (compactSectionsFunctor V) η
  have he := openRestrictionCompactSectionsNatIso_inv_corestrict (K := K) i hi hUV
  change (eU.inv.rightDerivedFunctorPlus ≫ (derivedCompositionIso R (compactSectionsFunctor U)).hom) ≫
      Functor.whiskerLeft R.rightDerivedFunctorPlus η.rightDerivedFunctorPlus =
    (compactCorestrictNat (hi.functor.map (homOfLE hUV)).le).rightDerivedFunctorPlus ≫
      (eV.inv.rightDerivedFunctorPlus ≫ (derivedCompositionIso R (compactSectionsFunctor V)).hom)
  rw [Category.assoc, ← hd, ← Category.assoc, ← NatTrans.rightDerivedFunctorPlus_comp,
    he, NatTrans.rightDerivedFunctorPlus_comp, Category.assoc]

/-- The actual native compact-cohomology diagram is preserved by actual
open restriction, with the actual image-open reindexing and all maps. -/
def compactDerivedOpenRestrictionCohomologyDiagramIso (i : X ⟶ Y) (hi : IsOpenEmbedding i)
    (A : DerivedCategory.Plus (Y.Sheaf (ModuleCat.{0} K))) (q : ℤ) :
    hi.functor ⋙ compactDerivedCohomologyDiagram A q ≅
      compactDerivedCohomologyDiagram
        ((hi.sheafPullback (ModuleCat.{0} K)).rightDerivedFunctorPlus.obj A) q := by
  let H := DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} K) q
  refine NatIso.ofComponents
    (fun U => H.mapIso ((compactDerivedOpenRestrictionIso i hi U).app A)) ?_
  intro U V j
  change H.map ((compactDerivedCorestrict (hi.functor.map j).le).app A) ≫
      H.map ((compactDerivedOpenRestrictionIso i hi V).hom.app A) =
    H.map ((compactDerivedOpenRestrictionIso i hi U).hom.app A) ≫
      H.map ((compactDerivedCorestrict j.le).app
        ((hi.sheafPullback (ModuleCat.{0} K)).rightDerivedFunctorPlus.obj A))
  rw [← H.map_comp, ← H.map_comp]
  exact congrArg H.map
    (NatTrans.congr_app (compactDerivedOpenRestrictionIso_corestrict i hi j.le) A).symm

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
