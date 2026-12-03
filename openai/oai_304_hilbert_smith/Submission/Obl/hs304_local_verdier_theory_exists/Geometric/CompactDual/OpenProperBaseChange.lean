-- Adapted from this LOT tree, o164, session x0609, commit
-- 33954bf9a009ec7e607466f4a4f89aff5526a621,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/OpenProperBaseChange.lean.
-- Shared source pending HS304CompactSections acceptance; retain its original source comments.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.OpenProperBaseChange
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.OpenRestriction
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.ProperFunctor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite

noncomputable section

variable {K : Type} [Field K]

local instance openProperDualFlasque (Z : TopCat.{0}) [T2Space Z] [LocallyCompactSpace Z]
    (F : Z.Sheaf (ModuleCat.{0} K)) [TopCat.Sheaf.IsFlasque F] :
    TopCat.Sheaf.IsFlasque (compactDualSheaf F) := compactDualSheaf_isFlasque F

local instance openProperRestrictionFlasque {A B : TopCat.{0}} (i : A ⟶ B)
    (hi : IsOpenEmbedding i) (F : B.Sheaf (ModuleCat.{0} K)) [TopCat.Sheaf.IsFlasque F] :
    TopCat.Sheaf.IsFlasque ((hi.sheafPullback (ModuleCat.{0} K)).obj F) :=
  openRestriction_isFlasque i hi F

local instance openProperOpenPushFlasque {A B C : TopCat.{0}} (f : A ⟶ B)
    (k : C ⟶ B) (hk : IsOpenEmbedding k) (F : A.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] : TopCat.Sheaf.IsFlasque
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f ⋙
        Submission.Lib.HS304TestTopology.openModuleRestriction K k hk).obj F) := by
  change TopCat.Sheaf.IsFlasque ((hk.sheafPullback (ModuleCat.{0} K)).obj
    ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).obj F))
  exact openRestriction_isFlasque k hk _

local instance openProperPushOpenFlasque {A B C : TopCat.{0}} (i : B ⟶ A)
    (hi : IsOpenEmbedding i) (g : B ⟶ C) (F : A.Sheaf (ModuleCat.{0} K))
    [TopCat.Sheaf.IsFlasque F] : TopCat.Sheaf.IsFlasque
      ((Submission.Lib.HS304TestTopology.openModuleRestriction K i hi ⋙
        TopCat.Sheaf.pushforward (ModuleCat.{0} K) g).obj F) := by
  change TopCat.Sheaf.IsFlasque ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) g).obj
    ((hi.sheafPullback (ModuleCat.{0} K)).obj F))
  letI := openRestriction_isFlasque i hi F
  exact TopCat.Presheaf.IsFlasque.pushforward_isFlasque
    ((hi.sheafPullback (ModuleCat.{0} K)).obj F).obj g

variable {X Y X' Y' : TopCat.{0}} [T2Space X] [T2Space Y] [T2Space X'] [T2Space Y']
    [LocallyCompactSpace X] [LocallyCompactSpace Y]
    [LocallyCompactSpace X'] [LocallyCompactSpace Y']

/-- Proper/open base change respects the SAME actual compact-dual comparisons. -/
theorem compactDualSheaf_openProperBaseChange
    (f : X ⟶ Y) (g : X' ⟶ Y') (i : X' ⟶ X) (k : Y' ⟶ Y)
    (hf : IsProperMap f) (hg : IsProperMap g)
    (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k) (sq : IsPullback i g f k)
    (F : X.Sheaf (ModuleCat.{0} K)) [TopCat.Sheaf.IsFlasque F] :
    compactDualSheafMap
        ((Submission.Lib.HS304TestTopology.pushforwardOpenSquareIso K f g i k hi hk sq).hom.app F) ≫
      (compactDualSheafOpenRestrictionIso k hk
        ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).obj F)).hom ≫
      (hk.sheafPullback (ModuleCat.{0} K)).map (compactDualSheafProperIso F f hf).hom ≫
      (Submission.Lib.HS304TestTopology.pushforwardOpenSquareIso K f g i k hi hk sq).hom.app
        (compactDualSheaf F) =
    (compactDualSheafProperIso ((hi.sheafPullback (ModuleCat.{0} K)).obj F) g hg).hom ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{0} K) g).map
        (compactDualSheafOpenRestrictionIso i hi F).hom := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext O
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  change Module.Dual K (compactSections
    ((Submission.Lib.HS304TestTopology.openModuleRestriction K i hi ⋙
      TopCat.Sheaf.pushforward (ModuleCat.{0} K) g).obj F) O.unop) at φ
  apply LinearMap.ext
  intro c
  let e := (Submission.Lib.HS304TestTopology.pushforwardOpenSquareIso K f g i k hi hk sq).hom.app F
  let eO := eqToIso (Submission.Lib.HS304TestTopology.openSquare_sectionOpens f g i k hi hk sq O.unop)
  let E := (compactSectionDiagram F).mapIso eO
  let lO := openRestrictionCompactSectionsEquiv k hk
    ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) f).obj F) O.unop
  let lP := properCompactSectionsEquiv F f hf (hk.functor.obj O.unop)
  let rP := properCompactSectionsEquiv ((hi.sheafPullback (ModuleCat.{0} K)).obj F) g hg O.unop
  let rO := openRestrictionCompactSectionsEquiv i hi F ((Opens.map g).obj O.unop)
  let u := lO.symm (lP.symm (E.inv c))
  have hl : E.hom (lP (lO u)) = c := by
    dsimp only [u]
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact ConcreteCategory.congr_hom E.inv_hom_id c
  have hb := compactSections_openProperBaseChange f g i k hf hg hi hk sq F O.unop u
  have hr : rO (rP (compactSectionsMap e O.unop u)) = c := hb.symm.trans hl
  have hu : compactSectionsMap e O.unop u = rP.symm (rO.symm c) := by
    apply rP.injective
    rw [LinearEquiv.apply_symm_apply]
    apply rO.injective
    rw [LinearEquiv.apply_symm_apply]
    exact hr
  change φ (compactSectionsMap e O.unop u) = φ (rP.symm (rO.symm c))
  exact congrArg φ hu

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
