-- Adapted from this LOT tree, obligation o169, session x0622, commit 0da4e964171f6b588d2d6abfda488f2485bcc19b;
-- Original source: Submission/Obl/hs304_compact_support_image_duality/OpenRestrictionUniqueness.lean. Earlier source credits are retained below.
import Submission.Lib.HS304CompactSourceFunctors.OpenComparisons

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_open_core_image_duality

open CategoryTheory CategoryTheory.Functor
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CompactSourceFunctors
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance openUniquenessChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance openUniquenessAdditive {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) : (openSheafRestriction i hi).Additive :=
  openRestrictionAdditive i hi

-- Adapted from this LOT tree, o004, session x0100, commit a4ecfb7,
-- Submission/Lib/HS304ProperSheaves/DerivedComparisonShift.lean,
-- natTrans_commShift_of_precomp (unadmitted candidate).
theorem shiftCompatible_of_precomp
    {C H D : Type*} [Category* C] [Category* H] [Category* D]
    [HasShift C ℤ] [HasShift H ℤ] [HasShift D ℤ]
    (L : C ⥤ H) [L.CommShift ℤ]
    [((whiskeringLeft C H D).obj L).Faithful]
    {F G : H ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ] (τ : F ⟶ G)
    (h : NatTrans.CommShift (whiskerLeft L τ) ℤ) : NatTrans.CommShift τ ℤ := by
  have := h
  constructor
  intro n
  apply ((whiskeringLeft C H D).obj L).map_injective
  ext X
  change (F.commShiftIso n).hom.app (L.obj X) ≫ (τ.app (L.obj X))⟦n⟧' =
    τ.app ((L.obj X)⟦n⟧) ≫ (G.commShiftIso n).hom.app (L.obj X)
  apply (cancel_epi (F.map ((L.commShiftIso n).hom.app X))).mp
  have hn := NatTrans.shift_app_comm (whiskerLeft L τ) n X
  simp only [Functor.commShiftIso_comp_hom_app, whiskerLeft_app, Category.assoc] at hn
  rw [← τ.naturality_assoc] at hn
  exact hn

variable {X U : TestSpace} (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
  (R : OpenRestriction X U i hi)

/-- Any restriction pinned on every cochain complex is the canonical restriction. -/
def openRestrictionCanonicalIso : R.functor ≅ (ambientOpenRestriction X U i hi).functor :=
  (Localization.fullyFaithfulWhiskeringLeft
    (DerivedCategory.Plus.Q (C := RealSheaf X.top))
    (CochainComplex.Plus.quasiIso (RealSheaf X.top)) (Ambient U.top)).preimageIso
      (R.comparison.symm ≪≫ (ambientOpenRestriction X U i hi).comparison)

theorem openRestrictionCanonicalIso_precomp :
    whiskerLeft (DerivedCategory.Plus.Q (C := RealSheaf X.top))
      (openRestrictionCanonicalIso i hi R).hom =
        (R.comparison.symm ≪≫ (ambientOpenRestriction X U i hi).comparison).hom :=
  (Localization.fullyFaithfulWhiskeringLeft
    (DerivedCategory.Plus.Q (C := RealSheaf X.top))
    (CochainComplex.Plus.quasiIso (RealSheaf X.top)) (Ambient U.top)).map_preimage _

/-- The given cochain comparison also pins the shift compatibility. -/
theorem openRestrictionCanonicalIso_commShift :
    letI := R.commShift
    letI := (ambientOpenRestriction X U i hi).commShift
    NatTrans.CommShift (openRestrictionCanonicalIso i hi R).hom ℤ := by
  letI := R.commShift
  letI := (ambientOpenRestriction X U i hi).commShift
  letI := R.comparisonShift
  letI := (ambientOpenRestriction X U i hi).comparisonShift
  let h := Localization.fullyFaithfulWhiskeringLeft
    (DerivedCategory.Plus.Q (C := RealSheaf X.top))
    (CochainComplex.Plus.quasiIso (RealSheaf X.top)) (Ambient U.top)
  letI := h.faithful
  apply shiftCompatible_of_precomp (DerivedCategory.Plus.Q (C := RealSheaf X.top))
  rw [openRestrictionCanonicalIso_precomp]
  dsimp only [Iso.trans_hom, Iso.symm_hom]
  haveI hR : NatTrans.CommShift R.comparison.inv ℤ :=
    NatTrans.CommShift.of_iso_inv R.comparison ℤ
  exact NatTrans.CommShift.comp R.comparison.inv
    (ambientOpenRestriction X U i hi).comparison.hom ℤ

/-- In particular, the arbitrary supplied restriction is the actual derived inverse image. -/
def openRestrictionPullbackComparison :
    R.functor ≅ Submission.Lib.HS304DerivedSheaves.derivedPullback
      (R := ℝ) (TopCat.ofHom i) :=
  openRestrictionCanonicalIso i hi R ≪≫ ambientOpenRestrictionPullbackIso X U i hi

end
end Submission.Obl.hs304_open_core_image_duality
