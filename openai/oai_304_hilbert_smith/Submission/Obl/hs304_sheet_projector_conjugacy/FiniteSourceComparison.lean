import Submission.Obl.hs304_sheet_projector_conjugacy.SourceCutoff
import Submission.Obl.hs304_sheet_projector_conjugacy.NativeOpenPush

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304TestTopology Submission.Lib.HS304SheetGeometry
open Submission.Obl.hs304_compact_source_germ_calculus

noncomputable section

local instance finiteSourceDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance finiteSourceTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance finiteSourceTestTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance finiteSourceTestLinear (X : TopCat.{0}) : Linear ℝ (TestCategory X) :=
  testLinear X

variable {j : ℕ} (T : Geometry j)
    (U : Opens (TestSpace.sphere (2 * j + 3)).top)
    [IsIso (planeCoefficientMap T)] {ι : Type} [Fintype ι]
    (β : LocallyConstant U ι) (z : ι → Circle)
    (A₀ : TestCategory (TestSpace.sphere (2 * j + 3)).top) (hA : HasCutoffs A₀.obj)
    (K : Set (TestSpace.sphere (2 * j + 3)).top) (hK : IsCompact K) (hKU : K ⊆ U)
    (p : A₀ ⟶ T.orientation.obj)

/-- The exact source phase intertwines every doubled component of the
global native cutoff row with that component's constant circle matrix. -/
theorem finiteSourceCutoff_intertwining (i : ι) :
    let B := NativeLabelCutoff.family A₀ hA U β K hK hKU
    let t := NativeLabelCutoff.nativeSumHom A₀ hA U β K hK hKU ≫ p
    let G := sourceNativeRestriction T U
    G.map (objectCircle (B i) (z i)) ≫
        G.map (biprod.map (biproduct.ι B i ≫ t) (biproduct.ι B i ≫ t)) =
      G.map (biprod.map (biproduct.ι B i ≫ t) (biproduct.ι B i ≫ t)) ≫
        (sourceCircleIso T U (β.map z)).hom := by
  let V : Opens (openSpace (TestSpace.sphere (2 * j + 3)) U).top :=
    ⟨{x : U | β x = i}, β.isLocallyConstant.isOpen_fiber i⟩
  let c := LabelCutoff.data A₀.obj hA U β K hK hKU i
  have hu : ∀ x ∈ V, (β.map z) x = z i := by
    intro x hx
    change z (β x) = z i
    rw [show β x = i from hx]
  have hSV : (sourceInclusion U) ⁻¹' c.supp ⊆ V := by
    intro x hx
    exact (mem_labelOpen U β i x).mp (c.supp_subset hx)
  have h := sourceCutoff_intertwining T U (β.map z) (z i) V hu
    (NativeLabelCutoff.family A₀ hA U β K hK hKU i) c.supp hSV c.supportedIn
    ((ObjectProperty.homMk c.hom :
      NativeLabelCutoff.family A₀ hA U β K hK hKU i ⟶ A₀) ≫ p)
  simpa only [NativeLabelCutoff.nativeSumHom, Category.assoc, biproduct.ι_desc_assoc]
    using h

/-- On a target where the global cutoff row splits, every natural
comparison with the pushed restricted source gives the same phase operation. -/
theorem finiteSourceComparisons_eq
    {D : Type*} [Category* D] [Preadditive D] [HasBinaryBiproducts D]
    (F : TestCategory (TestSpace.sphere (2 * j + 3)).top ⥤ D) [F.Additive]
    (H : LocalCategory (T.localData (openSpace (TestSpace.sphere (2 * j + 3)) U)) ⥤ D)
    (e₁ e₂ : F ≅ sourceNativeRestriction T U ⋙ H)
    (ht : SplitEpi (F.map
      (NativeLabelCutoff.nativeSumHom A₀ hA U β K hK hKU ≫ p))) :
    e₁.hom.app (spherePlane T).obj ≫ H.map (sourceCircleIso T U (β.map z)).hom ≫
        e₁.inv.app (spherePlane T).obj =
      e₂.hom.app (spherePlane T).obj ≫ H.map (sourceCircleIso T U (β.map z)).hom ≫
        e₂.inv.app (spherePlane T).obj := by
  apply natIso_phase_conjugates_eq F
    (NativeLabelCutoff.family A₀ hA U β K hK hKU)
    (NativeLabelCutoff.nativeSumHom A₀ hA U β K hK hKU ≫ p) ht z e₁ e₂
  intro i
  simpa only [Functor.comp_map, CategoryTheory.Functor.map_comp] using
    congrArg H.map (finiteSourceCutoff_intertwining T U β z A₀ hA K hK hKU p i)

end
end Submission.Obl.hs304_sheet_projector_conjugacy
