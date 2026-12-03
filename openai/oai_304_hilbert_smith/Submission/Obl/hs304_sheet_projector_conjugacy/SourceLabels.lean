import Submission.Lib.HS304SheetGeometry.Transport
import Submission.Obl.hs304_sheet_projector_conjugacy.LocalTransportIndependence

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304TestTopology

noncomputable section

variable {j p : ℕ} [Fact p.Prime] (C : Chart j p)
    (h : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top))
    {k : ℕ} {V : Set C.Orbit}
    (ht : ∀ y : C.Orbit, y ∉ V → h y = h C.infinity)
    (hinfty : C.infinity ∉ V) (β : C.W → ZMod (p ^ k))
    (hβ : IsLocallyConstant
      ({w : C.W | C.orbitMap (OnePoint.some w) ∈ V}.domRestrict β))

local instance sourceLabelCompactAction : AddAction (PadicInt p) (OnePoint C.W) := C.compactAction

/-- Collapse sends the actual punctured source into the labelled sheet region. -/
def sourceToSheetRegion :
    C(Submission.Lib.HS304SheetGeometry.sourceOpen C h,
      Submission.Lib.HS304SheetGeometry.sheetRegion C V) :=
  ⟨fun x => ⟨C.collapse x.1,
    Submission.Lib.HS304SheetGeometry.orbitTestOpen_subset C
      (TestSpace.sphere (2 * j + 3)) h V ht x.2⟩, by fun_prop⟩

/-- Keep the original finite sheet label on the sphere source. Equal circle
phases are allowed to belong to different labels. -/
def sourceSheetLabel :
    LocallyConstant (Submission.Lib.HS304SheetGeometry.sourceOpen C h) (ZMod (p ^ k)) :=
  (liftedRegionSheetLabel C.orbitMap V hinfty
    (Submission.Lib.HS304SheetGeometry.chart_orbitMap_vadd C) β hβ).comap
      (sourceToSheetRegion C h ht)

theorem sourceSheetLabel_phase
    (χ : AddChar (ZMod (p ^ k)) (CommGroup.primaryComponent Circle p)) (a : ZMod (p ^ k)) :
    (sourceSheetLabel C h ht hinfty β hβ).map
        (fun b => ((χ (a * b) : CommGroup.primaryComponent Circle p) : Circle)) =
      Submission.Lib.HS304SheetGeometry.sourceSheetPhase C h ht hinfty β hβ χ a := by
  apply LocallyConstant.ext
  intro x
  rfl

end
end Submission.Obl.hs304_sheet_projector_conjugacy
