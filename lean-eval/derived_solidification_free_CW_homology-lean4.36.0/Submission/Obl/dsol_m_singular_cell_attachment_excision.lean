import Mathlib
import ChallengeDeps
import Submission.Lib.CellAttachment
import Submission.Obl.dsol_m_singular_cell_attachment_excision.Charts

/-!
Singular attachment excision follows by a strict comparison from a collar
cover. The radial clamp makes the comparison commute exactly; small singular
chains give the cover's canonical cone quasi-isomorphism. Radial deformations
and the characteristic charts identify all four comparison maps as homotopy
equivalences. The constructions also apply to the zero-dimensional disk.
-/

theorem Submission.dsol_m_singular_cell_attachment_excision :
    Submission.Lib.CellAttachment.Excisive
      LightCondensed.Solid.singularChainsLightCondAbComplexFunctor :=
  Submission.Obl.dsol_m_singular_cell_attachment_excision.excisive_of_collarCharts
    (fun s => ⟨Submission.Obl.dsol_m_singular_cell_attachment_excision.collarCharts s⟩)
