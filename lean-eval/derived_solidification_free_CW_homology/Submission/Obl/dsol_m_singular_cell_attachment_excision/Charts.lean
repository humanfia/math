import Submission.Obl.dsol_m_singular_cell_attachment_excision.Assembly
import Submission.Obl.dsol_m_singular_cell_attachment_excision.AttachmentImages

noncomputable section
namespace Submission.Obl.dsol_m_singular_cell_attachment_excision
open Submission.Lib.CellAttachment

/-- The characteristic charts on the inner disk and collar overlap have the
specified actual forward maps. -/
def collarCharts (s : Square) : CollarCharts s where
  inner := Geometry.innerDiskHomeomorph s (3 / 4) (by norm_num)
  overlap := Geometry.annulusOverlapHomeomorph s (1 / 2) (3 / 4) (by norm_num) (by norm_num)
  inner_apply _ := rfl
  overlap_apply _ := rfl

end Submission.Obl.dsol_m_singular_cell_attachment_excision
