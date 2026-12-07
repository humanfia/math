-- Ported by x1082 from this LOT tree, obligation o294 (k4_physical_row_packet_source), branch x1082 and the branches merged into it; namespace Submission.Obl.k4_physical_row_packet_source renamed to Submission.Obl.k4_staged_weak_breadth_discovery. Earlier provenance lines are kept below.
-- Ported from this LOT tree (oai_074): obligation o287 k4_physical_parent_potential_source,
-- file Submission/Obl/k4_physical_parent_potential_source/ParentSource/Broad/Source/Jets2/ParameterCompatibility.lean on the union of branches x1035 7054b970, x1065 bf5af759, x1066 90ebad49, x1037 47d17da5
-- (x1082, 2026-10-22); namespace Submission.Obl.k4_physical_parent_potential_source renamed to Submission.Obl.k4_staged_weak_breadth_discovery.Parent. Per-file credits below are the original authors'.
/- Reuse the existing qualification definitions under the original source
namespace. The implementations and provenance are in Qualification/. -/
import Submission.Obl.k4_staged_weak_breadth_discovery.Parent.Qualification.ParameterZoom
import Submission.Obl.k4_staged_weak_breadth_discovery.Parent.Qualification.DyadicParameterBins
import Submission.Obl.k4_staged_weak_breadth_discovery.Parent.Qualification.CanonicalParameterWorlds

namespace Submission.Obl.k4_staged_weak_breadth_discovery.Parent.ParentSource.Broad.Source.Jets2

export Submission.Obl.k4_staged_weak_breadth_discovery.Parent.Qualification.Jets2 (
  zoomCoefficients measurable_zoomCoefficients zx_zoom zy_zoom
  zv_zoom zR_zoom zoom_coefficients_bound zoom_piece_diameter
  zoom_residual_decomposition zoom_residual_near_original_state zoom_residual_original_state_range parameterCode
  measurable_parameterCode dyadicParameterWidth dyadicParameterWidth_pos coarsenParameterCode
  coarsen_parameterCode original_parameter_fiber_subset exists_dyadicParameterWidth parameterLevel
  parameterLevel_width zoomParameterPiece measurable_zoomParameterPiece zoomParameterPiece_diameter
  parameterCenter original_parameter_center_distance original_parameter_center_bound original_parameter_zoom_coefficients_bound
  original_parameter_worlds_finite)

end Submission.Obl.k4_staged_weak_breadth_discovery.Parent.ParentSource.Broad.Source.Jets2
