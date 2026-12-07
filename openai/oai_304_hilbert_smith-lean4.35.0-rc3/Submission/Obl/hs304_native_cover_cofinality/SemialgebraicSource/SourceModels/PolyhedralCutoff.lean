-- Adapted from LOT tree oai_304_hilbert_smith, obligation o194, session x0692,
-- commit 82d9ccc9b6cdf264ed30d48474226111fc67ce75, file Submission/Obl/hs304_geometric_pole_rows/SemialgebraicSource/SourceModels/PolyhedralCutoff.lean.
-- Earlier source attribution is preserved below.
-- Adapted from this LOT tree oai_304_hilbert_smith, obligation o173, session x0756,
-- commit db2b3e7, file Submission/Obl/hs304_semialgebraic_sphere_comparison/SourceModels/PolyhedralCutoff.lean.
-- Existing source credits, including x0610 source-model provenance, are retained below.
-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165, session x0610,
-- commit 7f573f3, file Submission/Obl/hs304_concrete_sphere_lattice/PolyhedralCutoff.lean.
-- Original attribution comments, where present, are retained below.
-- Re-export the gate-accepted o184 implementation, originally developed here.
import Mathlib
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.PolyhedralCutoff

set_option autoImplicit false

namespace Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.Cutoff

export Submission.Obl.hs304_compact_source_germ_calculus.Poly.Cutoff (
  closedCell
  openCell
  boundaryCell
  closed_diff_open_eq_boundary_cells
  open_union_relative
  finite_convex_closed_cover
  finite_convex_boundary_cover
)

end Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.Cutoff
