-- Adapted from LOT tree oai_304_hilbert_smith, obligation o194, session x0692,
-- commit 82d9ccc9b6cdf264ed30d48474226111fc67ce75, file Submission/Obl/hs304_geometric_pole_rows/SemialgebraicSource/SourceModels/SubsetUnionTriangle.lean.
-- Earlier source attribution is preserved below.
-- Adapted from this LOT tree oai_304_hilbert_smith, obligation o173, session x0756,
-- commit db2b3e7, file Submission/Obl/hs304_semialgebraic_sphere_comparison/SourceModels/SubsetUnionTriangle.lean.
-- Existing source credits, including x0610 source-model provenance, are retained below.
-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165, session x0610,
-- commit 7f573f3, file Submission/Obl/hs304_concrete_sphere_lattice/SubsetUnionTriangle.lean.
-- Original attribution comments, where present, are retained below.
-- Re-export the gate-accepted o184 implementation, originally developed here.
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.ClosedCoverSheaf
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.SubsetFiniteModels
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.SingleTrianglePlus
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.SubsetUnionTriangle

set_option autoImplicit false

namespace Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels

export Submission.Obl.hs304_compact_source_germ_calculus.Poly (
  nestedSubsetHomeomorph
  nestedSubsetCoefficientIso
  subsetCoefficientComplex_union
)

end Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels
