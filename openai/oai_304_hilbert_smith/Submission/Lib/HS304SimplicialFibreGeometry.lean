-- Adapted from: here:o028
import Submission.Lib.HS304SimplicialFibreGeometry.ContractibleBasis
import Submission.Lib.HS304SimplicialFibreGeometry.LocallyConstant
import Submission.Lib.HS304SimplicialFibreGeometry.Reindex
import Submission.Lib.HS304SimplicialFibreGeometry.FiniteRealCohomology
import Submission.Lib.HS304SimplicialFibreGeometry.StratumCohomology

/-!
# Geometry and bounded finite cohomology of finite simplicial fibres

Actual simplicial fibres have open contractible neighbourhood bases and finite
good covers. Their integral singular homology is finitely generated in each
degree and vanishes above a finite bound. Flat extension to reals and the
accepted field universal-coefficient comparison give the same finite,
bounded result for the actual singular cochain complex. The package also
contains finite locally constant coefficients and vertex-reindexing homeomorphisms.

The Mayer–Vietoris and contractible-space calculations are imported from
pinned `LeanPool.HopfProblem`, with exact source files named at the wrappers.
Whole face-interior inverse images retract canonically onto their literal fibres,
so they inherit bounded finite singular cohomology too. No sheaf/singular
comparison is asserted by this package.
-/
