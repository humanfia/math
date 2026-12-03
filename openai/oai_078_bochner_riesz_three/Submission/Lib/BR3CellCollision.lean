import Submission.Lib.BR3CellCollision.CellMass
import Submission.Lib.BR3CellCollision.Geometry
import Submission.Lib.BR3CellCollision.PencilCoarsening

/-!
# Original conditional collision and small-cell deletion

Adapted from: here:o161

The original uniform-incidence law has a Frostman atom cap at every coarse
slope precision, even after conditioning on any nonempty point subset.
A family of point cells smaller than alpha*a^d times the original population
carries at most144*rho^(-2eta)*alpha*h^s of the averaged coarse-h collision.
The affine pencil map also pays each occupied coarse parameter cell from an
original centered pencil ball, with bounded overlap. These are finite source
estimates; no geometric collision detector or incidence gain is assumed.
-/
