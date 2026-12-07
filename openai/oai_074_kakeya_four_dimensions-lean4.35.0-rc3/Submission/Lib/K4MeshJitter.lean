import Submission.Lib.K4MeshJitter.Coupling
import Submission.Lib.K4MeshJitter.Mesh
import Submission.Lib.K4MeshJitter.Pairs

/-!
Adapted from: here:o254 (session x0898).
Finite-cell jitter preserving the full original source law. Exact index-base
density ceilings follow from finite mesh caps with no cell-count loss;
resolved near agreement and all original assignments survive the coupling.
The abstract coupling kernels originate in o247/x0870, commit01a6ea7b.
-/
