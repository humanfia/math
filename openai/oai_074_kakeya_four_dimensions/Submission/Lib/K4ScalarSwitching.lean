import Submission.Lib.K4ScalarSwitching.PolynomialDegree
import Submission.Lib.K4ScalarSwitching.Switching
import Submission.Lib.K4ScalarSwitching.SwitchPath
import Submission.Lib.K4ScalarSwitching.SwitchSlice
import Submission.Lib.K4ScalarSwitching.SwitchPathBounds
import Submission.Lib.K4ScalarSwitching.TensorRemez
import Submission.Lib.K4ScalarSwitching.MinorSublevel
import Submission.Lib.K4ScalarSwitching.SwitchEndpoint
import Submission.Lib.K4ScalarSwitching.SwitchScaling
import Submission.Lib.K4ScalarSwitching.SymmetricSublevel
import Submission.Lib.K4ScalarSwitching.EndpointChange
import Submission.Lib.K4ScalarSwitching.Resampling
import Submission.Lib.K4ScalarSwitching.LineRefresh

import Submission.Lib.K4ScalarSwitching.SwitchTimes
import Submission.Lib.K4ScalarSwitching.SwitchPathError
import Submission.Lib.K4ScalarSwitching.SwitchExceptional
import Submission.Lib.K4ScalarSwitching.SwitchConservativity
import Submission.Lib.K4ScalarSwitching.PathDomination
import Submission.Lib.K4ScalarSwitching.StationaryPaths

/-!
# Scalar switching polynomials, endpoint volume, and conditional laws

Adapted from: here:o062
Purpose: Actual switching-height polynomials and minors, signed-cube sublevels, endpoint-cell volume, and stationary continuous transition laws.

x0511 supplied the actual-polynomial/minor/tensor kernels; x0212 supplied
the signed-cube transfer, endpoint-volume and continuous probability kernels.
The polynomial primitives and fiber estimates come from accepted K4PolynomialPotential.
-/
