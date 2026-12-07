-- Adapted from: here:o165
import Submission.Lib.HS304PointWitt.PointMiddleCoefficients
import Submission.Lib.HS304PointWitt.ScalarLineNormalization
import Submission.Lib.HS304PointWitt.Contractible
import Submission.Lib.HS304PointWitt.MiddleForms

/-!
# Point duality and its actual integral Witt forms

Odd point Witt groups vanish. In even degree actual form classes reduce to
finite middle forms through explicit neutral complements. In all degrees,
linear duality forces finite cohomology of every point test object, without
a sheaf/singular comparison for compact polyhedral sources. This package also
records fixed-degree contractible and nullhomotopic pushforward vanishing.
An actual middle line form gives a natural, full coefficient comparison with
canonical evaluation biduality and coefficient-one pairing equal to one.
No sphere-rank, signature, cylinder, or localization theorem is asserted.
-/
