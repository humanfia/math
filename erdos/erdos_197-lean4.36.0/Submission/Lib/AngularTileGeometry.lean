-- Adapted from: here:o018
import Submission.Lib.AngularTileGeometry.Coordinates
import Submission.Lib.AngularTileGeometry.OriginRank

/-! Ranks on alternating open tiles of an unwrapped circle. The cut determines
the last start preceding the phase origin, a stationary flow recovers its rank
from any open tile containing it, and reflected rank ties rule out equal labels
on consecutive tiles of the same colour. -/
