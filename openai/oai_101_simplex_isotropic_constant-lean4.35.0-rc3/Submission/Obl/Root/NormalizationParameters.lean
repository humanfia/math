import Submission.Obl.Root.HazardCoordinates

namespace Submission.Obl.Root

/-- Time and positive affine scale used in Gaussian transport normalization. -/
abbrev NormalizationParameters (m : ℕ) :=
  Set.Icc (0:ℝ) 1 × PositiveMatrix (Fin m)

end Submission.Obl.Root
