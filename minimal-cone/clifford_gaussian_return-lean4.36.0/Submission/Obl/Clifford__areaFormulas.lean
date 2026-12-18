import Submission.Obl.Clifford__areaFormulas.LinkArea

open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn

theorem Submission.Clifford.areaFormulas :
    ∀ (H : Profile) (J : Param), Parametrizes H J →
      gaussianArea (slice H) = diskMean J ∧ ∀ k : ℕ, 2 ≤ k →
        sphereArea k (coneFn k H) = linkMean k J :=
  Submission.Obl.Clifford__areaFormulas.areaFormulas
