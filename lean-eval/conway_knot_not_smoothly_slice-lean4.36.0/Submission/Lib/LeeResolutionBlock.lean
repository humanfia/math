import Submission.Lib.LeeMovieRank

/-! The ordinary differential in one quantum grading on a set of resolutions.
For an upper set this is the subcomplex differential. For a lower set it is
the differential on the quotient by the complementary upper set. -/

namespace Submission.Lib.LeeResolutionBlock

open RibbonPresentation LeeMovieRank

/-- Enhancement coordinates in the specified region and bidegree. -/
abbrev Basis (d : Diagram) (S : Set (Resolution d)) (h q : ℤ) :=
  {a : Enhancement d // a.1 ∈ S ∧ homDegree a = h ∧ quantumDegree a = q}

/-- The block between consecutive homological degrees, retaining only
the saddle coefficients that preserve the chosen quantum degree. -/
noncomputable def differential (d : Diagram) (S : Set (Resolution d)) (h q : ℤ)
    (x : Basis d S h q → ℚ) (z : Basis d S (h + 1) q) : ℚ :=
  letI := Fintype.ofFinite (Basis d S h q)
  ∑ a : Basis d S h q, coefficient a.val z.val * x a

end Submission.Lib.LeeResolutionBlock
