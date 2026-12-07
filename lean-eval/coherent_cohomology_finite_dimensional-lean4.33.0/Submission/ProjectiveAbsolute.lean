import Submission.HigherDirectImageProjective
import Submission.FiniteSections

open CategoryTheory AlgebraicGeometry

namespace Submission.ProjectiveSpace

noncomputable section

theorem absolute_higherDirectImage_coherent
    (N : ℕ) (M : (scheme ℚ N).Modules) [M.IsFinitePresentation]
    (degree : ℕ) :
    (Submission.HigherDirectImage.obj (toSpec ℚ N) M degree).IsFinitePresentation :=
  Submission.HigherDirectImage.projectiveSpace_isFinitePresentation ℚ N M degree

theorem absolute_finite_cohomology
    (N : ℕ) (M : (scheme ℚ N).Modules) [M.IsFinitePresentation]
    (degree : ℕ) :
    letI := cohomologyModule ℚ N M degree
    Module.Finite ℚ (M.sheaf.H degree) := by
  letI := cohomologyModule ℚ N M degree
  let P := Submission.HigherDirectImage.obj (toSpec ℚ N) M degree
  letI : P.IsFinitePresentation :=
    absolute_higherDirectImage_coherent N M degree
  letI : Module.Finite ℚ
      ((moduleSpecΓFunctor (R := CommRingCat.of ℚ)).obj P) :=
    Submission.finite_sections_of_coherent_on_spec ℚ P
  let c : P ⟶ cohomologyTildeSheaf ℚ N M degree :=
    cohomologyTildeComparison ℚ N M degree
  letI : IsIso c := cohomologyTildeComparison_isIso ℚ N M degree
  let e₁ := (moduleSpecΓFunctor (R := CommRingCat.of ℚ)).mapIso (asIso c)
  let e₂ := (tilde.toTildeΓNatIso (R := CommRingCat.of ℚ)).app
    (cohomologyTildeModule ℚ N M degree)
  exact Module.Finite.equiv (e₁.toLinearEquiv.trans e₂.toLinearEquiv.symm)

end

end Submission.ProjectiveSpace
