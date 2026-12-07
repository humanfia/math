import Submission.Helpers

open LeanEval.AlgebraicGeometry
open CategoryTheory AlgebraicGeometry TensorProduct

variable {X : Scheme.{0}} {M : X.Modules}

namespace Submission

theorem coherent_cohomology_finite_dimensional (f : X ⟶ Spec (CommRingCat.of ℚ)) [IsProper f]
    [M.IsFiniteType] [M.IsQuasicoherent] (n : ℕ) :
    Module.Finite ℚ (ℚ ⊗[ℤ] M.sheaf.H n) := by
  letI : AlgebraicGeometry.IsNoetherian X :=
    isNoetherian_of_isProper_toSpec_rat f
  letI : M.IsFinitePresentation :=
    isFinitePresentation_of_isFiniteType_of_isQuasicoherent M
  letI : Module ℚ (M.sheaf.H n) :=
    sheafCohomologyModule f M n
  letI : Module.Finite ℚ (M.sheaf.H n) :=
    (ProperDevissage.good_of_isProper f M) n
  exact finite_rationalization _

end Submission
