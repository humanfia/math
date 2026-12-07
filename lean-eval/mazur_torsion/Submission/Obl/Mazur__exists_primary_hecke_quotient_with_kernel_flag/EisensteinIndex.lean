import Submission.Lib.HeckeCotangent.HeckeRepresentation
import Submission.Lib.HeckeCotangent.RationalAnnihilator
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.EisensteinIndex
open Submission.Lib.PrimeEisensteinQuotient Submission.Lib.HeckeCotangent
open scoped Submission.Lib.HeckeCotangent.OriginGerm TensorProduct
variable {p : ℕ} (M : Model p)
theorem finite_rational_rank : Module.Finite ℚ (ℚ ⊗[ℤ] M.T) :=
  (finite_rationalization_of_representation (heckeCotangentRepresentation M)
    (heckeCotangentRepresentation_injective M)).2
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.EisensteinIndex
