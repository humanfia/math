import Submission.E8Complex
import Submission.TensorLie

namespace Submission.AdjointTensor

open scoped TensorProduct
open Submission.E8Complex Submission.TensorLie

noncomputable section

local instance : LieRingModule (LieAlgebra.e₈ ℂ) AdjointSpace :=
  adjointCertificate.lieRingModule

local instance : LieModule ℂ (LieAlgebra.e₈ ℂ) AdjointSpace :=
  adjointCertificate.lieModule

abbrev Symmetric : Submodule ℂ (AdjointSpace ⊗[ℂ] AdjointSpace) :=
  symmetricSubmodule ℂ (LieAlgebra.e₈ ℂ) AdjointSpace

abbrev Alternating : Submodule ℂ (AdjointSpace ⊗[ℂ] AdjointSpace) :=
  alternatingSubmodule ℂ (LieAlgebra.e₈ ℂ) AdjointSpace

theorem finrank_add : Module.finrank ℂ Symmetric + Module.finrank ℂ Alternating = 61504 := by
  have hpq : IsCompl
      (symmetricSubmodule ℂ (LieAlgebra.e₈ ℂ) AdjointSpace)
      (alternatingSubmodule ℂ (LieAlgebra.e₈ ℂ) AdjointSpace) :=
    isCompl_symmetric_alternating_complex
  have hpq' : IsCompl Symmetric Alternating :=
    LieSubmodule.isCompl_toSubmodule.mpr hpq
  calc
    Module.finrank ℂ Symmetric + Module.finrank ℂ Alternating =
        Module.finrank ℂ (AdjointSpace ⊗[ℂ] AdjointSpace) := by
      simpa only using Submodule.finrank_add_eq_of_isCompl hpq'
    _ = 61504 := by rw [Module.finrank_tensorProduct, adjoint_finrank]

theorem finrank_sub_cast :
    (Module.finrank ℂ Symmetric : ℂ) - Module.finrank ℂ Alternating = 248 := by
  calc
    (Module.finrank ℂ Symmetric : ℂ) - Module.finrank ℂ Alternating =
        LinearMap.trace ℂ (AdjointSpace ⊗[ℂ] AdjointSpace)
          (comm (R := ℂ) (L := LieAlgebra.e₈ ℂ)
            (M := AdjointSpace) (N := AdjointSpace)).toLinearMap :=
      trace_comm_eq_finrank_sub.symm
    _ = Module.finrank ℂ AdjointSpace := by
      change LinearMap.trace ℂ (AdjointSpace ⊗[ℂ] AdjointSpace)
        (TensorProduct.comm ℂ AdjointSpace AdjointSpace).toLinearMap = _
      exact trace_comm
    _ = 248 := by exact_mod_cast adjoint_finrank

theorem symmetric_finrank : Module.finrank ℂ Symmetric = 30876 := by
  have hsum := finrank_add
  have hdiff : (Module.finrank ℂ Symmetric : ℤ) - Module.finrank ℂ Alternating = 248 := by
    exact_mod_cast finrank_sub_cast
  omega

theorem alternating_finrank : Module.finrank ℂ Alternating = 30628 := by
  have hsum := finrank_add
  have hdiff : (Module.finrank ℂ Symmetric : ℤ) - Module.finrank ℂ Alternating = 248 := by
    exact_mod_cast finrank_sub_cast
  omega

end


end Submission.AdjointTensor
