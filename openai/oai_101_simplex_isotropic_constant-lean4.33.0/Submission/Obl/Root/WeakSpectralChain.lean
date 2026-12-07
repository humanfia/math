import Submission.Obl.Entropy__c1_bounded_matrix_calculus.CFCEntry

namespace Submission.Obl.Root.WeakSpectralSurplus

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Spectral coordinates of one matrix derivative field. -/
def ChainAt {A : Matrix n n ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ)
    (Z D : n → Matrix n n ℝ) : Prop :=
  ∀ r i j, ((hA.eigenvectorUnitary : Matrix n n ℝ).transpose*D r*hA.eigenvectorUnitary) i j=
    dslope f (hA.eigenvalues i) (hA.eigenvalues j)*
      ((hA.eigenvectorUnitary : Matrix n n ℝ).transpose*Z r*hA.eigenvectorUnitary) i j

end Submission.Obl.Root.WeakSpectralSurplus
