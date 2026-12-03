import Submission.Obl.Root.WeakAffineFamilyExistence
import Submission.Obl.Root.WeakFamilyNormalization

namespace Submission.Obl.Root

open Submission.Obl.Entropy__smooth_approximation

/-- Every regular target has an actual weak affine transport family with a
normalization zero at the target endpoint. -/
theorem exists_normalized_weakAffineTransportFamily {m : ℕ} [Nonempty (Fin m)]
    {V : EuclideanSpace ℝ (Fin m) → ℝ} (hV : Regular V) :
    ∃ S : WeakAffineTransportFamily V, ∃ P,
      symmetricNormalization (S.potential (⟨1,by simp⟩,P))=0 := by
  obtain ⟨S⟩ := exists_weakAffineTransportFamily hV
  obtain ⟨P,hP⟩ := S.exists_normalization_zero hV
  exact ⟨S,P,hP⟩

end Submission.Obl.Root
