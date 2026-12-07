import Submission.Obl.FixedPriceModels.Basic
import Submission.Obl.FixedPriceModels.PermutationCounts

/-! The common independent permutation model. -/

namespace Submission.Obl.FixedPriceModels

/-- Inverse generator images make the right-action row maps the sampled permutations. -/
def randomModel {ι V : Type*} (p : ι → Equiv.Perm V) :
    FreeGroup ι →* Equiv.Perm V := FreeGroup.lift (fun i => (p i)⁻¹)

@[simp] lemma randomModel_of {ι V : Type*} (p : ι → Equiv.Perm V) (i : ι) :
    randomModel p (FreeGroup.of i) = (p i)⁻¹ := by simp [randomModel]

@[simp] lemma randomModel_inv_of {ι V : Type*} (p : ι → Equiv.Perm V) (i : ι) :
    randomModel p ((FreeGroup.of i)⁻¹) = p i := by simp

@[simp] lemma randomModel_row_zero {n : ℕ} (p : Fin 100 → Equiv.Perm (Fin n)) :
    randomModel p ((rowLetter 0)⁻¹) = 1 := by simp

lemma randomModel_row_ne_zero {n : ℕ} (p : Fin 100 → Equiv.Perm (Fin n))
    {i : Fin 100} (hi : i ≠ 0) : randomModel p ((rowLetter i)⁻¹) = p i := by
  simp [rowLetter, hi]

end Submission.Obl.FixedPriceModels
