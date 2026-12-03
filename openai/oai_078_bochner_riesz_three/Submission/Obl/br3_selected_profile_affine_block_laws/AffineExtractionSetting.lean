import Submission.Obl.br3_selected_profile_affine_block_laws.ProfileData
import Submission.Obl.br3_selected_profile_affine_block_laws.AffineExtractionDirections
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshAnalyticData
import Submission.Obl.br3_selected_profile_affine_block_laws.MixedSelectedMeshProfile

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset AnalyticCertificate PhysicalProfile
open scoped Classical

/-- A clock group contains at least one original coordinate, hence
there are at most four clock groups. -/
theorem AnalyticCertificate.ClockSetting.num_groups_le_four {m : ℝ} (σ : ClockSetting m) :
    σ.n ≤ 4 := by
  have hsurj : Function.Surjective σ.ι := by
    intro i
    by_contra hi
    have hnone (j : Fin 4) : σ.ι j ≠ i := fun hj => hi ⟨j, hj⟩
    have hsum := σ.weight_sum i
    simp only [Finset.sum_filter] at hsum
    simp only [hnone, ite_false, sum_const_zero] at hsum
    norm_num at hsum
  simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective σ.ι hsurj

/-- Every clock group contains at most the four original coordinates. -/
theorem AnalyticCertificate.ClockSetting.groupSize_le_four {m : ℝ} (σ : ClockSetting m)
    (i : Fin σ.n) : (∑ j : Fin 4, if σ.ι j = i then (1 : ℝ) else 0) ≤ 4 := by
  calc
    _ ≤ ∑ _j : Fin 4, (1 : ℝ) := by
      apply sum_le_sum
      intro j _
      split_ifs <;> norm_num
    _ = 4 := by norm_num

/-- Identifying the two middle clock groups forces their physical
clock values, `1` and `m`, to agree. -/
theorem AnalyticCertificate.ClockSetting.eq_one_of_middle_tied {m : ℝ} (σ : ClockSetting m)
    (h : σ.ι 1 = σ.ι 2) : m = 1 := by
  have he := (σ.clock 1).symm.trans ((congrArg σ.c h).trans (σ.clock 2))
  simpa [certClock] using he.symm

/-- The actual selected physical ambient has the common block
coordinate representation used by every extraction estimate. -/
theorem MixedSelectedMeshProfile.has_physical_block_coordinates {γ β m : ℝ}
    (M : MixedSelectedMeshProfile γ β m) (hm : 0 < m) :
    HasPhysicalBlockCoordinates (M.physical.ambient hm) :=
  physicalAmbient_has_block_coordinates hm M.physical.profile_bounds
    M.physical.profile_lipschitz M.input.τ

end Submission.Obl.br3_selected_profile_affine_block_laws
