/-
Adapted from: here:o204
Original o204 sources and file-level provenance are recorded below.
-/
/- Original provenance: here:o204, session x0706, commit d013eb32;
   original file Submission/Obl/k4_uniform_sampled_isotropic_branches/HeavyGeometricGroups.lean. -/
import Submission.Lib.K4OriginalGeometricReference.PotentialGroups

/-!
Keeping the earlier original source mass in the joint support bound lets
it cancel in heavy-group selection. The remaining reference is geometric;
it need not equal any old narrowed chart's full assignment prior.
-/

namespace Submission.Lib.K4OriginalGeometricReference

noncomputable section

/-- MK base filling plus a source-mass-relative joint support bound gives
an original group floor at the GEOMETRIC signal reference. The earlier
source mass cancels, provided the later counted source retains a fixed
fraction of that same earlier mass. -/
theorem exists_heavy_geometric_reference_group
    {I J : Type*} [Fintype I] (joint : Finset J) (cells : I → Finset J)
    (lists : J → Finset I) (mass : I → ℝ)
    {η Kfill D Ksupport loss mesh earlierMass geometricReference : ℝ}
    (hη : 0 < η) (hKfill : 0 < Kfill) (hD0 : 0 < D) (hKsupport : 0 < Ksupport)
    (hloss : 0 < loss) (hmesh : 0 < mesh) (hMass : 0 < earlierMass)
    (hReference : 0 < geometricReference)
    (hmass : ∀ i, 0 ≤ mass i) (hretained : earlierMass / loss ≤ ∑ i, mass i)
    (hsub : ∀ i, cells i ⊆ joint)
    (hlists : ∀ i j, j ∈ cells i → i ∈ lists j)
    (hD : ∀ j ∈ joint, ((lists j).card : ℝ) ≤ D)
    (hfilling : ∀ i, 0 < mass i → η ≤ ((cells i).card : ℝ) * Kfill * mesh ^ 3)
    (hjoint : (joint.card : ℝ) * mesh ^ 3 ≤ Ksupport * earlierMass / geometricReference) :
    ∃ i, 0 < mass i ∧
      η * geometricReference / (loss * Kfill * D * Ksupport) ≤ mass i := by
  obtain ⟨i, hi, hbound⟩ := exists_heavy_positive_potential_group_from_base_filling
    joint cells lists mass hη hKfill hD0 hmesh (by positivity)
    (show 0 < earlierMass / loss by positivity) hmass hretained hsub hlists hD hfilling hjoint
  refine ⟨i, hi, ?_⟩
  have hid : (earlierMass / loss) * η /
      (Kfill * D * (Ksupport * earlierMass / geometricReference)) =
      η * geometricReference / (loss * Kfill * D * Ksupport) := by
    field_simp [hMass.ne', hloss.ne', hReference.ne', hKfill.ne', hD0.ne', hKsupport.ne']
  simpa only [hid] using hbound

/-- Geometric support and compatible-packet references at two depths have
exactly the ORIGINAL profile ratio. Their shared time and determinant
cancel without any old full-prior calibration. -/
theorem geometric_group_mass_vs_compatible_capacity
    {N oldTime oldDet fSupport fFine Kmass Kcapacity groupMass totalCapacity : ℝ}
    (hN : 0 < N) (hTime : 0 < oldTime) (hDet : 0 < oldDet)
    (hKmass : 0 ≤ Kmass) (hKcapacity : 0 < Kcapacity)
    (hmass : Kmass * (oldTime * oldDet * N ^ (-fSupport)) ≤ groupMass)
    (hcapacity : totalCapacity ≤ Kcapacity * (oldTime * oldDet * N ^ (-fFine))) :
    (Kmass / Kcapacity) * N ^ (-(fSupport - fFine)) * totalCapacity ≤ groupMass := by
  calc
    _ ≤ (Kmass / Kcapacity) * N ^ (-(fSupport - fFine)) *
        (Kcapacity * (oldTime * oldDet * N ^ (-fFine))) :=
      mul_le_mul_of_nonneg_left hcapacity (by positivity)
    _ = Kmass * (oldTime * oldDet * N ^ (-fSupport)) := by
      have hpow : N ^ (-(fSupport - fFine)) * N ^ (-fFine) = N ^ (-fSupport) := by
        rw [← Real.rpow_add hN]
        congr 1
        ring
      calc
        _ = Kmass * oldTime * oldDet *
            (N ^ (-(fSupport - fFine)) * N ^ (-fFine)) := by field_simp
        _ = _ := by rw [hpow]; ring
    _ ≤ _ := hmass

end

end Submission.Lib.K4OriginalGeometricReference
