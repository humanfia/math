import Submission.Lib.K4OriginalGeometricReference.PotentialGroups

namespace Submission.Obl.k4_physical_parent_potential_candidates

open scoped BigOperators

noncomputable section

/-- The physical census and mass-free base filling select a group against the
full old reference. The source and group masses need no normalization. -/
theorem exists_heavy_group_of_physical_census
    {I J : Type*} [Fintype I]
    (joint : Finset J) (cells : I → Finset J) (lists : J → Finset I)
    (mass : I → ℝ) {reference sourceLoss fillingLoss listLoss censusLoss θ p w d : ℝ}
    (href : 0 < reference) (hsourceLoss : 0 < sourceLoss)
    (hfillingLoss : 0 < fillingLoss) (hlistLoss : 0 < listLoss)
    (hcensusLoss : 0 < censusLoss) (hθ : 0 < θ) (hp : 0 < p) (hw : 0 < w)
    (hmass : ∀ i, 0 ≤ mass i)
    (hsource : reference / sourceLoss ≤ ∑ i, mass i)
    (hsub : ∀ i, cells i ⊆ joint)
    (hlists : ∀ i j, j ∈ cells i → i ∈ lists j)
    (hlists_card : ∀ j ∈ joint, ((lists j).card : ℝ) ≤ listLoss)
    (hfill : ∀ i, 0 < mass i → θ ≤ ((cells i).card : ℝ) * fillingLoss * p ^ 3)
    (hcensus : (joint.card : ℝ) ≤ censusLoss / (p ^ 3 * w ^ d)) :
    ∃ i, 0 < mass i ∧
      reference * θ * w ^ d / (sourceLoss * fillingLoss * listLoss * censusLoss) ≤ mass i := by
  have hwd : 0 < w ^ d := Real.rpow_pos_of_pos hw d
  have hcensus' : (joint.card : ℝ) * p ^ 3 ≤ censusLoss / w ^ d := by
    calc
      _ ≤ (censusLoss / (p ^ 3 * w ^ d)) * p ^ 3 :=
        mul_le_mul_of_nonneg_right hcensus (pow_nonneg hp.le 3)
      _ = _ := by field_simp
  obtain ⟨i, hi, hbound⟩ :=
    Submission.Lib.K4OriginalGeometricReference.exists_heavy_positive_potential_group_from_base_filling
      joint cells lists mass hθ hfillingLoss hlistLoss hp
      (div_pos hcensusLoss hwd) (div_pos href hsourceLoss) hmass hsource hsub hlists
      hlists_card hfill hcensus'
  refine ⟨i, hi, ?_⟩
  convert hbound using 1 <;> field_simp

end

end Submission.Obl.k4_physical_parent_potential_candidates
