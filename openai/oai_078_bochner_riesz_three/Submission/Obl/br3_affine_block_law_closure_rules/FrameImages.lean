import Submission.Obl.br3_affine_block_law_closure_rules.FramePointLaw
import Submission.Obl.br3_affine_block_law_closure_rules.ReferenceSlices

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

namespace TiedBlockLaw

variable {x q z s σ ρ κ : ℝ} (D : TiedBlockLaw x q z s σ ρ κ)

theorem frame_x_image_cap (hρ : 0 < ρ) (k : Fin D.M) (hk : 0 < D.ν k)
    (E : Finset (Fin D.N)) (t ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (hE : ∀ a ∈ E, |D.o a k 0 - t| ≤ ℓ) :
    ∑ c ∈ E.image (fun a => D.groupBins k a 0),
      fiberIn (D.frameLaw k) univ (fun a => D.groupBins k a 0) c ≤ ρ ^ (-κ) * (ℓ + ρ) ^ x := by
  classical
  rw [sum_fiberIn_values]
  apply le_trans ?_ (D.frame_x_cap k hk t (ℓ + ρ) (by linarith))
  apply sum_le_sum_of_subset_of_nonneg _ (fun a _ _ => D.frameLaw_nonneg k a)
  intro a ha
  obtain ⟨b, hb, hba⟩ := mem_image.mp (mem_filter.mp ha).2
  have hc := (GroupedBlockLaw.close_of_floor_eq hρ ((D.groupBins_eq_iff k b a 0).mp hba 0 rfl)).le
  have ht := abs_sub_le (D.o a k 0) (D.o b k 0) t
  rw [abs_sub_comm (D.o b k 0)] at hc
  exact mem_filter.mpr ⟨mem_univ a, by linarith [hE b hb]⟩

theorem frame_z_image_cap (hρ : 0 < ρ) (k : Fin D.M) (hk : 0 < D.ν k)
    (E : Finset (Fin D.N)) (t ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (hE : ∀ a ∈ E, |D.o a k 3 - t| ≤ ℓ) :
    ∑ c ∈ E.image (fun a => D.groupBins k a 2),
      fiberIn (D.frameLaw k) univ (fun a => D.groupBins k a 2) c ≤ ρ ^ (-κ) * (ℓ + ρ) ^ z := by
  classical
  rw [sum_fiberIn_values]
  apply le_trans ?_ (D.frame_z_cap k hk t (ℓ + ρ) (by linarith))
  apply sum_le_sum_of_subset_of_nonneg _ (fun a _ _ => D.frameLaw_nonneg k a)
  intro a ha
  obtain ⟨b, hb, hba⟩ := mem_image.mp (mem_filter.mp ha).2
  have hc := (GroupedBlockLaw.close_of_floor_eq hρ ((D.groupBins_eq_iff k b a 2).mp hba 3 rfl)).le
  have ht := abs_sub_le (D.o a k 3) (D.o b k 3) t
  rw [abs_sub_comm (D.o b k 3)] at hc
  exact mem_filter.mpr ⟨mem_univ a, by linarith [hE b hb]⟩

end TiedBlockLaw
end Submission.Obl.br3_affine_block_law_closure_rules
