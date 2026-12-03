import Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Cell

namespace Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2

open Finset

/-- The same cell count holds for an arbitrary finite subfamily. -/
theorem cell_subfamily_card_le {m J : ℕ} (S : Finset (Fin m))
    (W P : Fin m → Plane) (χ : Fin m → Fin J)
    {ρ δ R : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hR : 0 ≤ R)
    (V X : Plane)
    (hsep : ∀ i j, i ≠ j → χ i = χ j →
      ρ ≤ ‖W i - W j‖ ∨ δ ≤ ‖P i - P j‖)
    (hW : ∀ i ∈ S, ‖W i - V‖ ≤ R * ρ)
    (hP : ∀ i ∈ S, ‖P i - X‖ ≤ 2 * δ) :
    (S.card : ℝ) ≤ J * ((8 * R + 2) ^ 2 * 18 ^ 2) := by
  classical
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  simpa using cell_card_le (fun i => W (e i).val) (fun i => P (e i).val)
    (fun i => χ (e i).val) hρ hδ hR V X
    (fun i j hij hc => hsep _ _ (by
      intro he
      exact hij (e.injective (Subtype.ext he))) hc)
    (fun i => hW _ (e i).property) (fun i => hP _ (e i).property)

/-- Arbitrary averaging boxes have bounded overlap whenever membership puts
their physical position centers within two position scales of the point. -/
theorem site_boxes_overlap_le {α : Type*} {m J : ℕ}
    (box : Fin m → Set α) (point : α → Plane)
    (W P : Fin m → Plane) (χ : Fin m → Fin J)
    {ρ δ R : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hR : 0 ≤ R)
    (V : Plane)
    (hsep : ∀ i j, i ≠ j → χ i = χ j →
      ρ ≤ ‖W i - W j‖ ∨ δ ≤ ‖P i - P j‖)
    (hW : ∀ i, ‖W i - V‖ ≤ R * ρ)
    (hbox : ∀ i x, x ∈ box i → ‖P i - point x‖ ≤ 2 * δ)
    (x : α) :
    (∑ i, (box i).indicator (fun _ => (1 : ℝ)) x) ≤
      J * ((8 * R + 2) ^ 2 * 18 ^ 2) := by
  classical
  have hc := cell_subfamily_card_le (univ.filter (fun i => x ∈ box i)) W P χ
    hρ hδ hR V (point x) hsep (fun i _ => hW i)
    (fun i hi => hbox i x (mem_filter.mp hi).2)
  convert hc using 1
  simp only [Set.indicator, Finset.sum_boole]

end Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2
