-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/ProjectionReflection.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.TorusProjection

namespace Submission.Obl.br3_rw_epsilon_gain.TorusGrid

/-- A scalar reflection and translation doubles the number of occupied floor
bins at most. The bound is independent of the mesh and the translation. -/
theorem reflected_bins_card_le {ι : Type*} (P : Finset ι) (g : ι → ℝ) (δ b : ℝ) :
    (P.image (fun p => ⌊(b - g p) / δ⌋)).card ≤
      2 * (P.image (fun p => ⌊g p / δ⌋)).card := by
  classical
  let B := P.image (fun p => ⌊g p / δ⌋)
  let F (i : Fin 2) := B.image (fun z => ⌊b / δ⌋ - z - ((i : ℕ) : ℤ))
  have hcover : P.image (fun p => ⌊(b - g p) / δ⌋) ⊆ Finset.univ.biUnion F := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨i, hi⟩ := floor_add_bit (g p / δ) ((b - g p) / δ)
    have heq : g p / δ + (b - g p) / δ = b / δ := by ring
    rw [heq] at hi
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ?_⟩
    refine ⟨⌊g p / δ⌋, Finset.mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩
    omega
  calc
    _ ≤ (Finset.univ.biUnion F).card := Finset.card_le_card hcover
    _ ≤ ∑ i : Fin 2, (F i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin 2, B.card := Finset.sum_le_sum (fun i _ => Finset.card_image_le)
    _ = _ := by simp [B]

end Submission.Obl.br3_rw_epsilon_gain.TorusGrid
