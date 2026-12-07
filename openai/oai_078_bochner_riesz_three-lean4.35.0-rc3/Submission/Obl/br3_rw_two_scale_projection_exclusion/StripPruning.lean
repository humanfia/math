import Submission.Obl.br3_rw_two_scale_projection_exclusion.Pruning
import Submission.Obl.br3_regular_time_mesh_transfer.TimePrefixes

namespace Submission.Obl.br3_rw_two_scale_projection_exclusion

open Finset

/-- Specialize robust strip pruning to arbitrary positive fine and coarse
meshes. A fine interval meets at most two coarse intervals. -/
theorem prune_projection_strips (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (a : ℝ)
    {δ r τ L M N : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r) (hM : 0 < M)
    (hupper : ((S.image (fun x => ⌊(x 1 - a * x 0) / δ⌋)).card : ℝ) ≤ N)
    (hbudget : 2 * N < L * M)
    (hrobust : ∀ Q : Finset (EuclideanSpace ℝ (Fin 2)), Q ⊆ S →
      τ ≤ ∑ x ∈ Q, μ x →
      L ≤ ((Q.image (fun x => ⌊(x 1 - a * x 0) / r⌋)).card : ℝ)) :
    ∃ G : Finset (EuclideanSpace ℝ (Fin 2)), G ⊆ S ∧
      (∑ x ∈ S \ G, μ x) < τ ∧
      (∀ j : ℤ,
        (((G.filter (fun x => ⌊(x 1 - a * x 0) / r⌋ = j)).image
          (fun x => ⌊(x 1 - a * x 0) / δ⌋)).card : ℝ) ≤ M) ∧
      (∀ x ∈ G, ∀ y ∈ S,
        ⌊(y 1 - a * y 0) / r⌋ = ⌊(x 1 - a * x 0) / r⌋ → y ∈ G) := by
  classical
  apply prune_large_image_fibers S μ (fun x => ⌊(x 1 - a * x 0) / δ⌋)
    (fun x => ⌊(x 1 - a * x 0) / r⌋) hM (K := 2)
  · intro i
    let T := S.filter (fun x => ⌊(x 1 - a * x 0) / δ⌋ = i)
    have hfine : (T.image (fun x => ⌊(x 1 - a * x 0) / δ⌋)).card ≤ 1 := by
      apply card_le_one.mpr
      intro u hu v hv
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
      exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have hh := Submission.Obl.br3_regular_time_mesh_transfer.floor_image_card_le
      T (fun x => x 1 - a * x 0) hδ hδr
    have htwo : (T.image (fun x => ⌊(x 1 - a * x 0) / r⌋)).card ≤ 2 := by omega
    exact_mod_cast htwo
  · exact (mul_le_mul_of_nonneg_left hupper (by norm_num : (0 : ℝ) ≤ 2)).trans_lt hbudget
  · exact hrobust

end Submission.Obl.br3_rw_two_scale_projection_exclusion
