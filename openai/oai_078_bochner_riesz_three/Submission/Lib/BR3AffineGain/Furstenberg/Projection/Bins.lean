-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Projection/Bins.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Projection.Part3

namespace Submission.Lib.BR3AffineGain.Furstenberg

open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP

/-- Robust projection expansion, expressed by occupied integer bins. -/
theorem graph_bin_expansion (ε b β : ℝ) (hε : 0 < ε) (hb : 0 < b) (hβ : 0 < β) :
    ∃ η δ₀ : ℝ, 0 < η ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ α C : ℝ, 0 < δ → δ ≤ δ₀ → 0 ≤ α → α ≤ 1 - ε →
        1 ≤ C → C ≤ δ ^ (-η) →
        ∀ (G : Finset (ℝ × ℝ)) (S : Finset ℝ), G.Nonempty → S.Nonempty →
          (∀ p ∈ G, |p.1| ≤ 4 ∧ |p.2| ≤ 4) →
          RectangleFrostman δ C (1 + b) G → RealFiniteFrostman δ C β S →
          (∀ t ∈ S, t ∈ Set.Icc (0 : ℝ) 1) →
          (∀ a ∈ G.image Prod.fst, ∀ a' ∈ G.image Prod.fst, a ≠ a' → δ ≤ dist a a') →
          (∀ a ∈ G.image Prod.snd, ∀ a' ∈ G.image Prod.snd, a ≠ a' → δ ≤ dist a a') →
          ((G.image Prod.fst).card : ℝ) ≤ δ ^ (-α - η) →
          ((G.image Prod.snd).card : ℝ) ≤ δ ^ (-α - η) →
          δ ^ (η - 2 * α) ≤ (G.card : ℝ) →
          ∃ t ∈ S, ∀ H : Finset (ℝ × ℝ), H ⊆ G →
            δ ^ η * (G.card : ℝ) ≤ (H.card : ℝ) →
            δ ^ (-α - η) ≤
              ((H.image (fun p => ⌊(p.1 + t * p.2) / δ⌋)).card : ℝ) := by
  classical
  obtain ⟨η, D, hη, hD, hD1, h⟩ := graph_square_expansion ε b β hε hb hβ
  refine ⟨η, D, hη, hD, hD1, ?_⟩
  intro δ α C hδ hδD hα hαmax hC hCb G S hG hS hbound hGF hSF hSb hAsep hBsep hAc hBc hGc
  obtain ⟨t, ht, hproject⟩ := h δ α (1 + b) β C hδ hδD hα hαmax le_rfl le_rfl
    hC hCb G S hG hS hbound hGF hSF hSb hAsep hBsep hAc hBc hGc
  refine ⟨t, ht, ?_⟩
  intro H hHG hH
  exact Submission.Lib.BR3ScalarExpansion.CoverLower.bin_count H (fun p : ℝ × ℝ => p.1 + t * p.2) hδ (hproject H hHG hH)

end Submission.Lib.BR3AffineGain.Furstenberg
