/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SoftProfiles/GoodSupport.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.PointGood
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.GridInterface

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles

open Finset
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos)
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning

/-- Extend avoidance of the original rich cells to every coarse scale.
At large scales the full point count already satisfies the bound. -/
theorem original_support_of_good_cells {N n : ℕ} {ρ ζ ε t : ℝ}
    {P : Finset Plane} {T G : Plane → Finset Plane}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (ht : 0 ≤ t) (hε : 0 < ε)
    (hζt : ζ * t ≤ ε) (hGT : ∀ x ∈ P, G x ⊆ T x)
    (hgood : ∀ k : ℕ, k ≤ n → ρ ≤ mesh N k → mesh N k ≤ ρ ^ ζ →
      ∀ l ∈ P.biUnion G, grid (mesh N k) l ∉ richCoarseCells P T ρ (mesh N k) (ε / 4) t)
    {k : ℕ} (hkn : k ≤ n) (hρk : ρ ≤ mesh N k)
    {l : Plane} (hl : l ∈ P.biUnion G) :
    ((tubeSupport P T (grid (mesh N k)) (grid (mesh N k) l)).card : ℝ) ≤
      ρ ^ (-ε) * (mesh N k) ^ t * P.card := by
  classical
  have hk := mesh_pos N k
  by_cases hsmall : mesh N k ≤ ρ ^ ζ
  · have hn := hgood k hkn hρk hsmall l hl
    have hlT : l ∈ P.biUnion T := by
      obtain ⟨x, hx, hl⟩ := mem_biUnion.mp hl
      exact mem_biUnion.mpr ⟨x, hx, hGT x hx hl⟩
    have hbound : ((tubeSupport P T (grid (mesh N k)) (grid (mesh N k) l)).card : ℝ) ≤
        ρ ^ (-(ε / 4)) * (mesh N k) ^ t * P.card := by
      by_contra hbad
      exact hn (mem_filter.mpr ⟨mem_image_of_mem _ hlT, lt_of_not_ge hbad⟩)
    have hp : ρ ^ (-(ε / 4)) ≤ ρ ^ (-ε) :=
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
    exact hbound.trans (by gcongr)
  · have hone : 1 ≤ ρ ^ (-ε) * (mesh N k) ^ t := by
      calc
        1 ≤ ρ ^ (-ε + ζ * t) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1.le (by linarith)
        _ = ρ ^ (-ε) * (ρ ^ ζ) ^ t := by
          rw [← Real.rpow_mul hρ.le, ← Real.rpow_add hρ]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Real.rpow_nonneg hρ.le _) (le_of_not_ge hsmall) ht)
          (Real.rpow_nonneg hρ.le _)
    exact (Nat.cast_le.mpr (card_filter_le _ _)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hone (Nat.cast_nonneg P.card))

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles
