/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/ReverseSources.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
-- Reused from this obligation o005, peer x0093, audited commit298af90d.
-- Existing source attributions are retained below.
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.TerminalSubgraph
import Submission.Obl.br3_rw_multiscale_of_expansion.Windows
import Submission.Lib.BR3PreparedDualGain
import Submission.Obl.br3_rw_critical_endpoint.Light

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain

open Finset
open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PreparedDualGain (reverseFibre dual dualFamily)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos)
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning (grid tubeSupport mem_tubeSupport)
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Duality

/-- The reverse population above a set of terminal representatives is
covered by the ORIGINAL supporting-point sets in its earlier cells.
Only lines are rounded; every reverse-fibre member remains an actual point. -/
theorem terminal_reverse_union_subset (N n k : ℕ) (hkn : k ≤ n)
    (P L : Finset Plane) (T G : Plane → Finset Plane)
    (hGT : ∀ x ∈ P, G x ⊆ T x) :
    L.biUnion (reverseFibre P (terminalSubpencil (mesh N n) P T G)) ⊆
      (L.image (grid (mesh N k))).biUnion (tubeSupport P T (grid (mesh N k))) := by
  classical
  intro x hx
  obtain ⟨l, hl, hx⟩ := mem_biUnion.mp hx
  obtain ⟨hxP, hlG⟩ := mem_filter.mp hx
  obtain ⟨v, hv, hvl⟩ := mem_image.mp hlG
  have hvU : v ∈ P.biUnion T := mem_biUnion.mpr ⟨x, hxP, hGT x hxP hv⟩
  have hprefix : grid (mesh N k) l = grid (mesh N k) v := by
    apply (grid_block_iff N k _ _).mpr
    rw [← hvl]
    exact terminal_gridRep_prefix N k n hkn (P.biUnion T) hvU
  exact mem_biUnion.mpr ⟨grid (mesh N k) l, mem_image_of_mem _ hl,
    mem_tubeSupport.mpr ⟨hxP, v, hGT x hxP hv, hprefix.symm⟩⟩

/-- A terminal line ball meets at most nine earlier cells. Each is charged
once to its original source population, without dividing by a retained
degree or replacing that population by a covering number. -/
theorem terminal_reverse_union_card_le {C : ℝ} (hC : 0 ≤ C)
    (N n k : ℕ) (hkn : k ≤ n) (P L : Finset Plane)
    (T G : Plane → Finset Plane) (hGT : ∀ x ∈ P, G x ⊆ T x)
    (hL : L ⊆ P.biUnion (terminalSubpencil (mesh N n) P T G))
    (hsource : ∀ l ∈ P.biUnion G,
      ((tubeSupport P T (grid (mesh N k)) (grid (mesh N k) l)).card : ℝ) ≤ C)
    (z : Plane) (hball : ∀ l ∈ L, dist l z ≤ mesh N k) :
    ((L.biUnion (reverseFibre P (terminalSubpencil (mesh N n) P T G))).card : ℝ) ≤
      9 * C := by
  classical
  let B := L.image (grid (mesh N k))
  have hB : B.card ≤ 9 :=
    Submission.Obl.br3_rw_critical_endpoint.Boot.cells_of_ball_card (mesh_pos N k) L z hball
  have hcap (b : ℤ × ℤ) (hb : b ∈ B) :
      ((tubeSupport P T (grid (mesh N k)) b).card : ℝ) ≤ C := by
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hb
    obtain ⟨x, hx, hlx⟩ := mem_biUnion.mp (hL hl)
    obtain ⟨v, hv, hvl⟩ := mem_image.mp hlx
    have hvU : v ∈ P.biUnion T := mem_biUnion.mpr ⟨x, hx, hGT x hx hv⟩
    have hprefix : grid (mesh N k) l = grid (mesh N k) v := by
      apply (grid_block_iff N k _ _).mpr
      rw [← hvl]
      exact terminal_gridRep_prefix N k n hkn (P.biUnion T) hvU
    rw [hprefix]
    exact hsource v (mem_biUnion.mpr ⟨x, hx, hv⟩)
  calc
    _ ≤ ((B.biUnion (tubeSupport P T (grid (mesh N k)))).card : ℝ) :=
      Nat.cast_le.mpr (card_le_card (terminal_reverse_union_subset N n k hkn P L T G hGT))
    _ ≤ ∑ b ∈ B, ((tubeSupport P T (grid (mesh N k)) b).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    _ ≤ ∑ _b ∈ B, C := sum_le_sum hcap
    _ = (B.card : ℝ) * C := by simp
    _ ≤ 9 * C := mul_le_mul_of_nonneg_right (by exact_mod_cast hB) hC

/-- Original block source bounds control a ball at every intermediate
radius. The coefficient depends only on the original block length. -/
theorem terminal_reverse_union_ball_bound {ρ ε t r : ℝ}
    (hρ : 0 < ρ) (ht : 0 ≤ t) (N n : ℕ) (hscale : mesh N n ≤ ρ / 4)
    (P L : Finset Plane) (T G : Plane → Finset Plane)
    (hGT : ∀ x ∈ P, G x ⊆ T x)
    (hL : L ⊆ P.biUnion (terminalSubpencil (mesh N n) P T G))
    (hsource : ∀ k : ℕ, k ≤ n → ρ ≤ mesh N k → ∀ l ∈ P.biUnion G,
      ((tubeSupport P T (grid (mesh N k)) (grid (mesh N k) l)).card : ℝ) ≤
        ρ ^ (-ε) * (mesh N k) ^ t * P.card)
    (hr : ρ ≤ r) (hr1 : r ≤ 1) (z : Plane) (hball : ∀ l ∈ L, dist l z ≤ r) :
    ((L.biUnion (reverseFibre P (terminalSubpencil (mesh N n) P T G))).card : ℝ) ≤
      (9 * ((2 : ℝ) ^ N) ^ t) * ρ ^ (-ε) * r ^ t * P.card := by
  classical
  have hr0 : 0 < r := hρ.trans_le hr
  obtain ⟨k, _, hkn, hrk, hkr⟩ :=
    Submission.Obl.br3_rw_multiscale_of_expansion.exists_mesh_near N 0 n
      (Nat.zero_le _) r (hscale.trans (by linarith)) (by simpa [mesh] using hr1)
  have hbound := terminal_reverse_union_card_le
    (show 0 ≤ ρ ^ (-ε) * (mesh N k) ^ t * P.card by
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hρ.le _)
        (Real.rpow_nonneg (mesh_pos N k).le _)) (Nat.cast_nonneg _))
    N n k hkn P L T G hGT hL (hsource k hkn (hr.trans hrk)) z
    (fun l hl => (hball l hl).trans hrk)
  have hp : (mesh N k) ^ t ≤ ((2 : ℝ) ^ N) ^ t * r ^ t := by
    calc
      _ ≤ (((2 : ℝ) ^ N) * r) ^ t := Real.rpow_le_rpow (mesh_pos N k).le hkr ht
      _ = _ := Real.mul_rpow (by positivity) hr0.le
  calc
    _ ≤ 9 * (ρ ^ (-ε) * (mesh N k) ^ t * P.card) := hbound
    _ ≤ 9 * (ρ ^ (-ε) * (((2 : ℝ) ^ N) ^ t * r ^ t) * P.card) := by gcongr
    _ = _ := by ring

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain
