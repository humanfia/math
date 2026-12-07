/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/TerminalSource.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.TerminalSubgraph
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.SharpReversePopulation

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

open Finset
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos)

namespace Duality

/-- Terminal representatives are actual members of the original union. -/
theorem terminalPencil_subset_original_union {h : ℝ}
    (P : Finset Plane) (T : Plane → Finset Plane) {x : Plane} (hx : x ∈ P) :
    terminalPencil h P T x ⊆ P.biUnion T := by
  classical
  intro l hl
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hl
  exact (gridRep_spec (mem_biUnion.mpr ⟨x, hx, hv⟩)).1

/-- The terminal-rounded full pencils satisfy the normalized upper bound
at twice the original precision, with the exact scalar coefficient charged. -/
theorem terminalPencil_normalized_nc {ρ h η η' s d : ℝ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hs : 0 ≤ s)
    (hh : 0 < h) (hhρ : h ≤ ρ) (hcfg : Cfg ρ η s d P m T)
    (hcoef : ρ ^ (-η) * (3 : ℝ) ^ s ≤ (2 * ρ) ^ (-η')) :
    ∀ x ∈ P, ∀ (z : Plane) (r : ℝ), 2 * ρ ≤ r →
      (((terminalPencil h P T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤
        (2 * ρ) ^ (-η') * r ^ s * m := by
  have hC : 1 ≤ ρ ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (by linarith)
  intro x hx z r hr
  have hr0 : 0 < r := (show 0 < 2 * ρ by positivity).trans_le hr
  have hsource (z : Plane) (r : ℝ) (hr : ρ ≤ r) :
      (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ s * m := by
    have hnc : Submission.Lib.BR3Incidence.Nonconcentrated ρ s (ρ ^ (-η)) (T x) :=
      (hcfg.2.2.2.2.2 x hx).2.2.2.1
    have h := hnc.count_le hC hs z r hr
    simpa only [(hcfg.2.2.2.2.2 x hx).1] using h
  exact (terminalPencil_frostman hh hhρ (by positivity) hs P T hx hsource z r
    (by linarith)).trans (by gcongr)

/-- The accepted terminal regularity theorem also gives the pair-valued
grid labels used by sharp reverse-population pruning. -/
theorem terminalPencil_grid_regular {ρ : ℝ} (N n : ℕ)
    (hsmall : 2 * mesh N n ≤ ρ) (P : Finset Plane) (T : Plane → Finset Plane)
    (hsep : ∀ x ∈ P, ∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l')
    (hreg : ∀ k ≤ n, ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
      ((T x).filter (fun v => grid (mesh N k) v = grid (mesh N k) l)).card =
        ((T y).filter (fun v => grid (mesh N k) v = grid (mesh N k) l')).card) :
    ∀ k ≤ n, ∀ x ∈ P, ∀ y ∈ P,
      ∀ l ∈ terminalPencil (mesh N n) P T x, ∀ l' ∈ terminalPencil (mesh N n) P T y,
      (((terminalPencil (mesh N n) P T x).filter (fun v =>
        grid (mesh N k) v = grid (mesh N k) l)).card) =
      (((terminalPencil (mesh N n) P T y).filter (fun v =>
        grid (mesh N k) v = grid (mesh N k) l')).card) := by
  have hregB : ∀ k ≤ n, ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
      ((T x).filter (fun v => Submission.Obl.br3_rw_regularize.blockGrid N k v =
        Submission.Obl.br3_rw_regularize.blockGrid N k l)).card =
      ((T y).filter (fun v => Submission.Obl.br3_rw_regularize.blockGrid N k v =
        Submission.Obl.br3_rw_regularize.blockGrid N k l')).card := by
    intro k hk x hx y hy l hl v hv
    simpa only [mesh, grid_block_iff N k] using hreg k hk x hx y hy l hl v hv
  intro k hk x hx y hy l hl v hv
  simpa only [mesh, grid_block_iff N k] using
    terminalPencil_block_regular N n hsmall P T hsep hregB k hk x hx y hy l hl v hv

end Duality

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
