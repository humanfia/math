/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SoftProfiles/RetainedPrefixes.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_isotropic_grid_projections.Counting
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.API
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.GridTransfer
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.TerminalRounding
import Submission.Lib.BR3PrefixMass

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos cell)
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Duality
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

/-- Actual original cell populations bound any terminal-rounded retained
pencil. This is a count on that pencil, without a support expectation. -/
theorem terminal_subset_prefix_mass {N n k : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hscale : mesh N n ≤ ρ / 4) (hkn : k ≤ n)
    (P : Finset Plane) (T : Plane → Finset Plane) {x : Plane} (hx : x ∈ P)
    (hsep : ∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l')
    (μ : ℕ)
    (hpop : ∀ b ∈ (T x).image (blockGrid N k),
      ((T x).filter (fun l => blockGrid N k l = b)).card = μ)
    (W : Finset Plane) (hW : W ⊆ terminalPencil (mesh N n) P T x) :
    (W.card : ℝ) ≤ (μ : ℝ) * (W.image (blockGrid N k)).card := by
  classical
  apply Submission.Obl.br3_isotropic_grid_projections.card_le_of_fibers
  intro b
  have hsub : W.filter (fun l => blockGrid N k l = b) ⊆
      (terminalPencil (mesh N n) P T x).filter (fun l => blockGrid N k l = b) :=
    filter_subset_filter _ hW
  have hterminal := terminalPencil_population (mesh_pos N n)
    (show 2 * mesh N n ≤ ρ by linarith) P T hx hsep (blockGrid N k) b
    (fun l hl => terminal_gridRep_prefix N k n hkn (P.biUnion T) hl)
  have hbound : ((T x).filter (fun l => blockGrid N k l = b)).card ≤ μ := by
    by_cases hb : b ∈ (T x).image (blockGrid N k)
    · exact (hpop b hb).le
    · have he : (T x).filter (fun l => blockGrid N k l = b) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro l hl heq
        exact hb (mem_image.mpr ⟨l, hl, heq⟩)
      simp only [he, card_empty]
      exact Nat.zero_le _
  exact_mod_cast (card_le_card hsub).trans (hterminal.trans_le hbound)

/-- An actual degree-retaining subgraph of terminal-rounded pencils
retains the original coarse excess, losing only its chosen degree loss.
The conclusion holds for every retained source point. -/
theorem retained_prefix_excess {N n k : ℕ} {ρ η s d θ v : ℝ}
    (hρ : 0 < ρ) (hscale : mesh N n ≤ ρ / 4) (hkn : k ≤ n)
    (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane) (hm : 0 < m)
    (hcfg : Configuration ρ η s d m P T)
    (hreg : ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
      (cell (T x) (blockGrid N k) l).card = (cell (T y) (blockGrid N k) l').card)
    (hexcess : ∃ x ∈ P,
      ρ ^ (-θ) * ((2 : ℝ) ^ (N * k)) ^ s <
        (((T x).image (blockGrid N k)).card : ℝ))
    {x : Plane} (hx : x ∈ P) (W : Finset Plane)
    (hW : W ⊆ terminalPencil (mesh N n) P T x)
    (hdegree : ρ ^ v * m ≤ (W.card : ℝ)) :
    ρ ^ (v - θ) * ((2 : ℝ) ^ (N * k)) ^ s <
      ((W.image (blockGrid N k)).card : ℝ) := by
  classical
  obtain ⟨F, μ, hF, hμ, hprod, hcount, huniform⟩ :=
    Submission.Lib.BR3PrefixMass.common_population P T (blockGrid N k) m
      hcfg.nonempty hm hcfg.card_eq hreg
  have hprodR : (F : ℝ) * μ = m := by exact_mod_cast hprod
  have hμR : 0 < (μ : ℝ) := Nat.cast_pos.mpr hμ
  have hbound := terminal_subset_prefix_mass hρ hscale hkn P T hx
    (hcfg.line_sep x hx) μ (huniform x hx) W hW
  have hretained : ρ ^ v * F ≤ ((W.image (blockGrid N k)).card : ℝ) := by
    apply (mul_le_mul_iff_of_pos_right hμR).mp
    calc
      ρ ^ v * F * μ = ρ ^ v * m := by rw [mul_assoc, hprodR]
      _ ≤ (W.card : ℝ) := hdegree
      _ ≤ (μ : ℝ) * (W.image (blockGrid N k)).card := hbound
      _ = _ := by ring
  obtain ⟨x₀, hx₀, hexcess₀⟩ := hexcess
  rw [hcount x₀ hx₀] at hexcess₀
  calc
    _ = ρ ^ v * (ρ ^ (-θ) * ((2 : ℝ) ^ (N * k)) ^ s) := by
      rw [← mul_assoc, ← Real.rpow_add hρ]
      congr 2
    _ < ρ ^ v * F := mul_lt_mul_of_pos_left hexcess₀ (Real.rpow_pos_of_pos hρ _)
    _ ≤ _ := hretained

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles
