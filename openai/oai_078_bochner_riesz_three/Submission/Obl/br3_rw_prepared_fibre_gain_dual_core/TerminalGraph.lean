/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/TerminalGraph.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
-- Reused from this obligation o005, peer x0093, commit4a255645.
-- Existing source attributions are retained below.
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.TerminalSource
import Submission.Lib.BR3PreparedDualGain

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain

open Finset
open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane residual)
open Submission.Lib.BR3PreparedDualGain (reverseFibre)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos)
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning (gridReps)
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Duality

private noncomputable def pairEdges (P : Finset Plane) (G : Plane → Finset Plane) :
    Finset (Plane × Plane) := by
  classical
  exact (P.sigma G).image (fun e => (e.1, e.2))

private theorem pairEdges_mem {P : Finset Plane} {G : Plane → Finset Plane} {x l : Plane} :
    (x, l) ∈ pairEdges P G ↔ x ∈ P ∧ l ∈ G x := by
  classical
  simp [pairEdges]

private theorem pairEdges_card (P : Finset Plane) (G : Plane → Finset Plane) :
    ((pairEdges P G).card : ℝ) = ∑ x ∈ P, ((G x).card : ℝ) := by
  classical
  have hinj : Function.Injective (fun e : (Σ _ : Plane, Plane) => (e.1, e.2)) := by
    rintro ⟨x, l⟩ ⟨y, v⟩ h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl
  simp only [pairEdges, card_image_of_injective _ hinj, card_sigma, Nat.cast_sum]

/-- Choose both terminal colours by actual incidence mass. The retained
lines and every reverse fibre are separated at the doubled incidence
width; their vertices remain actual original representatives and points. -/
theorem exists_separated_terminal_graph_with_source_separation {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (N n : ℕ)
    (hscale : mesh N n ≤ ρ / 4) (hprev : ρ / 4 < mesh N (n - 1))
    (P : Finset Plane) (T G : Plane → Finset Plane)
    (hGT : ∀ x ∈ P, G x ⊆ T x)
    (hPsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y)
    (hTsep : ∀ x ∈ P, ∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') :
    ∃ F : Plane → Finset Plane,
      (∀ x ∈ P, F x ⊆ terminalSubpencil (mesh N n) P T G x) ∧
      (∑ x ∈ P, ((G x).card : ℝ)) ≤
        (16 * (2 : ℝ) ^ N) ^ 4 * ∑ x ∈ P, ((F x).card : ℝ) ∧
      (∀ l ∈ P.biUnion F, ∀ l' ∈ P.biUnion F, l ≠ l' → 2 * ρ ≤ dist l l') ∧
      (∀ l : Plane, ∀ x ∈ reverseFibre P F l, ∀ y ∈ reverseFibre P F l,
        x ≠ y → 2 * ρ ≤ dist x y) ∧
      (∀ x ∈ P, ∀ y ∈ P, (F x).Nonempty → (F y).Nonempty →
        x ≠ y → 2 * ρ ≤ dist x y) := by
  classical
  let h := mesh N n
  let A := terminalSubpencil h P T G
  have hh : 0 < h := mesh_pos N n
  have hsmall : 2 * h ≤ ρ := by dsimp [h]; linarith
  let H := pairEdges P A
  obtain ⟨c, e, hcolour⟩ := exists_terminal_edge_colours N h H
  let F : Plane → Finset Plane := fun x =>
    (A x).filter (fun l => wideColor (16 * 2 ^ N) h x = c ∧ wideColor (16 * 2 ^ N) h l = e)
  have hFsub (x : Plane) : F x ⊆ A x := filter_subset _ _
  have hFcolour (x l : Plane) (hl : l ∈ F x) :
      wideColor (16 * 2 ^ N) h x = c ∧ wideColor (16 * 2 ^ N) h l = e :=
    (mem_filter.mp hl).2
  have hgraph : H.filter (fun z => wideColor (16 * 2 ^ N) h z.1 = c ∧
      wideColor (16 * 2 ^ N) h z.2 = e) = pairEdges P F := by
    ext z
    rcases z with ⟨x, l⟩
    simp only [mem_filter, H, pairEdges_mem, F]
    tauto
  have hmass : (∑ x ∈ P, ((G x).card : ℝ)) ≤
      (16 * (2 : ℝ) ^ N) ^ 4 * ∑ x ∈ P, ((F x).card : ℝ) := by
    have hcards : (∑ x ∈ P, ((G x).card : ℝ)) = (H.card : ℝ) := by
      change (∑ x ∈ P, ((G x).card : ℝ)) = ((pairEdges P A).card : ℝ)
      rw [pairEdges_card]
      apply sum_congr rfl
      intro x hx
      rw [terminalSubpencil_card hh hsmall P T G hx (hGT x hx) (hTsep x hx)]
    simpa only [hcards, hgraph, pairEdges_card] using hcolour
  have hpalette : 2 * ρ ≤ (((16 * 2 ^ N : ℕ) : ℝ) - 1) * h :=
    terminal_palette_scale hρ hρ1 N n hscale hprev
  have hM : 1 ≤ 16 * 2 ^ N := Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine ⟨F, fun x _ => hFsub x, hmass, ?_, ?_, ?_⟩
  · have hwide (l : Plane) (hl : l ∈ P.biUnion F) :
        l ∈ wideReps (P.biUnion T) (16 * 2 ^ N) h e := by
      obtain ⟨x, hx, hl⟩ := mem_biUnion.mp hl
      have hlA := hFsub x hl
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hlA
      exact mem_filter.mpr ⟨mem_image_of_mem _
        (mem_biUnion.mpr ⟨x, hx, hGT x hx hv⟩), (hFcolour x _ hl).2⟩
    intro l hl l' hl' hne
    exact hpalette.trans (wideReps_separated hM hh (P.biUnion T) e
      l (hwide l hl) l' (hwide l' hl') hne).le
  · intro l x hx y hy hne
    obtain ⟨hxP, hlx⟩ := mem_filter.mp hx
    obtain ⟨hyP, hly⟩ := mem_filter.mp hy
    exact hpalette.trans (wide_original_points_separated hM hh hsmall P hPsep c
      x (mem_filter.mpr ⟨hxP, (hFcolour x l hlx).1⟩)
      y (mem_filter.mpr ⟨hyP, (hFcolour y l hly).1⟩) hne).le
  · intro x hx y hy hFx hFy hne
    obtain ⟨l, hl⟩ := hFx
    obtain ⟨v, hv⟩ := hFy
    exact hpalette.trans (wide_original_points_separated hM hh hsmall P hPsep c
      x (mem_filter.mpr ⟨hx, (hFcolour x l hl).1⟩)
      y (mem_filter.mpr ⟨hy, (hFcolour y v hv).1⟩) hne).le

/-- The original terminal-graph interface is retained for the finest gain. -/
theorem exists_separated_terminal_graph {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (N n : ℕ)
    (hscale : mesh N n ≤ ρ / 4) (hprev : ρ / 4 < mesh N (n - 1))
    (P : Finset Plane) (T G : Plane → Finset Plane)
    (hGT : ∀ x ∈ P, G x ⊆ T x)
    (hPsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y)
    (hTsep : ∀ x ∈ P, ∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') :
    ∃ F : Plane → Finset Plane,
      (∀ x ∈ P, F x ⊆ terminalSubpencil (mesh N n) P T G x) ∧
      (∑ x ∈ P, ((G x).card : ℝ)) ≤
        (16 * (2 : ℝ) ^ N) ^ 4 * ∑ x ∈ P, ((F x).card : ℝ) ∧
      (∀ l ∈ P.biUnion F, ∀ l' ∈ P.biUnion F, l ≠ l' → 2 * ρ ≤ dist l l') ∧
      (∀ l : Plane, ∀ x ∈ reverseFibre P F l, ∀ y ∈ reverseFibre P F l,
        x ≠ y → 2 * ρ ≤ dist x y) := by
  obtain ⟨F, hF, hmass, hsep, hreverse, _hsource⟩ :=
    exists_separated_terminal_graph_with_source_separation hρ hρ1 N n hscale hprev P T G hGT hPsep hTsep
  exact ⟨F, hF, hmass, hsep, hreverse⟩

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain
