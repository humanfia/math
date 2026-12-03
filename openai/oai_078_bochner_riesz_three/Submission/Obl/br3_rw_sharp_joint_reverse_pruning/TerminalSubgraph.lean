/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/TerminalSubgraph.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.TerminalColoring

/-!
# Retained subgraphs under one fixed terminal rounding

Every image in this file uses the representatives of the ORIGINAL union.
Pencil injectivity preserves fine incidence mass and permits exact lifting
of a selected rounded subgraph back to the original assigned graph.
-/

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning
namespace Duality

open Finset
open scoped BigOperators

noncomputable def terminalSubpencil (h : ℝ) (P : Finset Plane)
    (T G : Plane → Finset Plane) (x : Plane) : Finset Plane := by
  classical
  exact (G x).image (gridRep (P.biUnion T) h)

/-- Restriction and terminal rounding use the same ambient representatives. -/
theorem terminalSubpencil_subset {h : ℝ} (P : Finset Plane)
    (T G : Plane → Finset Plane) {x : Plane} (hG : G x ⊆ T x) :
    terminalSubpencil h P T G x ⊆ terminalPencil h P T x :=
  image_subset_image hG

/-- Every retained row has exactly the same mass before and after rounding. -/
theorem terminalSubpencil_card {δ h : ℝ} (hh : 0 < h) (hsmall : 2 * h ≤ δ)
    (P : Finset Plane) (T G : Plane → Finset Plane) {x : Plane} (hx : x ∈ P)
    (hG : G x ⊆ T x)
    (hsep : ∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → δ ≤ dist l l') :
    (terminalSubpencil h P T G x).card = (G x).card := by
  classical
  exact card_image_of_injOn ((gridRep_injOn_of_separated hh hsmall (T x) (P.biUnion T)
    (subset_biUnion_of_mem T hx) hsep).mono hG)

/-- Any rounded ball count is charged to the retained ORIGINAL row, with
only the radius enlarged. -/
theorem terminalSubpencil_ball_le {h : ℝ} (hh : 0 < h) (P : Finset Plane)
    (T G : Plane → Finset Plane) {x : Plane} (hx : x ∈ P) (hG : G x ⊆ T x)
    (z : Plane) (r : ℝ) :
    (((terminalSubpencil h P T G x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤
      (((G x).filter (fun l => dist l z ≤ r + 2 * h)).card : ℝ) := by
  classical
  have hsub : (G x).filter (fun l => dist (gridRep (P.biUnion T) h l) z ≤ r) ⊆
      (G x).filter (fun l => dist l z ≤ r + 2 * h) := by
    intro l hl
    obtain ⟨hlG, hlball⟩ := mem_filter.mp hl
    refine mem_filter.mpr ⟨hlG, ?_⟩
    have hd := dist_gridRep hh (mem_biUnion.mpr ⟨_, hx, hG hlG⟩)
    have ht := dist_triangle l (gridRep (P.biUnion T) h l) z
    linarith
  calc
    _ ≤ (((G x).filter (fun l => dist (gridRep (P.biUnion T) h l) z ≤ r)).card : ℝ) := by
      rw [terminalSubpencil, filter_image]
      exact Nat.cast_le.mpr card_image_le
    _ ≤ _ := Nat.cast_le.mpr (card_le_card hsub)

/-- Original-normalized line-ball incidence bounds pass to any retained
terminal subgraph without renormalizing its probabilities. -/
theorem terminalSubpencil_incidence_ball_le {h : ℝ} (hh : 0 < h) (P : Finset Plane)
    (T G F : Plane → Finset Plane) (hG : ∀ x ∈ P, G x ⊆ T x)
    (hF : ∀ x ∈ P, F x ⊆ terminalSubpencil h P T G x) (z : Plane) (r : ℝ) :
    (∑ x ∈ P, (((F x).filter (fun l => dist l z ≤ r)).card : ℝ)) ≤
      ∑ x ∈ P, (((G x).filter (fun l => dist l z ≤ r + 2 * h)).card : ℝ) := by
  classical
  apply sum_le_sum
  intro x hx
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (hF x hx)))).trans
    (terminalSubpencil_ball_le hh P T G hx (hG x hx) z r)

/-- A selected terminal row lifts exactly to a subset of its original row. -/
theorem lift_terminal_row {δ h : ℝ} (hh : 0 < h) (hsmall : 2 * h ≤ δ)
    (P : Finset Plane) (T : Plane → Finset Plane) {x : Plane} (hx : x ∈ P)
    (hsep : ∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → δ ≤ dist l l')
    (F : Finset Plane) (hF : F ⊆ terminalPencil h P T x) :
    ∃ H : Finset Plane, H ⊆ T x ∧ H.card = F.card ∧
      H.image (gridRep (P.biUnion T) h) = F := by
  classical
  let H := (T x).filter (fun l => gridRep (P.biUnion T) h l ∈ F)
  have himage : H.image (gridRep (P.biUnion T) h) = F := by
    ext l
    constructor
    · intro hl
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hl
      exact (mem_filter.mp hv).2
    · intro hl
      obtain ⟨v, hv, rfl⟩ := mem_image.mp (hF hl)
      exact mem_image.mpr ⟨v, mem_filter.mpr ⟨hv, hl⟩, rfl⟩
  refine ⟨H, filter_subset _ _, ?_, himage⟩
  rw [← himage]
  exact (card_image_of_injOn ((gridRep_injOn_of_separated hh hsmall (T x) (P.biUnion T)
    (subset_biUnion_of_mem T hx) hsep).mono (filter_subset _ _))).symm

/-- Simultaneous lifting preserves every selected row degree and all coarse
union labels. Consequently the original retained-excess theorem can be used
after terminal colouring and later degree selection. -/
theorem lift_terminal_subgraph {δ h : ℝ} (hh : 0 < h) (hsmall : 2 * h ≤ δ)
    (P : Finset Plane) (T F : Plane → Finset Plane)
    (hsep : ∀ x ∈ P, ∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → δ ≤ dist l l')
    (hF : ∀ x ∈ P, F x ⊆ terminalPencil h P T x) :
    ∃ G : Plane → Finset Plane,
      (∀ x ∈ P, G x ⊆ T x ∧ (G x).card = (F x).card ∧
        (G x).image (gridRep (P.biUnion T) h) = F x) ∧
      ∀ {I : Type} [DecidableEq I] (label : Plane → I),
        (∀ l ∈ P.biUnion T, label (gridRep (P.biUnion T) h l) = label l) →
        (P.biUnion G).image label = (P.biUnion F).image label := by
  classical
  have hchoose (x : Plane) : ∃ H : Finset Plane, x ∈ P → H ⊆ T x ∧
      H.card = (F x).card ∧ H.image (gridRep (P.biUnion T) h) = F x := by
    by_cases hx : x ∈ P
    · obtain ⟨H, hH⟩ := lift_terminal_row hh hsmall P T hx (hsep x hx) (F x) (hF x hx)
      exact ⟨H, fun _ => hH⟩
    · exact ⟨∅, fun h => (hx h).elim⟩
  choose G hG using hchoose
  refine ⟨G, hG, ?_⟩
  intro I _ label hlabel
  ext b
  constructor
  · intro hb
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hb
    obtain ⟨x, hx, hl⟩ := mem_biUnion.mp hl
    refine mem_image.mpr ⟨gridRep (P.biUnion T) h l, ?_, ?_⟩
    · apply mem_biUnion.mpr
      refine ⟨x, hx, ?_⟩
      rw [← (hG x hx).2.2]
      exact mem_image_of_mem _ hl
    · exact hlabel _ (mem_biUnion.mpr ⟨_, hx, (hG x hx).1 hl⟩)
  · intro hb
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hb
    obtain ⟨x, hx, hl⟩ := mem_biUnion.mp hl
    rw [← (hG x hx).2.2] at hl
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hl
    refine mem_image.mpr ⟨v, mem_biUnion.mpr ⟨_, hx, hv⟩, ?_⟩
    exact (hlabel _ (mem_biUnion.mpr ⟨_, hx, (hG x hx).1 hv⟩)).symm

end Duality
end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
