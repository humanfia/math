/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/DualTransport.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.DualSeparation

/-!
# Transporting actual populations to the rounded reverse graph

Rounding increases a ball radius by at most two fine meshes. The population
on the right is always the original assigned incidence population.
-/

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning
namespace Duality

open Finset
open scoped BigOperators

/-- A finite subgraph has no more edges than its ambient graph, counted
from arbitrary reverse fibres. -/
theorem reverse_mass_le_graph (S L : Finset Plane) (H : Finset (Plane × Plane)) :
    (∑ l ∈ L, (S.filter (fun x => (x, l) ∈ H)).card) ≤ H.card := by
  classical
  calc
    _ = ∑ l ∈ L, ∑ x ∈ S, if (x, l) ∈ H then (1 : ℕ) else 0 := by
      simp only [sum_boole, Nat.cast_id]
    _ = ∑ e ∈ S.product L, if e ∈ H then (1 : ℕ) else 0 :=
      (sum_product_right S L (fun e : Plane × Plane => if e ∈ H then (1 : ℕ) else 0)).symm
    _ = ((S.product L).filter (fun e => e ∈ H)).card := sum_boole _ _
    _ ≤ H.card := card_le_card (fun _ hx => (mem_filter.mp hx).2)

/-- A representative lies within two fine meshes of its original point. -/
theorem dist_gridRep {δ : ℝ} (hδ : 0 < δ) {S : Finset Plane} {x : Plane} (hx : x ∈ S) :
    dist x (gridRep S δ x) ≤ 2 * δ := by
  exact (Submission.Obl.br3_rw_critical_endpoint.Boot.dist_lt_of_cell_eq hδ
    ((gridRep_spec hx).2).symm).le

/-- Rounded line-endpoint ball populations are bounded by original assigned
line incidences in a slightly larger ball. This needs no regularity. -/
theorem roundedEdges_ball_le {δ : ℝ} (hδ : 0 < δ)
    (P : Finset Plane) (T : Plane → Finset Plane) (z : Plane) (r : ℝ) :
    (((roundedEdges δ P T).filter (fun e => dist e.2 z ≤ r)).card : ℝ) ≤
      ∑ x ∈ P, (((T x).filter (fun l => dist l z ≤ r + 2 * δ)).card : ℝ) := by
  classical
  let f : (Σ _ : Plane, Plane) → Plane × Plane := fun e =>
    (gridRep P δ e.1, gridRep (P.biUnion T) δ e.2)
  have hsub : (P.sigma T).filter (fun e => dist (f e).2 z ≤ r) ⊆
      P.sigma (fun x => (T x).filter (fun l => dist l z ≤ r + 2 * δ)) := by
    intro e he
    obtain ⟨heS, heball⟩ := mem_filter.mp he
    obtain ⟨hx, hl⟩ := mem_sigma.mp heS
    refine mem_sigma.mpr ⟨hx, mem_filter.mpr ⟨hl, ?_⟩⟩
    have hd := dist_gridRep hδ (mem_biUnion.mpr ⟨_, hx, hl⟩)
    have ht := dist_triangle e.2 (gridRep (P.biUnion T) δ e.2) z
    change dist (gridRep (P.biUnion T) δ e.2) z ≤ r at heball
    linarith
  calc
    _ ≤ (((P.sigma T).filter (fun e => dist (f e).2 z ≤ r)).card : ℝ) := by
      rw [roundedEdges, filter_image]
      exact_mod_cast card_image_le
    _ ≤ ((P.sigma (fun x => (T x).filter (fun l => dist l z ≤ r + 2 * δ))).card : ℝ) :=
      Nat.cast_le.mpr (card_le_card hsub)
    _ = _ := by rw [card_sigma, Nat.cast_sum]

/-- A point-ball population in the separated dual point set is charged to
original line incidence mass, rather than to the unweighted union size. -/
theorem roundedReverse_point_ball_mass_le {δ : ℝ} (hδ : 0 < δ)
    (P : Finset Plane) (T : Plane → Finset Plane) (c d : GridColor) (z : Plane) (r : ℝ) :
    (∑ l ∈ (coloredReps (P.biUnion T) δ d).filter (fun l => dist l z ≤ r),
      ((roundedReverse δ P T c l).card : ℝ)) ≤
      ∑ x ∈ P, (((T x).filter (fun l => dist l z ≤ r + 2 * δ)).card : ℝ) := by
  classical
  let H := (roundedEdges δ P T).filter (fun e => dist e.2 z ≤ r)
  have heq (l : Plane) (hl : dist l z ≤ r) :
      roundedReverse δ P T c l = (coloredReps P δ c).filter (fun x => (x, l) ∈ H) := by
    ext x
    simp only [roundedReverse, H, mem_filter]
    simp only [hl, and_true]
  calc
    _ = ∑ l ∈ (coloredReps (P.biUnion T) δ d).filter (fun l => dist l z ≤ r),
        (((coloredReps P δ c).filter (fun x => (x, l) ∈ H)).card : ℝ) :=
      sum_congr rfl (fun l hl => by rw [heq l (mem_filter.mp hl).2])
    _ ≤ (H.card : ℝ) := by
      exact_mod_cast reverse_mass_le_graph (coloredReps P δ c)
        ((coloredReps (P.biUnion T) δ d).filter (fun l => dist l z ≤ r)) H
    _ ≤ _ := roundedEdges_ball_le hδ P T z r

/-- Reverse fibre populations count points supporting a line in the same
original fine cell. Controlling exact shared lines alone would not suffice
for this bound. -/
theorem roundedReverse_fibre_ball_le {δ : ℝ} (hδ : 0 < δ)
    (P : Finset Plane) (T : Plane → Finset Plane) (c : GridColor)
    (l z : Plane) (r : ℝ) :
    (((roundedReverse δ P T c l).filter (fun x => dist x z ≤ r)).card : ℝ) ≤
      ((P.filter (fun x => dist x z ≤ r + 2 * δ ∧
        ∃ v ∈ T x, grid δ v = grid δ l)).card : ℝ) := by
  classical
  let S := P.filter (fun x => dist x z ≤ r + 2 * δ ∧
    ∃ v ∈ T x, grid δ v = grid δ l)
  have hsub : (roundedReverse δ P T c l).filter (fun x => dist x z ≤ r) ⊆
      S.image (gridRep P δ) := by
    intro x hx
    obtain ⟨hxR, hxball⟩ := mem_filter.mp hx
    obtain ⟨_, hedge⟩ := mem_filter.mp hxR
    obtain ⟨e, he, hpair⟩ := mem_image.mp hedge
    obtain ⟨heP, heT⟩ := mem_sigma.mp he
    have hxp : gridRep P δ e.1 = x := congrArg Prod.fst hpair
    have hlp : gridRep (P.biUnion T) δ e.2 = l := congrArg Prod.snd hpair
    refine mem_image.mpr ⟨e.1, mem_filter.mpr ⟨heP, ?_, ?_⟩, hxp⟩
    · have hd := dist_gridRep hδ heP
      rw [hxp] at hd
      have ht := dist_triangle e.1 x z
      linarith
    · refine ⟨e.2, heT, ?_⟩
      exact ((gridRep_spec (mem_biUnion.mpr ⟨_, heP, heT⟩)).2).symm.trans
        (congrArg (grid δ) hlp)
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans (Nat.cast_le.mpr card_image_le)

end Duality
end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
