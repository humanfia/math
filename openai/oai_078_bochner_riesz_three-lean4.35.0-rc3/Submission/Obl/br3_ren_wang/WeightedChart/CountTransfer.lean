-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/CountTransfer.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.FiniteGraph
import Submission.Lib.BR3Incidence

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane Nonconcentrated)

/-- Each selected label pays its original, disjoint source fibre once. -/
theorem lower_preimage_count {X B : Type*} [DecidableEq X] [DecidableEq B]
    (H : Finset X) (f : X → B) (E : Finset B) (V : X → Prop) [DecidablePred V]
    (K : ℕ) (hmin : ∀ e ∈ E, K ≤ (H.filter (fun x => f x = e)).card)
    (hpre : ∀ x ∈ H, f x ∈ E → V x) :
    K * E.card ≤ (H.filter V).card := by
  classical
  calc
    _ = ∑ _e ∈ E, K := by simp [mul_comm]
    _ ≤ ∑ e ∈ E, (H.filter (fun x => f x = e)).card := sum_le_sum hmin
    _ = (H.filter (fun x => f x ∈ E)).card := sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ (H.filter V).card := card_le_card (by
      intro x hx
      obtain ⟨hxH, hxf⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hxH, hpre x hxH hxf⟩)

section Graph
variable {Y L : Type*} [DecidableEq Y] [DecidableEq L]

/-- The actual geometric pair support of a point/pencil family. -/
noncomputable def graph (P : Finset Y) (T : Y → Finset L) : Finset (Y × L) :=
  P.biUnion (fun y => (T y).image (fun l => (y, l)))

theorem mem_graph (P : Finset Y) (T : Y → Finset L) (y : Y) (l : L) :
    (y, l) ∈ graph P T ↔ y ∈ P ∧ l ∈ T y := by
  classical
  simp only [graph, mem_biUnion, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨y', hy', l', hl', hyy', hll'⟩
    subst y'
    subst l'
    exact ⟨hy', hl'⟩
  · rintro ⟨hy, hl⟩
    exact ⟨y, hy, l, hl, rfl, rfl⟩

theorem card_graph (P : Finset Y) (T : Y → Finset L) :
    (graph P T).card = ∑ y ∈ P, (T y).card := by
  classical
  have hdisj : (P : Set Y).PairwiseDisjoint (fun y => (T y).image (fun l => (y, l))) := by
    intro y hy y' hy' hne
    apply disjoint_left.mpr
    intro e he he'
    obtain ⟨l, hl, hle⟩ := mem_image.mp he
    obtain ⟨l', hl', hl'e⟩ := mem_image.mp he'
    exact hne (congrArg Prod.fst (hle.trans hl'e.symm))
  rw [graph, card_biUnion hdisj]
  apply sum_congr rfl
  intro y hy
  exact card_image_of_injective _ (fun l l' he => (Prod.mk.inj he).2)

theorem card_graph_constant (P : Finset Y) (T : Y → Finset L) (m : ℕ)
    (hcard : ∀ y ∈ P, (T y).card = m) :
    (graph P T).card = m * P.card := by
  rw [card_graph, sum_congr rfl hcard]
  simp [mul_comm]

end Graph

/-- A positive multiplicity floor transfers original weighted point counts
to unweighted counts on a common-degree geometric family. -/
theorem point_count_transfer {X : Type*} [DecidableEq X]
    (H : Finset X) (pt ln : X → Plane) (Q : Finset Plane)
    (W : Plane → Finset Plane) (m K : ℕ)
    (hcard : ∀ y ∈ Q, (W y).card = m)
    (hmin : ∀ y ∈ Q, ∀ l ∈ W y,
      K ≤ (H.filter (fun x => (pt x, ln x) = (y, l))).card)
    (z : Plane) (r : ℝ) :
    K * m * (Q.filter (fun y => dist y z ≤ r)).card ≤
      (H.filter (fun x => dist (pt x) z ≤ r)).card := by
  classical
  let A := Q.filter (fun y => dist y z ≤ r)
  have hh := lower_preimage_count H (fun x => (pt x, ln x)) (graph A W)
    (fun x => dist (pt x) z ≤ r) K (by
      intro e he
      have he' := (mem_graph A W e.1 e.2).mp he
      exact hmin e.1 (mem_filter.mp he'.1).1 e.2 he'.2) (by
      intro x hx he
      exact (mem_filter.mp ((mem_graph A W (pt x) (ln x)).mp he).1).2)
  rw [card_graph_constant A W m (fun y hy => hcard y (mem_filter.mp hy).1)] at hh
  simpa only [mul_assoc] using hh

/-- The same multiplicity floor transfers each individual original
conditional pencil count, before using the point-fibre spread bound. -/
theorem line_count_transfer {X : Type*} [DecidableEq X]
    (H : Finset X) (pt ln : X → Plane) (Q : Finset Plane)
    (W : Plane → Finset Plane) (K : ℕ)
    (hmin : ∀ y ∈ Q, ∀ l ∈ W y,
      K ≤ (H.filter (fun x => (pt x, ln x) = (y, l))).card)
    {y : Plane} (hy : y ∈ Q) (z : Plane) (r : ℝ) :
    K * ((W y).filter (fun l => dist l z ≤ r)).card ≤
      (H.filter (fun x => pt x = y ∧ dist (ln x) z ≤ r)).card := by
  classical
  let E := (((W y).filter (fun l => dist l z ≤ r)).image (fun l => (y, l)))
  have hh := lower_preimage_count H (fun x => (pt x, ln x)) E
    (fun x => pt x = y ∧ dist (ln x) z ≤ r) K (by
      intro e he
      obtain ⟨l, hl, rfl⟩ := mem_image.mp he
      exact hmin y hy l (mem_filter.mp hl).1) (by
      intro x hx he
      obtain ⟨l, hl, hel⟩ := mem_image.mp he
      have hp : pt x = y := (congrArg Prod.fst hel).symm
      have hl' : l = ln x := congrArg Prod.snd hel
      exact ⟨hp, by simpa only [hl'] using (mem_filter.mp hl).2⟩)
  have hE : E.card = ((W y).filter (fun l => dist l z ≤ r)).card :=
    card_image_of_injective _ (fun l l' he => (Prod.mk.inj he).2)
  simpa only [hE] using hh

end Submission.Obl.br3_ren_wang.WeightedChart
