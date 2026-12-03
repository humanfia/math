/-
Adapted from this LOT tree, o078, branch x0518, commit 8af322e04b402c7050d3c81763d9a8a11308f1e6.
Source: Submission/Obl/br3_rw_subcritical_step/LocalDegreePruning.lean.
The source file and its own attribution comments are retained below,
with its local module and namespace names changed for o162.
-/
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.LocalRichLines
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.PruneCellEdges

namespace Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)

/-- Simultaneous local degree control at any finite collection of useful
scales. The point population comparison is required in each occupied
cell. The incidence loss depends on the number of scales, not the number
of occupied cells. -/
theorem IncidenceBound.prune_local_cell_degrees {J B : Type*} [DecidableEq B]
    {s d b κ α : ℝ} (hG : IncidenceBound s d b) (hκ : 0 < κ) (hα : 0 < α)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hd : 0 ≤ d) (hd2 : d ≤ 2) :
    ∃ η D A : ℝ, 0 < η ∧ 0 < D ∧ 0 < A ∧
      ∀ δ : ℝ, 0 < δ → δ < D →
      ∀ (P : Finset Plane) (T : Plane → Finset Plane) (m : ℕ),
        0 < m → Configuration δ η s d m P T →
      ∀ (K : Finset J) (R r : J → ℝ) (cell : J → Plane → B) (q : J → B → Plane),
        (∀ k ∈ K, 0 < R k ∧ R k ≤ 1 ∧ 0 < r k ∧ r k ≤ 1 ∧
          R k * r k = δ ∧ R k ≤ δ ^ κ) →
        (∀ k ∈ K, ∀ i ∈ P.image (cell k), |q k i 0| ≤ 1 ∧
          ∀ x ∈ P, cell k x = i →
            |x 0 - q k i 0| ≤ r k ∧ |x 1 - q k i 1| ≤ r k) →
        (∀ k ∈ K, ∀ i ∈ P.image (cell k),
          (P.card : ℝ) ≤ δ ^ (-η) * (r k) ^ (-d) *
            (P.filter (fun x => cell k x = i)).card) →
      ∃ W : Plane → Finset Plane,
        (∀ x ∈ P, W x ⊆ T x) ∧
        (1 - (K.card : ℝ) * δ ^ η) * (P.card : ℝ) * m ≤
          ∑ x ∈ P, ((W x).card : ℝ) ∧
        ∀ k ∈ K, ∀ i ∈ P.image (cell k), ∀ l : Plane,
          (((P.filter (fun x => cell k x = i)).filter
            (fun x => l ∈ W x)).card : ℝ) ≤
              A * (P.filter (fun x => cell k x = i)).card * (R k) ^ (b - α) := by
  classical
  obtain ⟨η, D, A, hη, hD, hA, hrich⟩ :=
    hG.few_rich_local_edges hκ hα hs hs1 hd hd2
  refine ⟨η, D, A, hη, hD, hA, ?_⟩
  intro δ hδ hδD P T m hm hcfg K R r cell q hscale hbox hpopulation
  let Q : J → B → Finset Plane := fun k i => P.filter (fun x => cell k x = i)
  let H : J → B → Finset Plane := fun k i =>
    (P.biUnion T).filter (fun l =>
      A * (Q k i).card * (R k) ^ (b - α) ≤
        (((Q k i).filter (fun x => l ∈ T x)).card : ℝ))
  have hbad : ∀ k ∈ K, ∀ i ∈ P.image (cell k),
      (∑ x ∈ Q k i, ((T x ∩ H k i).card : ℝ)) ≤
        δ ^ η * (Q k i).card * m := by
    intro k hk i hi
    obtain ⟨hR, hR1, hr, hr1, heq, hrelative⟩ := hscale k hk
    have hQ : (Q k i).Nonempty := by
      obtain ⟨x, hx, hxi⟩ := Finset.mem_image.mp hi
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxi⟩⟩
    apply (hrich δ (R k) (r k) hδ hδD hR hR1 hr hr1 heq hrelative
      P (Q k i) T m hm hcfg (Finset.filter_subset _ _) hQ
      (q k i) (hbox k hk i hi).1 ?_ (hpopulation k hk i hi) (H k i) ?_).le
    · intro x hx
      exact (hbox k hk i hi).2 x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
    · intro l hl
      exact (Finset.mem_filter.mp hl).2
  obtain ⟨W, hWT, hretained, hdisjoint⟩ :=
    prune_cellwise_edges P T K cell H m hcfg.card_eq hbad
  refine ⟨W, hWT, hretained, ?_⟩
  intro k hk i hi l
  have hR : 0 < R k := (hscale k hk).1
  by_cases hhigh : A * (Q k i).card * (R k) ^ (b - α) ≤
      (((Q k i).filter (fun x => l ∈ T x)).card : ℝ)
  · have hempty : (Q k i).filter (fun x => l ∈ W x) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hxQ, hlW⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxP, hxi⟩ := Finset.mem_filter.mp hxQ
      have hlU : l ∈ P.biUnion T :=
        Finset.mem_biUnion.mpr ⟨x, hxP, hWT x hxP hlW⟩
      have hlH : l ∈ H k (cell k x) := by
        dsimp [H]
        rw [hxi]
        exact Finset.mem_filter.mpr ⟨hlU, hhigh⟩
      exact Finset.disjoint_left.mp (hdisjoint k hk x hxP) hlW hlH
    change (((Q k i).filter (fun x => l ∈ W x)).card : ℝ) ≤ _
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hsub : (Q k i).filter (fun x => l ∈ W x) ⊆
        (Q k i).filter (fun x => l ∈ T x) := by
      intro x hx
      obtain ⟨hxQ, hlW⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr
        ⟨hxQ, hWT x (Finset.mem_filter.mp hxQ).1 hlW⟩
    exact (show (((Q k i).filter (fun x => l ∈ W x)).card : ℝ) ≤
      (((Q k i).filter (fun x => l ∈ T x)).card : ℝ) by
        exact_mod_cast Finset.card_le_card hsub).trans (lt_of_not_ge hhigh).le

end Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
