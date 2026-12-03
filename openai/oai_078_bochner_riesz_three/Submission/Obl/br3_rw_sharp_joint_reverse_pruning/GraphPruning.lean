/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/GraphPruning.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.CellGraph

/-!
# Retaining dense rows and their original occupied cells

The row upper bound is the actual common attached degree, rather than the
cardinality of the whole line union. Original cell populations are retained
when passing from a selected row set to its occupied cells.
-/

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

open Finset
open scoped BigOperators

/-- A row cap and a lower bound on the actual edge mass give many rows whose
degree is a fixed fraction of that cap. -/
theorem exists_many_large_rows {X : Type*} [DecidableEq X]
    (P : Finset X) (f : X → ℝ) {q M : ℝ} (hP : P.Nonempty)
    (hq : 0 < q) (hM : 0 < M) (hcap : ∀ x ∈ P, f x ≤ M)
    (hmass : q * (P.card : ℝ) * M ≤ ∑ x ∈ P, f x) :
    ∃ G : Finset X, G ⊆ P ∧ G.Nonempty ∧ (q / 2) * P.card ≤ (G.card : ℝ) ∧
      ∀ x ∈ G, (q / 2) * M ≤ f x := by
  classical
  let t := (q / 2) * M
  let G := P.filter (fun x => t ≤ f x)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hsum : (∑ x ∈ P, f x) ≤ (P.card : ℝ) * t + (G.card : ℝ) * M := by
    calc
      _ ≤ ∑ x ∈ P, (t + if t ≤ f x then M else 0) := by
        apply sum_le_sum
        intro x hx
        split_ifs with h
        · linarith [hcap x hx]
        · linarith [le_of_not_ge h]
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter]
        simp only [sum_const, nsmul_eq_mul, G]
  have hsize : (q / 2) * P.card ≤ (G.card : ℝ) := by
    have hh := hmass.trans hsum
    dsimp [t] at hh
    apply (mul_le_mul_iff_right₀ hM).mp
    nlinarith
  have hG : G.Nonempty := by
    apply card_pos.mp
    have hPpos : (0 : ℝ) < P.card := Nat.cast_pos.mpr hP.card_pos
    have : (0 : ℝ) < G.card := (by positivity : 0 < (q / 2) * P.card).trans_le hsize
    exact_mod_cast this
  exact ⟨G, filter_subset _ _, hG, hsize, fun _ hx => (mem_filter.mp hx).2⟩

/-- A selected subset with many original points occupies the same fraction
of the original equal-population cells. It need not have equal populations
of its own. -/
theorem occupied_cells_retained {X B : Type*} [DecidableEq X] [DecidableEq B]
    (P G : Finset X) (label : X → B) {p : ℕ} {q : ℝ}
    (hp : 0 < p) (hGP : G ⊆ P)
    (hpop : ∀ b ∈ P.image label, (P.filter (fun x => label x = b)).card = p)
    (hretain : q * (P.card : ℝ) ≤ G.card) :
    q * ((P.image label).card : ℝ) ≤ (G.image label).card := by
  classical
  have hPcard : P.card = (P.image label).card * p := by
    calc
      _ = ∑ b ∈ P.image label, (P.filter (fun x => label x = b)).card :=
        card_eq_sum_card_image label P
      _ = ∑ _b ∈ P.image label, p := sum_congr rfl hpop
      _ = _ := by simp
  have hGcard : G.card ≤ (G.image label).card * p := by
    calc
      _ = ∑ b ∈ G.image label, (G.filter (fun x => label x = b)).card :=
        card_eq_sum_card_image label G
      _ ≤ ∑ _b ∈ G.image label, p := by
        apply sum_le_sum
        intro b hb
        rw [← hpop b (image_subset_image hGP hb)]
        exact card_le_card (filter_subset_filter _ hGP)
      _ = _ := by simp
  have hcap : (G.card : ℝ) ≤ ((G.image label).card : ℝ) * p := by exact_mod_cast hGcard
  rw [hPcard, Nat.cast_mul] at hretain
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hp)).mp
  nlinarith [hretain.trans hcap]

/-- Cells with many original supporting rows form a small family. This
counts the original graph, including every row's own occupied cells. -/
theorem coarse_heavy_card_bound {X Y B : Type*}
    [DecidableEq X] [DecidableEq Y] [DecidableEq B]
    (P : Finset X) (T : X → Finset Y) (label : Y → B) (hP : P.Nonempty)
    (F : ℕ) (hcount : ∀ x ∈ P, ((T x).image label).card = F)
    (H : Finset B) (hH : H ⊆ (P.biUnion T).image label) (Λ : ℝ)
    (hheavy : ∀ b ∈ H, Λ * P.card ≤ ((tubeSupport P T label b).card : ℝ)) :
    (H.card : ℝ) * Λ ≤ F := by
  classical
  have hPpos : (0 : ℝ) < P.card := Nat.cast_pos.mpr hP.card_pos
  have hsum : (∑ b ∈ (P.biUnion T).image label,
      ((tubeSupport P T label b).card : ℝ)) = (P.card : ℝ) * F := by
    exact_mod_cast sum_tubeSupport_card_of_uniform P T label F hcount
  apply (mul_le_mul_iff_right₀ hPpos).mp
  calc
    (P.card : ℝ) * ((H.card : ℝ) * Λ) = ∑ _b ∈ H, Λ * P.card := by simp; ring
    _ ≤ ∑ b ∈ H, ((tubeSupport P T label b).card : ℝ) := sum_le_sum hheavy
    _ ≤ ∑ b ∈ (P.biUnion T).image label, ((tubeSupport P T label b).card : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hH (fun _ _ _ => Nat.cast_nonneg _)
    _ = (P.card : ℝ) * F := hsum

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
