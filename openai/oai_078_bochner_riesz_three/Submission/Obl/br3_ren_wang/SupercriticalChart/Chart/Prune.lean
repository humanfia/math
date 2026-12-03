-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- SupercriticalChart/Chart/Prune.lean; existing attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 0965611dd29bed0235b79cb160d9f983670bbe9b.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Chart/Prune.lean.
-- Original attribution and proof retained; owned namespace/imports adapted.
import Submission.Obl.br3_ren_wang.SupercriticalChart.Chart.TubeNC
import Submission.Obl.br3_ren_wang.SupercriticalChart.Chart.PencilCounts

/-!
# Retained graphs: intersections and short tube rows

Own code of session x0827.

* Finitely many prunings `W a ⊆ T`, each retaining all but `ε a` of the incidences, have a
  common refinement retaining all but `∑ ε a`, contained in every `W a`; any count bound that
  is monotone under removal (canonical degrees) passes to it.
* Removing the incidences whose zoomed-tube row is shorter than `μmin` costs at most
  `μmin` times the number of tubes per point, and leaves every nonempty row of length at least
  `μmin`.
-/

namespace Submission.Obl.br3_ren_wang.SupercriticalChart.Chart

open scoped BigOperators
open Finset
open Submission.Lib.BR3Incidence (residual)
open Submission.Obl.br3_ren_wang.SupercriticalChart.P157
open scoped Classical

/-- The common refinement of finitely many retained graphs. -/
noncomputable def commonRetained {ι : Type*} (A : Finset ι) (T : Plane → Finset Plane)
    (W : ι → Plane → Finset Plane) (x : Plane) : Finset Plane :=
  (T x).filter (fun l => ∀ a ∈ A, l ∈ W a x)

theorem commonRetained_subset {ι : Type*} (A : Finset ι) (T : Plane → Finset Plane)
    (W : ι → Plane → Finset Plane) (x : Plane) : commonRetained A T W x ⊆ T x :=
  Finset.filter_subset _ _

theorem commonRetained_subset_of_mem {ι : Type*} {A : Finset ι} {T : Plane → Finset Plane}
    {W : ι → Plane → Finset Plane} {a : ι} (ha : a ∈ A) (x : Plane) :
    commonRetained A T W x ⊆ W a x := by
  intro l hl
  exact (Finset.mem_filter.mp hl).2 a ha

/-- The common refinement loses at most the sum of the losses. -/
theorem commonRetained_mass {ι : Type*} (A : Finset ι) (P : Finset Plane)
    (T : Plane → Finset Plane) (W : ι → Plane → Finset Plane)
    (hW : ∀ a ∈ A, ∀ x ∈ P, W a x ⊆ T x) (M : ℝ) (ε : ι → ℝ)
    (hret : ∀ a ∈ A, (∑ x ∈ P, ((T x).card : ℝ)) - ε a * M ≤ ∑ x ∈ P, ((W a x).card : ℝ)) :
    (∑ x ∈ P, ((T x).card : ℝ)) - (∑ a ∈ A, ε a) * M ≤
      ∑ x ∈ P, ((commonRetained A T W x).card : ℝ) := by
  -- the removed incidences of the common refinement are covered by those of the W a
  have hcover : ∀ x ∈ P, ((T x).card : ℝ) - (commonRetained A T W x).card ≤
      ∑ a ∈ A, (((T x).card : ℝ) - (W a x).card) := by
    intro x hx
    have hsplit : ((T x).card : ℝ) - (commonRetained A T W x).card =
        ((T x).filter (fun l => ¬ ∀ a ∈ A, l ∈ W a x)).card := by
      have := Finset.card_filter_add_card_filter_not (s := T x)
        (fun l => ∀ a ∈ A, l ∈ W a x)
      unfold commonRetained
      rw [← this]
      push_cast
      ring
    rw [hsplit]
    have hsub : (T x).filter (fun l => ¬ ∀ a ∈ A, l ∈ W a x) ⊆
        A.biUnion (fun a => (T x).filter (fun l => l ∉ W a x)) := by
      intro l hl
      obtain ⟨hlT, hnot⟩ := Finset.mem_filter.mp hl
      push Not at hnot
      obtain ⟨a, ha, hla⟩ := hnot
      exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨hlT, hla⟩⟩
    calc (((T x).filter (fun l => ¬ ∀ a ∈ A, l ∈ W a x)).card : ℝ)
        ≤ ((A.biUnion (fun a => (T x).filter (fun l => l ∉ W a x))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ a ∈ A, (((T x).filter (fun l => l ∉ W a x)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ = ∑ a ∈ A, (((T x).card : ℝ) - (W a x).card) := by
          apply Finset.sum_congr rfl
          intro a ha
          have h1 := Finset.card_filter_add_card_filter_not (s := T x) (fun l => l ∈ W a x)
          have h2 : (T x).filter (fun l => l ∈ W a x) = W a x := by
            ext l
            simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun h => ⟨hW a ha x hx h, h⟩⟩
          rw [h2] at h1
          rw [← h1]
          push_cast
          ring
  have hsum := Finset.sum_le_sum hcover
  rw [Finset.sum_sub_distrib, Finset.sum_comm] at hsum
  have hA : ∑ a ∈ A, ∑ x ∈ P, (((T x).card : ℝ) - (W a x).card) ≤ ∑ a ∈ A, ε a * M := by
    apply Finset.sum_le_sum
    intro a ha
    rw [Finset.sum_sub_distrib]
    linarith [hret a ha]
  rw [← Finset.sum_mul] at hA
  linarith

variable {N a₀ k : ℕ} {P : Finset Plane} {T W : Plane → Finset Plane}

/-- Remove the incidences whose zoomed-tube row is shorter than `μmin`. -/
noncomputable def longRows (N a₀ k : ℕ) (P : Finset Plane) (W : Plane → Finset Plane)
    (μmin : ℕ) (x : Plane) : Finset Plane :=
  (W x).filter (fun l => μmin ≤ rowIn N a₀ k P W (tubeKey N a₀ k P x l) x)

theorem longRows_subset (μmin : ℕ) (x : Plane) : longRows N a₀ k P W μmin x ⊆ W x :=
  Finset.filter_subset _ _

/-- A whole tube row is kept or removed together, so every kept row is long. -/
theorem rowIn_longRows {μmin : ℕ} {x l : Plane} (hl : l ∈ longRows N a₀ k P W μmin x) :
    μmin ≤ rowIn N a₀ k P (longRows N a₀ k P W μmin) (tubeKey N a₀ k P x l) x := by
  have hlong := (Finset.mem_filter.mp hl).2
  have heq : (longRows N a₀ k P W μmin x).filter (fun l' => tubeKey N a₀ k P x l' =
      tubeKey N a₀ k P x l) = (W x).filter (fun l' => tubeKey N a₀ k P x l' =
      tubeKey N a₀ k P x l) := by
    ext l'
    simp only [longRows, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hl', -⟩, hk⟩; exact ⟨hl', hk⟩
    · rintro ⟨hl', hk⟩
      exact ⟨⟨hl', by rw [hk]; exact hlong⟩, hk⟩
  unfold rowIn
  rw [heq]
  exact hlong

/-- The incidences removed for short rows: at most `μmin` per tube of each point. -/
theorem longRows_loss (μmin : ℕ) (x : Plane) :
    ((W x).card : ℝ) - (longRows N a₀ k P W μmin x).card ≤
      μmin * ((W x).image (tubeKey N a₀ k P x)).card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := W x)
    (fun l => μmin ≤ rowIn N a₀ k P W (tubeKey N a₀ k P x l) x)
  have hrem : ((W x).card : ℝ) - (longRows N a₀ k P W μmin x).card =
      ((W x).filter (fun l => ¬ μmin ≤ rowIn N a₀ k P W (tubeKey N a₀ k P x l) x)).card := by
    unfold longRows
    rw [← hsplit]; push_cast; ring
  rw [hrem]
  -- group the short-row incidences by their tube
  have hfib := Finset.card_eq_sum_card_fiberwise (f := tubeKey N a₀ k P x)
    (s := (W x).filter (fun l => ¬ μmin ≤ rowIn N a₀ k P W (tubeKey N a₀ k P x l) x))
    (t := (W x).image (tubeKey N a₀ k P x))
    (fun l hl => Finset.mem_image_of_mem _ (Finset.mem_filter.mp hl).1)
  rw [hfib]
  push_cast
  calc ∑ κ ∈ (W x).image (tubeKey N a₀ k P x),
        ((((W x).filter (fun l => ¬ μmin ≤ rowIn N a₀ k P W (tubeKey N a₀ k P x l) x)).filter
          (fun l => tubeKey N a₀ k P x l = κ)).card : ℝ)
      ≤ ∑ _κ ∈ (W x).image (tubeKey N a₀ k P x), (μmin : ℝ) := by
        apply Finset.sum_le_sum
        intro κ _
        by_cases hκ : μmin ≤ rowIn N a₀ k P W κ x
        · have : ((W x).filter (fun l => ¬ μmin ≤ rowIn N a₀ k P W (tubeKey N a₀ k P x l) x)).filter
              (fun l => tubeKey N a₀ k P x l = κ) = ∅ := by
            apply Finset.filter_eq_empty_iff.mpr
            intro l hl hlk
            exact (Finset.mem_filter.mp hl).2 (hlk ▸ hκ)
          rw [this, Finset.card_empty, Nat.cast_zero]
          exact Nat.cast_nonneg _
        · push Not at hκ
          have hsub : ((W x).filter (fun l => ¬ μmin ≤ rowIn N a₀ k P W
              (tubeKey N a₀ k P x l) x)).filter (fun l => tubeKey N a₀ k P x l = κ) ⊆
              (W x).filter (fun l => tubeKey N a₀ k P x l = κ) := by
            intro l hl
            simp only [Finset.mem_filter] at hl ⊢
            exact ⟨hl.1.1, hl.2⟩
          have := Finset.card_le_card hsub
          unfold rowIn at hκ
          exact_mod_cast (this.trans hκ.le)
    _ = μmin * ((W x).image (tubeKey N a₀ k P x)).card := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end Submission.Obl.br3_ren_wang.SupercriticalChart.Chart
