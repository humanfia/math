import Mathlib
-- Adapted from LOT tree oai_078_bochner_riesz_three, obligation o168 (br3_rw_saturated_spatial_collision), branch x0620, file Submission/Obl/br3_rw_saturated_spatial_collision/Adapted/SpreadBush/Skeleton.lean (commit c4314ea; own code of sessions x0618/x0620 on o168, first written by x0620; files under Adapted/ say where their own code came from). Only the namespace and module paths were changed (to Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain).
-- Adapted from LOT tree oai_078_bochner_riesz_three, obligation o141 (br3_rw_ahlfors_two_scale_gain), branch x0514, file Submission/Lib/BR3SpreadBush/Skeleton.lean (commit 2e096d0, x0514's pending lib contribution Submission.Lib.BR3SpreadBush; own code of session x0514, first written under Submission/Obl/br3_rw_ahlfors_two_scale_gain/). Only the namespace was changed; to be replaced by an import once it is in lib.


/-!
# Spread-bush gain: the combinatorial skeleton

Adapted from: here:o141 (own code of session x0514, first written on o141 branch x0514
under `Submission/Obl/br3_rw_ahlfors_two_scale_gain/`).

Abstract form of the counting in the spread-bush argument:

* every cell `Q` carries a family `C Q` of coarse directions of common size `mc`;
* `h Q τ ≥ 0` is a per-direction count (separated heights of the `τ`-users of `Q`);
* (zoom) every half of `C Q` carries total count at least `Z0`;
* (coarse) choosing any half `G Q ⊆ C Q` in every cell, the union of the chosen
  directions has at least `N0` elements;
* (balanced count) if every chosen direction has some cell where its count is at
  least `H0`, then the incidence union has at least `K0 * H0 * #(union)` elements.

Then the union has at least `K0 * (Z0 / mc) * N0` elements. The class size `mc`
enters only through `Z0 / mc`; in the application `Z0 ~ mc`-independent and
`N0 ~ mc`, so it cancels.
-/

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.Adapted.SpreadBush

open Finset

/-- Directions of a cell whose count is below the threshold. -/
noncomputable def badDirs {Cell Dir : Type*} (C : Cell → Finset Dir) (h : Cell → Dir → ℝ)
    (H0 : ℝ) (Q : Cell) : Finset Dir :=
  (C Q).filter (fun τ => h Q τ < H0)

/-- Directions of a cell whose count reaches the threshold. -/
noncomputable def goodDirs {Cell Dir : Type*} (C : Cell → Finset Dir) (h : Cell → Dir → ℝ)
    (H0 : ℝ) (Q : Cell) : Finset Dir :=
  (C Q).filter (fun τ => H0 ≤ h Q τ)

theorem goodDirs_subset {Cell Dir : Type*} (C : Cell → Finset Dir)
    (h : Cell → Dir → ℝ) (H0 : ℝ) (Q : Cell) : goodDirs C h H0 Q ⊆ C Q :=
  filter_subset _ _

theorem badDirs_subset {Cell Dir : Type*} (C : Cell → Finset Dir)
    (h : Cell → Dir → ℝ) (H0 : ℝ) (Q : Cell) : badDirs C h H0 Q ⊆ C Q :=
  filter_subset _ _

/-- If every half of `C Q` carries count at least `Z0 > 0`, then fewer than half of
the directions have count below `Z0 / #(C Q)`. -/
theorem good_half {Cell Dir : Type*} (C : Cell → Finset Dir)
    (h : Cell → Dir → ℝ) (Q : Cell) {Z0 : ℝ} (hZ0 : 0 < Z0)
    (hcard : 0 < (C Q).card)
    (hzoom : ∀ B ⊆ C Q, (C Q).card ≤ 2 * B.card → Z0 ≤ ∑ τ ∈ B, h Q τ) :
    (C Q).card ≤ 2 * (goodDirs C h (Z0 / (C Q).card) Q).card := by
  classical
  set H0 := Z0 / ((C Q).card : ℝ) with hH0
  have hsplit : (goodDirs C h H0 Q).card + (badDirs C h H0 Q).card = (C Q).card := by
    unfold goodDirs badDirs
    rw [add_comm]
    have := Finset.card_filter_add_card_filter_not (s := C Q) (fun τ => h Q τ < H0)
    simpa [not_lt] using this
  by_contra hlt
  push Not at hlt
  -- then the bad directions form at least half
  have hbad : (C Q).card ≤ 2 * (badDirs C h H0 Q).card := by omega
  have hbadpos : 0 < (badDirs C h H0 Q).card := by omega
  have hsum := hzoom (badDirs C h H0 Q) (badDirs_subset C h H0 Q) hbad
  have hlt' : ∑ τ ∈ badDirs C h H0 Q, h Q τ < ∑ τ ∈ badDirs C h H0 Q, H0 := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact Finset.card_pos.mp hbadpos
    · intro τ hτ
      exact (Finset.mem_filter.mp hτ).2
  rw [Finset.sum_const, nsmul_eq_mul] at hlt'
  have hle : ((badDirs C h H0 Q).card : ℝ) * H0 ≤ Z0 := by
    have hb : ((badDirs C h H0 Q).card : ℝ) ≤ (C Q).card := by
      exact_mod_cast Finset.card_le_card (badDirs_subset C h H0 Q)
    have hCpos : (0 : ℝ) < (C Q).card := by exact_mod_cast hcard
    calc ((badDirs C h H0 Q).card : ℝ) * H0 ≤ ((C Q).card : ℝ) * H0 := by
          apply mul_le_mul_of_nonneg_right hb
          rw [hH0]; positivity
      _ = Z0 := by rw [hH0]; field_simp
  linarith

/-- The spread-bush skeleton. -/
theorem skeleton {Cell Dir : Type*} [DecidableEq Dir]
    (cells : Finset Cell) (C : Cell → Finset Dir) (h : Cell → Dir → ℝ)
    {Z0 N0 K0 Lcard : ℝ} (mc : ℕ)
    (hZ0 : 0 < Z0) (hK0 : 0 ≤ K0)
    (hmc : 0 < mc) (hC : ∀ Q ∈ cells, (C Q).card = mc)
    (hzoom : ∀ Q ∈ cells, ∀ B ⊆ C Q, (C Q).card ≤ 2 * B.card →
      Z0 ≤ ∑ τ ∈ B, h Q τ)
    (hcoarse : ∀ G : Cell → Finset Dir,
      (∀ Q ∈ cells, G Q ⊆ C Q ∧ (C Q).card ≤ 2 * (G Q).card) →
      N0 ≤ ((cells.biUnion G).card : ℝ))
    (hbal : ∀ (G : Cell → Finset Dir) (H0 : ℝ),
      (∀ Q ∈ cells, ∀ τ ∈ G Q, H0 ≤ h Q τ) →
      K0 * H0 * ((cells.biUnion G).card : ℝ) ≤ Lcard) :
    K0 * (Z0 / mc) * N0 ≤ Lcard := by
  classical
  set H0 : ℝ := Z0 / (mc : ℝ) with hH0
  let G : Cell → Finset Dir := fun Q => goodDirs C h H0 Q
  have hG : ∀ Q ∈ cells, G Q ⊆ C Q ∧ (C Q).card ≤ 2 * (G Q).card := by
    intro Q hQ
    refine ⟨goodDirs_subset C h H0 Q, ?_⟩
    have hcardQ := hC Q hQ
    have hpos : 0 < (C Q).card := by rw [hcardQ]; exact hmc
    have := good_half C h Q hZ0 hpos (hzoom Q hQ)
    have hH0' : Z0 / ((C Q).card : ℝ) = H0 := by rw [hcardQ]
    simpa [G, hH0'] using this
  have hN := hcoarse G hG
  have hgood : ∀ Q ∈ cells, ∀ τ ∈ G Q, H0 ≤ h Q τ := by
    intro Q hQ τ hτ
    exact (Finset.mem_filter.mp hτ).2
  have hB := hbal G H0 hgood
  have hH0nn : 0 ≤ H0 := by rw [hH0]; positivity
  calc K0 * (Z0 / mc) * N0 = K0 * H0 * N0 := by rw [hH0]
    _ ≤ K0 * H0 * ((cells.biUnion G).card : ℝ) := by
        apply mul_le_mul_of_nonneg_left hN
        exact mul_nonneg hK0 hH0nn
    _ ≤ Lcard := hB

end Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.Adapted.SpreadBush
