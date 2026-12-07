-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/FiniteLayers.lean; existing attribution follows.
import Submission.Lib.BR3CloudSelection.JointRefinement

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
  (Balanced leafFiber leafFiber_pos)
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
  (fiber_ge_of_balanced)

/-- The accepted whole-fiber selector at any fixed polynomial source
cardinality. All constants precede the source precision and its labels. -/
theorem exists_whole_fiber_polynomial_layer {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ D ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ D →
      ∀ {X L : Type} [DecidableEq X] [DecidableEq L],
      ∀ (H : Finset X) (f : X → L), H.Nonempty → (H.card : ℝ) ≤ δ ^ (-C) →
      ∃ U ⊆ H, U.Nonempty ∧ δ ^ ε * (H.card : ℝ) ≤ U.card ∧
        Balanced U f (4 / 3) ∧ ∀ x ∈ U, leafFiber U f x = leafFiber H f x := by
  let a := C / 7
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨D₀, hD₀, hD₀1, hlayer⟩ :=
    Submission.Lib.BR3CloudSelection.exists_whole_fiber_degree_layer (ε / a) (by positivity)
  refine ⟨min 1 (D₀ ^ (1 / a)), by positivity, min_le_left _ _, ?_⟩
  intro δ hδ hδD X L _ _ H f hH hcard
  have hδa : δ ^ a ≤ D₀ := by
    have hh := Real.rpow_le_rpow hδ.le (hδD.trans (min_le_right _ _)) ha.le
    rw [← Real.rpow_mul hD₀.le, show (1 / a) * a = 1 by field_simp, Real.rpow_one] at hh
    exact hh
  have hcap : (H.card : ℝ) ≤ (δ ^ a) ^ (-7 : ℝ) := by
    rw [← Real.rpow_mul hδ.le, show a * (-7) = -C by dsimp [a]; ring]
    exact hcard
  obtain ⟨U, hUH, hU, hret, hbal, hwhole⟩ :=
    hlayer (δ ^ a) (Real.rpow_pos_of_pos hδ _) hδa H f hH hcap
  refine ⟨U, hUH, hU, ?_, hbal, hwhole⟩
  simpa only [← Real.rpow_mul hδ.le, show a * (ε / a) = ε by field_simp] using hret

/-- A balanced finite observation has an actual positive minimum
fiber size. Its total cardinality is bounded by twice that minimum
times the number of occupied labels. -/
theorem balanced_fiber_minimum {X L : Type} [DecidableEq X] [DecidableEq L]
    (H : Finset X) (f : X → L) (hH : H.Nonempty) (hB : Balanced H f (4 / 3)) :
    ∃ m : ℕ, 0 < m ∧
      (∀ x ∈ H, m ≤ (leafFiber H f x).card ∧ ((leafFiber H f x).card : ℝ) ≤ 2 * m) ∧
      (H.card : ℝ) ≤ 2 * m * (H.image f).card := by
  classical
  obtain ⟨x₀, hx₀, hmin⟩ := exists_min_image H (fun x => (leafFiber H f x).card) hH
  let m := (leafFiber H f x₀).card
  have hm : 0 < m := leafFiber_pos f hx₀
  refine ⟨m, hm, ?_, ?_⟩
  · intro x hx
    refine ⟨hmin x hx, ?_⟩
    have hh := hB x hx x₀ hx₀
    change ((leafFiber H f x).card : ℝ) ≤ (4 / 3 : ℝ) * m at hh
    nlinarith [show (0 : ℝ) ≤ m by positivity]
  · have hh := (Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine.balanced_fiber_card_bounds H f hB hx₀).2
    change (H.card : ℝ) ≤ (4 / 3 : ℝ) * (H.image f).card * m at hh
    nlinarith [show (0 : ℝ) ≤ m * (H.image f).card by positivity]

end Submission.Obl.br3_ren_wang.WeightedChart
