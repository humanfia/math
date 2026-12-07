-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part15.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part14

/-! Furstenberg bush estimate: dependency-ordered adaptation of accepted LOT code.
Each declaration keeps its exact returned provenance. The namespaces are owned
by this obligation. Simp registrations are local; decidability helpers are
transparent abbreviations. -/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

noncomputable section WZAdaptation
attribute [local simp] Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count.rot_one Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count.rot_zero Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.rot_one Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.rot_zero
-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.rich_numerics, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/RichNumerics.lean:57-153, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem rich_numerics {ε₀ η : ℝ} (hε₀ : 0 < ε₀) (hη : 0 < η) (hε₀1 : ε₀ ≤ 1 / 1000)
    (hη1 : η ≤ 1 / 1000) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r ≤ r₁ →
      r ≤ 1 / 100 ∧
      52 * r ≤ r ^ (20 * (ε₀ + η)) ∧
      10 ^ 6 * r ^ (-2 - 4 * η) * (r ^ (20 * (ε₀ + η))) ^ (1 / 2 : ℝ) ≤
        r ^ (4 * η + ε₀ - 2) / 4 ∧
      r ^ (-1 + 200 * (ε₀ + η)) ≤ 3 / 369664 * r ^ (8 * η + 2 * ε₀ - 1) ∧
      (∀ L : ℕ, (2 : ℝ) ^ L ≤ 128 / r →
        152 * ((L : ℝ) + 1) * (16 * Real.sqrt 20 * 10 ^ 6 * ((L : ℝ) + 1) * (8 / 3) *
          r ^ (-(10 * η) - ε₀)) * r ^ (-η) ≤ r ^ (-(100 * (ε₀ + η)))) ∧
      r ^ (-1 + 100 * (ε₀ + η)) * (12 * 52 ^ (1 / 2 : ℝ) * r ^ (-2 * η) *
        (r ^ (20 * (ε₀ + η))) ^ (-(1 / 2) : ℝ)) ≤ 3 / 128 * r ^ (5 * η + ε₀ - 1) := by
  set κ := ε₀ + η with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨a₂, ha₂, ha₂1, h₂⟩ := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.exists_power_bound 52 (s := 1 - 20 * κ) (by linarith)
  obtain ⟨a₃, ha₃, ha₃1, h₃⟩ := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.exists_power_bound (4 * 10 ^ 6) (s := 2 * η + 9 * ε₀)
    (by positivity)
  obtain ⟨a₄, ha₄, ha₄1, h₄⟩ := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.exists_power_bound (369664 / 3) (s := 192 * η + 198 * ε₀)
    (by positivity)
  obtain ⟨a₅, ha₅, h₅⟩ := scales_le_rpow (c := κ) hκ0
  obtain ⟨a₅', ha₅', ha₅'1, h₅'⟩ :=
    Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.exists_power_bound (152 * (16 * Real.sqrt 20 * 10 ^ 6 * (8 / 3))) (s := 85 * η + 95 * ε₀)
    (by positivity)
  obtain ⟨a₆, ha₆, ha₆1, h₆⟩ := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.exists_power_bound (128 / 3 * (12 * 52 ^ (1 / 2 : ℝ)))
    (s := 83 * η + 89 * ε₀) (by positivity)
  refine ⟨min (1 / 100) (min a₂ (min a₃ (min a₄ (min a₅ (min a₅' a₆))))), by positivity, ?_⟩
  intro r hr hrr
  have hr2 : r ≤ a₂ := (hrr.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hr3 : r ≤ a₃ := ((hrr.trans (min_le_right _ _)).trans (min_le_right _ _)).trans
    (min_le_left _ _)
  have hr4 : r ≤ a₄ := (((hrr.trans (min_le_right _ _)).trans (min_le_right _ _)).trans
    (min_le_right _ _)).trans (min_le_left _ _)
  have hr5 : r ≤ a₅ := ((((hrr.trans (min_le_right _ _)).trans (min_le_right _ _)).trans
    (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hr5' : r ≤ a₅' := (((((hrr.trans (min_le_right _ _)).trans (min_le_right _ _)).trans
    (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_left _ _)
  have hr6 : r ≤ a₆ := (((((hrr.trans (min_le_right _ _)).trans (min_le_right _ _)).trans
    (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_right _ _)
  have hhalf : ∀ x : ℝ, (r ^ x) ^ (1 / 2 : ℝ) = r ^ (x / 2) := by
    intro x; rw [← Real.rpow_mul hr.le]; congr 1; ring
  have hnhalf : ∀ x : ℝ, (r ^ x) ^ (-(1 / 2) : ℝ) = r ^ (-(x / 2)) := by
    intro x; rw [← Real.rpow_mul hr.le]; congr 1; ring
  refine ⟨hrr.trans (min_le_left _ _), ?_, ?_, ?_, ?_, ?_⟩
  · -- 52 r ≤ r ^ (20 κ)
    have := mul_rpow_le_of_bound (a := 1) (b := 20 * κ) hr (h₂ r hr hr2) (by ring)
    rwa [Real.rpow_one] at this
  · rw [hhalf]
    have h := mul_rpow_le_of_bound (a := -2 - 4 * η + 10 * κ) (b := 4 * η + ε₀ - 2) hr
      (h₃ r hr hr3) (by rw [hκ]; ring)
    have e1 : r ^ (-2 - 4 * η) * r ^ (20 * κ / 2) = r ^ (-2 - 4 * η + 10 * κ) := by
      rw [← Real.rpow_add hr]; congr 1; ring
    rw [mul_assoc, e1]
    linarith
  · have h := mul_rpow_le_of_bound (a := -1 + 200 * κ) (b := 8 * η + 2 * ε₀ - 1) hr
      (h₄ r hr hr4) (by rw [hκ]; ring)
    linarith
  · intro L hL
    have hL' := h₅ r hr hr5 L hL
    have hL0 : (0 : ℝ) ≤ (L : ℝ) + 1 := by positivity
    have hsq : ((L : ℝ) + 1) * ((L : ℝ) + 1) ≤ r ^ (-(2 * κ)) * r ^ (-(2 * κ)) :=
      mul_le_mul hL' hL' hL0 (Real.rpow_nonneg hr.le _)
    have hK := h₅' r hr hr5'
    have hpos : 0 < r ^ (-(10 * η) - ε₀) * r ^ (-η) := by positivity
    calc 152 * ((L : ℝ) + 1) * (16 * Real.sqrt 20 * 10 ^ 6 * ((L : ℝ) + 1) * (8 / 3) *
          r ^ (-(10 * η) - ε₀)) * r ^ (-η)
        = (152 * (16 * Real.sqrt 20 * 10 ^ 6 * (8 / 3))) * (((L : ℝ) + 1) * ((L : ℝ) + 1)) *
            (r ^ (-(10 * η) - ε₀) * r ^ (-η)) := by ring
      _ ≤ r ^ (-(85 * η + 95 * ε₀)) * (r ^ (-(2 * κ)) * r ^ (-(2 * κ))) *
            (r ^ (-(10 * η) - ε₀) * r ^ (-η)) := by gcongr
      _ = r ^ (-(100 * (ε₀ + η))) := by
          rw [← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr]
          congr 1; rw [hκ]; ring
  · rw [hnhalf]
    have h := h₆ r hr hr6
    have hfold : r ^ (-1 + 100 * κ) * r ^ (-2 * η) * r ^ (-(20 * κ / 2)) =
        r ^ (5 * η + ε₀ - 1) * r ^ (83 * η + 89 * ε₀) := by
      rw [← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; rw [hκ]; ring
    have hq : 0 < r ^ (83 * η + 89 * ε₀) := Real.rpow_pos_of_pos hr _
    have hp : 0 < r ^ (5 * η + ε₀ - 1) := Real.rpow_pos_of_pos hr _
    have hinv : r ^ (-(83 * η + 89 * ε₀)) * r ^ (83 * η + 89 * ε₀) = 1 := by
      rw [← Real.rpow_add hr]; simp
    have h' : 128 / 3 * (12 * 52 ^ (1 / 2 : ℝ)) * r ^ (83 * η + 89 * ε₀) ≤ 1 := by
      calc 128 / 3 * (12 * 52 ^ (1 / 2 : ℝ)) * r ^ (83 * η + 89 * ε₀)
          ≤ r ^ (-(83 * η + 89 * ε₀)) * r ^ (83 * η + 89 * ε₀) :=
            mul_le_mul_of_nonneg_right h hq.le
        _ = 1 := hinv
    have h'' : 12 * 52 ^ (1 / 2 : ℝ) * r ^ (83 * η + 89 * ε₀) ≤ 3 / 128 := by
      nlinarith
    calc r ^ (-1 + 100 * κ) * (12 * 52 ^ (1 / 2 : ℝ) * r ^ (-2 * η) * r ^ (-(20 * κ / 2)))
        = (12 * 52 ^ (1 / 2 : ℝ)) * (r ^ (-1 + 100 * κ) * r ^ (-2 * η) * r ^ (-(20 * κ / 2))) := by
          ring
      _ = (12 * 52 ^ (1 / 2 : ℝ) * r ^ (83 * η + 89 * ε₀)) * r ^ (5 * η + ε₀ - 1) := by
          rw [hfold]; ring
      _ ≤ 3 / 128 * r ^ (5 * η + ε₀ - 1) := mul_le_mul_of_nonneg_right h'' hp.le

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.nearCount, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/TwoEndsPrune.lean:21-23, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Number of points of `H` within `d` of the position of `p`. -/
noncomputable def nearCount {α : Type*} (H : Finset α) (pos : α → ℝ) (d : ℝ) (p : α) : ℕ :=
  (H.filter (fun p' => |pos p - pos p'| ≤ d)).card

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.sum_nearCount, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/TwoEndsPrune.lean:25-32, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem sum_nearCount {α : Type*} (H : Finset α) (pos : α → ℝ) (d : ℝ) :
    ∑ p ∈ H, nearCount H pos d p =
      ((H ×ˢ H).filter (fun q => |pos q.1 - pos q.2| ≤ d)).card := by
  classical
  rw [Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p _
  rw [nearCount, Finset.card_filter]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.two_ends_prune, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/TwoEndsPrune.lean:34-108, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem two_ends_prune {α : Type*} [DecidableEq α] (H : Finset α) (pos : α → ℝ)
    {r σ B : ℝ} (K₀ : ℕ) (hB : 0 < B) (hr : 0 < r)
    (hpairs : ∀ k ≤ K₀,
      (((H ×ˢ H).filter (fun q => |pos q.1 - pos q.2| ≤ r * 2 ^ k)).card : ℝ) ≤
        B * (r * 2 ^ k) ^ σ * (H.card : ℝ) ^ 2) :
    ∃ H' ⊆ H, (H.card : ℝ) ≤ 2 * (H'.card : ℝ) ∧
      ∀ p ∈ H', ∀ k ≤ K₀,
        (nearCount H pos (r * 2 ^ k) p : ℝ) ≤
          2 * (K₀ + 1) * B * (r * 2 ^ k) ^ σ * (H.card : ℝ) := by
  classical
  set bad : ℕ → Finset α := fun k => H.filter (fun p =>
    2 * (K₀ + 1) * B * (r * 2 ^ k) ^ σ * (H.card : ℝ) < (nearCount H pos (r * 2 ^ k) p : ℝ))
    with hbad
  -- each bad set is small
  have hbadsmall : ∀ k ≤ K₀, 2 * (K₀ + 1) * ((bad k).card : ℝ) ≤ (H.card : ℝ) := by
    intro k hk
    have hdpos : 0 < (r * 2 ^ k) ^ σ := Real.rpow_pos_of_pos (by positivity) σ
    by_cases hH : H.card = 0
    · have : bad k = ∅ := by
        rw [Finset.card_eq_zero] at hH
        simp [hbad, hH]
      rw [this]; simp
    have hHpos : (0 : ℝ) < H.card := by exact_mod_cast Nat.pos_of_ne_zero hH
    set T : ℝ := 2 * (K₀ + 1) * B * (r * 2 ^ k) ^ σ * (H.card : ℝ) with hT
    have hTpos : 0 < T := by positivity
    have h1 : ((bad k).card : ℝ) * T ≤ ∑ p ∈ bad k, (nearCount H pos (r * 2 ^ k) p : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro p hp
      exact (Finset.mem_filter.mp hp).2.le
    have h2 : ∑ p ∈ bad k, (nearCount H pos (r * 2 ^ k) p : ℝ) ≤
        ∑ p ∈ H, (nearCount H pos (r * 2 ^ k) p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Nat.cast_nonneg _)
    have h3 : ∑ p ∈ H, (nearCount H pos (r * 2 ^ k) p : ℝ) ≤
        B * (r * 2 ^ k) ^ σ * (H.card : ℝ) ^ 2 := by
      have := hpairs k hk
      rw [← sum_nearCount] at this
      exact_mod_cast this
    have h4 : ((bad k).card : ℝ) * T ≤ B * (r * 2 ^ k) ^ σ * (H.card : ℝ) ^ 2 :=
      h1.trans (h2.trans h3)
    have h5 : ((bad k).card : ℝ) * T = (2 * (K₀ + 1) * ((bad k).card : ℝ)) *
        (B * (r * 2 ^ k) ^ σ * (H.card : ℝ)) := by rw [hT]; ring
    have h6 : B * (r * 2 ^ k) ^ σ * (H.card : ℝ) ^ 2 =
        (H.card : ℝ) * (B * (r * 2 ^ k) ^ σ * (H.card : ℝ)) := by ring
    rw [h5, h6] at h4
    exact le_of_mul_le_mul_right h4 (by positivity)
  -- remove all bad points
  set allbad : Finset α := (Finset.range (K₀ + 1)).biUnion bad with hallbad
  refine ⟨H \ allbad, Finset.sdiff_subset, ?_, ?_⟩
  · have hU : (allbad.card : ℝ) ≤ ∑ k ∈ Finset.range (K₀ + 1), ((bad k).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsum : ∑ k ∈ Finset.range (K₀ + 1), ((bad k).card : ℝ) ≤
        ∑ k ∈ Finset.range (K₀ + 1), (H.card : ℝ) / (2 * (K₀ + 1)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : k ≤ K₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [le_div_iff₀ (by positivity)]
      linarith [hbadsmall k hk']
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hhalf : ((K₀ + 1 : ℕ) : ℝ) * ((H.card : ℝ) / (2 * (K₀ + 1))) = (H.card : ℝ) / 2 := by
      push_cast; field_simp
    rw [hhalf] at hsum
    have hcard : (H.card : ℝ) ≤ ((H \ allbad).card : ℝ) + (allbad.card : ℝ) := by
      have h := Finset.card_le_card_sdiff_add_card (s := H) (t := allbad)
      exact_mod_cast h
    linarith
  · intro p hp k hk
    have hpH := (Finset.mem_sdiff.mp hp).1
    have hpnb := (Finset.mem_sdiff.mp hp).2
    by_contra hcon
    push Not at hcon
    apply hpnb
    rw [hallbad, Finset.mem_biUnion]
    exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), Finset.mem_filter.mpr ⟨hpH, hcon⟩⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.two_ends_frostman, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/TwoEndsPrune.lean:110-175, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Window bounds on the pruned set. -/
theorem two_ends_frostman {α : Type*} [DecidableEq α] (H : Finset α) (pos : α → ℝ)
    {r σ B : ℝ} (K₀ : ℕ) (hB : 0 < B) (hr : 0 < r) (hσ : 0 ≤ σ)
    (hpairs : ∀ k ≤ K₀,
      (((H ×ˢ H).filter (fun q => |pos q.1 - pos q.2| ≤ r * 2 ^ k)).card : ℝ) ≤
        B * (r * 2 ^ k) ^ σ * (H.card : ℝ) ^ 2) :
    ∃ H' ⊆ H, (H.card : ℝ) ≤ 2 * (H'.card : ℝ) ∧
      ∀ x ρ : ℝ, r ≤ ρ → 4 * ρ ≤ r * 2 ^ K₀ →
        ((H'.filter (fun p => |pos p - x| ≤ ρ)).card : ℝ) ≤
          2 * (K₀ + 1) * B * (4 * ρ) ^ σ * (H.card : ℝ) := by
  classical
  obtain ⟨H', hH'H, hcard, hnear⟩ := two_ends_prune H pos K₀ hB hr hpairs
  refine ⟨H', hH'H, hcard, ?_⟩
  intro x ρ hρ hρK
  set W := H'.filter (fun p => |pos p - x| ≤ ρ) with hW
  by_cases hWe : W = ∅
  · rw [hWe, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ (4 * ρ) ^ σ := Real.rpow_nonneg (by linarith) σ
    positivity
  obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hWe
  have hpH' := (Finset.mem_filter.mp hp).1
  have hpx := (Finset.mem_filter.mp hp).2
  -- a dyadic scale between 2ρ and 4ρ
  have hex : ∃ k : ℕ, 2 * ρ ≤ r * 2 ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * ρ / r) (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, by rw [div_lt_iff₀ hr] at hk; linarith⟩
  let k := Nat.find hex
  have hk : 2 * ρ ≤ r * 2 ^ k := Nat.find_spec hex
  have hρ0 : 0 < ρ := hr.trans_le hρ
  have hk0 : k ≠ 0 := by
    intro h0
    have := hk
    rw [show k = 0 from h0, pow_zero, mul_one] at this
    linarith
  have hkmin : r * 2 ^ (k - 1) < 2 * ρ := by
    have := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hk0) one_pos)
    exact lt_of_not_ge this
  have hkup : r * 2 ^ k ≤ 4 * ρ := by
    have h2 : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [h2]; nlinarith
  have hkK : k ≤ K₀ := by
    by_contra hcon
    push Not at hcon
    have h1 : (2 : ℝ) ^ K₀ < 2 ^ k := pow_lt_pow_right₀ (by norm_num) hcon
    have h2 : r * 2 ^ K₀ < r * 2 ^ k := mul_lt_mul_of_pos_left h1 hr
    linarith
  have hsub : W ⊆ H.filter (fun p' => |pos p - pos p'| ≤ r * 2 ^ k) := by
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    refine Finset.mem_filter.mpr ⟨hH'H hq'.1, ?_⟩
    have h1 := hq'.2
    calc |pos p - pos q| = |(pos p - x) - (pos q - x)| := by ring_nf
      _ ≤ |pos p - x| + |pos q - x| := abs_sub _ _
      _ ≤ ρ + ρ := add_le_add hpx h1
      _ ≤ r * 2 ^ k := by linarith
  have hW1 : (W.card : ℝ) ≤ (nearCount H pos (r * 2 ^ k) p : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  refine hW1.trans ((hnear p hpH' k hkK).trans ?_)
  have hmono : (r * 2 ^ k) ^ σ ≤ (4 * ρ) ^ σ :=
    Real.rpow_le_rpow (by positivity) hkup hσ
  have hc : 0 ≤ 2 * ((K₀ : ℝ) + 1) * B := by positivity
  calc 2 * ((K₀ : ℝ) + 1) * B * (r * 2 ^ k) ^ σ * (H.card : ℝ)
      = (2 * ((K₀ : ℝ) + 1) * B) * (r * 2 ^ k) ^ σ * (H.card : ℝ) := by ring
    _ ≤ (2 * ((K₀ : ℝ) + 1) * B) * (4 * ρ) ^ σ * (H.card : ℝ) := by gcongr
    _ = _ := by ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.half_rich_class, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/RichClass.lean:33-548, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

set_option maxHeartbeats 8000000 in
theorem half_rich_class (ε₀ η : ℝ) (hε₀ : 0 < ε₀) (hη : 0 < η) (hε₀1 : ε₀ ≤ 1 / 1000)
    (hη1 : η ≤ 1 / 1000) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r ≤ r₁ → ∀ (P : Finset E2) (D : Finset (E2 × E2)),
      HalfData r ε₀ η P D →
      ∃ (p₀ n : E2) (A : Finset E2), ‖n‖ = 1 ∧ ‖p₀‖ ≤ 4 ∧ A ⊆ P ∧
        (∀ p ∈ A, |SP.acrossCoord n p₀ p| ≤ 9 * r) ∧
        (∀ p ∈ A, ∀ p' ∈ A, p ≠ p' → r ≤ |SP.alongCoord n p₀ p - SP.alongCoord n p₀ p'|) ∧
        (∀ x ρ : ℝ, r ≤ ρ → ((A.filter (fun p => |SP.alongCoord n p₀ p - x| ≤ ρ)).card : ℝ) ≤
            r ^ (-(100 * (ε₀ + η))) * ρ ^ (1 / 2 : ℝ) * (A.card : ℝ)) ∧
        r ^ (-(1 / 2) + 100 * (ε₀ + η)) ≤ (A.card : ℝ) ∧
        ∀ p ∈ A, r ^ (-1 + 100 * (ε₀ + η)) ≤
          ((P.filter (fun q => r ^ (20 * (ε₀ + η)) ≤ dist q p ∧
            ∃ e ∈ bushOf D p, |inner ℝ (q - p) e| < 26 * r)).card : ℝ) := by
  classical
  obtain ⟨r₁, hr₁, hnum⟩ := rich_numerics hε₀ hη hε₀1 hη1
  refine ⟨r₁, hr₁, ?_⟩
  intro r hr hrr P D h
  obtain ⟨hF1, hF2, hF3, hF4, hF5, hF6⟩ := hnum r hr hrr
  obtain ⟨J₀, cls, hJD, hJcard, hclsJ, hgeo, hsame, hclose⟩ := h.classes hF1 hη
  have hDP : ∀ q ∈ D, q.1 ∈ P := fun q hq => (h.D_mem q hq).1
  have hcls4 : ∀ q ∈ D, ‖(cls q).1‖ ≤ 4 ∧ ‖(cls q).2‖ = 1 := fun q hq =>
    ⟨h.P_norm _ (hDP _ (hJD (hclsJ q hq))), (h.D_mem _ (hJD (hclsJ q hq))).2⟩
  have hPpos : (0 : ℝ) < P.card := by exact_mod_cast Finset.card_pos.mpr h.P_ne
  -- the number of pins
  have hPup : (P.card : ℝ) ≤ r ^ (-η) * (8 / r) := by
    have hk := h.P_kt 0 8 (by linarith only [hF1])
    have hfull : P.filter (fun p => dist p 0 ≤ 8) = P := by
      apply Finset.filter_true_of_mem
      intro p hp
      rw [dist_zero_right]
      linarith only [h.P_norm p hp]
    rwa [hfull] at hk
  -- far pairs
  set d₀ := r ^ (20 * (ε₀ + η)) with hd₀
  have hd₀52 : 52 * r ≤ d₀ := hF2
  have hd₀r : r ≤ d₀ := by linarith only [hd₀52, hr]
  set F := farPairs D cls d₀ with hFdef
  have hFlow : 3 / 4 * r ^ (4 * η + ε₀ - 2) ≤ (F.card : ℝ) := by
    have heq : (sameClass D cls).filter (fun qq => ¬ d₀ ≤ dist qq.1.1 qq.2.1) =
        (sameClass D cls).filter (fun qq => dist qq.1.1 qq.2.1 < d₀) := by
      ext qq; simp only [Finset.mem_filter, not_le]
    have hsplit : ((sameClass D cls).filter (fun qq => d₀ ≤ dist qq.1.1 qq.2.1)).card +
        ((sameClass D cls).filter (fun qq => dist qq.1.1 qq.2.1 < d₀)).card =
        (sameClass D cls).card := by
      rw [← heq]; exact Finset.card_filter_add_card_filter_not _
    have hcl := hclose d₀ hd₀r
    have hFeq : F = (sameClass D cls).filter (fun qq => d₀ ≤ dist qq.1.1 qq.2.1) := rfl
    have hsR : (F.card : ℝ) + (((sameClass D cls).filter (fun qq => dist qq.1.1 qq.2.1 < d₀)).card : ℝ) =
        ((sameClass D cls).card : ℝ) := by
      rw [hFeq]; exact_mod_cast hsplit
    linarith only [hsR, hcl, hF3, hsame]
  have hFpos : (0 : ℝ) < F.card :=
    lt_of_lt_of_le (mul_pos (by norm_num) (Real.rpow_pos_of_pos hr _)) hFlow
  -- good points and good far pairs
  set τ := (F.card : ℝ) / (4 * (P.card : ℝ)) with hτ
  set Good := P.filter (fun p => τ ≤ (farCount D cls d₀ p : ℝ)) with hGood
  set GF := F.filter (fun qq => qq.1.1 ∈ Good ∧ qq.2.1 ∈ Good) with hGFdef
  have hGF : (F.card : ℝ) / 2 ≤ (GF.card : ℝ) := far_good_pairs D cls d₀ P hDP h.P_ne
  have hGFmem : ∀ qq ∈ GF, qq.1 ∈ D ∧ qq.2 ∈ D ∧ cls qq.1 = cls qq.2 ∧ qq.1.1 ∈ Good ∧
      qq.2.1 ∈ Good := by
    intro qq hqq
    have hqq' := Finset.mem_filter.mp hqq
    have hf := farPairs_mem hqq'.1
    exact ⟨hf.1, hf.2.1, hf.2.2.1, hqq'.2.1, hqq'.2.2⟩
  -- class weights
  set w : E2 × E2 → ℝ := fun j => ((GF.filter (fun qq => cls qq.1 = j)).card : ℝ) with hw
  set W : ℝ := (GF.card : ℝ) with hWdef
  have hWsum : W = ∑ j ∈ J₀, w j := by
    have := Finset.card_eq_sum_card_fiberwise (f := fun qq => cls qq.1) (s := GF) (t := J₀)
      (fun qq hqq => hclsJ _ (hGFmem qq hqq).1)
    have h2 : ((GF.card : ℕ) : ℝ) =
        ∑ j ∈ J₀, (((GF.filter (fun qq => cls qq.1 = j)).card : ℕ) : ℝ) := by
      exact_mod_cast this
    exact h2
  have hWlow : 3 / 8 * r ^ (4 * η + ε₀ - 2) ≤ W := by rw [hWdef]; linarith only [hGF, hFlow]
  have hWpos : 0 < W :=
    lt_of_lt_of_le (mul_pos (by norm_num) (Real.rpow_pos_of_pos hr _)) hWlow
  set n2 : E2 × E2 → ℝ := fun j => ((D.filter (fun q => cls q = j)).card : ℝ) ^ 2 with hn2
  have hn2sum : ∑ j ∈ J₀, n2 j = ((sameClass D cls).card : ℝ) := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := fun qq => cls qq.1) (s := sameClass D cls)
      (t := J₀) (fun qq hqq => by
        unfold sameClass at hqq
        exact hclsJ _ (Finset.mem_product.mp (Finset.mem_filter.mp hqq).1).1)
    have h2 : ∀ j ∈ J₀, ((sameClass D cls).filter (fun qq => cls qq.1 = j)).card =
        (D.filter (fun q => cls q = j)).card ^ 2 := by
      intro j _
      rw [sq, ← Finset.card_product]
      congr 1
      ext qq
      unfold sameClass
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨h1, h4⟩, h2, h3.symm.trans h4⟩
      · rintro ⟨⟨h1, h4⟩, h2, h5⟩; exact ⟨⟨⟨h1, h2⟩, h4.trans h5.symm⟩, h4⟩
    rw [Finset.sum_congr rfl h2] at h1
    rw [h1]; push_cast; rfl
  have hn2pos : 0 < ∑ j ∈ J₀, n2 j := by
    rw [hn2sum]; exact lt_of_lt_of_le (Real.rpow_pos_of_pos hr _) hsame
  have hJpos : (0 : ℝ) < J₀.card := by
    have hne : J₀.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty] at hn2pos
      exact lt_irrefl _ hn2pos
    exact_mod_cast Finset.card_pos.mpr hne
  set ρ₀ : ℝ := W / (8 * ∑ j ∈ J₀, n2 j) with hρ₀
  set c₀ : ℝ := (∑ j ∈ J₀, n2 j) / (J₀.card : ℝ) with hc₀
  have hρ₀pos : 0 < ρ₀ := by
    rw [hρ₀]; exact div_pos hWpos (mul_pos (by norm_num) hn2pos)
  have hρc : ρ₀ * c₀ = W / (8 * (J₀.card : ℝ)) := by
    rw [hρ₀, hc₀, div_mul_div_comm,
      div_eq_div_iff (mul_pos (mul_pos (by norm_num) hn2pos) hJpos).ne'
        (mul_pos (by norm_num) hJpos).ne']
    ring
  -- scales
  have hexL : ∃ L : ℕ, 64 ≤ r * 2 ^ L := by
    obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (64 / r) (by norm_num : (1 : ℝ) < 2)
    exact ⟨L, by rw [div_lt_iff₀ hr] at hL; linarith only [hL]⟩
  set L := Nat.find hexL with hLdef
  have hL64 : 64 ≤ r * 2 ^ L := Nat.find_spec hexL
  have hL128 : (2 : ℝ) ^ L ≤ 128 / r := by
    rw [le_div_iff₀ hr]
    by_cases hL0 : L = 0
    · rw [hL0]; norm_num; linarith only [hF1]
    · have hmin := Nat.find_min hexL (Nat.sub_lt (Nat.pos_of_ne_zero hL0) one_pos)
      rw [← hLdef] at hmin
      push Not at hmin
      have e : L - 1 + 1 = L := Nat.sub_add_cancel (Nat.pos_of_ne_zero hL0)
      have h2 : (2 : ℝ) ^ L = 2 * 2 ^ (L - 1) := by
        rw [← pow_succ']; rw [e]
      rw [h2]; linarith only [hmin]
  set cl : E2 × E2 → ℕ → ℝ := fun j k =>
    (((sameClass D cls).filter (fun qq => cls qq.1 = j ∧
      dist qq.1.1 qq.2.1 < 20 * (r * 2 ^ k))).card : ℝ) with hcl
  set X : ℕ → ℝ := fun k => 10 ^ 6 * r ^ (-2 - 4 * η) * (20 * (r * 2 ^ k)) ^ (1 / 2 : ℝ) with hX
  have hXsum : ∀ k ≤ L, ∑ j ∈ J₀, cl j k ≤ X k := by
    intro k _
    have h1 := Finset.card_eq_sum_card_fiberwise (f := fun qq => cls qq.1)
      (s := (sameClass D cls).filter (fun qq => dist qq.1.1 qq.2.1 < 20 * (r * 2 ^ k)))
      (t := J₀) (fun qq hqq => by
        have hqq' := Finset.mem_filter.mp hqq
        unfold sameClass at hqq'
        exact hclsJ _ (Finset.mem_product.mp (Finset.mem_filter.mp hqq'.1).1).1)
    have h2 : ∀ j ∈ J₀, (((sameClass D cls).filter (fun qq => dist qq.1.1 qq.2.1 <
        20 * (r * 2 ^ k))).filter (fun qq => cls qq.1 = j)).card =
        ((sameClass D cls).filter (fun qq => cls qq.1 = j ∧
          dist qq.1.1 qq.2.1 < 20 * (r * 2 ^ k))).card := by
      intro j _
      rw [Finset.filter_filter]
      congr 1
      ext qq
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3, h2⟩
      · rintro ⟨h1, h3, h2⟩; exact ⟨h1, h2, h3⟩
    rw [Finset.sum_congr rfl h2] at h1
    have hd : r ≤ 20 * (r * 2 ^ k) := by
      have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have hm := mul_le_mul_of_nonneg_left this hr.le
      linarith only [hm, hr]
    have h3 := hclose (20 * (r * 2 ^ k)) hd
    calc ∑ j ∈ J₀, cl j k = (((sameClass D cls).filter (fun qq => dist qq.1.1 qq.2.1 <
          20 * (r * 2 ^ k))).card : ℝ) := by
          simp only [hcl]; exact_mod_cast h1.symm
      _ ≤ X k := h3
  -- the selection
  have hsel := class_selection J₀ w (fun j => n2 j + c₀) cl X L (ρ := ρ₀) (W := W)
    (fun j _ => Nat.cast_nonneg _) (fun j _ k => Nat.cast_nonneg _) hWsum hWpos hXsum
    hρ₀pos.le (fun j _ => add_nonneg (sq_nonneg _) (div_nonneg hn2pos.le (Nat.cast_nonneg _)))
    (by
      have e : ∑ j ∈ J₀, (n2 j + c₀) = 2 * ∑ j ∈ J₀, n2 j := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hc₀,
          mul_div_cancel₀ _ hJpos.ne']
        ring
      have e2 : ρ₀ * (2 * ∑ j ∈ J₀, n2 j) = W / 4 := by
        rw [hρ₀, div_mul_eq_mul_div, div_eq_div_iff (mul_pos (by norm_num) hn2pos).ne'
          (by norm_num)]
        ring
      show ρ₀ * ∑ j ∈ J₀, (n2 j + c₀) ≤ W / 4
      rw [e, e2])
  obtain ⟨j₀, hj₀, hwj₀pos, hρn2, hclj⟩ := hsel
  have hwrich : W / (8 * (J₀.card : ℝ)) ≤ w j₀ := by
    have hn2nn : 0 ≤ n2 j₀ := sq_nonneg _
    have h1 : ρ₀ * c₀ ≤ ρ₀ * (n2 j₀ + c₀) :=
      mul_le_mul_of_nonneg_left (by linarith only [hn2nn]) hρ₀pos.le
    have h2 : ρ₀ * (n2 j₀ + c₀) ≤ w j₀ := hρn2
    linarith only [h1, h2, hρc]
  -- the line and the good pins of the class
  have hj₀D : j₀ ∈ D := hJD hj₀
  have hnu : ‖j₀.2‖ = 1 := (h.D_mem j₀ hj₀D).2
  have hp₀4 : ‖j₀.1‖ ≤ 4 := h.P_norm _ (hDP _ hj₀D)
  set H := (pinsOf D cls j₀).filter (fun p => p ∈ Good) with hHdef
  have hHpins : H ⊆ pinsOf D cls j₀ := Finset.filter_subset _ _
  have hpinsP : pinsOf D cls j₀ ⊆ P := by
    intro p hp; obtain ⟨e, he, _⟩ := mem_pinsOf.mp hp; exact hDP _ he
  have hHP : H ⊆ P := hHpins.trans hpinsP
  have hnearH : ∀ p ∈ pinsOf D cls j₀, |acrossCoord j₀.2 j₀.1 p| < 9 * r := by
    intro p hp
    obtain ⟨e, he, hce⟩ := mem_pinsOf.mp hp
    have hg := (hgeo _ he).1
    rw [hce] at hg
    exact hg
  -- the weight of the class is at most the square of the labels at good pins
  have hwH : w j₀ ≤ (2 * r ^ (-η) * (H.card : ℝ)) ^ 2 := by
    set LH := D.filter (fun q => cls q = j₀ ∧ q.1 ∈ H) with hLH
    have hsub : GF.filter (fun qq => cls qq.1 = j₀) ⊆ LH ×ˢ LH := by
      intro qq hqq
      have hqq' := Finset.mem_filter.mp hqq
      have hm := hGFmem qq hqq'.1
      have h1H : qq.1.1 ∈ H := Finset.mem_filter.mpr
        ⟨mem_pinsOf.mpr ⟨qq.1.2, by simpa using hm.1, by simpa using hqq'.2⟩, hm.2.2.2.1⟩
      have h2H : qq.2.1 ∈ H := Finset.mem_filter.mpr
        ⟨mem_pinsOf.mpr ⟨qq.2.2, by simpa using hm.2.1, by
          have := hm.2.2.1; rw [hqq'.2] at this; simpa using this.symm⟩, hm.2.2.2.2⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hm.1, hqq'.2, h1H⟩,
        Finset.mem_filter.mpr ⟨hm.2.1, by rw [← hm.2.2.1]; exact hqq'.2, h2H⟩⟩
    have hLHc := class_labels_at_le hr h.D_kt hgeo hnu hHP
    have h1 : w j₀ ≤ ((LH ×ˢ LH).card : ℝ) := by
      simp only [hw]; exact_mod_cast Finset.card_le_card hsub
    rw [Finset.card_product] at h1
    push_cast at h1
    have hLH0 : (0 : ℝ) ≤ LH.card := Nat.cast_nonneg _
    calc w j₀ ≤ (LH.card : ℝ) * LH.card := h1
      _ ≤ (2 * r ^ (-η) * (H.card : ℝ)) * (2 * r ^ (-η) * (H.card : ℝ)) :=
          mul_le_mul hLHc hLHc hLH0 (hLH0.trans hLHc)
      _ = _ := by ring
  -- pair counts of `H` along the line
  set X₀ : E2 → ℝ := fun p => alongCoord j₀.2 j₀.1 p with hX₀
  have hlab : ∀ p ∈ pinsOf D cls j₀, ∃ e, (p, e) ∈ D ∧ cls (p, e) = j₀ :=
    fun p hp => mem_pinsOf.mp hp
  choose! lab hlabD hlabc using hlab
  set B : ℝ := 4 * ((L : ℝ) + 1) * (4 * r ^ (-(2 * η)) / W) * (10 ^ 6 * r ^ (-2 - 4 * η)) *
    (20 : ℝ) ^ (1 / 2 : ℝ) with hBdef
  have hBpos : 0 < B := by
    rw [hBdef]
    exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (Nat.cast_add_one_pos L))
      (div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hr _)) hWpos))
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos hr _))) (Real.rpow_pos_of_pos (by norm_num) _)
  have hpairs : ∀ k ≤ L, (((H ×ˢ H).filter (fun q => |X₀ q.1 - X₀ q.2| ≤ r * 2 ^ k)).card : ℝ) ≤
      B * (r * 2 ^ k) ^ (1 / 2 : ℝ) * (H.card : ℝ) ^ 2 := by
    intro k hk
    have hsub : ((H ×ˢ H).filter (fun q => |X₀ q.1 - X₀ q.2| ≤ r * 2 ^ k)).image
        (fun pp => ((pp.1, lab pp.1), (pp.2, lab pp.2))) ⊆
        (sameClass D cls).filter (fun qq => cls qq.1 = j₀ ∧
          dist qq.1.1 qq.2.1 < 20 * (r * 2 ^ k)) := by
      intro qq hqq
      obtain ⟨pp, hpp, rfl⟩ := Finset.mem_image.mp hqq
      have hpp' := Finset.mem_filter.mp hpp
      have h1 := hHpins (Finset.mem_product.mp hpp'.1).1
      have h2 := hHpins (Finset.mem_product.mp hpp'.1).2
      refine Finset.mem_filter.mpr ⟨?_, hlabc _ h1, ?_⟩
      · unfold sameClass
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hlabD _ h1, hlabD _ h2⟩,
          by rw [hlabc _ h1, hlabc _ h2]⟩
      · show dist pp.1 pp.2 < 20 * (r * 2 ^ k)
        have halong : |inner ℝ (pp.1 - pp.2) (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp j₀.2)| ≤ r * 2 ^ k := by
          have := hpp'.2; simp only [hX₀] at this; rwa [alongCoord_sub] at this
        have hacross : |inner ℝ (pp.1 - pp.2) j₀.2| ≤ 18 * r := by
          rw [← acrossCoord_sub]
          calc |acrossCoord j₀.2 j₀.1 pp.1 - acrossCoord j₀.2 j₀.1 pp.2|
              ≤ |acrossCoord j₀.2 j₀.1 pp.1| + |acrossCoord j₀.2 j₀.1 pp.2| := abs_sub _ _
            _ ≤ 18 * r := by linarith only [hnearH _ h1, hnearH _ h2]
        have hframe := inner_frame hnu (pp.1 - pp.2) (pp.1 - pp.2)
        rw [real_inner_self_eq_norm_sq] at hframe
        have h2k : r ≤ r * 2 ^ k := by
          have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
          have hm := mul_le_mul_of_nonneg_left this hr.le
          linarith only [hm]
        have hsq : ‖pp.1 - pp.2‖ ^ 2 < (20 * (r * 2 ^ k)) ^ 2 := by
          rw [hframe]
          have ha2 : inner ℝ (pp.1 - pp.2) (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp j₀.2) ^ 2 ≤ (r * 2 ^ k) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) halong 2
          have hb2 : inner ℝ (pp.1 - pp.2) j₀.2 ^ 2 ≤ (18 * (r * 2 ^ k)) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hacross.trans (by linarith only [h2k])) 2
          have hX2 : 0 < (r * 2 ^ k) ^ 2 := pow_pos (mul_pos hr (pow_pos two_pos k)) 2
          have e18 : (18 * (r * 2 ^ k)) ^ 2 = 324 * (r * 2 ^ k) ^ 2 := by ring
          have e20 : (20 * (r * 2 ^ k)) ^ 2 = 400 * (r * 2 ^ k) ^ 2 := by ring
          rw [e18] at hb2
          rw [e20]
          linarith only [ha2, hb2, hX2]
        rw [dist_eq_norm]
        exact (pow_lt_pow_iff_left₀ (norm_nonneg _)
          (mul_pos (by norm_num) (mul_pos hr (pow_pos two_pos k))).le (by norm_num)).mp hsq
    have hinj : Set.InjOn (fun pp : E2 × E2 => ((pp.1, lab pp.1), (pp.2, lab pp.2)))
        ↑((H ×ˢ H).filter (fun q => |X₀ q.1 - X₀ q.2| ≤ r * 2 ^ k)) := by
      intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext hab.1.1 hab.2.1
    have hcard : (((H ×ˢ H).filter (fun q => |X₀ q.1 - X₀ q.2| ≤ r * 2 ^ k)).card : ℝ) ≤
        cl j₀ k := by
      simp only [hcl]
      rw [← Finset.card_image_of_injOn hinj]
      exact_mod_cast Finset.card_le_card hsub
    refine hcard.trans ((hclj k hk).trans ?_)
    have hXk : X k = 10 ^ 6 * r ^ (-2 - 4 * η) * ((20 : ℝ) ^ (1 / 2 : ℝ) *
        (r * 2 ^ k) ^ (1 / 2 : ℝ)) := by
      simp only [hX]
      rw [Real.mul_rpow (x := (20 : ℝ)) (y := r * 2 ^ k) (z := 1 / 2) (by norm_num)
        (mul_pos hr (pow_pos two_pos k)).le]
    rw [hXk]
    have hw2 : w j₀ / W ≤ 4 * r ^ (-(2 * η)) * (H.card : ℝ) ^ 2 / W := by
      apply div_le_div_of_nonneg_right _ hWpos.le
      have e : (2 * r ^ (-η) * (H.card : ℝ)) ^ 2 = 4 * r ^ (-(2 * η)) * (H.card : ℝ) ^ 2 := by
        have : (r ^ (-η)) ^ 2 = r ^ (-(2 * η)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; congr 1; push_cast; ring
        rw [mul_pow, mul_pow, this]; ring
      rw [← e]; exact hwH
    have hnn : 0 ≤ 10 ^ 6 * r ^ (-2 - 4 * η) * ((20 : ℝ) ^ (1 / 2 : ℝ) *
        (r * 2 ^ k) ^ (1 / 2 : ℝ)) :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hr.le _))
        (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
          (Real.rpow_nonneg (mul_pos hr (pow_pos two_pos k)).le _))
    calc 4 * ((L : ℝ) + 1) * (w j₀ / W) * (10 ^ 6 * r ^ (-2 - 4 * η) *
          ((20 : ℝ) ^ (1 / 2 : ℝ) * (r * 2 ^ k) ^ (1 / 2 : ℝ)))
        ≤ 4 * ((L : ℝ) + 1) * (4 * r ^ (-(2 * η)) * (H.card : ℝ) ^ 2 / W) *
            (10 ^ 6 * r ^ (-2 - 4 * η) * ((20 : ℝ) ^ (1 / 2 : ℝ) * (r * 2 ^ k) ^ (1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hw2 (mul_pos (by norm_num) (Nat.cast_add_one_pos L)).le) hnn
      _ = B * (r * 2 ^ k) ^ (1 / 2 : ℝ) * (H.card : ℝ) ^ 2 := by
          rw [hBdef]; ring
  -- prune
  obtain ⟨H', hH'H, hH'card, hwin⟩ := two_ends_frostman H X₀ L hBpos hr
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hpairs
  have hH'P : H' ⊆ P := hH'H.trans hHP
  have hnearH' : ∀ p ∈ H', |acrossCoord j₀.2 j₀.1 p| ≤ 9 * r :=
    fun p hp => (hnearH p (hHpins (hH'H hp))).le
  obtain ⟨A, hAH', hAsep, hAcard⟩ := along_separated_prune hr h.P_kt hnu hH'P hnearH'
  refine ⟨j₀.1, j₀.2, A, hnu, hp₀4, hAH'.trans hH'P, fun p hp => hnearH' p (hAH' hp), hAsep,
    ?_, ?_, ?_⟩
  · -- windows
    intro x ρ hρ
    have hρ0 : 0 ≤ ρ := hr.le.trans hρ
    have hρs : 0 ≤ ρ ^ (1 / 2 : ℝ) := Real.rpow_nonneg hρ0 _
    have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    have hBle : B ≤ 16 * Real.sqrt 20 * 10 ^ 6 * ((L : ℝ) + 1) * (8 / 3) * r ^ (-(10 * η) - ε₀) := by
      rw [hBdef]
      have hWinv : 1 / W ≤ 8 / 3 * r ^ (-(4 * η + ε₀ - 2)) := by
        rw [div_le_iff₀ hWpos]
        have e : r ^ (-(4 * η + ε₀ - 2)) * r ^ (4 * η + ε₀ - 2) = 1 := by
          rw [← Real.rpow_add hr,
            show -(4 * η + ε₀ - 2) + (4 * η + ε₀ - 2) = (0 : ℝ) by ring, Real.rpow_zero]
        have hm := mul_le_mul_of_nonneg_left hWlow
          (le_of_lt (Real.rpow_pos_of_pos hr (-(4 * η + ε₀ - 2))))
        calc (1 : ℝ) = 8 / 3 * (r ^ (-(4 * η + ε₀ - 2)) * (3 / 8 * r ^ (4 * η + ε₀ - 2))) := by
              rw [← e]; ring
          _ ≤ 8 / 3 * (r ^ (-(4 * η + ε₀ - 2)) * W) :=
              mul_le_mul_of_nonneg_left hm (by norm_num)
          _ = 8 / 3 * r ^ (-(4 * η + ε₀ - 2)) * W := by ring
      have e2 : r ^ (-(2 * η)) * r ^ (-2 - 4 * η) * r ^ (-(4 * η + ε₀ - 2)) =
          r ^ (-(10 * η) - ε₀) := by
        rw [← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; ring
      rw [← Real.sqrt_eq_rpow]
      have hpos1 : 0 ≤ 4 * ((L : ℝ) + 1) * 4 * r ^ (-(2 * η)) * (10 ^ 6 * r ^ (-2 - 4 * η)) *
          Real.sqrt 20 :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (Nat.cast_add_one_pos L).le) (by norm_num)) (Real.rpow_nonneg hr.le _))
          (mul_nonneg (by norm_num) (Real.rpow_nonneg hr.le _))) (Real.sqrt_nonneg _)
      calc 4 * ((L : ℝ) + 1) * (4 * r ^ (-(2 * η)) / W) * (10 ^ 6 * r ^ (-2 - 4 * η)) *
            Real.sqrt 20
          = (4 * ((L : ℝ) + 1) * 4 * r ^ (-(2 * η)) * (10 ^ 6 * r ^ (-2 - 4 * η)) *
              Real.sqrt 20) * (1 / W) := by ring
        _ ≤ (4 * ((L : ℝ) + 1) * 4 * r ^ (-(2 * η)) * (10 ^ 6 * r ^ (-2 - 4 * η)) *
              Real.sqrt 20) * (8 / 3 * r ^ (-(4 * η + ε₀ - 2))) :=
            mul_le_mul_of_nonneg_left hWinv hpos1
        _ = 16 * Real.sqrt 20 * 10 ^ 6 * ((L : ℝ) + 1) * (8 / 3) *
              (r ^ (-(2 * η)) * r ^ (-2 - 4 * η) * r ^ (-(4 * η + ε₀ - 2))) := by ring
        _ = _ := by rw [e2]
    have hconst : 152 * ((L : ℝ) + 1) * B * r ^ (-η) ≤ r ^ (-(100 * (ε₀ + η))) := by
      refine le_trans ?_ (hF5 L hL128)
      have : 0 ≤ 152 * ((L : ℝ) + 1) := mul_nonneg (by norm_num) (Nat.cast_add_one_pos L).le
      have hrη : 0 ≤ r ^ (-η) := Real.rpow_nonneg hr.le _
      calc 152 * ((L : ℝ) + 1) * B * r ^ (-η) ≤
          152 * ((L : ℝ) + 1) * (16 * Real.sqrt 20 * 10 ^ 6 * ((L : ℝ) + 1) * (8 / 3) *
            r ^ (-(10 * η) - ε₀)) * r ^ (-η) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBle this) hrη
        _ = _ := rfl
    have hsub : A.filter (fun p => |alongCoord j₀.2 j₀.1 p - x| ≤ ρ) ⊆
        H'.filter (fun p => |X₀ p - x| ≤ ρ) := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hAH' hp'.1, hp'.2⟩
    have hle1 : ((A.filter (fun p => |alongCoord j₀.2 j₀.1 p - x| ≤ ρ)).card : ℝ) ≤
        ((H'.filter (fun p => |X₀ p - x| ≤ ρ)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hrbig : (1 : ℝ) ≤ r ^ (-(100 * (ε₀ + η))) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr (by linarith only [hF1]) (by linarith only [hε₀, hη])
    by_cases hbig : 4 * ρ ≤ r * 2 ^ L
    · have hw := hwin x ρ hρ hbig
      have h4 : (4 * ρ) ^ (1 / 2 : ℝ) = 2 * ρ ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hρ0]
        congr 1
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h4] at hw
      have hHH' : (H.card : ℝ) ≤ 2 * (19 * r ^ (-η) * (A.card : ℝ)) := hH'card.trans (by linarith only [hAcard])
      have hcoef : 0 ≤ 2 * ((L : ℝ) + 1) * B * (2 * ρ ^ (1 / 2 : ℝ)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_add_one_pos L).le) hBpos.le)
          (mul_nonneg (by norm_num) hρs)
      calc ((A.filter (fun p => |alongCoord j₀.2 j₀.1 p - x| ≤ ρ)).card : ℝ)
          ≤ ((H'.filter (fun p => |X₀ p - x| ≤ ρ)).card : ℝ) := hle1
        _ ≤ 2 * ((L : ℝ) + 1) * B * (2 * ρ ^ (1 / 2 : ℝ)) * (H.card : ℝ) := hw
        _ ≤ 2 * ((L : ℝ) + 1) * B * (2 * ρ ^ (1 / 2 : ℝ)) * (2 * (19 * r ^ (-η) * (A.card : ℝ))) :=
            mul_le_mul_of_nonneg_left hHH' hcoef
        _ = (152 * ((L : ℝ) + 1) * B * r ^ (-η)) * (ρ ^ (1 / 2 : ℝ) * (A.card : ℝ)) := by ring
        _ ≤ r ^ (-(100 * (ε₀ + η))) * (ρ ^ (1 / 2 : ℝ) * (A.card : ℝ)) :=
            mul_le_mul_of_nonneg_right hconst (mul_nonneg hρs hA0)
        _ = _ := by ring
    · push Not at hbig
      have hρ16 : 16 ≤ ρ := by linarith only [hbig, hL64]
      have hsq : (4 : ℝ) ≤ ρ ^ (1 / 2 : ℝ) := by
        rw [show (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) by
          rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num]
        exact Real.rpow_le_rpow (by norm_num) hρ16 (by norm_num)
      have hle : ((A.filter (fun p => |alongCoord j₀.2 j₀.1 p - x| ≤ ρ)).card : ℝ) ≤ A.card := by
        exact_mod_cast Finset.card_filter_le _ _
      have h1 : (A.card : ℝ) ≤ ρ ^ (1 / 2 : ℝ) * (A.card : ℝ) := by
        have := mul_le_mul_of_nonneg_right hsq hA0
        linarith only [this, hA0]
      have h2 : ρ ^ (1 / 2 : ℝ) * (A.card : ℝ) ≤
          r ^ (-(100 * (ε₀ + η))) * (ρ ^ (1 / 2 : ℝ) * (A.card : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hrbig (mul_nonneg hρs hA0)
        linarith only [this]
      calc ((A.filter (fun p => |alongCoord j₀.2 j₀.1 p - x| ≤ ρ)).card : ℝ) ≤ A.card := hle
        _ ≤ r ^ (-(100 * (ε₀ + η))) * (ρ ^ (1 / 2 : ℝ) * (A.card : ℝ)) := h1.trans h2
        _ = _ := by ring
  · -- richness
    have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    have hrη : 0 < r ^ (-η) := Real.rpow_pos_of_pos hr _
    have hJinv : r ^ (1 + ε₀) ≤ 1 / (J₀.card : ℝ) := by
      rw [le_div_iff₀ hJpos]
      have e : r ^ (1 + ε₀) * r ^ (-1 - ε₀) = 1 := by
        rw [← Real.rpow_add hr, show (1 + ε₀) + (-1 - ε₀) = (0 : ℝ) by ring, Real.rpow_zero]
      have hp : 0 < r ^ (1 + ε₀) := Real.rpow_pos_of_pos hr _
      have hm := mul_le_mul_of_nonneg_left hJcard.le hp.le
      linarith only [hm, e]
    have hwlow : 3 / 64 * r ^ (4 * η + 2 * ε₀ - 1) ≤ w j₀ := by
      have e : r ^ (4 * η + 2 * ε₀ - 1) = r ^ (4 * η + ε₀ - 2) * r ^ (1 + ε₀) := by
        rw [← Real.rpow_add hr]; congr 1; ring
      calc 3 / 64 * r ^ (4 * η + 2 * ε₀ - 1) = (3 / 8 * r ^ (4 * η + ε₀ - 2)) / 8 * r ^ (1 + ε₀) := by
            rw [e]; ring
        _ ≤ W / 8 * (1 / (J₀.card : ℝ)) := by
            apply mul_le_mul (by linarith only [hWlow]) hJinv (Real.rpow_nonneg hr.le _)
              (div_nonneg hWpos.le (by norm_num))
        _ = W / (8 * (J₀.card : ℝ)) := by rw [div_mul_div_comm, mul_one]
        _ ≤ w j₀ := hwrich
    -- #A ^ 2 ≥ #H ^ 2 r ^ (2 η) / 1444 ≥ w j₀ r ^ (4 η) / 5776
    have hAH : (H.card : ℝ) ≤ 38 * r ^ (-η) * (A.card : ℝ) := by linarith only [hH'card, hAcard]
    have hsqA : r ^ (-1 + 200 * (ε₀ + η)) ≤ (A.card : ℝ) ^ 2 := by
      refine hF4.trans ?_
      have e1 : (2 * r ^ (-η) * (H.card : ℝ)) ^ 2 ≤ (2 * r ^ (-η) * (38 * r ^ (-η) * (A.card : ℝ))) ^ 2 := by
        have h0 : 0 ≤ 2 * r ^ (-η) * (H.card : ℝ) :=
          mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hr.le _)) (Nat.cast_nonneg _)
        exact pow_le_pow_left₀ h0 (mul_le_mul_of_nonneg_left hAH
          (mul_nonneg (by norm_num) (Real.rpow_nonneg hr.le _))) 2
      have e2 : (2 * r ^ (-η) * (38 * r ^ (-η) * (A.card : ℝ))) ^ 2 =
          5776 * (r ^ (-η)) ^ 4 * (A.card : ℝ) ^ 2 := by ring
      have e3 : (r ^ (-η)) ^ 4 * r ^ (4 * η) = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
        have : -η * ((4 : ℕ) : ℝ) + 4 * η = 0 := by push_cast; ring
        rw [this, Real.rpow_zero]
      have hchain : 3 / 64 * r ^ (4 * η + 2 * ε₀ - 1) ≤ 5776 * (r ^ (-η)) ^ 4 * (A.card : ℝ) ^ 2 :=
        hwlow.trans (hwH.trans (e1.trans (le_of_eq e2)))
      have e4 : r ^ (8 * η + 2 * ε₀ - 1) = r ^ (4 * η + 2 * ε₀ - 1) * r ^ (4 * η) := by
        rw [← Real.rpow_add hr]; congr 1; ring
      have hr4 : 0 < r ^ (4 * η) := Real.rpow_pos_of_pos hr _
      calc 3 / 369664 * r ^ (8 * η + 2 * ε₀ - 1) =
          (3 / 64 * r ^ (4 * η + 2 * ε₀ - 1)) * r ^ (4 * η) / 5776 := by rw [e4]; ring
        _ ≤ (5776 * (r ^ (-η)) ^ 4 * (A.card : ℝ) ^ 2) * r ^ (4 * η) / 5776 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hchain hr4.le) (by norm_num)
        _ = (A.card : ℝ) ^ 2 * ((r ^ (-η)) ^ 4 * r ^ (4 * η)) := by ring
        _ = (A.card : ℝ) ^ 2 := by rw [e3, mul_one]
    have hpowsq : (r ^ (-(1 / 2) + 100 * (ε₀ + η))) ^ 2 = r ^ (-1 + 200 * (ε₀ + η)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; congr 1; push_cast; ring
    rw [← hpowsq] at hsqA
    exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg hr.le _) hA0 (by norm_num)).mp hsqA
  · -- degrees
    intro p hp
    have hpG : p ∈ Good := (Finset.mem_filter.mp (hH'H (hAH' hp))).2
    have hpP : p ∈ P := (Finset.mem_filter.mp hpG).1
    have hτp : τ ≤ (farCount D cls d₀ p : ℝ) := (Finset.mem_filter.mp hpG).2
    have hdeg := h.good_degree hF1 hη cls hgeo hcls4 hd₀52 p hpP
    have hτlow : 3 / 128 * r ^ (5 * η + ε₀ - 1) ≤ τ := by
      rw [hτ, le_div_iff₀ (mul_pos (by norm_num) hPpos)]
      have e : r ^ (5 * η + ε₀ - 1) * (4 * (r ^ (-η) * (8 / r))) =
          32 * r ^ (4 * η + ε₀ - 2) := by
        have : r ^ (5 * η + ε₀ - 1) * r ^ (-η) / r = r ^ (4 * η + ε₀ - 2) := by
          rw [← Real.rpow_add hr, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hr]
          congr 1; ring
        calc r ^ (5 * η + ε₀ - 1) * (4 * (r ^ (-η) * (8 / r)))
            = 32 * (r ^ (5 * η + ε₀ - 1) * r ^ (-η) / r) := by ring
          _ = _ := by rw [this]
      have hm : 3 / 128 * r ^ (5 * η + ε₀ - 1) * (4 * (P.card : ℝ)) ≤
          3 / 128 * r ^ (5 * η + ε₀ - 1) * (4 * (r ^ (-η) * (8 / r))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPup (by norm_num))
          (mul_nonneg (by norm_num) (Real.rpow_nonneg hr.le _))
      calc 3 / 128 * r ^ (5 * η + ε₀ - 1) * (4 * (P.card : ℝ))
          ≤ 3 / 128 * r ^ (5 * η + ε₀ - 1) * (4 * (r ^ (-η) * (8 / r))) := hm
        _ = 3 / 128 * (r ^ (5 * η + ε₀ - 1) * (4 * (r ^ (-η) * (8 / r)))) := by ring
        _ = 3 / 128 * (32 * r ^ (4 * η + ε₀ - 2)) := by rw [e]
        _ = 3 / 4 * r ^ (4 * η + ε₀ - 2) := by ring
        _ ≤ (F.card : ℝ) := hFlow
    set K := 12 * 52 ^ (1 / 2 : ℝ) * r ^ (-2 * η) * d₀ ^ (-(1 / 2) : ℝ) with hK
    have hKpos : 0 < K := by
      rw [hK]
      exact mul_pos (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _))
        (Real.rpow_pos_of_pos hr _)) (Real.rpow_pos_of_pos (lt_of_lt_of_le hr hd₀r) _)
    have hchain : r ^ (-1 + 100 * (ε₀ + η)) * K ≤ K * ((P.filter (fun q => d₀ ≤ dist q p ∧
        ∃ e ∈ bushOf D p, |inner ℝ (q - p) e| < 26 * r)).card : ℝ) := by
      calc r ^ (-1 + 100 * (ε₀ + η)) * K ≤ 3 / 128 * r ^ (5 * η + ε₀ - 1) := hF6
        _ ≤ τ := hτlow
        _ ≤ (farCount D cls d₀ p : ℝ) := hτp
        _ ≤ _ := hdeg
    have hchain' : K * r ^ (-1 + 100 * (ε₀ + η)) ≤ K * ((P.filter (fun q => d₀ ≤ dist q p ∧
        ∃ e ∈ bushOf D p, |inner ℝ (q - p) e| < 26 * r)).card : ℝ) := by
      rw [mul_comm K]; exact hchain
    exact le_of_mul_le_mul_left hchain' hKpos

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.richClassStep_holds, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Done.lean:13-14, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem richClassStep_holds : RichClassStep :=
  fun ε₀ η h1 h2 h3 h4 => half_rich_class ε₀ η h1 h2 h3 h4

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.half_fixed_katz_tao, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Done.lean:16-17, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem half_fixed_katz_tao : FixedKatzTaoAt (1 / 2) :=
  half_fixed_of_richClass richClassStep_holds

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.wz_furstenberg_katz_tao_half, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half.lean:15-16, lib da2150fe199f.
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem Submission.Lib.BR3AffineGain.Furstenberg.Bush.Global.wz_furstenberg_katz_tao_half : ∃ ε₀ η r₀ : ℝ, 0 < ε₀ ∧ 0 < η ∧ 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ (P : Set (EuclideanSpace ℝ (Fin 2))) (D : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))), P.Finite → P.Nonempty → D.Finite → (∀ p ∈ P, ‖p‖ ≤ 4) → (∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → r ≤ dist p p') → r ^ (η - 1) ≤ (P.ncard : ℝ) → (∀ (x : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ), r ≤ ρ → ((P ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ r ^ (-η) * (ρ / r)) → (∀ q ∈ D, q.1 ∈ P ∧ ‖q.2‖ = 1) → (∀ p ∈ P, r ^ (η - 1 / 2) ≤ ({e | (p, e) ∈ D}.ncard : ℝ)) → (∀ p e e', (p, e) ∈ D → (p, e') ∈ D → e ≠ e' → r ≤ dist e e') → (∀ p ∈ P, ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 → ∀ ρ : ℝ, r ≤ ρ → ({e | (p, e) ∈ D ∧ dist e u ≤ ρ}.ncard : ℝ) ≤ r ^ (-η) * (ρ / r) ^ (1 / 2 : ℝ)) → ∃ J ⊆ D, (∀ q ∈ J, ∀ q' ∈ J, q ≠ q' → (r ≤ dist q.2 q'.2 ∧ r ≤ dist q.2 (-q'.2)) ∨ r ≤ |inner ℝ (q.1 - q'.1) q.2|) ∧ r ^ (-(2 * (1 / 2 : ℝ)) - ε₀) ≤ (J.ncard : ℝ) := by
  exact Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.half_fixed_katz_tao




-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.cellsHit, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/CellEnergy.lean:41-44, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators
section Cells
variable {ι : Type*} [DecidableEq ι]
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The cells containing pins of the class `j` among `U`. -/
noncomputable def cellsHit (D : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2) (U : Finset E2)
    (cell : E2 → ι) (j : E2 × E2) : Finset ι :=
  (pinsOf D cls j ∩ U).image cell

end Cells
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.tubeCells, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/DenseTube.lean:31-34, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators
section DenseTube
variable {ι τ : Type*} [DecidableEq ι] [DecidableEq τ]
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The cells met by the classes of the coarse tube `t`. -/
noncomputable def tubeCells (D : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2) (U : Finset E2)
    (cell : E2 → ι) (J₀ : Finset (E2 × E2)) (tube : E2 × E2 → τ) (t : τ) : Finset ι :=
  (J₀.filter (fun j => tube j = t)).biUnion (fun j => cellsHit D cls U cell j)

end DenseTube
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.roundZero, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/ColumnCodes.lean:28-29, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Round toward zero to a multiple of `w`. -/
noncomputable def roundZero (w t : ℝ) : ℝ := if 0 ≤ t then w * ⌊t / w⌋ else w * ⌈t / w⌉

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.TubeCoordinates.pointChart, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/TubeCoordinates/NormalChart.lean:12-14, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from workspace o157, branch x0572 (commit 9dec67f), TubeCoordinates/NormalChart.lean;
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Orthogonal point coordinates with first axis `v`. -/
noncomputable def pointChart (v p : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) : ℝ × ℝ :=
  (inner ℝ p v, inner ℝ p (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v))

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.tubeCol, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/ColumnCodes.lean:75-76, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The column of a point. -/
noncomputable def tubeCol (v : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (w : ℝ) (x : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) : ℝ := roundZero w (pointChart v x).1

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.FailData, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/FailData.lean:28-44, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit c7aca52cd124.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Hypotheses of the bush estimate at exponent `s`, together with the failure of its
conclusion, in finset form. -/
structure FailData (r s ε₀ η : ℝ) (P : Finset E2) (D : Finset (E2 × E2)) : Prop where
  r_pos : 0 < r
  P_ne : P.Nonempty
  P_norm : ∀ p ∈ P, ‖p‖ ≤ 4
  P_sep : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → r ≤ dist p p'
  P_card : r ^ (η - 1) ≤ (P.card : ℝ)
  P_kt : ∀ (x : E2) (ρ : ℝ), r ≤ ρ →
    ((P.filter (fun p => dist p x ≤ ρ)).card : ℝ) ≤ r ^ (-η) * (ρ / r)
  D_mem : ∀ q ∈ D, q.1 ∈ P ∧ ‖q.2‖ = 1
  D_card : ∀ p ∈ P, r ^ (η - s) ≤ ((bushOf D p).card : ℝ)
  D_sep : ∀ p e e', (p, e) ∈ D → (p, e') ∈ D → e ≠ e' → r ≤ dist e e'
  D_kt : ∀ p ∈ P, ∀ u : E2, ‖u‖ = 1 → ∀ ρ : ℝ, r ≤ ρ →
    (((bushOf D p).filter (fun e => dist e u ≤ ρ)).card : ℝ) ≤ r ^ (-η) * (ρ / r) ^ s
  few_lines : ∀ J ⊆ D, (∀ q ∈ J, ∀ q' ∈ J, q ≠ q' → StripSep r q q') →
    (J.card : ℝ) < r ^ (-(2 * s) - ε₀)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.arcOf, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/AtScale.lean:28-29, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 197726a72f30.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The `ρ`-grid square containing the normal `e` (an arc of length `≍ ρ`). -/
noncomputable def arcOf (ρ : ℝ) (e : E2) : ℤ × ℤ := (⌊e 0 / ρ⌋, ⌊e 1 / ρ⌋)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.cellOf, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/AtScale.lean:25-26, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 197726a72f30.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The `ρ`-grid square containing `x`. -/
noncomputable def cellOf (ρ : ℝ) (x : E2) : ℤ × ℤ := (⌊x 0 / ρ⌋, ⌊x 1 / ρ⌋)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.palBase, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Leaves.lean:35-36, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The palette base `r ^ (-1/n)`: `palScale r n i = palBase r n ^ (-i) = r ^ (i / n)`. -/
def palBase (r : ℝ) (n : ℕ) : ℝ := r ^ (-(1 / (n : ℝ)))

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.palScale, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Leaves.lean:38-39, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The palette scale `i ≤ n`: `r ^ (i / n)`; scale `0` is `1` and scale `n` is `r`. -/
def palScale (r : ℝ) (n i : ℕ) : ℝ := palBase r n ^ (-(i : ℝ))

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_tower_balanced_refinement.leafFiber, obligation o036, Submission/Obl/wz_tower_balanced_refinement/Regularize.lean:30-32, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped ENNReal
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The fiber containing a chosen leaf. -/
def leafFiber {α β : Type*} [DecidableEq α] (S : Finset α) (p : α → β) (i : α) : Finset α :=
  S.filter fun a => p a = p i

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_tower_balanced_refinement.Balanced, obligation o036, Submission/Obl/wz_tower_balanced_refinement/Regularize.lean:34-37, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped ENNReal
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Every two occupied fibers have comparable cardinalities. -/
def Balanced {α β : Type*} [DecidableEq α] (S : Finset α) (p : α → β) (R : ℝ) : Prop :=
  ∀ i ∈ S, ∀ i' ∈ S,
    ((leafFiber S p i).card : ℝ) ≤ R * (leafFiber S p i').card

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Leaves.lean:50-95, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- One regularized failed configuration: `S ⊆ D` with `|S| ≥ r ^ ε |D|`, both failed
(`FailData` with `η = ε`); the lines `J₀ ⊆ D` (a maximal `StripSep r` family, so
`|J₀| < r ^ (-2 s - ε₀)`) with the class map `cls` (9r/r geometry); the pins of every line
are `(1 - s)`-Frostman along it (constant `r ^ (-κ)`); tubes `J₁ j ⊆ J₀` at every palette
scale `j ≤ n` with the map `tb j` (9ρ/ρ geometry, `StripSep ρ`); and every map used at the
palette scales is balanced with ratio `r ^ (-ε)`. -/
structure HighConfig (r s ε₀ ε κ : ℝ) (n : ℕ) (P : Finset E2) (D S J₀ : Finset (E2 × E2))
    (cls : E2 × E2 → E2 × E2) (J₁ : ℕ → Finset (E2 × E2))
    (tb : ℕ → E2 × E2 → E2 × E2) : Prop where
  fail : FailData r s ε₀ ε P D
  sub : S ⊆ D
  mass : r ^ ε * (D.card : ℝ) ≤ S.card
  failS : FailData r s ε₀ ε (S.image Prod.fst) S
  lines_sub : J₀ ⊆ D
  lines_sep : ∀ x ∈ J₀, ∀ y ∈ J₀, x ≠ y → StripSep r x y
  cls_mem : ∀ q ∈ D, cls q ∈ J₀
  cls_geo : ∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
    (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r)
  line_frostman : ∀ q ∈ S, ∀ c : ℝ, r ≤ c →
    (((S.filter (fun q' => cls q' = cls q)).filter (fun q' => dist q'.1 q.1 < c)).card : ℝ) ≤
      r ^ (-κ) * c ^ (1 - s) * (S.filter (fun q' => cls q' = cls q)).card
  tubes_sub : ∀ j, J₁ j ⊆ J₀
  tubes_sep : ∀ j ≤ n, ∀ x ∈ J₁ j, ∀ y ∈ J₁ j, x ≠ y → StripSep (palScale r n j) x y
  tube_mem : ∀ j ≤ n, ∀ ℓ ∈ J₀, tb j ℓ ∈ J₁ j
  tube_geo : ∀ j ≤ n, ∀ ℓ ∈ J₀,
    |inner ℝ (ℓ.1 - (tb j ℓ).1) (tb j ℓ).2| < 9 * palScale r n j ∧
      (dist ℓ.2 (tb j ℓ).2 < palScale r n j ∨ dist ℓ.2 (-(tb j ℓ).2) < palScale r n j)
  bal_pin : Balanced S Prod.fst (r ^ (-ε))
  bal_cls : Balanced S cls (r ^ (-ε))
  bal_cell : ∀ i ≤ n, Balanced S (fun q => cellOf (palScale r n i) q.1) (r ^ (-ε))
  bal_arc : ∀ j ≤ n, Balanced S (fun q => arcOf (palScale r n j) q.2) (r ^ (-ε))
  bal_tube : ∀ j ≤ n, Balanced S (fun q => tb j (cls q)) (r ^ (-ε))
  bal_pin_arc : ∀ j ≤ n, Balanced S (fun q => (q.1, arcOf (palScale r n j) q.2)) (r ^ (-ε))
  bal_pin_tube : ∀ j ≤ n, Balanced S (fun q => (q.1, tb j (cls q))) (r ^ (-ε))
  bal_cell_cls : ∀ i ≤ n,
    Balanced S (fun q => (cellOf (palScale r n i) q.1, cls q)) (r ^ (-ε))
  bal_cell_arc : ∀ i ≤ n, ∀ j ≤ n,
    Balanced S (fun q => (cellOf (palScale r n i) q.1, arcOf (palScale r n j) q.2)) (r ^ (-ε))
  bal_cell_tube : ∀ i ≤ n, ∀ j ≤ n,
    Balanced S (fun q => (cellOf (palScale r n i) q.1, tb j (cls q))) (r ^ (-ε))
  bal_tube2 : ∀ h ≤ n, ∀ a ≤ n,
    Balanced S (fun q => tb h (tb a (cls q))) (r ^ (-ε))
  bal_pin_tube2 : ∀ h ≤ n, ∀ a ≤ n,
    Balanced S (fun q => (q.1, tb h (tb a (cls q)))) (r ^ (-ε))
  bal_cell_tube2 : ∀ i ≤ n, ∀ h ≤ n, ∀ a ≤ n,
    Balanced S (fun q => (cellOf (palScale r n i) q.1, tb h (tb a (cls q)))) (r ^ (-ε))

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.cellCount, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Profiles.lean:23-24, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The number of occupied `ρ`-grid squares. -/
noncomputable def cellCount (Q : Finset E2) (ρ : ℝ) : ℕ := (Q.image (cellOf ρ)).card

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.cellProfile, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Profiles.lean:186-188, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The cell profile at the palette scales `B ^ (-i)`. -/
noncomputable def cellProfile (Q : Finset E2) (B : ℝ) (i : ℕ) : ℝ :=
  Real.logb B (cellCount Q (B ^ (-(i : ℝ))))

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.bushProfile, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Leaves.lean:45-48, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The bush profile of the pin `p₀`: `F i = log_B #(occupied palScale i - arcs of its
bush)` (`arcOf` and `cellOf` are the same square cells). -/
def bushProfile (r : ℝ) (n : ℕ) (S : Finset (E2 × E2)) (p₀ : E2) (i : ℕ) : ℝ :=
  cellProfile (bushOf S p₀) (palBase r n) i

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.ptProfile, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Leaves.lean:41-43, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The point profile `G i = log_B #(occupied palScale i - cells of the pins of S)`. -/
def ptProfile (r : ℝ) (n : ℕ) (S : Finset (E2 × E2)) (i : ℕ) : ℝ :=
  cellProfile (S.image Prod.fst) (palBase r n) i

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.tubeAxis, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TubeChart.lean:27-28, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The axis of the tube of the label `T`. -/
noncomputable def tubeAxis (T : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane := -Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp T.2

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.windowLabels, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseAObjects.lean:32-35, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The labels of the coarse tube `T` at the window `(a, h)`. -/
def windowLabels (S : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2)
    (tb : ℕ → E2 × E2 → E2 × E2) (a h : ℕ) (T : E2 × E2) : Finset (E2 × E2) :=
  S.filter (fun q => tb h (tb a (cls q)) = T)

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.windowLines, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseAObjects.lean:37-40, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The `δ`-lines of the coarse tube `T`. -/
def windowLines (S : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2)
    (tb : ℕ → E2 × E2 → E2 × E2) (a h : ℕ) (T : E2 × E2) : Finset (E2 × E2) :=
  (windowLabels S cls tb a h T).image (fun q => tb a (cls q))

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.windowPin, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseAObjects.lean:47-50, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The pin relation of the coarse tube `T`. -/
def windowPin (S : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2)
    (tb : ℕ → E2 × E2 → E2 × E2) (a h : ℕ) (T : E2 × E2) (j : E2 × E2) (x : E2) : Prop :=
  ∃ q ∈ windowLabels S cls tb a h T, q.1 = x ∧ tb a (cls q) = j

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.windowPins, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseAObjects.lean:42-45, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The pins of the coarse tube `T`. -/
def windowPins (S : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2)
    (tb : ℕ → E2 × E2 → E2 × E2) (a h : ℕ) (T : E2 × E2) : Finset E2 :=
  (windowLabels S cls tb a h T).image Prod.fst

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High

end WZAdaptation
