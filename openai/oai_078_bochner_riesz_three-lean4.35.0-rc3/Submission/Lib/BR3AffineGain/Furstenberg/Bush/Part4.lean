-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part4.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part3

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
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.unit_circle_near_perpendicular, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/CircleGeometry.lean:40-53, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias unit_circle_near_perpendicular := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.unit_circle_near_perpendicular

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.unit_circle_strip_two_balls, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/CircleGeometry.lean:55-71, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias unit_circle_strip_two_balls := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.unit_circle_strip_two_balls

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.lc_normal_close, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/LineCount.lean:151-185, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- If two unit vectors are both nearly orthogonal to a long vector `w`, they are close up
to sign. -/
lemma lc_normal_close {w e n : E2} {c d₀ : ℝ} (hd₀ : 0 < d₀) (hw : d₀ ≤ ‖w‖)
    (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hwe : |inner ℝ w e| ≤ 2 * c)
    (hwn : |inner ℝ w n| ≤ 2 * c) :
    dist e n ≤ 8 * c / d₀ ∨ dist e (-n) ≤ 8 * c / d₀ := by
  have hw0 : w ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hw; linarith
  have hc0 : 0 ≤ c := by have := abs_nonneg (inner ℝ w e); linarith
  obtain ⟨e₀, -, hball⟩ := SP.unit_circle_strip_two_balls (v := w) hw0 (s := 2 * c)
  have hbound : 2 * (2 * c) / ‖w‖ ≤ 4 * c / d₀ := by
    rw [show 2 * (2 * c) = 4 * c by ring]
    exact div_le_div_of_nonneg_left (by positivity) hd₀ hw
  have h1 := hball e he (by rw [real_inner_comm]; exact hwe)
  have h2 := hball n hn (by rw [real_inner_comm]; exact hwn)
  have key : 8 * c / d₀ = 4 * c / d₀ + 4 * c / d₀ := by ring
  rw [key]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · left
    calc dist e n ≤ dist e e₀ + dist e₀ n := dist_triangle _ _ _
      _ = dist e e₀ + dist n e₀ := by rw [dist_comm e₀ n]
      _ ≤ _ := by linarith
  · right
    calc dist e (-n) ≤ dist e e₀ + dist e₀ (-n) := dist_triangle _ _ _
      _ = dist e e₀ + dist n (-e₀) := by
          rw [← dist_neg_neg e₀ (-n), neg_neg, dist_comm (-e₀) n]
      _ ≤ _ := by linarith
  · right
    calc dist e (-n) ≤ dist e (-e₀) + dist (-e₀) (-n) := dist_triangle _ _ _
      _ = dist e (-e₀) + dist n e₀ := by rw [dist_neg_neg, dist_comm e₀ n]
      _ ≤ _ := by linarith
  · left
    calc dist e n ≤ dist e (-e₀) + dist (-e₀) n := dist_triangle _ _ _
      _ = dist e (-e₀) + dist n (-e₀) := by rw [dist_comm (-e₀) n]
      _ ≤ _ := by linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.lc_sq_rpow_half, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/LineCount.lean:25-26, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma lc_sq_rpow_half {y : ℝ} (hy : 0 ≤ y) : (y ^ (1 / 2 : ℝ)) ^ 2 = y := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.norm_le_eight_of_norm_le_four, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/Geometry.lean:70-72, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma norm_le_eight_of_norm_le_four {x y : E2} (hx : ‖x‖ ≤ 4) (hy : ‖y‖ ≤ 4) : ‖x - y‖ ≤ 8 := by
  calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    _ ≤ 8 := by linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.HalfData.near_line_degree, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/LineCount.lean:467-577, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem HalfData.near_line_degree {r ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : HalfData r ε₀ η P D) (hr : r ≤ 1 / 100) (hη : 0 < η) (hη1 : η ≤ 1 / 100)
    (p : E2) (hp : p ∈ P) (n p₀ : E2) (hn : ‖n‖ = 1)
    (hpl : |inner ℝ (p - p₀) n| ≤ 64 * r) {c d₀ : ℝ} (hd₀ : 0 < d₀) (hc : 64 * r ≤ c) :
    ((P.filter (fun q => d₀ ≤ dist q p ∧ |inner ℝ (q - p₀) n| < c ∧
        ∃ e ∈ bushOf D p, |inner ℝ (q - p) e| < 64 * r)).card : ℝ) ≤
      10 ^ 9 * r ^ (-1 - ε₀ - 8 * η) * (c / d₀) ^ (1 / 2 : ℝ) := by
  classical
  have hr0 := h.r_pos
  have hc0 : 0 < c := by linarith
  obtain ⟨T, hT⟩ : ∃ T : Finset E2, T = P.filter (fun q => d₀ ≤ dist q p ∧
      |inner ℝ (q - p₀) n| < c ∧ ∃ e ∈ bushOf D p, |inner ℝ (q - p) e| < 64 * r) := ⟨_, rfl⟩
  rw [← hT]
  rcases T.eq_empty_or_nonempty with hTe | ⟨q₀, hq₀⟩
  · rw [hTe, Finset.card_empty, Nat.cast_zero]; positivity
  have hd8 : d₀ ≤ 8 := by
    rw [hT, Finset.mem_filter] at hq₀
    have h8 : dist q₀ p ≤ 8 := by
      rw [dist_eq_norm]; exact norm_le_eight_of_norm_le_four (h.P_norm _ hq₀.1) (h.P_norm _ hp)
    linarith [hq₀.2.1]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 8 * c / d₀ := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hρr : r ≤ ρ := by
    rw [hρ, le_div_iff₀ hd₀]
    nlinarith
  -- the normals close to `± n`
  obtain ⟨E, hE⟩ : ∃ E : Finset E2, E = (bushOf D p).filter (fun e => dist e n ≤ ρ) ∪
      (bushOf D p).filter (fun e => dist e (-n) ≤ ρ) := ⟨_, rfl⟩
  have hEcard : (E.card : ℝ) ≤ 2 * (r ^ (-η) * (ρ / r) ^ (1 / 2 : ℝ)) := by
    have h1 := h.D_kt p hp n hn ρ hρr
    have h2 := h.D_kt p hp (-n) (by rw [norm_neg, hn]) ρ hρr
    have h3 : (E.card : ℝ) ≤ (((bushOf D p).filter (fun e => dist e n ≤ ρ)).card : ℝ) +
        (((bushOf D p).filter (fun e => dist e (-n) ≤ ρ)).card : ℝ) := by
      rw [hE]; exact_mod_cast Finset.card_union_le _ _
    linarith
  have hEbush : ∀ e ∈ E, e ∈ bushOf D p := by
    intro e he
    rw [hE, Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at he
    rcases he with he | he
    · exact he.1
    · exact he.1
  -- every point lies on a strip with normal in `E`
  have hTsub : T ⊆ E.biUnion
      (fun e => P.filter (fun x => |inner ℝ x e - inner ℝ p e| ≤ 64 * r)) := by
    intro q hq
    rw [hT, Finset.mem_filter] at hq
    obtain ⟨hqP, hqd, hqn, e, he, hqe⟩ := hq
    rw [Finset.mem_biUnion]
    have heu : ‖e‖ = 1 := (h.D_mem _ (mem_bushOf.mp he)).2
    refine ⟨e, ?_, ?_⟩
    · have hw : d₀ ≤ ‖q - p‖ := by rw [← dist_eq_norm]; exact hqd
      have hwe : |inner ℝ (q - p) e| ≤ 2 * c := by linarith
      have hwn : |inner ℝ (q - p) n| ≤ 2 * c := by
        have : inner ℝ (q - p) n = inner ℝ (q - p₀) n - inner ℝ (p - p₀) n := by
          rw [← inner_sub_left]; congr 1; abel
        rw [this]
        calc _ ≤ |inner ℝ (q - p₀) n| + |inner ℝ (p - p₀) n| := abs_sub _ _
          _ ≤ 2 * c := by linarith
      have hcl := lc_normal_close hd₀ hw heu hn hwe hwn
      rw [hE, Finset.mem_union, Finset.mem_filter, Finset.mem_filter, hρ]
      rcases hcl with h1 | h1
      · exact Or.inl ⟨he, h1⟩
      · exact Or.inr ⟨he, h1⟩
    · rw [Finset.mem_filter, ← inner_sub_left]
      exact ⟨hqP, hqe.le⟩
  have hstrip : ∀ e ∈ E,
      (((P.filter (fun x => |inner ℝ x e - inner ℝ p e| ≤ 64 * r)).card : ℕ) : ℝ) ≤
        10 ^ 7 * r ^ (-(1 / 2) - ε₀ - 7 * η) := by
    intro e he
    have heu : ‖e‖ = 1 := (h.D_mem _ (mem_bushOf.mp (hEbush e he))).2
    exact h.line_count hr hη hη1 e heu (inner ℝ p e)
  have hTcard : (T.card : ℝ) ≤ E.card * (10 ^ 7 * r ^ (-(1 / 2) - ε₀ - 7 * η)) := by
    have hc1 := (Finset.card_le_card hTsub).trans Finset.card_biUnion_le
    have hc3 := Finset.sum_le_sum hstrip
    rw [Finset.sum_const, nsmul_eq_mul] at hc3
    have hc4 : (T.card : ℝ) ≤ ∑ e ∈ E,
        (((P.filter (fun x => |inner ℝ x e - inner ℝ p e| ≤ 64 * r)).card : ℕ) : ℝ) := by
      exact_mod_cast hc1
    linarith
  -- the square root
  have hX : (ρ / r) ^ (1 / 2 : ℝ) ≤ 3 * (c / d₀) ^ (1 / 2 : ℝ) * r ^ (-(1 / 2 : ℝ)) := by
    have hA0 : 0 ≤ (ρ / r) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (div_nonneg hρ0 hr0.le) _
    have hB0 : 0 ≤ 3 * (c / d₀) ^ (1 / 2 : ℝ) * r ^ (-(1 / 2 : ℝ)) := by positivity
    rw [← sq_le_sq₀ hA0 hB0]
    rw [mul_pow, mul_pow, lc_sq_rpow_half (y := ρ / r) (div_nonneg hρ0 hr0.le),
      lc_sq_rpow_half (y := c / d₀) (by positivity)]
    have hr2 : (r ^ (-(1 / 2 : ℝ))) ^ 2 = r⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le, ← Real.rpow_neg_one]
      norm_num
    rw [hr2, hρ]
    have hnn : 0 ≤ c / d₀ * r⁻¹ := by positivity
    have e1 : 8 * c / d₀ / r = 8 * (c / d₀ * r⁻¹) := by ring
    have e2 : (3 : ℝ) ^ 2 * (c / d₀) * r⁻¹ = 9 * (c / d₀ * r⁻¹) := by ring
    rw [e1, e2]
    linarith
  have hexp : r ^ (-(1 / 2) - ε₀ - 7 * η) * r ^ (-η) * r ^ (-(1 / 2 : ℝ)) =
      r ^ (-1 - ε₀ - 8 * η) := by
    rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]; congr 1; ring
  have hL0 : 0 ≤ 10 ^ 7 * r ^ (-(1 / 2) - ε₀ - 7 * η) := by positivity
  have hY0 : 0 ≤ (c / d₀) ^ (1 / 2 : ℝ) := by positivity
  have hZ0 : 0 ≤ r ^ (-1 - ε₀ - 8 * η) := by positivity
  calc (T.card : ℝ) ≤ E.card * (10 ^ 7 * r ^ (-(1 / 2) - ε₀ - 7 * η)) := hTcard
    _ ≤ (2 * (r ^ (-η) * (ρ / r) ^ (1 / 2 : ℝ))) * (10 ^ 7 * r ^ (-(1 / 2) - ε₀ - 7 * η)) :=
        mul_le_mul_of_nonneg_right hEcard hL0
    _ ≤ (2 * (r ^ (-η) * (3 * (c / d₀) ^ (1 / 2 : ℝ) * r ^ (-(1 / 2 : ℝ))))) *
          (10 ^ 7 * r ^ (-(1 / 2) - ε₀ - 7 * η)) := by gcongr
    _ = 6 * 10 ^ 7 * (r ^ (-(1 / 2) - ε₀ - 7 * η) * r ^ (-η) * r ^ (-(1 / 2 : ℝ))) *
          (c / d₀) ^ (1 / 2 : ℝ) := by ring
    _ = 6 * 10 ^ 7 * r ^ (-1 - ε₀ - 8 * η) * (c / d₀) ^ (1 / 2 : ℝ) := by rw [hexp]
    _ ≤ 10 ^ 9 * r ^ (-1 - ε₀ - 8 * η) * (c / d₀) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hZ0) hY0

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.asm_N_iff, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Assembly.lean:198-201, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem asm_N_iff {D : Finset (E2 × E2)} {r d₀ c : ℝ} {p₀ s p q : E2} :
    asm_N D r d₀ c p₀ s p q ↔ d₀ ≤ dist q p ∧ (∃ e ∈ bushOf D p, |inner ℝ (q - p) e| < 26 * r) ∧
      c ≤ inner ℝ (q - p₀) s :=
  Iff.rfl

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.asm_degree_split, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Assembly.lean:569-618, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The far bush neighbours of a point near the line: few of them near the line, the others
on one of the two sides. -/
theorem asm_degree_split {r ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : HalfData r ε₀ η P D) (hr : r ≤ 1 / 100) (hη : 0 < η) (hη1 : η ≤ 1 / 100)
    {p n p₀ : E2} (hp : p ∈ P) (hn : ‖n‖ = 1) (hpl : |inner ℝ (p - p₀) n| ≤ 64 * r)
    {c d₀ : ℝ} (hd₀ : 0 < d₀) (hc : 64 * r ≤ c) :
    ((P.filter (fun q => d₀ ≤ dist q p ∧
        ∃ e ∈ bushOf D p, |inner ℝ (q - p) e| < 26 * r)).card : ℝ) ≤
      10 ^ 9 * r ^ (-1 - ε₀ - 8 * η) * (c / d₀) ^ (1 / 2 : ℝ) +
        (((P.filter (asm_N D r d₀ c p₀ n p)).card : ℝ) +
          ((P.filter (asm_N D r d₀ c p₀ (-n) p)).card : ℝ)) := by
  have hr0 := h.r_pos
  have hsub : P.filter (fun q => d₀ ≤ dist q p ∧
        ∃ e ∈ bushOf D p, |inner ℝ (q - p) e| < 26 * r) ⊆
      P.filter (fun q => d₀ ≤ dist q p ∧ |inner ℝ (q - p₀) n| < c ∧
        ∃ e ∈ bushOf D p, |inner ℝ (q - p) e| < 64 * r) ∪
      (P.filter (asm_N D r d₀ c p₀ n p) ∪ P.filter (asm_N D r d₀ c p₀ (-n) p)) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨hqP, hqd, e, he, hqe⟩ := hq
    by_cases hlt : |inner ℝ (q - p₀) n| < c
    · apply Finset.mem_union_left
      rw [Finset.mem_filter]
      exact ⟨hqP, hqd, hlt, e, he, by linarith⟩
    · apply Finset.mem_union_right
      rw [not_lt, le_abs'] at hlt
      rcases hlt with hlt | hlt
      · apply Finset.mem_union_right
        rw [Finset.mem_filter]
        refine ⟨hqP, asm_N_iff.mpr ⟨hqd, ⟨e, he, hqe⟩, ?_⟩⟩
        rw [inner_neg_right]
        linarith
      · apply Finset.mem_union_left
        rw [Finset.mem_filter]
        exact ⟨hqP, asm_N_iff.mpr ⟨hqd, ⟨e, he, hqe⟩, hlt⟩⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (P.filter (fun q => d₀ ≤ dist q p ∧
      |inner ℝ (q - p₀) n| < c ∧ ∃ e ∈ bushOf D p, |inner ℝ (q - p) e| < 64 * r))
    (P.filter (asm_N D r d₀ c p₀ n p) ∪ P.filter (asm_N D r d₀ c p₀ (-n) p))
  have h3 := Finset.card_union_le (P.filter (asm_N D r d₀ c p₀ n p))
    (P.filter (asm_N D r d₀ c p₀ (-n) p))
  have hnear := h.near_line_degree hr hη hη1 p hp n p₀ hn hpl hd₀ hc
  have h4 : ((P.filter (fun q => d₀ ≤ dist q p ∧
        ∃ e ∈ bushOf D p, |inner ℝ (q - p) e| < 26 * r)).card : ℝ) ≤
      ((P.filter (fun q => d₀ ≤ dist q p ∧ |inner ℝ (q - p₀) n| < c ∧
        ∃ e ∈ bushOf D p, |inner ℝ (q - p) e| < 64 * r)).card : ℝ) +
        (((P.filter (asm_N D r d₀ c p₀ n p)).card : ℝ) +
          ((P.filter (asm_N D r d₀ c p₀ (-n) p)).card : ℝ)) := by
    exact_mod_cast h1.trans (h2.trans (Nat.add_le_add_left h3 _))
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.asm_absorb, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Assembly.lean:58-71, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Absorbing a constant into a power gap at small scales. -/
lemma asm_absorb {r κ C X Y : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hCC : C ≤ 10 ^ 12) (hu : 10 ^ 12 * r ^ κ ≤ 1) (hXY : Y + κ ≤ X) : C * r ^ X ≤ r ^ Y := by
  have h1 : r ^ X = r ^ (X - Y) * r ^ Y := by
    rw [← Real.rpow_add hr]; congr 1; ring
  have h2 : r ^ (X - Y) ≤ r ^ κ := Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  have h3 : 0 < r ^ Y := Real.rpow_pos_of_pos hr Y
  have h4 : 0 < r ^ (X - Y) := Real.rpow_pos_of_pos hr _
  have h5 : C * r ^ (X - Y) ≤ 1 := by
    calc C * r ^ (X - Y) ≤ 10 ^ 12 * r ^ κ := mul_le_mul hCC h2 h4.le (by norm_num)
      _ ≤ 1 := hu
  rw [h1, ← mul_assoc]
  calc C * r ^ (X - Y) * r ^ Y ≤ 1 * r ^ Y := mul_le_mul_of_nonneg_right h5 h3.le
    _ = r ^ Y := one_mul _

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.asm_num_c, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Assembly.lean:100-104, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma asm_num_c {r κ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hκ1 : κ ≤ 1 / 1000)
    (hu : 10 ^ 12 * r ^ κ ≤ 1) : 64 * r ≤ r ^ (900 * κ) := by
  have h := asm_absorb (C := 64) (X := 1) (Y := 900 * κ) hr hr1 (by norm_num) hu
    (by linarith)
  rwa [Real.rpow_one] at h

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.asm_num_near, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Assembly.lean:84-98, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma asm_num_near {r κ ε₀ η : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hκ : 0 < κ)
    (hu : 10 ^ 12 * r ^ κ ≤ 1) (hεη : ε₀ + 8 * η ≤ 8 * κ) :
    10 ^ 9 * r ^ (-1 - ε₀ - 8 * η) * (r ^ (900 * κ) / r ^ (20 * κ)) ^ (1 / 2 : ℝ) ≤
      r ^ (-1 + 100 * κ) / 2 := by
  have e1 : r ^ (-1 - ε₀ - 8 * η) * (r ^ (900 * κ) / r ^ (20 * κ)) ^ (1 / 2 : ℝ) =
      r ^ (-1 - ε₀ - 8 * η + 440 * κ) := by
    rw [← Real.rpow_sub hr, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
    congr 1
    ring
  have h2 : r ^ (-1 - ε₀ - 8 * η + 440 * κ) ≤ r ^ (-1 + 432 * κ) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  have h3 := asm_absorb (C := 2 * 10 ^ 9) (X := -1 + 432 * κ) (Y := -1 + 100 * κ) hr hr1
    (by norm_num) hu (by linarith)
  rw [mul_assoc, e1]
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.asm_across_neg, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Assembly.lean:212-213, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem asm_across_neg (n p₀ q : E2) : SP.acrossCoord (-n) p₀ q = -SP.acrossCoord n p₀ q := by
  simp only [SP.acrossCoord, inner_neg_right]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.asm_perp_neg, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Assembly.lean:205-207, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem asm_perp_neg (v : E2) : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp (-v) = -Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v := by
  ext i
  fin_cases i <;> simp [Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.asm_along_neg, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Assembly.lean:209-210, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem asm_along_neg (n p₀ q : E2) : SP.alongCoord (-n) p₀ q = -SP.alongCoord n p₀ q := by
  simp only [SP.alongCoord, asm_perp_neg, inner_neg_right]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.NearFirst, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Triples.lean:20-22, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- `p` lies between `p₁` and `p₂` (by position `x`) and is at least as close to `p₁`. -/
def NearFirst {α : Type*} (x : α → ℝ) (p₁ p p₂ : α) : Prop :=
  min (x p₁) (x p₂) ≤ x p ∧ x p ≤ max (x p₁) (x p₂) ∧ |x p - x p₁| ≤ |x p - x p₂|

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.asm_P_card_le, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Assembly.lean:244-252, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem asm_P_card_le {r ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : HalfData r ε₀ η P D) (hr8 : r ≤ 8) : (P.card : ℝ) ≤ r ^ (-η) * (8 / r) := by
  have h1 := h.P_kt 0 8 hr8
  have h2 : P.filter (fun p => dist p 0 ≤ 8) = P := by
    apply Finset.filter_true_of_mem
    intro p hp
    rw [dist_zero_right]
    linarith [h.P_norm p hp]
  rwa [h2] at h1

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.asm_close_pairs, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Assembly.lean:254-273, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem asm_close_pairs {α : Type*} {A : Finset α} (x : α → ℝ) {c M : ℝ}
    (hM : ∀ a ∈ A, ((A.filter (fun b => |x b - x a| ≤ c)).card : ℝ) ≤ M) :
    (((A ×ˢ A).filter (fun ab => |x ab.1 - x ab.2| < c)).card : ℝ) ≤ A.card * M := by
  have e : ((A ×ˢ A).filter (fun ab => |x ab.1 - x ab.2| < c)).card =
      ∑ a ∈ A, (A.filter (fun b => |x a - x b| < c)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.card_filter]
  have h1 : ∀ a ∈ A, ((A.filter (fun b => |x a - x b| < c)).card : ℝ) ≤ M := by
    intro a ha
    refine le_trans ?_ (hM a ha)
    have hsub : A.filter (fun b => |x a - x b| < c) ⊆ A.filter (fun b => |x b - x a| ≤ c) := by
      intro b hb
      rw [Finset.mem_filter] at hb ⊢
      exact ⟨hb.1, by rw [abs_sub_comm]; exact hb.2.le⟩
    exact_mod_cast Finset.card_le_card hsub
  rw [e, Nat.cast_sum]
  calc ∑ a ∈ A, ((A.filter (fun b => |x a - x b| < c)).card : ℝ) ≤ ∑ _a ∈ A, M :=
        Finset.sum_le_sum h1
    _ = A.card * M := by rw [Finset.sum_const, nsmul_eq_mul]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.asm_halfBush, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Assembly.lean:217-226, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem asm_halfBush {r ε₀ η K : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : HalfData r ε₀ η P D) {p : E2} (hp : p ∈ P) (hKη : r ^ (-η) ≤ K) :
    SP.HalfBush r K (bushOf D p) := by
  refine ⟨fun e he => (h.D_mem _ (mem_bushOf.mp he)).2,
    fun e he e' he' hne => h.D_sep p e e' (mem_bushOf.mp he) (mem_bushOf.mp he') hne, ?_⟩
  intro u hu ρ hρ
  have h1 := h.D_kt p hp u hu ρ hρ
  have h2 : 0 ≤ (ρ / r) ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (div_nonneg (h.r_pos.le.trans hρ) h.r_pos.le) _
  exact h1.trans (mul_le_mul_of_nonneg_right hKη h2)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.asm_nearFirst_abs, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Assembly.lean:239-242, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem asm_nearFirst_abs {α : Type*} {x : α → ℝ} {p₁ p p₂ : α} (h : NearFirst x p₁ p p₂) :
    |x p - x p₁| ≤ |x p₂ - x p| := by
  obtain ⟨-, -, h3⟩ := h
  rwa [abs_sub_comm (x p₂) (x p)]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.asm_nearFirst_prod, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Assembly.lean:228-237, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem asm_nearFirst_prod {α : Type*} {x : α → ℝ} {p₁ p p₂ : α} (h : NearFirst x p₁ p p₂) :
    0 ≤ (x p - x p₁) * (x p₂ - x p) := by
  obtain ⟨h1, h2, -⟩ := h
  rcases le_total (x p₁) (x p₂) with h | h
  · rw [min_eq_left h] at h1
    rw [max_eq_right h] at h2
    exact mul_nonneg (by linarith) (by linarith)
  · rw [min_eq_right h] at h1
    rw [max_eq_left h] at h2
    nlinarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.asm_config, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Assembly.lean:277-386, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The `HalfConfig` from the output of the triple selection. -/
theorem asm_config {r ε₀ η K c c' θ B : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : HalfData r ε₀ η P D)
    {s p₀ p₁ p₂ : E2} {A₁ H Q : Finset E2} {N : E2 → E2 → Prop} [∀ p q, Decidable (N p q)]
    (hs : ‖s‖ = 1) (hp₀ : ‖p₀‖ ≤ 4) (hA₁P : A₁ ⊆ P) (hp₁ : p₁ ∈ A₁) (hp₂ : p₂ ∈ A₁)
    (hQP : Q ⊆ P) (hHA : H ⊆ A₁)
    (hacross : ∀ p ∈ A₁, |SP.acrossCoord s p₀ p| ≤ 9 * r)
    (hsep : ∀ p ∈ A₁, ∀ p' ∈ A₁, p ≠ p' →
      r ≤ |SP.alongCoord s p₀ p - SP.alongCoord s p₀ p'|)
    (hfrost : ∀ x ρ : ℝ, r ≤ ρ →
      ((A₁.filter (fun p => |SP.alongCoord s p₀ p - x| ≤ ρ)).card : ℝ) ≤
        B * ρ ^ (1 / 2 : ℝ) * (A₁.card : ℝ))
    (hN : ∀ p q, N p q → (∃ e ∈ bushOf D p, |inner ℝ (q - p) e| < 26 * r) ∧
      c ≤ inner ℝ (q - p₀) s)
    (hgap : c ≤ |SP.alongCoord s p₀ p₂ - SP.alongCoord s p₀ p₁|)
    (hQN : ∀ q ∈ Q, N p₁ q ∧ N p₂ q)
    (hQcard : θ ^ 3 / 384 * (P.card : ℝ) ≤ Q.card)
    (hHcard : θ ^ 3 / 384 * (A₁.card : ℝ) ≤ H.card)
    (hH : ∀ p ∈ H, NearFirst (SP.alongCoord s p₀) p₁ p p₂ ∧
      θ ^ 3 / 384 * (Q.card : ℝ) ≤ ((Q.filter (fun q => N p q)).card : ℝ))
    (hKη : r ^ (-η) ≤ K) (hcc : c' ≤ c) (hθ : 0 < θ) (hA₁ne : A₁.Nonempty)
    (hfrostK : B ≤ K * (θ ^ 3 / 384))
    (hmany : K⁻¹ * r⁻¹ ≤ θ ^ 3 / 384 * (P.card : ℝ))
    (hdense : K⁻¹ ≤ θ ^ 3 / 384) :
    SP.HalfConfig r K c' s p₀ p₁ p₂ H Q (bushOf D) (fun p => Q.filter (fun q => N p q)) := by
  have hr := h.r_pos
  have hK : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hr _) hKη
  have hθ3 : 0 < θ ^ 3 / 384 := by positivity
  have hP : ∀ p ∈ insert p₁ (insert p₂ (H ∪ Q)), p ∈ P := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_union] at hp
    rcases hp with hp | hp | hp | hp
    · rw [hp]; exact hA₁P hp₁
    · rw [hp]; exact hA₁P hp₂
    · exact hA₁P (hHA hp)
    · exact hQP hp
  refine ⟨hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- bush
    intro p hp
    exact asm_halfBush h (hP p hp) hKη
  · -- base_on_line
    exact ⟨(hacross p₁ hp₁).trans (by linarith), (hacross p₂ hp₂).trans (by linarith)⟩
  · -- base_gap
    exact hcc.trans hgap
  · -- line_pins
    intro p hp
    obtain ⟨hnf, -⟩ := hH p hp
    exact ⟨(hacross p (hHA hp)).trans (by linarith), asm_nearFirst_prod hnf,
      asm_nearFirst_abs hnf⟩
  · -- line_sep
    intro p hp p' hp' hne
    exact hsep p (hHA hp) p' (hHA hp') hne
  · -- line_frostman
    intro x ρ hρ
    have h1 : ((H.filter (fun p => |SP.alongCoord s p₀ p - x| ≤ ρ)).card : ℝ) ≤
        ((A₁.filter (fun p => |SP.alongCoord s p₀ p - x| ≤ ρ)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hHA)
    have h2 := hfrost x ρ hρ
    have hρ0 : 0 ≤ ρ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (hr.le.trans hρ) _
    have hA0 : (0 : ℝ) ≤ A₁.card := Nat.cast_nonneg _
    calc ((H.filter (fun p => |SP.alongCoord s p₀ p - x| ≤ ρ)).card : ℝ)
        ≤ B * ρ ^ (1 / 2 : ℝ) * (A₁.card : ℝ) := h1.trans h2
      _ ≤ K * (θ ^ 3 / 384) * ρ ^ (1 / 2 : ℝ) * (A₁.card : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfrostK hρ0) hA0
      _ = K * ρ ^ (1 / 2 : ℝ) * (θ ^ 3 / 384 * (A₁.card : ℝ)) := by ring
      _ ≤ K * ρ ^ (1 / 2 : ℝ) * (H.card : ℝ) :=
          mul_le_mul_of_nonneg_left hHcard (mul_nonneg hK.le hρ0)
  · -- line_nonempty
    have hA₁pos : (0 : ℝ) < A₁.card := by exact_mod_cast Finset.card_pos.mpr hA₁ne
    have hHpos : (0 : ℝ) < H.card := lt_of_lt_of_le (mul_pos hθ3 hA₁pos) hHcard
    exact Finset.card_pos.mp (by exact_mod_cast hHpos)
  · -- line_bounded
    intro p hp
    have hpP : p ∈ P := by
      simp only [Finset.mem_insert] at hp
      rcases hp with hp | hp | hp
      · rw [hp]; exact hA₁P hp₁
      · rw [hp]; exact hA₁P hp₂
      · exact hA₁P (hHA hp)
    exact norm_le_eight_of_norm_le_four (h.P_norm p hpP) hp₀
  · -- pins_sep
    intro q hq q' hq' hne
    exact h.P_sep q (hQP hq) q' (hQP hq') hne
  · -- pins_bounded
    intro q hq
    exact norm_le_eight_of_norm_le_four (h.P_norm q (hQP hq)) hp₀
  · -- pins_far
    intro q hq
    exact hcc.trans (hN p₁ q (hQN q hq).1).2
  · -- pins_many
    exact hmany.trans hQcard
  · -- join₁
    intro q hq
    obtain ⟨⟨e, he, hlt⟩, -⟩ := hN p₁ q (hQN q hq).1
    exact ⟨e, he, by linarith⟩
  · -- join₂
    intro q hq
    obtain ⟨⟨e, he, hlt⟩, -⟩ := hN p₂ q (hQN q hq).2
    exact ⟨e, he, by linarith⟩
  · -- line_dense
    intro p hp
    refine ⟨Finset.filter_subset _ _, ?_, ?_⟩
    · have h1 := (hH p hp).2
      have hQ0 : (0 : ℝ) ≤ Q.card := Nat.cast_nonneg _
      calc K⁻¹ * (Q.card : ℝ) ≤ θ ^ 3 / 384 * Q.card := mul_le_mul_of_nonneg_right hdense hQ0
        _ ≤ _ := h1
    · intro q hq
      obtain ⟨-, hq'⟩ := Finset.mem_filter.mp hq
      obtain ⟨⟨e, he, hlt⟩, -⟩ := hN p q hq'
      exact ⟨e, he, by linarith⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.asm_num_big, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Assembly.lean:106-120, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma asm_num_big {r κ η : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hκ1 : κ ≤ 1 / 1000) (hη : η ≤ κ)
    (hu : 10 ^ 12 * r ^ κ ≤ 1) :
    4 * (r ^ (-η) * (8 / r)) ≤ r ^ (-(1 / 2) + 100 * κ) / 2 * (r ^ (-1 + 100 * κ) / 4) := by
  have e1 : r ^ (-η + -1) = r ^ (-η) * r ^ (-1 : ℝ) := Real.rpow_add hr _ _
  have e2 : r ^ (-(1 / 2) + 100 * κ + (-1 + 100 * κ)) =
      r ^ (-(1 / 2) + 100 * κ) * r ^ (-1 + 100 * κ) := Real.rpow_add hr _ _
  rw [Real.rpow_neg_one] at e1
  have h := asm_absorb (C := 256) (X := -η + -1) (Y := -(1 / 2) + 100 * κ + (-1 + 100 * κ))
    hr hr1 (by norm_num) hu (by linarith)
  rw [e1, e2] at h
  have e3 : 4 * (r ^ (-η) * (8 / r)) = 32 * (r ^ (-η) * r⁻¹) := by ring
  have e4 : r ^ (-(1 / 2) + 100 * κ) / 2 * (r ^ (-1 + 100 * κ) / 4) =
      r ^ (-(1 / 2) + 100 * κ) * r ^ (-1 + 100 * κ) / 8 := by ring
  rw [e3, e4]
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.asm_rpow_pow3, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Assembly.lean:73-77, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma asm_rpow_pow3 {r : ℝ} (hr : 0 < r) (a : ℝ) : (r ^ a) ^ 3 = r ^ (3 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
  congr 1
  push_cast
  ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.asm_rpow_cube101, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Assembly.lean:79-82, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma asm_rpow_cube101 {r κ : ℝ} (hr : 0 < r) : (r ^ (101 * κ)) ^ 3 = r ^ (303 * κ) := by
  rw [asm_rpow_pow3 hr]
  congr 1
  ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.asm_num_close, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Assembly.lean:134-146, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma asm_num_close {r κ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hκ : 0 < κ)
    (hu : 10 ^ 12 * r ^ κ ≤ 1) :
    2 * r ^ (-(100 * κ)) * (r ^ (900 * κ)) ^ (1 / 2 : ℝ) ≤ (r ^ (101 * κ) / 32) ^ 3 / 96 := by
  have e1 : r ^ (-(100 * κ)) * (r ^ (900 * κ)) ^ (1 / 2 : ℝ) = r ^ (350 * κ) := by
    rw [← Real.rpow_mul hr.le, ← Real.rpow_add hr]
    congr 1
    ring
  have h := asm_absorb (C := 6291456) (X := 350 * κ) (Y := 303 * κ) hr hr1 (by norm_num)
    hu (by linarith)
  have e4 : (r ^ (101 * κ) / 32) ^ 3 / 96 = r ^ (303 * κ) / 3145728 := by
    rw [div_pow, asm_rpow_cube101 hr]; ring
  rw [mul_assoc, e1, e4]
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.asm_num_dense, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Assembly.lean:175-183, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma asm_num_dense {r κ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hκ : 0 < κ)
    (hu : 10 ^ 12 * r ^ κ ≤ 1) :
    (r ^ (-(1000 * κ)))⁻¹ ≤ (r ^ (101 * κ) / 32) ^ 3 / 384 := by
  have h := asm_absorb (C := 12582912) (X := 1000 * κ) (Y := 303 * κ) hr hr1
    (by norm_num) hu (by linarith)
  have e4 : (r ^ (101 * κ) / 32) ^ 3 / 384 = r ^ (303 * κ) / 12582912 := by
    rw [div_pow, asm_rpow_cube101 hr]; ring
  rw [Real.rpow_neg hr.le, inv_inv, e4]
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.asm_num_frost, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Assembly.lean:148-159, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma asm_num_frost {r κ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hκ : 0 < κ)
    (hu : 10 ^ 12 * r ^ κ ≤ 1) :
    2 * r ^ (-(100 * κ)) ≤ r ^ (-(1000 * κ)) * ((r ^ (101 * κ) / 32) ^ 3 / 384) := by
  have e3 : r ^ (-(1000 * κ) + 303 * κ) = r ^ (-(1000 * κ)) * r ^ (303 * κ) :=
    Real.rpow_add hr _ _
  have h := asm_absorb (C := 25165824) (X := -(100 * κ)) (Y := -(1000 * κ) + 303 * κ) hr hr1
    (by norm_num) hu (by linarith)
  have e4 : r ^ (-(1000 * κ)) * ((r ^ (101 * κ) / 32) ^ 3 / 384) =
      r ^ (-(1000 * κ) + 303 * κ) / 12582912 := by
    rw [div_pow, asm_rpow_cube101 hr, e3]; ring
  rw [e4]
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.asm_num_many, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Assembly.lean:161-173, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma asm_num_many {r κ η : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hκ : 0 < κ) (hη : η ≤ κ)
    (hu : 10 ^ 12 * r ^ κ ≤ 1) :
    (r ^ (-(1000 * κ)))⁻¹ * r⁻¹ ≤ (r ^ (101 * κ) / 32) ^ 3 / 384 * r ^ (η - 1) := by
  have e1 : (r ^ (-(1000 * κ)))⁻¹ * r⁻¹ = r ^ (1000 * κ + -1) := by
    rw [Real.rpow_neg hr.le, inv_inv, Real.rpow_add hr, Real.rpow_neg_one]
  have e3 : r ^ (303 * κ + (η - 1)) = r ^ (303 * κ) * r ^ (η - 1) := Real.rpow_add hr _ _
  have e4 : (r ^ (101 * κ) / 32) ^ 3 / 384 * r ^ (η - 1) =
      r ^ (303 * κ + (η - 1)) / 12582912 := by
    rw [div_pow, asm_rpow_cube101 hr, e3]; ring
  have h := asm_absorb (C := 12582912) (X := 1000 * κ + -1) (Y := 303 * κ + (η - 1)) hr hr1
    (by norm_num) hu (by linarith)
  rw [e1, e4]
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.asm_num_theta, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Assembly.lean:122-132, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma asm_num_theta {r κ η : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hη : η ≤ κ) :
    r ^ (101 * κ) / 32 * (r ^ (-η) * (8 / r)) ≤ r ^ (-1 + 100 * κ) / 4 := by
  have e1 : r ^ (101 * κ + -η + -1) = r ^ (101 * κ) * r ^ (-η) * r ^ (-1 : ℝ) := by
    rw [Real.rpow_add hr, Real.rpow_add hr]
  have h2 : r ^ (101 * κ + -η + -1) ≤ r ^ (-1 + 100 * κ) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  rw [Real.rpow_neg_one] at e1
  have e3 : r ^ (101 * κ) / 32 * (r ^ (-η) * (8 / r)) = r ^ (101 * κ + -η + -1) / 4 := by
    rw [e1]; ring
  rw [e3]
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.triple_sel_decNearFirst, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Triples.lean:24-28, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Decidability of `NearFirst` (classical), used locally in this file. -/
noncomputable abbrev triple_sel_decNearFirst {α : Type*} (x : α → ℝ) (p₁ p p₂ : α) :
    Decidable (NearFirst x p₁ p p₂) :=
  Classical.dec _

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.triple_sel_ite_six, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Triples.lean:65-80, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem triple_sel_ite_six (s₁ s₂ s₃ s₄ s₅ s₆ : Prop) [Decidable s₁] [Decidable s₂]
    [Decidable s₃] [Decidable s₄] [Decidable s₅] [Decidable s₆]
    (h : s₁ ∨ s₂ ∨ s₃ ∨ s₄ ∨ s₅ ∨ s₆) :
    (1 : ℝ) ≤ (if s₁ then 1 else 0) + (if s₂ then 1 else 0) + (if s₃ then 1 else 0) +
      (if s₄ then 1 else 0) + (if s₅ then 1 else 0) + (if s₆ then 1 else 0) := by
  have h0 : ∀ (s : Prop) [Decidable s], (0 : ℝ) ≤ if s then 1 else 0 := by
    intro s _; split_ifs <;> norm_num
  have e1 := h0 s₁; have e2 := h0 s₂; have e3 := h0 s₃
  have e4 := h0 s₄; have e5 := h0 s₅; have e6 := h0 s₆
  rcases h with h | h | h | h | h | h
  · rw [ite_eq_left h]; linarith
  · rw [ite_eq_left h]; linarith
  · rw [ite_eq_left h]; linarith
  · rw [ite_eq_left h]; linarith
  · rw [ite_eq_left h]; linarith
  · rw [ite_eq_left h]; linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.triple_sel_key, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Triples.lean:188-284, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Averaging over the pairs `(a, b)`: some `c`-far pair has many common neighbours and a large
weight. -/
theorem triple_sel_key {α β : Type*} (A : Finset α) (Q₀ : Finset β) (x : α → ℝ)
    (N : α → β → Prop) [∀ p q, Decidable (N p q)] {θ c : ℝ} (hθ : 0 < θ)
    (hm : 0 < (A.card : ℝ)) (hn : 0 < (Q₀.card : ℝ))
    (hT : (A.card : ℝ) ^ 3 * θ ^ 3 * Q₀.card ≤ 6 * ∑ a ∈ A, ∑ b ∈ A,
      ∑ p ∈ A.filter (fun p => NearFirst x a p b),
        (((Q₀.filter (fun q => N a q ∧ N b q)).filter (fun q => N p q)).card : ℝ))
    (hclose : (((A ×ˢ A).filter (fun ab => |x ab.1 - x ab.2| < c)).card : ℝ) ≤
        θ ^ 3 / 96 * (A.card : ℝ) ^ 2) :
    ∃ a ∈ A, ∃ b ∈ A, c ≤ |x b - x a| ∧
      θ ^ 3 / 384 * (Q₀.card : ℝ) ≤ ((Q₀.filter (fun q => N a q ∧ N b q)).card : ℝ) ∧
      θ ^ 3 / 192 * (A.card : ℝ) * ((Q₀.filter (fun q => N a q ∧ N b q)).card : ℝ) ≤
        ∑ p ∈ A.filter (fun p => NearFirst x a p b),
          (((Q₀.filter (fun q => N a q ∧ N b q)).filter (fun q => N p q)).card : ℝ) := by
  by_contra hcon
  push Not at hcon
  have hθ3 : 0 < θ ^ 3 := by positivity
  have hpt : ∀ a ∈ A, ∀ b ∈ A,
      ∑ p ∈ A.filter (fun p => NearFirst x a p b),
          (((Q₀.filter (fun q => N a q ∧ N b q)).filter (fun q => N p q)).card : ℝ) ≤
        (A.card : ℝ) * Q₀.card * (if |x a - x b| < c then 1 else 0) +
          (A.card : ℝ) * (θ ^ 3 / 384 * Q₀.card) +
          θ ^ 3 / 192 * (A.card : ℝ) * ((Q₀.filter (fun q => N a q ∧ N b q)).card : ℝ) := by
    intro a ha b hb
    have hQn : ((Q₀.filter (fun q => N a q ∧ N b q)).card : ℝ) ≤ Q₀.card := by
      exact_mod_cast Finset.card_filter_le _ _
    have hQ0 : (0 : ℝ) ≤ ((Q₀.filter (fun q => N a q ∧ N b q)).card : ℝ) := Nat.cast_nonneg _
    have hΦle : ∑ p ∈ A.filter (fun p => NearFirst x a p b),
        (((Q₀.filter (fun q => N a q ∧ N b q)).filter (fun q => N p q)).card : ℝ) ≤
        (A.card : ℝ) * ((Q₀.filter (fun q => N a q ∧ N b q)).card : ℝ) := by
      calc _ ≤ ∑ p ∈ A.filter (fun p => NearFirst x a p b),
            ((Q₀.filter (fun q => N a q ∧ N b q)).card : ℝ) :=
            Finset.sum_le_sum (fun p _ => by exact_mod_cast Finset.card_filter_le _ _)
        _ = ((A.filter (fun p => NearFirst x a p b)).card : ℝ) *
            ((Q₀.filter (fun q => N a q ∧ N b q)).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ hQ0
            exact_mod_cast Finset.card_filter_le _ _
    have hA1 : (0 : ℝ) ≤ (A.card : ℝ) * (θ ^ 3 / 384 * Q₀.card) := by positivity
    have hA2 : (0 : ℝ) ≤ θ ^ 3 / 192 * (A.card : ℝ) *
        ((Q₀.filter (fun q => N a q ∧ N b q)).card : ℝ) := by positivity
    by_cases hcl : |x a - x b| < c
    · rw [ite_eq_left hcl]
      have : (A.card : ℝ) * ((Q₀.filter (fun q => N a q ∧ N b q)).card : ℝ) ≤
          (A.card : ℝ) * Q₀.card := mul_le_mul_of_nonneg_left hQn hm.le
      linarith
    · rw [ite_eq_right hcl]
      have hfar : c ≤ |x b - x a| := by rw [abs_sub_comm]; exact not_lt.mp hcl
      by_cases hbig : θ ^ 3 / 384 * (Q₀.card : ℝ) ≤
          ((Q₀.filter (fun q => N a q ∧ N b q)).card : ℝ)
      · have := hcon a ha b hb hfar hbig
        linarith
      · have : (A.card : ℝ) * ((Q₀.filter (fun q => N a q ∧ N b q)).card : ℝ) ≤
            (A.card : ℝ) * (θ ^ 3 / 384 * Q₀.card) :=
          mul_le_mul_of_nonneg_left (not_le.mp hbig).le hm.le
        linarith
  have hsum := Finset.sum_le_sum (fun a ha => Finset.sum_le_sum (fun b hb => hpt a ha b hb))
  have e1 : ∑ a ∈ A, ∑ b ∈ A, ((A.card : ℝ) * Q₀.card * (if |x a - x b| < c then 1 else 0)) =
      (A.card : ℝ) * Q₀.card *
        (((A ×ˢ A).filter (fun ab => |x ab.1 - x ab.2| < c)).card : ℝ) := by
    rw [Finset.natCast_card_filter, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
  have e2 : ∑ a ∈ A, ∑ b ∈ A, ((A.card : ℝ) * (θ ^ 3 / 384 * Q₀.card)) =
      (A.card : ℝ) * ((A.card : ℝ) * ((A.card : ℝ) * (θ ^ 3 / 384 * Q₀.card))) := by
    simp only [Finset.sum_const, nsmul_eq_mul]
  have e3 : ∑ a ∈ A, ∑ b ∈ A,
      (θ ^ 3 / 192 * (A.card : ℝ) * ((Q₀.filter (fun q => N a q ∧ N b q)).card : ℝ)) =
      θ ^ 3 / 192 * (A.card : ℝ) *
        ∑ a ∈ A, ∑ b ∈ A, ((Q₀.filter (fun q => N a q ∧ N b q)).card : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
  have hsplit : ∑ a ∈ A, ∑ b ∈ A,
      ((A.card : ℝ) * Q₀.card * (if |x a - x b| < c then 1 else 0) +
        (A.card : ℝ) * (θ ^ 3 / 384 * Q₀.card) +
        θ ^ 3 / 192 * (A.card : ℝ) * ((Q₀.filter (fun q => N a q ∧ N b q)).card : ℝ)) =
      ∑ a ∈ A, ∑ b ∈ A, ((A.card : ℝ) * Q₀.card * (if |x a - x b| < c then 1 else 0)) +
        ∑ a ∈ A, ∑ b ∈ A, ((A.card : ℝ) * (θ ^ 3 / 384 * Q₀.card)) +
        ∑ a ∈ A, ∑ b ∈ A,
          (θ ^ 3 / 192 * (A.card : ℝ) * ((Q₀.filter (fun q => N a q ∧ N b q)).card : ℝ)) := by
    simp only [Finset.sum_add_distrib]
  have hQsum : ∑ a ∈ A, ∑ b ∈ A, ((Q₀.filter (fun q => N a q ∧ N b q)).card : ℝ) ≤
      (A.card : ℝ) * ((A.card : ℝ) * Q₀.card) := by
    calc _ ≤ ∑ a ∈ A, ∑ b ∈ A, (Q₀.card : ℝ) :=
          Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => by
            exact_mod_cast Finset.card_filter_le _ _))
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  have hc1 := mul_le_mul_of_nonneg_left hclose
    (by positivity : (0 : ℝ) ≤ (A.card : ℝ) * Q₀.card)
  have hc3 := mul_le_mul_of_nonneg_left hQsum
    (by positivity : (0 : ℝ) ≤ θ ^ 3 / 192 * (A.card : ℝ))
  have hK : 0 < (A.card : ℝ) ^ 3 * θ ^ 3 * Q₀.card := by positivity
  rw [hsplit, e1, e2, e3] at hsum
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.triple_sel_sum_perm6, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Triples.lean:84-108, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem triple_sel_sum_perm6 {α : Type*} (A : Finset α) (f : α → α → α → ℝ) :
    ∑ a ∈ A, ∑ p ∈ A, ∑ b ∈ A,
        (f a p b + f b p a + f p a b + f b a p + f a b p + f p b a) =
      6 * ∑ a ∈ A, ∑ p ∈ A, ∑ b ∈ A, f a p b := by
  have e2 : ∑ a ∈ A, ∑ p ∈ A, ∑ b ∈ A, f b p a = ∑ a ∈ A, ∑ p ∈ A, ∑ b ∈ A, f a p b := by
    calc ∑ a ∈ A, ∑ p ∈ A, ∑ b ∈ A, f b p a = ∑ a ∈ A, ∑ b ∈ A, ∑ p ∈ A, f b p a :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ b ∈ A, ∑ a ∈ A, ∑ p ∈ A, f b p a := Finset.sum_comm
      _ = ∑ b ∈ A, ∑ p ∈ A, ∑ a ∈ A, f b p a :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  have e3 : ∑ a ∈ A, ∑ p ∈ A, ∑ b ∈ A, f p a b = ∑ a ∈ A, ∑ p ∈ A, ∑ b ∈ A, f a p b :=
    Finset.sum_comm
  have e4 : ∑ a ∈ A, ∑ p ∈ A, ∑ b ∈ A, f b a p = ∑ a ∈ A, ∑ p ∈ A, ∑ b ∈ A, f a p b := by
    calc ∑ a ∈ A, ∑ p ∈ A, ∑ b ∈ A, f b a p = ∑ a ∈ A, ∑ b ∈ A, ∑ p ∈ A, f b a p :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ b ∈ A, ∑ a ∈ A, ∑ p ∈ A, f b a p := Finset.sum_comm
  have e5 : ∑ a ∈ A, ∑ p ∈ A, ∑ b ∈ A, f a b p = ∑ a ∈ A, ∑ p ∈ A, ∑ b ∈ A, f a p b :=
    Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  have e6 : ∑ a ∈ A, ∑ p ∈ A, ∑ b ∈ A, f p b a = ∑ a ∈ A, ∑ p ∈ A, ∑ b ∈ A, f a p b := by
    calc ∑ a ∈ A, ∑ p ∈ A, ∑ b ∈ A, f p b a = ∑ p ∈ A, ∑ a ∈ A, ∑ b ∈ A, f p b a :=
          Finset.sum_comm
      _ = ∑ p ∈ A, ∑ b ∈ A, ∑ a ∈ A, f p b a :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  simp only [Finset.sum_add_distrib, e2, e3, e4, e5, e6]
  ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.triple_sel_weighted_count, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Triples.lean:110-128, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Weighted count of patterns: `(∑ w) ^ 3 ≤ 6 ∑ w a w p w b g a p b` when, for every triple,
one of its six orderings has `g ≥ 1`. -/
theorem triple_sel_weighted_count {α : Type*} (A : Finset α) (w : α → ℝ)
    (hw : ∀ a ∈ A, 0 ≤ w a) (g : α → α → α → ℝ)
    (hg : ∀ a p b, 1 ≤ g a p b + g b p a + g p a b + g b a p + g a b p + g p b a) :
    (∑ a ∈ A, w a) ^ 3 ≤ 6 * ∑ a ∈ A, ∑ p ∈ A, ∑ b ∈ A, w a * w p * w b * g a p b := by
  have hcube : ∑ a ∈ A, ∑ p ∈ A, ∑ b ∈ A, w a * w p * w b = (∑ a ∈ A, w a) ^ 3 := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have hperm := triple_sel_sum_perm6 A (fun a p b => w a * w p * w b * g a p b)
  rw [← hcube, ← hperm]
  apply Finset.sum_le_sum; intro a ha
  apply Finset.sum_le_sum; intro p hp
  apply Finset.sum_le_sum; intro b hb
  have h0 : 0 ≤ w a * w p * w b := mul_nonneg (mul_nonneg (hw a ha) (hw p hp)) (hw b hb)
  have h1 := mul_le_mul_of_nonneg_left (hg a p b) h0
  calc w a * w p * w b = w a * w p * w b * 1 := by ring
    _ ≤ w a * w p * w b * (g a p b + g b p a + g p a b + g b a p + g a b p + g p b a) := h1
    _ = _ := by ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.triple_sel_lower, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Triples.lean:130-170, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Lower bound for the total weighted number of patterns, by Jensen's inequality. -/
theorem triple_sel_lower {α β : Type*} (A : Finset α) (Q₀ : Finset β)
    (w : β → α → ℝ) (g : α → α → α → ℝ) (hw : ∀ q a, 0 ≤ w q a)
    (hg : ∀ a p b, 1 ≤ g a p b + g b p a + g p a b + g b a p + g a b p + g p b a)
    {τ : ℝ} (hτ : 0 ≤ τ) (hdeg : ∀ a ∈ A, τ ≤ ∑ q ∈ Q₀, w q a) :
    ((A.card : ℝ) * τ) ^ 3 ≤ 6 * (Q₀.card : ℝ) ^ 2 *
      ∑ a ∈ A, ∑ b ∈ A, ∑ p ∈ A, ∑ q ∈ Q₀, w q a * w q p * w q b * g a p b := by
  have h1 : ∀ q ∈ Q₀, (∑ a ∈ A, w q a) ^ 3 ≤
      6 * ∑ a ∈ A, ∑ p ∈ A, ∑ b ∈ A, w q a * w q p * w q b * g a p b :=
    fun q _ => triple_sel_weighted_count A (w q) (fun a _ => hw q a) g hg
  have h2 : ∑ q ∈ Q₀, (∑ a ∈ A, w q a) ^ 3 ≤
      6 * ∑ q ∈ Q₀, ∑ a ∈ A, ∑ p ∈ A, ∑ b ∈ A, w q a * w q p * w q b * g a p b := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum h1
  have h3 : (∑ q ∈ Q₀, ∑ a ∈ A, w q a) ^ 3 ≤
      (Q₀.card : ℝ) ^ 2 * ∑ q ∈ Q₀, (∑ a ∈ A, w q a) ^ 3 :=
    pow_sum_le_card_mul_sum_pow (fun q _ => Finset.sum_nonneg (fun a _ => hw q a)) 2
  have h4 : (A.card : ℝ) * τ ≤ ∑ q ∈ Q₀, ∑ a ∈ A, w q a := by
    rw [Finset.sum_comm]
    calc (A.card : ℝ) * τ = A.card • τ := (nsmul_eq_mul _ _).symm
      _ ≤ ∑ a ∈ A, ∑ q ∈ Q₀, w q a :=
        Finset.card_nsmul_le_sum A (fun a => ∑ q ∈ Q₀, w q a) τ hdeg
  have h5 : ((A.card : ℝ) * τ) ^ 3 ≤ (∑ q ∈ Q₀, ∑ a ∈ A, w q a) ^ 3 :=
    pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hτ) h4 3
  have h6 : ∑ q ∈ Q₀, ∑ a ∈ A, ∑ p ∈ A, ∑ b ∈ A, w q a * w q p * w q b * g a p b =
      ∑ a ∈ A, ∑ b ∈ A, ∑ p ∈ A, ∑ q ∈ Q₀, w q a * w q p * w q b * g a p b := by
    calc ∑ q ∈ Q₀, ∑ a ∈ A, ∑ p ∈ A, ∑ b ∈ A, w q a * w q p * w q b * g a p b
        = ∑ a ∈ A, ∑ q ∈ Q₀, ∑ p ∈ A, ∑ b ∈ A, w q a * w q p * w q b * g a p b :=
          Finset.sum_comm
      _ = ∑ a ∈ A, ∑ p ∈ A, ∑ q ∈ Q₀, ∑ b ∈ A, w q a * w q p * w q b * g a p b :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ a ∈ A, ∑ p ∈ A, ∑ b ∈ A, ∑ q ∈ Q₀, w q a * w q p * w q b * g a p b :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
      _ = ∑ a ∈ A, ∑ b ∈ A, ∑ p ∈ A, ∑ q ∈ Q₀, w q a * w q p * w q b * g a p b :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [← h6]
  have hn2 : (0 : ℝ) ≤ (Q₀.card : ℝ) ^ 2 := by positivity
  calc ((A.card : ℝ) * τ) ^ 3 ≤ (∑ q ∈ Q₀, ∑ a ∈ A, w q a) ^ 3 := h5
    _ ≤ (Q₀.card : ℝ) ^ 2 * ∑ q ∈ Q₀, (∑ a ∈ A, w q a) ^ 3 := h3
    _ ≤ (Q₀.card : ℝ) ^ 2 * (6 * ∑ q ∈ Q₀, ∑ a ∈ A, ∑ p ∈ A, ∑ b ∈ A,
          w q a * w q p * w q b * g a p b) := mul_le_mul_of_nonneg_left h2 hn2
    _ = _ := by ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.triple_sel_phi_eq, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Triples.lean:172-186, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The pair weight `Φ(a, b)` written as a sum of indicator products. -/
theorem triple_sel_phi_eq {α β : Type*} (A : Finset α) (Q₀ : Finset β) (x : α → ℝ)
    (N : α → β → Prop) [∀ p q, Decidable (N p q)] (a b : α) :
    ∑ p ∈ A.filter (fun p => NearFirst x a p b),
        (((Q₀.filter (fun q => N a q ∧ N b q)).filter (fun q => N p q)).card : ℝ) =
      ∑ p ∈ A, ∑ q ∈ Q₀, (if N a q then (1 : ℝ) else 0) * (if N p q then 1 else 0) *
        (if N b q then 1 else 0) * (if NearFirst x a p b then 1 else 0) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.filter_filter, Finset.natCast_card_filter]
  by_cases hNF : NearFirst x a p b
  · simp only [hNF, ite_true, mul_one]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    by_cases h1 : N a q <;> by_cases h2 : N b q <;> by_cases h3 : N p q <;> simp [h1, h2, h3]
  · simp [hNF]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.triple_sel_median, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Triples.lean:34-40, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Of three reals, one lies between the other two. -/
theorem triple_sel_median (u v w : ℝ) :
    (min v w ≤ u ∧ u ≤ max v w) ∨ (min u w ≤ v ∧ v ≤ max u w) ∨
      (min u v ≤ w ∧ w ≤ max u v) := by
  simp only [min_le_iff, le_max_iff]
  rcases le_total u v with h1 | h1 <;> rcases le_total v w with h2 | h2 <;>
    rcases le_total u w with h3 | h3 <;> tauto

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half

end WZAdaptation
