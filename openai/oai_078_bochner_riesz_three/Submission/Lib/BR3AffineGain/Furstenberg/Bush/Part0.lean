-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part0.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Base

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
-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.KatzTaoFurstenbergAt, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/FromKatzTao.lean:16-31, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

def KatzTaoFurstenbergAt (r σ ε₀ η : ℝ) : Prop :=
  ∀ (P : Set Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (D : Set (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane)), P.Finite → P.Nonempty → D.Finite →
    (∀ p ∈ P, ‖p‖ ≤ 4) →
    (∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → r ≤ dist p p') →
    r ^ (η - 1) ≤ (P.ncard : ℝ) →
    (∀ (x : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (ρ : ℝ), r ≤ ρ →
      ((P ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ r ^ (-η) * (ρ / r)) →
    (∀ q ∈ D, q.1 ∈ P ∧ ‖q.2‖ = 1) →
    (∀ p ∈ P, r ^ (η - σ) ≤ ({e | (p, e) ∈ D}.ncard : ℝ)) →
    (∀ p e e', (p, e) ∈ D → (p, e') ∈ D → e ≠ e' → r ≤ dist e e') →
    (∀ p ∈ P, ∀ u : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane, ‖u‖ = 1 → ∀ ρ : ℝ, r ≤ ρ →
      ({e | (p, e) ∈ D ∧ dist e u ≤ ρ}.ncard : ℝ) ≤ r ^ (-η) * (ρ / r) ^ σ) →
    ∃ J ⊆ D, (∀ q ∈ J, ∀ q' ∈ J, q ≠ q' →
      (r ≤ dist q.2 q'.2 ∧ r ≤ dist q.2 (-q'.2)) ∨
        r ≤ |inner ℝ (q.1 - q'.1) q.2|) ∧
      r ^ (-(2 * σ) - ε₀) ≤ (J.ncard : ℝ)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.FixedKatzTaoAt, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/FromHalf.lean:13-16, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The fixed-exponent estimate at one exponent. -/
def FixedKatzTaoAt (s : ℝ) : Prop :=
  ∃ ε₀ η r₀ : ℝ, 0 < ε₀ ∧ 0 < η ∧ 0 < r₀ ∧
    ∀ r : ℝ, 0 < r → r ≤ r₀ → KatzTaoFurstenbergAt r s ε₀ η

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.FixedKatzTaoCore, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/FromKatzTao.lean:33-37, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Fixed-exponent analytic input in the usual absolute point-count convention. -/
def FixedKatzTaoCore : Prop :=
  ∀ s : ℝ, 1 / 2 ≤ s → s < 1 → ∃ ε₀ η r₀ : ℝ,
    0 < ε₀ ∧ 0 < η ∧ 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ → KatzTaoFurstenbergAt r s ε₀ η

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.fixed_katz_tao_of_half_and_open, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/FromHalf.lean:18-23, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem fixed_katz_tao_of_half_and_open (hhalf : FixedKatzTaoAt (1 / 2))
    (hopen : ∀ s : ℝ, 1 / 2 < s → s < 1 → FixedKatzTaoAt s) : FixedKatzTaoCore := by
  intro s hs hs1
  rcases eq_or_lt_of_le hs with h | h
  · rw [← h]; exact hhalf
  · exact hopen s h hs1

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.SeparatedFurstenbergAt, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/SeparatedFurstenberg.lean:19-34, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0444 (o141, commit 89688bb).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The frozen Furstenberg bush estimate at one scale, with the additional
assumption that its points are separated. -/
def SeparatedFurstenbergAt (r σ ε₀ η : ℝ) : Prop :=
  ∀ (P : Set FPlane) (D : Set (FPlane × FPlane)), P.Finite → P.Nonempty → D.Finite →
    (∀ p ∈ P, ‖p‖ ≤ 4) →
    (∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → r ≤ dist p p') →
    (∀ (x : FPlane) (ρ : ℝ), r ≤ ρ →
      ((P ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ r ^ (-η) * ρ * P.ncard) →
    (∀ q ∈ D, q.1 ∈ P ∧ ‖q.2‖ = 1) →
    (∀ p ∈ P, r ^ (η - σ) ≤ ({e | (p, e) ∈ D}.ncard : ℝ)) →
    (∀ p e e', (p, e) ∈ D → (p, e') ∈ D → e ≠ e' → r ≤ dist e e') →
    (∀ p ∈ P, ∀ u : FPlane, ‖u‖ = 1 → ∀ ρ : ℝ, r ≤ ρ →
      ({e | (p, e) ∈ D ∧ dist e u ≤ ρ}.ncard : ℝ) ≤ r ^ (-η) * (ρ / r) ^ σ) →
    ∃ J ⊆ D, (∀ q ∈ J, ∀ q' ∈ J, q ≠ q' → (r ≤ dist q.2 q'.2 ∧ r ≤ dist q.2 (-q'.2)) ∨
        r ≤ |inner ℝ (q.1 - q'.1) q.2|) ∧
      r ^ (-(2 * σ) - ε₀) ≤ (J.ncard : ℝ)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.FixedHighRangeSeparatedCore, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/FromFixedExponents.lean:15-19, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The fixed-exponent form of the remaining analytic input. -/
def FixedHighRangeSeparatedCore : Prop :=
  ∀ s : ℝ, 1 / 2 ≤ s → s < 1 → ∃ ε₀ η r₀ : ℝ,
    0 < ε₀ ∧ 0 < η ∧ 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ → SeparatedFurstenbergAt r s ε₀ η

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.ncard_biUnion_finset_le, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/Counting.lean:15-23, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma ncard_biUnion_finset_le {ι α : Type*} (F : Finset ι) (S : ι → Set α) :
    ((⋃ i ∈ F, S i).ncard : ℝ) ≤ ∑ i ∈ F, ((S i).ncard : ℝ) := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F haF ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert haF]
    have h1 : (((S a) ∪ ⋃ i ∈ F, S i).ncard : ℝ) ≤ ((S a).ncard : ℝ) + ((⋃ i ∈ F, S i).ncard : ℝ) := by
      exact_mod_cast Set.ncard_union_le _ _
    linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.closed_ball_count_from_open_ball_count, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/FrostmanExtraction.lean:20-43, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0444 (o141, commit 89688bb).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma closed_ball_count_from_open_ball_count {E : Type*} [PseudoMetricSpace E]
    (V : Finset E) {r δ : ℝ} (hr : 0 < r) (hrδ : r ≤ δ) (hδr : δ < 2 * r)
    (hcount : ∀ (x : E) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
      ((V.filter (fun a => a ∈ Metric.ball x ρ)).card : ℝ) ≤ 18 * (ρ / δ)) :
    ∀ (x : E) (ρ : ℝ), r ≤ ρ → ρ ≤ 1 / 2 →
      (((V : Set E) ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ 36 * ρ / r := by
  classical
  intro x ρ hρ hρhalf
  have hρpos := hr.trans_le hρ
  have hQsub : (V : Set E) ∩ Metric.closedBall x ρ ⊆
      ↑(V.filter (fun a => a ∈ Metric.ball x (2 * ρ))) := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨ha.1,
      Metric.mem_ball.mpr ((Metric.mem_closedBall.mp ha.2).trans_lt (by linarith only [hρpos]))⟩
  have hc := Set.ncard_le_ncard hQsub (Finset.finite_toSet _)
  have hb := hcount x (2 * ρ) (by linarith only [hδr, hρ]) (by linarith only [hρhalf])
  have hbound : ((V.filter (fun a => a ∈ Metric.ball x (2 * ρ))).card : ℝ) ≤
      36 * ρ / r := by
    calc _ ≤ 18 * (2 * ρ / δ) := hb
      _ ≤ 18 * (2 * ρ / r) := by gcongr
      _ = 36 * ρ / r := by ring
  exact (show (((V : Set E) ∩ Metric.closedBall x ρ).ncard : ℝ) ≤
    ((V.filter (fun a => a ∈ Metric.ball x (2 * ρ))).card : ℝ) by
      exact_mod_cast hc).trans hbound

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_normalized_projection_coarse_fine.dyadicLabel, obligation o052, Submission/Obl/wz_normalized_projection_coarse_fine/DyadicCells.lean:9-11, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The half-open dyadic cell containing a point, recorded by integer coordinates. -/
def dyadicLabel {d : ℕ} (k : ℕ) (p : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ :=
  fun i => ⌊(2 : ℝ) ^ k * p i⌋

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_normalized_projection_coarse_fine.abs_coordinate_sub_lt_of_dyadicLabel_eq, obligation o052, Submission/Obl/wz_normalized_projection_coarse_fine/DyadicCells.lean:34-42, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma abs_coordinate_sub_lt_of_dyadicLabel_eq {d : ℕ} {k : ℕ}
    {p q : EuclideanSpace ℝ (Fin d)} (hpq : dyadicLabel k p = dyadicLabel k q)
    (i : Fin d) : |p i - q i| < ((2 : ℝ) ^ k)⁻¹ := by
  have h := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun hpq i)
  change |(2 : ℝ) ^ k * p i - (2 : ℝ) ^ k * q i| < 1 at h
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ k)] at h
  rw [← one_div]
  apply (lt_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ k)).mpr
  simpa only [mul_comm] using h

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_normalized_projection_coarse_fine.dist_le_of_dyadicLabel_eq, obligation o052, Submission/Obl/wz_normalized_projection_coarse_fine/DyadicCells.lean:44-63, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A dyadic cell has diameter at most `sqrt(d)` times its side length. -/
lemma dist_le_of_dyadicLabel_eq {d : ℕ} {k : ℕ} {p q : EuclideanSpace ℝ (Fin d)}
    (hpq : dyadicLabel k p = dyadicLabel k q) :
    dist p q ≤ Real.sqrt d * ((2 : ℝ) ^ k)⁻¹ := by
  have hsq : ‖p - q‖ ^ 2 ≤ (d : ℝ) * (((2 : ℝ) ^ k)⁻¹) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin d, (((2 : ℝ) ^ k)⁻¹) ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hb := (abs_coordinate_sub_lt_of_dyadicLabel_eq hpq i).le
        have hs := mul_self_le_mul_self (abs_nonneg _) hb
        simpa only [PiLp.sub_apply, ← sq, sq_abs] using hs
      _ = _ := by simp
  rw [dist_eq_norm]
  have hroot := Real.sq_sqrt (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have hprod : (Real.sqrt d * ((2 : ℝ) ^ k)⁻¹) ^ 2 =
      (d : ℝ) * (((2 : ℝ) ^ k)⁻¹) ^ 2 := by rw [mul_pow, hroot]
  have hpos : 0 ≤ Real.sqrt d * ((2 : ℝ) ^ k)⁻¹ := by positivity
  nlinarith [norm_nonneg (p - q)]

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_normalized_projection_coarse_fine.floor_mem_three_cells, obligation o052, Submission/Obl/wz_normalized_projection_coarse_fine/DyadicCells.lean:71-76, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma floor_mem_three_cells {a b : ℝ} (hab : |a - b| ≤ 1) :
    ⌊a⌋ ∈ Finset.Icc (⌊b⌋ - 1) (⌊b⌋ + 1) := by
  obtain ⟨hab₁, hab₂⟩ := abs_le.mp hab
  have h₁ := Int.floor_mono (show b - 1 ≤ a by linarith)
  have h₂ := Int.floor_mono (show a ≤ b + 1 by linarith)
  exact Finset.mem_Icc.mpr ⟨by simpa using h₁, by simpa using h₂⟩

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_normalized_projection_coarse_fine.dyadicLabel_mem_nearby, obligation o052, Submission/Obl/wz_normalized_projection_coarse_fine/DyadicCells.lean:78-92, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A ball no larger than a grid cell meets at most three cells per coordinate. -/
lemma dyadicLabel_mem_nearby {d k : ℕ} {p q : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hpq : dist p q < r) (hr : r ≤ ((2 : ℝ) ^ k)⁻¹) :
    dyadicLabel k p ∈ Fintype.piFinset (fun i =>
      Finset.Icc (dyadicLabel k q i - 1) (dyadicLabel k q i + 1)) := by
  apply Fintype.mem_piFinset.mpr
  intro i
  apply floor_mem_three_cells
  have hc : |p i - q i| ≤ ((2 : ℝ) ^ k)⁻¹ := by
    have hh := PiLp.dist_apply_le p q i
    rw [Real.dist_eq] at hh
    exact hh.trans (hpq.le.trans hr)
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ k)]
  have hm := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (2 : ℝ) ^ k)
  simpa using hm

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_normalized_projection_coarse_fine.nearby_dyadicLabels_card, obligation o052, Submission/Obl/wz_normalized_projection_coarse_fine/DyadicCells.lean:94-101, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma nearby_dyadicLabels_card {d k : ℕ} (q : EuclideanSpace ℝ (Fin d)) :
    (Fintype.piFinset (fun i =>
      Finset.Icc (dyadicLabel k q i - 1) (dyadicLabel k q i + 1))).card = 3 ^ d := by
  have hc (i : Fin d) :
      (Finset.Icc (dyadicLabel k q i - 1) (dyadicLabel k q i + 1)).card = 3 := by
    rw [Int.card_Icc]
    omega
  simp [Fintype.card_piFinset, hc]

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_normalized_projection_coarse_fine.ball_count_le_of_dyadic_cells, obligation o052, Submission/Obl/wz_normalized_projection_coarse_fine/DyadicCells.lean:103-127, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Uniform dyadic cell quotas imply the corresponding metric-ball count. -/
theorem ball_count_le_of_dyadic_cells {α : Type*} [DecidableEq α] {d k : ℕ}
    (U : Finset α) (q : α → EuclideanSpace ℝ (Fin d)) {M r : ℝ}
    (hcell : ∀ l : Fin d → ℤ,
      ((U.filter (fun a => dyadicLabel k (q a) = l)).card : ℝ) ≤ M)
    (q₀ : EuclideanSpace ℝ (Fin d)) (hr : r ≤ ((2 : ℝ) ^ k)⁻¹) :
    ((U.filter (fun a => q a ∈ Metric.ball q₀ r)).card : ℝ) ≤ (3 : ℝ) ^ d * M := by
  classical
  let L := Fintype.piFinset (fun i =>
    Finset.Icc (dyadicLabel k q₀ i - 1) (dyadicLabel k q₀ i + 1))
  have hsub : U.filter (fun a => q a ∈ Metric.ball q₀ r) ⊆
      L.biUnion (fun l => U.filter (fun a => dyadicLabel k (q a) = l)) := by
    intro a ha
    obtain ⟨haU, haq⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_biUnion.mpr ⟨dyadicLabel k (q a), dyadicLabel_mem_nearby haq hr,
      Finset.mem_filter.mpr ⟨haU, rfl⟩⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc
    _ ≤ ∑ l ∈ L, ((U.filter (fun a => dyadicLabel k (q a) = l)).card : ℝ) := by
      exact_mod_cast hcard
    _ ≤ ∑ _l ∈ L, M := Finset.sum_le_sum fun l _ => hcell l
    _ = (3 : ℝ) ^ d * M := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [nearby_dyadicLabels_card]
      simp

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_normalized_projection_coarse_fine.dyadic_extraction_ball_count, obligation o052, Submission/Obl/wz_normalized_projection_coarse_fine/DyadicExtraction.lean:45-55, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- At the finest scale the extracted points have bounded multiplicity in each metric ball. -/
theorem dyadic_extraction_ball_count {α : Type*} [DecidableEq α] {d J : ℕ}
    (Q : Finset α) (q : α → EuclideanSpace ℝ (Fin d))
    (hcell : ∀ l : Fin d → ℤ,
      (Q.filter (fun a => dyadicLabel J (q a) = l)).card ≤ 1)
    (q₀ : EuclideanSpace ℝ (Fin d)) :
    (Q.filter (fun a => q a ∈ Metric.ball q₀ (((2 : ℝ) ^ J)⁻¹))).card ≤ 3 ^ d := by
  have h := ball_count_le_of_dyadic_cells Q q (M := 1)
    (fun l => by exact_mod_cast hcell l) q₀ le_rfl
  simp only [mul_one] at h
  exact_mod_cast h

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_normalized_projection_coarse_fine.dyadicLabel_coarse, obligation o052, Submission/Obl/wz_normalized_projection_coarse_fine/DyadicCells.lean:13-26, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma dyadicLabel_coarse {d : ℕ} {j k : ℕ} (hjk : j ≤ k)
    (p : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    dyadicLabel j p i = dyadicLabel k p i / (2 : ℤ) ^ (k - j) := by
  have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ j * (2 : ℝ) ^ (k - j) := by
    rw [← pow_add, Nat.add_sub_of_le hjk]
  have hcast : (((2 : ℕ) ^ (k - j) : ℕ) : ℝ) = (2 : ℝ) ^ (k - j) := by simp
  have he := Int.mul_natCast_floor_div_cancel
    (n := (2 : ℕ) ^ (k - j)) (by positivity) ((2 : ℝ) ^ j * p i)
  simp only [hcast, Nat.cast_pow, Nat.cast_ofNat] at he
  dsimp [dyadicLabel]
  rw [hpow]
  convert he.symm using 1
  congr 2
  ring

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_normalized_projection_coarse_fine.dyadicLabel_eq_of_finer_eq, obligation o052, Submission/Obl/wz_normalized_projection_coarse_fine/DyadicCells.lean:28-32, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma dyadicLabel_eq_of_finer_eq {d : ℕ} {j k : ℕ} (hjk : j ≤ k)
    {p q : EuclideanSpace ℝ (Fin d)} (hpq : dyadicLabel k p = dyadicLabel k q) :
    dyadicLabel j p = dyadicLabel j q := by
  funext i
  rw [dyadicLabel_coarse hjk, dyadicLabel_coarse hjk, hpq]

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_normalized_projection_coarse_fine.laminar_disjoint_cover, obligation o052, Submission/Obl/wz_normalized_projection_coarse_fine/LaminarExtraction.lean:7-39, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine
open Finset
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A finite laminar family has a disjoint subfamily with the same union. -/
lemma laminar_disjoint_cover {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (hlam : ∀ C ∈ F, ∀ D ∈ F, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D) :
    ∃ G ⊆ F, (G : Set (Finset α)).PairwiseDisjoint id ∧
      F.biUnion id = G.biUnion id := by
  classical
  let G := F.filter fun C => ∀ D ∈ F, C ⊆ D → D ⊆ C
  have hGF : G ⊆ F := Finset.filter_subset _ _
  have hcover : ∀ C ∈ F, ∃ D ∈ G, C ⊆ D := by
    intro C hC
    let H := F.filter fun D => C ⊆ D
    have hH : H.Nonempty := ⟨C, by simp [H, hC]⟩
    obtain ⟨D, hD, hmax⟩ := H.exists_max_image Finset.card hH
    have hDF : D ∈ F := (Finset.mem_filter.mp hD).1
    have hCD : C ⊆ D := (Finset.mem_filter.mp hD).2
    refine ⟨D, Finset.mem_filter.mpr ⟨hDF, ?_⟩, hCD⟩
    intro E hE hDE
    have hEH : E ∈ H := Finset.mem_filter.mpr ⟨hE, hCD.trans hDE⟩
    exact (Finset.eq_of_subset_of_card_le hDE (hmax E hEH)).ge
  refine ⟨G, hGF, ?_, ?_⟩
  · intro C hC D hD hne
    rcases hlam C (hGF hC) D (hGF hD) with hCD | hDC | hdisj
    · exact False.elim (hne (Finset.Subset.antisymm hCD
        ((Finset.mem_filter.mp hC).2 D (hGF hD) hCD)))
    · exact False.elim (hne (Finset.Subset.antisymm
        ((Finset.mem_filter.mp hD).2 C (hGF hC) hDC) hDC))
    · exact hdisj
  · apply Finset.Subset.antisymm
    · intro a ha
      obtain ⟨C, hC, haC⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨D, hD, hCD⟩ := hcover C hC
      exact Finset.mem_biUnion.mpr ⟨D, hD, hCD haC⟩
    · exact Finset.biUnion_subset_biUnion_of_subset_left id hGF

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_normalized_projection_coarse_fine.laminar_weighted_extraction, obligation o052, Submission/Obl/wz_normalized_projection_coarse_fine/LaminarExtraction.lean:41-120, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine
open Finset
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Integral selection under laminar cardinality constraints loses no fractional mass.
This is the finite extraction principle behind dyadic Katz--Tao selection. -/
theorem laminar_weighted_extraction {α : Type*} [DecidableEq α]
    (U : Finset α) (F : Finset (Finset α)) (cap : Finset α → ℕ) (w : α → ℝ)
    (hFU : ∀ C ∈ F, C ⊆ U)
    (hlam : ∀ C ∈ F, ∀ D ∈ F, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D)
    (hw : ∀ a ∈ U, 0 ≤ w a ∧ w a ≤ 1)
    (hcap : ∀ C ∈ F, ∑ a ∈ C, w a ≤ cap C) :
    ∃ Q ⊆ U, (∑ a ∈ U, w a) ≤ Q.card ∧
      ∀ C ∈ F, (Q ∩ C).card ≤ cap C := by
  classical
  let A := U.powerset.filter fun Q => ∀ C ∈ F, (Q ∩ C).card ≤ cap C
  have hA : A.Nonempty := ⟨∅, by simp [A]⟩
  obtain ⟨Q, hQ, hmax⟩ := A.exists_max_image Finset.card hA
  have hQU : Q ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hQ).1
  have hQcap : ∀ C ∈ F, (Q ∩ C).card ≤ cap C := (Finset.mem_filter.mp hQ).2
  let S := F.filter fun C => (Q ∩ C).card = cap C
  have hSF : S ⊆ F := Finset.filter_subset _ _
  have hcover : ∀ a ∈ U, a ∉ Q → a ∈ S.biUnion id := by
    intro a ha haQ
    by_contra hn
    have hfeas : insert a Q ∈ A := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset ha hQU), ?_⟩
      intro C hC
      by_cases haC : a ∈ C
      · have hnSat : (Q ∩ C).card ≠ cap C := by
          intro he
          exact hn (Finset.mem_biUnion.mpr
            ⟨C, Finset.mem_filter.mpr ⟨hC, he⟩, haC⟩)
        have hlt := lt_of_le_of_ne (hQcap C hC) hnSat
        rw [Finset.insert_inter_of_mem haC, Finset.card_insert_of_notMem]
        · omega
        · exact fun h => haQ (Finset.mem_inter.mp h).1
      · simpa [Finset.insert_inter_of_notMem haC] using hQcap C hC
    have hc := hmax (insert a Q) hfeas
    rw [Finset.card_insert_of_notMem haQ] at hc
    omega
  obtain ⟨G, hGS, hGdisj, hGcover⟩ := laminar_disjoint_cover S
    (fun C hC D hD => hlam C (hSF hC) D (hSF hD))
  let V := G.biUnion id
  have hVU : V ⊆ U := by
    intro a ha
    obtain ⟨C, hC, haC⟩ := Finset.mem_biUnion.mp ha
    exact hFU C (hSF (hGS hC)) haC
  have hout : U \ V ⊆ Q := by
    intro a ha
    obtain ⟨haU, haV⟩ := Finset.mem_sdiff.mp ha
    by_contra haQ
    exact haV (by change a ∈ G.biUnion id; rw [← hGcover]; exact hcover a haU haQ)
  have hQout : Q \ V = U \ V := by
    apply Finset.Subset.antisymm
    · exact Finset.sdiff_subset_sdiff_left V hQU
    · intro a ha
      exact Finset.mem_sdiff.mpr ⟨hout ha, (Finset.mem_sdiff.mp ha).2⟩
  have hVsum : (∑ a ∈ V, w a) ≤ ((Q ∩ V).card : ℝ) := by
    have hdisj : (G : Set (Finset α)).PairwiseDisjoint (fun C => Q ∩ C) := by
      intro C hC D hD hne
      exact (hGdisj hC hD hne).mono (Finset.inter_subset_right) (Finset.inter_subset_right)
    have hinter : Q ∩ V = G.biUnion (fun C => Q ∩ C) := by
      ext a
      simp only [V, Finset.mem_inter, Finset.mem_biUnion, id_eq]
      aesop
    rw [Finset.sum_biUnion hGdisj, hinter, Finset.card_biUnion hdisj, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro C hC
    rw [(Finset.mem_filter.mp (hGS hC)).2]
    exact hcap C (hSF (hGS hC))
  have houtsum : (∑ a ∈ U \ V, w a) ≤ ((Q \ V).card : ℝ) := by
    rw [hQout]
    calc
      _ ≤ ∑ _a ∈ U \ V, (1 : ℝ) := Finset.sum_le_sum fun a ha =>
        (hw a (Finset.mem_sdiff.mp ha).1).2
      _ = _ := by simp
  refine ⟨Q, hQU, ?_, hQcap⟩
  calc
    (∑ a ∈ U, w a) = (∑ a ∈ U \ V, w a) + ∑ a ∈ V, w a :=
      (Finset.sum_sdiff hVU).symm
    _ ≤ ((Q \ V).card : ℝ) + (Q ∩ V).card := add_le_add houtsum hVsum
    _ = Q.card := by exact_mod_cast Finset.card_sdiff_add_card_inter Q V

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_normalized_projection_coarse_fine.indexed_laminar_weighted_extraction, obligation o052, Submission/Obl/wz_normalized_projection_coarse_fine/LaminarExtraction.lean:122-159, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine
open Finset
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Indexed form of laminar extraction; repeated cells may impose different quotas. -/
theorem indexed_laminar_weighted_extraction {α ι : Type*}
    [DecidableEq α] [Fintype ι] (U : Finset α) (C : ι → Finset α)
    (cap : ι → ℕ) (w : α → ℝ)
    (hCU : ∀ i, C i ⊆ U)
    (hlam : ∀ i j, C i ⊆ C j ∨ C j ⊆ C i ∨ Disjoint (C i) (C j))
    (hw : ∀ a ∈ U, 0 ≤ w a ∧ w a ≤ 1)
    (hcap : ∀ i, ∑ a ∈ C i, w a ≤ cap i) :
    ∃ Q ⊆ U, (∑ a ∈ U, w a) ≤ Q.card ∧ ∀ i, (Q ∩ C i).card ≤ cap i := by
  classical
  let F := Finset.univ.image C
  have hex : ∀ D ∈ F, ∃ i, C i = D ∧ ∀ j, C j = D → cap i ≤ cap j := by
    intro D hD
    obtain ⟨i, hi, hCi⟩ := Finset.mem_image.mp hD
    let I := Finset.univ.filter fun j => C j = D
    have hI : I.Nonempty := ⟨i, by simp [I, hCi]⟩
    obtain ⟨j, hj, hmin⟩ := I.exists_min_image cap hI
    refine ⟨j, (Finset.mem_filter.mp hj).2, ?_⟩
    intro k hk
    exact hmin k (by simp [I, hk])
  let m (D : Finset α) := if hD : D ∈ F then cap (hex D hD).choose else 0
  have hm (i : ι) : m (C i) ≤ cap i := by
    have hi : C i ∈ F := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    simp only [m, dite_eq_left hi]
    exact (hex (C i) hi).choose_spec.2 i rfl
  have hmweight : ∀ D ∈ F, ∑ a ∈ D, w a ≤ m D := by
    intro D hD
    simp only [m, dite_eq_left hD]
    simpa only [(hex D hD).choose_spec.1] using hcap (hex D hD).choose
  obtain ⟨Q, hQU, hmass, hQcap⟩ := laminar_weighted_extraction U F m w
    (by intro D hD; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hD; exact hCU i)
    (by
      intro D hD E hE
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hD
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hE
      exact hlam i j) hw hmweight
  exact ⟨Q, hQU, hmass, fun i =>
    (hQcap (C i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)).trans (hm i)⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_normalized_projection_coarse_fine.nested_partition_cells_laminar, obligation o052, Submission/Obl/wz_normalized_projection_coarse_fine/DyadicCells.lean:129-151, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Fibers of nested partitions form a laminar family. -/
lemma nested_partition_cells_laminar {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (p : ℕ → α → β)
    (hnest : ∀ j k, j ≤ k → ∀ a b, p k a = p k b → p j a = p j b)
    (j k : ℕ) (u v : β) :
    U.filter (fun a => p j a = u) ⊆ U.filter (fun a => p k a = v) ∨
    U.filter (fun a => p k a = v) ⊆ U.filter (fun a => p j a = u) ∨
    Disjoint (U.filter (fun a => p j a = u)) (U.filter (fun a => p k a = v)) := by
  classical
  by_cases hd : Disjoint (U.filter (fun a => p j a = u)) (U.filter (fun a => p k a = v))
  · exact Or.inr (Or.inr hd)
  obtain ⟨a, ha, ha'⟩ := Finset.not_disjoint_iff.mp hd
  have haj := (Finset.mem_filter.mp ha).2
  have hak := (Finset.mem_filter.mp ha').2
  rcases le_total j k with hjk | hkj
  · right; left
    intro b hb
    obtain ⟨hbU, hbk⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨hbU, (hnest j k hjk b a (hbk.trans hak.symm)).trans haj⟩
  · left
    intro b hb
    obtain ⟨hbU, hbj⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨hbU, (hnest k j hkj b a (hbj.trans haj.symm)).trans hak⟩

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_normalized_projection_coarse_fine.dyadic_weighted_extraction, obligation o052, Submission/Obl/wz_normalized_projection_coarse_fine/DyadicExtraction.lean:11-43, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Simultaneous integral extraction for all dyadic cells down to a fixed depth. -/
theorem dyadic_weighted_extraction {α : Type*} [DecidableEq α] {d : ℕ}
    (U : Finset α) (q : α → EuclideanSpace ℝ (Fin d)) (J : ℕ) (w : α → ℝ)
    (hw : ∀ a ∈ U, 0 ≤ w a ∧ w a ≤ 1)
    (hcap : ∀ k, k ≤ J → ∀ l : Fin d → ℤ,
      (∑ a ∈ U.filter (fun a => dyadicLabel k (q a) = l), w a) ≤ (2 : ℝ) ^ (J - k)) :
    ∃ Q ⊆ U, (∑ a ∈ U, w a) ≤ Q.card ∧
      ∀ k, k ≤ J → ∀ l : Fin d → ℤ,
        (Q.filter (fun a => dyadicLabel k (q a) = l)).card ≤ 2 ^ (J - k) := by
  classical
  let I := Fin (J + 1) × {a // a ∈ U}
  let C (i : I) := U.filter (fun a => dyadicLabel i.1 (q a) = dyadicLabel i.1 (q i.2))
  have hCU (i : I) : C i ⊆ U := Finset.filter_subset _ _
  have hlam (i j : I) : C i ⊆ C j ∨ C j ⊆ C i ∨ Disjoint (C i) (C j) := by
    exact nested_partition_cells_laminar U (fun k a => dyadicLabel k (q a))
      (fun j k hjk a b hab => dyadicLabel_eq_of_finer_eq hjk hab) _ _ _ _
  have hcaps (i : I) : ∑ a ∈ C i, w a ≤ ((2 ^ (J - i.1.val) : ℕ) : ℝ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      hcap i.1 (by omega) (dyadicLabel i.1 (q i.2))
  obtain ⟨Q, hQU, hmass, hQcap⟩ := indexed_laminar_weighted_extraction U C
    (fun i => 2 ^ (J - i.1.val)) w hCU hlam hw hcaps
  refine ⟨Q, hQU, hmass, ?_⟩
  intro k hk l
  by_cases he : Q.filter (fun a => dyadicLabel k (q a) = l) = ∅
  · simp [he]
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨haQ, hal⟩ := Finset.mem_filter.mp ha
  let i : I := (⟨k, by omega⟩, ⟨a, hQU haQ⟩)
  have hcell : Q ∩ C i = Q.filter (fun a => dyadicLabel k (q a) = l) := by
    ext b
    simp only [C, i, hal, Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hQU h.1, h.2⟩⟩
  simpa only [hcell] using hQcap i

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_normalized_projection_coarse_fine.dyadic_frostman_quota_extraction, obligation o052, Submission/Obl/wz_normalized_projection_coarse_fine/DyadicExtraction.lean:97-152, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Convert a sublinear Frostman distribution into dyadic linear count quotas. -/
theorem dyadic_frostman_quota_extraction {α : Type*} [DecidableEq α] {d : ℕ}
    (U : Finset α) (q : α → EuclideanSpace ℝ (Fin d)) (J : ℕ)
    {K s : ℝ} (hK : 0 < K) (hs : s ≤ 1)
    (hmin : 1 ≤ K * (((2 : ℝ) ^ J)⁻¹) ^ s * U.card)
    (hcount : ∀ k, k ≤ J → ∀ l : Fin d → ℤ,
      ((U.filter (fun a => dyadicLabel k (q a) = l)).card : ℝ) ≤
        K * (((2 : ℝ) ^ k)⁻¹) ^ s * U.card) :
    ∃ Q ⊆ U, 1 / (K * (((2 : ℝ) ^ J)⁻¹) ^ s) ≤ (Q.card : ℝ) ∧
      ∀ k, k ≤ J → ∀ l : Fin d → ℤ,
        (Q.filter (fun a => dyadicLabel k (q a) = l)).card ≤ 2 ^ (J - k) := by
  classical
  let δ := ((2 : ℝ) ^ J)⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hp : 0 < δ ^ s := Real.rpow_pos_of_pos hδ _
  have hU : 0 < (U.card : ℝ) := by
    by_contra h
    have hz : (U.card : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg _)
    rw [hz, mul_zero] at hmin
    norm_num at hmin
  let D := K * δ ^ s * (U.card : ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  have hw : ∀ a ∈ U, 0 ≤ 1 / D ∧ 1 / D ≤ 1 := by
    intro a ha
    exact ⟨by positivity, (div_le_one hD).mpr hmin⟩
  have hcap : ∀ k, k ≤ J → ∀ l : Fin d → ℤ,
      (∑ _a ∈ U.filter (fun a => dyadicLabel k (q a) = l), 1 / D) ≤
        (2 : ℝ) ^ (J - k) := by
    intro k hk l
    have he : ((2 : ℝ) ^ k)⁻¹ / δ = (2 : ℝ) ^ (J - k) := by
      dsimp [δ]
      have hpow : (2 : ℝ) ^ J = 2 ^ k * 2 ^ (J - k) := by
        rw [← pow_add, Nat.add_sub_of_le hk]
      rw [div_inv_eq_mul, hpow, inv_mul_cancel_left₀ (by positivity)]
    have hratio : 1 ≤ ((2 : ℝ) ^ k)⁻¹ / δ := by
      rw [he]
      exact one_le_pow₀ (by norm_num)
    calc
      _ = ((U.filter (fun a => dyadicLabel k (q a) = l)).card : ℝ) / D := by
        simp [div_eq_mul_inv]
      _ ≤ (K * (((2 : ℝ) ^ k)⁻¹) ^ s * U.card) / D :=
        div_le_div_of_nonneg_right (hcount k hk l) hD.le
      _ = (((2 : ℝ) ^ k)⁻¹ / δ) ^ s := by
        rw [Real.div_rpow (by positivity) hδ.le]
        dsimp [D]
        field_simp
      _ ≤ ((2 : ℝ) ^ k)⁻¹ / δ := Real.rpow_le_self_of_one_le hratio hs
      _ = _ := he
  obtain ⟨Q, hQU, hmass, hQcap⟩ := dyadic_weighted_extraction U q J (fun _ => 1 / D) hw hcap
  refine ⟨Q, hQU, ?_, hQcap⟩
  calc
    _ = ∑ _a ∈ U, 1 / D := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      change 1 / (K * δ ^ s) = (U.card : ℝ) * (1 / (K * δ ^ s * U.card))
      field_simp
    _ ≤ Q.card := hmass

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_normalized_projection_coarse_fine.exists_dyadic_scale, obligation o052, Submission/Obl/wz_normalized_projection_coarse_fine/DyadicExtraction.lean:57-74, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma exists_dyadic_scale {J : ℕ} {r : ℝ}
    (hδr : ((2 : ℝ) ^ J)⁻¹ ≤ r) (hr1 : r ≤ 1) :
    ∃ k ≤ J, r ≤ ((2 : ℝ) ^ k)⁻¹ ∧ ((2 : ℝ) ^ k)⁻¹ < 2 * r := by
  have hr : 0 < r := (by positivity : 0 < ((2 : ℝ) ^ J)⁻¹).trans_le hδr
  obtain ⟨k, hk₁, hk₂⟩ := exists_nat_pow_near_of_lt_one hr hr1
    (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)
  have hpow (n : ℕ) : (1 / 2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ := by
    simp [div_pow]
  have hkJ : k ≤ J := by
    by_contra hk
    have hlt : (2 : ℝ) ^ J < 2 ^ k := pow_lt_pow_right₀ (by norm_num) (not_le.mp hk)
    have hi : ((2 : ℝ) ^ k)⁻¹ < ((2 : ℝ) ^ J)⁻¹ :=
      (inv_lt_inv₀ (by positivity) (by positivity)).mpr hlt
    rw [hpow] at hk₂
    linarith
  refine ⟨k, hkJ, by rwa [hpow] at hk₂, ?_⟩
  rw [pow_succ, hpow] at hk₁
  linarith

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_normalized_projection_coarse_fine.dyadic_quotas_ball_count, obligation o052, Submission/Obl/wz_normalized_projection_coarse_fine/DyadicExtraction.lean:76-95, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The dyadic linear quotas give a Katz--Tao bound at every intervening radius. -/
theorem dyadic_quotas_ball_count {α : Type*} [DecidableEq α] {d J : ℕ}
    (Q : Finset α) (q : α → EuclideanSpace ℝ (Fin d))
    (hcell : ∀ k, k ≤ J → ∀ l : Fin d → ℤ,
      (Q.filter (fun a => dyadicLabel k (q a) = l)).card ≤ 2 ^ (J - k))
    (q₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hδr : ((2 : ℝ) ^ J)⁻¹ ≤ r) (hr1 : r ≤ 1) :
    ((Q.filter (fun a => q a ∈ Metric.ball q₀ r)).card : ℝ) ≤
      2 * (3 : ℝ) ^ d * (r / ((2 : ℝ) ^ J)⁻¹) := by
  obtain ⟨k, hkJ, hrk, hkr⟩ := exists_dyadic_scale hδr hr1
  have hb := ball_count_le_of_dyadic_cells Q q (M := (2 : ℝ) ^ (J - k))
    (fun l => by exact_mod_cast hcell k hkJ l) q₀ hrk
  have he : (2 : ℝ) ^ k * 2 ^ (J - k) = 2 ^ J := by
    rw [← pow_add, Nat.add_sub_of_le hkJ]
  calc
    _ ≤ (3 : ℝ) ^ d * 2 ^ (J - k) := hb
    _ = (3 : ℝ) ^ d * (((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ J) := by
      rw [← he, inv_mul_cancel_left₀ (by positivity)]
    _ ≤ (3 : ℝ) ^ d * ((2 * r) * (2 : ℝ) ^ J) := by gcongr
    _ = _ := by rw [div_inv_eq_mul]; ring

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_separated_cover_refinement.color_relation, obligation o060, Submission/Obl/wz_separated_cover_refinement/Selection.lean:8-45, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_separated_cover_refinement
open Finset
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A symmetric relation of bounded degree has a coloring with a fixed palette. -/
theorem color_relation {I : Type*} [Fintype I] {K : ℕ} (hK : 0 < K)
    (R : I → I → Prop) (hR : ∀ {i j}, R i j → R j i)
    (hb : ∀ i, (univ.filter (R i)).card < K) :
    ∃ c : I → Fin K, ∀ i j, i ≠ j → R i j → c i ≠ c j := by
  classical
  have aux : ∀ s : Finset I, ∃ c : I → Fin K,
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → R i j → c i ≠ c j := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0, hK⟩, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨c, hc⟩ := ih
      let forbidden := (s.filter (R a)).image c
      have hcard : forbidden.card < (univ : Finset (Fin K)).card := by
        simp only [card_univ, Fintype.card_fin]
        exact (card_image_le.trans (card_le_card (filter_subset_filter _ (subset_univ s)))).trans_lt (hb a)
      obtain ⟨b, _, hb⟩ := exists_mem_notMem_of_card_lt_card hcard
      refine ⟨Function.update c a b, ?_⟩
      intro i hi j hj hij hrij
      rcases mem_insert.mp hi with hi | hi
      · subst i
        have hja : j ≠ a := Ne.symm hij
        have hjs : j ∈ s := (mem_insert.mp hj).resolve_left hja
        simp only [Function.update_self, Function.update_of_ne hja]
        intro he
        exact hb (mem_image.mpr ⟨j, mem_filter.mpr ⟨hjs, hrij⟩, he.symm⟩)
      · rcases mem_insert.mp hj with hj | hj
        · subst j
          have hia : i ≠ a := hij
          simp only [Function.update_self, Function.update_of_ne hia]
          intro he
          exact hb (mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, hR hrij⟩, he⟩)
        · have hia : i ≠ a := ne_of_mem_of_not_mem hi ha
          have hja : j ≠ a := ne_of_mem_of_not_mem hj ha
          simpa only [Function.update_of_ne hia, Function.update_of_ne hja] using hc i hi j hj hij hrij
  obtain ⟨c, hc⟩ := aux univ
  exact ⟨c, fun i j => hc i (mem_univ _) j (mem_univ _)⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_separated_cover_refinement


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_separated_cover_refinement.heavy_fibre, obligation o060, Submission/Obl/wz_separated_cover_refinement/Selection.lean:47-61, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_separated_cover_refinement
open Finset
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- One fibre of a finite map carries at least the mean weight. -/
theorem heavy_fibre {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (f : I → J) (w : I → ℝ) :
    ∃ j, (∑ i, w i) ≤ (Fintype.card J : ℝ) * ∑ i ∈ univ.filter (fun i => f i = j), w i := by
  classical
  let mass : J → ℝ := fun j => ∑ i ∈ univ.filter (fun i => f i = j), w i
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image univ mass univ_nonempty
  refine ⟨j, ?_⟩
  have hsum : ∑ j, mass j = ∑ i, w i := by
    dsimp [mass]
    exact sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
  rw [← hsum]
  calc ∑ b, mass b ≤ ∑ _b : J, mass j :=
      sum_le_sum fun b hb => hmax b hb
    _ = (Fintype.card J : ℝ) * mass j := by simp

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_separated_cover_refinement


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_normalized_projection_coarse_fine.separated_weighted_subset, obligation o052, Submission/Obl/wz_normalized_projection_coarse_fine/SeparatedSelection.lean:9-66, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Bounded local multiplicity permits weighted separation with a fixed finite loss. -/
theorem separated_weighted_subset {α E : Type*} [DecidableEq α] [PseudoMetricSpace E]
    (U : Finset α) (q : α → E) (w : α → ℝ) {r : ℝ} {K : ℕ}
    (hcount : ∀ a ∈ U, (U.filter (fun b => q b ∈ Metric.ball (q a) r)).card ≤ K) :
    ∃ V ⊆ U, (∑ a ∈ U, w a) ≤ ((K + 1 : ℕ) : ℝ) * ∑ a ∈ V, w a ∧
      ∀ a ∈ V, ∀ b ∈ V, a ≠ b → r ≤ dist (q a) (q b) := by
  classical
  let R (a b : {a // a ∈ U}) := dist (q a) (q b) < r
  have hR : ∀ {a b}, R a b → R b a := by
    intro a b h
    simpa only [R, dist_comm] using h
  have hU : (Finset.univ : Finset {a // a ∈ U}) = U.attach := by ext a; simp
  have hdegree (a : {a // a ∈ U}) : (Finset.univ.filter (R a)).card < K + 1 := by
    have he : (Finset.univ.filter (R a)).card =
        (U.filter (fun b => q b ∈ Metric.ball (q a) r)).card := by
      refine Finset.card_bij (fun b _ => b.val) ?_ ?_ ?_
      · intro b hb
        exact Finset.mem_filter.mpr ⟨b.property,
          by simpa only [R, Metric.mem_ball, dist_comm] using (Finset.mem_filter.mp hb).2⟩
      · intro b hb c hc hbc
        exact Subtype.ext hbc
      · intro b hb
        refine ⟨⟨b, (Finset.mem_filter.mp hb).1⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa only [R, Metric.mem_ball, dist_comm] using (Finset.mem_filter.mp hb).2⟩
    rw [he]
    exact Nat.lt_succ_of_le (hcount a a.property)
  obtain ⟨c, hc⟩ := Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_separated_cover_refinement.color_relation
    (Nat.succ_pos K) R hR hdegree
  obtain ⟨k, hk⟩ := Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_separated_cover_refinement.heavy_fibre c
    (fun a => w a)
  let S := Finset.univ.filter (fun a => c a = k)
  let e : {a // a ∈ U} ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  let V := S.map e
  have hVU : V ⊆ U := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
    exact b.property
  refine ⟨V, hVU, ?_, ?_⟩
  · have hsum : ∑ a ∈ V, w a = ∑ a ∈ S, w a := by
      exact Finset.sum_map S e w
    rw [hsum]
    simp only [Fintype.card_fin, hU, Finset.sum_attach] at hk
    convert hk using 1
    congr 1
    apply Finset.sum_congr
    · ext a
      simp [S, hU]
    · intro a ha
      rfl
  · intro a ha b hb hab
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hb
    have hij : i ≠ j := by intro h; exact hab (congrArg e h)
    have hci : c i = k := (Finset.mem_filter.mp hi).2
    have hcj : c j = k := (Finset.mem_filter.mp hj).2
    by_contra hdist
    exact hc i j hij (lt_of_not_ge hdist) (hci.trans hcj.symm)

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_normalized_projection_coarse_fine.dyadic_frostman_separated_extraction, obligation o052, Submission/Obl/wz_normalized_projection_coarse_fine/DyadicExtraction.lean:154-187, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A finite dyadic Frostman family has a separated Katz--Tao subset with an explicit size. -/
theorem dyadic_frostman_separated_extraction {α : Type*} [DecidableEq α] {d : ℕ}
    (U : Finset α) (q : α → EuclideanSpace ℝ (Fin d)) (J : ℕ)
    {K s : ℝ} (hK : 0 < K) (hs : s ≤ 1)
    (hmin : 1 ≤ K * (((2 : ℝ) ^ J)⁻¹) ^ s * U.card)
    (hcount : ∀ k, k ≤ J → ∀ l : Fin d → ℤ,
      ((U.filter (fun a => dyadicLabel k (q a) = l)).card : ℝ) ≤
        K * (((2 : ℝ) ^ k)⁻¹) ^ s * U.card) :
    ∃ V ⊆ U,
      1 / (K * (((2 : ℝ) ^ J)⁻¹) ^ s) ≤ ((3 : ℝ) ^ d + 1) * V.card ∧
      (∀ a ∈ V, ∀ b ∈ V, a ≠ b → ((2 : ℝ) ^ J)⁻¹ ≤ dist (q a) (q b)) ∧
      ∀ (q₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ), ((2 : ℝ) ^ J)⁻¹ ≤ r → r ≤ 1 →
        ((V.filter (fun a => q a ∈ Metric.ball q₀ r)).card : ℝ) ≤
          2 * (3 : ℝ) ^ d * (r / ((2 : ℝ) ^ J)⁻¹) := by
  classical
  obtain ⟨Q, hQU, hmass, hQcap⟩ := dyadic_frostman_quota_extraction U q J hK hs hmin hcount
  have hlocal (a : α) :
      (Q.filter (fun b => q b ∈ Metric.ball (q a) (((2 : ℝ) ^ J)⁻¹))).card ≤ 3 ^ d := by
    apply dyadic_extraction_ball_count Q q
    intro l
    simpa using hQcap J le_rfl l
  obtain ⟨V, hVQ, hVmass, hVsep⟩ := separated_weighted_subset Q q (fun _ => 1)
    (K := 3 ^ d) (fun a _ => hlocal a)
  have hcard : (Q.card : ℝ) ≤ ((3 : ℝ) ^ d + 1) * V.card := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one] using hVmass
  refine ⟨V, hVQ.trans hQU, hmass.trans hcard, hVsep, ?_⟩
  intro q₀ r hδr hr1
  have hc : (V.filter (fun a => q a ∈ Metric.ball q₀ r)).card ≤
      (Q.filter (fun a => q a ∈ Metric.ball q₀ r)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hVQ)
  exact (show ((V.filter (fun a => q a ∈ Metric.ball q₀ r)).card : ℝ) ≤
      ((Q.filter (fun a => q a ∈ Metric.ball q₀ r)).card : ℝ) by exact_mod_cast hc).trans
    (dyadic_quotas_ball_count Q q hQcap q₀ hδr hr1)

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.planar_frostman_separated_subset_core, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/FrostmanExtraction.lean:46-132, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0444 (o141, commit 89688bb).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

set_option maxHeartbeats 4000000 in
/-- A finite planar linear Frostman set contains a separated linear Frostman
subset, without requiring any separation in the input set. -/
theorem planar_frostman_separated_subset_core
    {r C : ℝ} {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hr : 0 < r) (hr1 : r ≤ 1) (hC : 1 ≤ C)
    (hP : P.Finite) (hPne : P.Nonempty)
    (hFr : ∀ (x : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ), r ≤ ρ →
      ((P ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ C * ρ * P.ncard) :
    ∃ Q ⊆ P, Q.Finite ∧ Q.Nonempty ∧
      1 / (40 * C * r) ≤ (Q.ncard : ℝ) ∧
      (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → r ≤ dist x y) ∧
      ∀ (x : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ), r ≤ ρ → ρ ≤ 1 / 2 →
        ((Q ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ 36 * ρ / r := by
  classical
  obtain ⟨J, hJlow, hJhigh⟩ := exists_nat_pow_near_of_lt_one hr hr1
    (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)
  have hpow (n : ℕ) : (1 / 2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ := by simp
  have hrJ : r ≤ ((2 : ℝ) ^ J)⁻¹ := by simpa only [hpow] using hJhigh
  have hJr : ((2 : ℝ) ^ J)⁻¹ < 2 * r := by
    rw [pow_succ, hpow] at hJlow
    linarith
  let U := hP.toFinset
  have hU : (↑U : Set (EuclideanSpace ℝ (Fin 2))) = P := hP.coe_toFinset
  have hUcard : U.card = P.ncard := by rw [← hU, Set.ncard_coe_finset]
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hscale (k : ℕ) (hk : k ≤ J) : r ≤ ((2 : ℝ) ^ k)⁻¹ := by
    apply hrJ.trans
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    exact pow_le_pow_right₀ (by norm_num) hk
  have hcell (k : ℕ) (hk : k ≤ J) (l : Fin 2 → ℤ) :
      ((U.filter (fun a => dyadicLabel k a = l)).card : ℝ) ≤
        (2 * C) * (((2 : ℝ) ^ k)⁻¹) ^ (1 : ℝ) * U.card := by
    by_cases he : U.filter (fun a => dyadicLabel k a = l) = ∅
    · simp only [he, Finset.card_empty, Nat.cast_zero]
      positivity
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have hla := (Finset.mem_filter.mp ha).2
    have hsub : (↑(U.filter (fun b => dyadicLabel k b = l)) : Set _) ⊆
        P ∩ Metric.closedBall a (2 * ((2 : ℝ) ^ k)⁻¹) := by
      intro b hb
      obtain ⟨hbU, hbl⟩ := Finset.mem_filter.mp hb
      refine ⟨by simpa only [← hU, Finset.mem_coe] using hbU, ?_⟩
      apply Metric.mem_closedBall.mpr
      calc dist b a ≤ Real.sqrt 2 * ((2 : ℝ) ^ k)⁻¹ :=
            dist_le_of_dyadicLabel_eq (hbl.trans hla.symm)
        _ ≤ 2 * ((2 : ℝ) ^ k)⁻¹ := by
          gcongr
          exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hc := Set.ncard_le_ncard hsub (hP.inter_of_left _)
    calc
      _ ≤ ((P ∩ Metric.closedBall a (2 * ((2 : ℝ) ^ k)⁻¹)).ncard : ℝ) := by
        exact_mod_cast hc
      _ ≤ C * (2 * ((2 : ℝ) ^ k)⁻¹) * P.ncard :=
        hFr _ _ (by linarith [hscale k hk])
      _ = _ := by rw [Real.rpow_one, hUcard]; ring
  have hmin : 1 ≤ (2 * C) * (((2 : ℝ) ^ J)⁻¹) ^ (1 : ℝ) * U.card := by
    obtain ⟨a, ha⟩ := hPne
    have haU : a ∈ U := by simpa only [← hU, Finset.mem_coe] using ha
    have hmem : a ∈ U.filter (fun b => dyadicLabel J b = dyadicLabel J a) := by simp [haU]
    have hn : 1 ≤ (U.filter (fun b => dyadicLabel J b = dyadicLabel J a)).card :=
      Finset.card_pos.mpr ⟨a, hmem⟩
    exact (by exact_mod_cast hn : (1 : ℝ) ≤ _).trans (hcell J le_rfl _)
  obtain ⟨V, hVU, hVmass, hVsep, hVcount⟩ := dyadic_frostman_separated_extraction
    U (fun a => a) J (by positivity : 0 < 2 * C) (by norm_num : (1 : ℝ) ≤ 1) hmin hcell
  have hVmass' : 1 / (40 * C * r) ≤ (V.card : ℝ) := by
    norm_num only [Real.rpow_one, Nat.cast_ofNat, Nat.reducePow] at hVmass
    have hden : 0 < 2 * C * ((2 : ℝ) ^ J)⁻¹ := by positivity
    have hmass := (div_le_iff₀ hden).mp hVmass
    apply (div_le_iff₀ (by positivity : 0 < 40 * C * r)).mpr
    have hm : (V.card : ℝ) * (2 * C * ((2 : ℝ) ^ J)⁻¹) ≤
        (V.card : ℝ) * (4 * C * r) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc
        2 * C * ((2 : ℝ) ^ J)⁻¹ ≤ 2 * C * (2 * r) :=
          mul_le_mul_of_nonneg_left hJr.le (by positivity)
        _ = 4 * C * r := by ring
    nlinarith
  have hVpos : 0 < (V.card : ℝ) := lt_of_lt_of_le (by positivity) hVmass'
  have hlocal := closed_ball_count_from_open_ball_count V hr hrJ hJr
    (by simpa only [show (2 : ℝ) * 3 ^ 2 = 18 by norm_num] using hVcount)
  refine ⟨(V : Set _), ?_, V.finite_toSet, ?_, ?_, ?_, hlocal⟩
  · intro x hx
    simpa only [← hU, Finset.mem_coe] using hVU hx
  · exact Finset.coe_nonempty.mpr (Finset.card_pos.mp (by exact_mod_cast hVpos))
  · simpa only [Set.ncard_coe_finset] using hVmass'
  · intro x hx y hy hxy
    exact hrJ.trans (hVsep x hx y hy hxy)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.planar_frostman_separated_subset_with_local_bound, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/FrostmanExtraction.lean:134-167, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0444 (o141, commit 89688bb).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The absolute small-ball bound also gives a normalized Frostman bound. -/
theorem planar_frostman_separated_subset_with_local_bound
    {r C : ℝ} {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hr : 0 < r) (hr1 : r ≤ 1) (hC : 1 ≤ C)
    (hP : P.Finite) (hPne : P.Nonempty)
    (hFr : ∀ (x : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ), r ≤ ρ →
      ((P ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ C * ρ * P.ncard) :
    ∃ Q ⊆ P, Q.Finite ∧ Q.Nonempty ∧
      1 / (40 * C * r) ≤ (Q.ncard : ℝ) ∧
      (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → r ≤ dist x y) ∧
      (∀ (x : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ), r ≤ ρ →
        ((Q ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ 1440 * C * ρ * Q.ncard) ∧
      ∀ (x : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ), r ≤ ρ → ρ ≤ 1 / 2 →
        ((Q ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ 36 * ρ / r := by
  obtain ⟨Q, hQP, hQ, hQne, hmass, hsep, hlocal⟩ :=
    planar_frostman_separated_subset_core hr hr1 hC hP hPne hFr
  refine ⟨Q, hQP, hQ, hQne, hmass, hsep, ?_, hlocal⟩
  intro x ρ hρ
  have hρpos := hr.trans_le hρ
  by_cases hρhalf : ρ ≤ 1 / 2
  · have hm := (div_le_iff₀ (by positivity : 0 < 40 * C * r)).mp hmass
    have hresult : 36 * ρ / r ≤ 1440 * C * ρ * Q.ncard := by
      rw [div_le_iff₀ hr]
      calc 36 * ρ ≤ 36 * ρ * ((Q.ncard : ℝ) * (40 * C * r)) :=
          le_mul_of_one_le_right (by positivity) hm
        _ = 1440 * C * ρ * Q.ncard * r := by ring
    exact (hlocal x ρ hρ hρhalf).trans hresult
  · have hc : ((Q ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ Q.ncard := by
      exact_mod_cast Set.ncard_le_ncard Set.inter_subset_left hQ
    have hfac : 1 ≤ 1440 * C * ρ := by
      have hρhalf' : (1 / 2 : ℝ) ≤ ρ := le_of_not_ge hρhalf
      calc (1 : ℝ) ≤ 1440 * 1 * (1 / 2 : ℝ) := by norm_num
        _ ≤ 1440 * C * ρ := by gcongr
    exact hc.trans (le_mul_of_one_le_left (Nat.cast_nonneg Q.ncard) hfac)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count

end WZAdaptation
