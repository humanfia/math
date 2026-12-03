-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part1.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part0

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
--   Submission.Obl.wz_furstenberg_bush_line_count.bounded_frostman_katz_tao_extraction, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/KatzTaoExtraction.lean:14-71, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem bounded_frostman_katz_tao_extraction : ∃ A : ℝ, 1 ≤ A ∧
    ∀ (r C : ℝ) (P : Set (EuclideanSpace ℝ (Fin 2))),
      0 < r → r ≤ 1 / 2 → 1 ≤ C → P.Finite → P.Nonempty →
      (∀ p ∈ P, ‖p‖ ≤ 4) →
      (∀ (x : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ), r ≤ ρ →
        ((P ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ C * ρ * P.ncard) →
      ∃ Q ⊆ P, Q.Finite ∧ Q.Nonempty ∧
        1 / (40 * C * r) ≤ (Q.ncard : ℝ) ∧ (Q.ncard : ℝ) ≤ A / r ∧
        (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → r ≤ dist x y) ∧
        (∀ (x : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ), r ≤ ρ →
          ((Q ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ 1440 * C * ρ * Q.ncard) ∧
        ∀ (x : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ), r ≤ ρ →
          ((Q ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ A * (ρ / r) := by
  classical
  obtain ⟨S, hcover⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4).elim_finite_subcover
    (fun x => Metric.ball x (1 / 2 : ℝ)) (fun _ => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by norm_num)⟩)
  let A : ℝ := 36 * ((S.card : ℝ) + 1)
  have hA36 : 36 ≤ A := by dsimp [A]; nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
  refine ⟨A, by linarith, ?_⟩
  intro r C P hr hrhalf hC hP hPne hPnorm hFr
  obtain ⟨Q, hQP, hQ, hQne, hmass, hsep, hQfr, hlocal⟩ :=
    planar_frostman_separated_subset_with_local_bound hr (by linarith) hC hP hPne hFr
  have hQcover : Q ⊆ ⋃ x ∈ S, Q ∩ Metric.closedBall x (1 / 2 : ℝ) := by
    intro q hq
    have hqball : q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hPnorm q (hQP hq)
    obtain ⟨x, hx, hqx⟩ := Set.mem_iUnion₂.mp (hcover hqball)
    exact Set.mem_iUnion₂.mpr ⟨x, hx, hq, (Metric.mem_ball.mp hqx).le⟩
  have hglobal : (Q.ncard : ℝ) ≤ 18 * (S.card : ℝ) / r := by
    calc (Q.ncard : ℝ)
        ≤ ((⋃ x ∈ S, Q ∩ Metric.closedBall x (1 / 2 : ℝ)).ncard : ℝ) := by
          exact_mod_cast Set.ncard_le_ncard hQcover
            (Set.Finite.biUnion S.finite_toSet (fun _ _ => hQ.inter_of_left _))
      _ ≤ ∑ x ∈ S, ((Q ∩ Metric.closedBall x (1 / 2 : ℝ)).ncard : ℝ) :=
        ncard_biUnion_finset_le S _
      _ ≤ ∑ _x ∈ S, (36 * (1 / 2 : ℝ) / r) :=
        Finset.sum_le_sum (fun x _ => hlocal x (1 / 2) hrhalf le_rfl)
      _ = 18 * (S.card : ℝ) / r := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  refine ⟨Q, hQP, hQ, hQne, hmass, ?_, hsep, hQfr, ?_⟩
  · exact hglobal.trans (div_le_div_of_nonneg_right
      (by dsimp [A]; nlinarith [Nat.cast_nonneg (α := ℝ) S.card]) hr.le)
  · intro x ρ hρ
    have hρpos := hr.trans_le hρ
    by_cases hρhalf : ρ ≤ 1 / 2
    · calc ((Q ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ 36 * ρ / r := hlocal x ρ hρ hρhalf
        _ = 36 * (ρ / r) := by ring
        _ ≤ A * (ρ / r) := mul_le_mul_of_nonneg_right hA36 (by positivity)
    · have hc : ((Q ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ Q.ncard := by
        exact_mod_cast Set.ncard_le_ncard Set.inter_subset_left hQ
      calc ((Q ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ Q.ncard := hc
        _ ≤ 18 * (S.card : ℝ) / r := hglobal
        _ ≤ (A * ρ) / r := by
          apply div_le_div_of_nonneg_right _ hr.le
          dsimp [A]
          have hρhalf' : 1 / 2 ≤ ρ := le_of_not_ge hρhalf
          nlinarith [mul_le_mul_of_nonneg_left hρhalf' (Nat.cast_nonneg (α := ℝ) S.card)]
        _ = A * (ρ / r) := by ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_slab_local_linearity.exists_small_rpow, obligation o104, Submission/Obl/wz_slab_local_linearity/SmallPowers.lean:6-11, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma exists_small_rpow {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → ρ ^ a ≤ B := by
  refine ⟨B ^ (1 / a), Real.rpow_pos_of_pos hB _, ?_⟩
  intro ρ hρ hρ₀
  calc ρ ^ a ≤ (B ^ (1 / a)) ^ a := Real.rpow_le_rpow hρ.le hρ₀ ha.le
    _ = B := by rw [← Real.rpow_mul hB.le, one_div_mul_cancel ha.ne', Real.rpow_one]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_slab_local_linearity.exists_small_monomial, obligation o104, Submission/Obl/wz_slab_local_linearity/SmallPowers.lean:13-29, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Every fixed positive constant is absorbed by a strict gap in power exponents
at sufficiently small positive scales. -/
lemma exists_small_monomial {a b C : ℝ} (hab : b < a) (hC : 0 < C) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → C * ρ ^ a ≤ ρ ^ b := by
  obtain ⟨ρ₀, hρ₀, hs⟩ := exists_small_rpow (sub_pos.mpr hab) (one_div_pos.mpr hC)
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ hρsmall
  have hp : C * ρ ^ (a - b) ≤ 1 := by
    have hh := (le_div_iff₀ hC).mp (hs ρ hρ hρsmall)
    simpa only [mul_comm] using hh
  have he : ρ ^ b * ρ ^ (a - b) = ρ ^ a := by
    rw [← Real.rpow_add hρ]
    congr 1
    ring
  calc C * ρ ^ a = ρ ^ b * (C * ρ ^ (a - b)) := by rw [← he]; ring
    _ ≤ ρ ^ b * 1 := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hρ.le _)
    _ = ρ ^ b := mul_one _

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.fixed_separated_of_katz_tao, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/FromKatzTao.lean:39-113, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma fixed_separated_of_katz_tao {s : ℝ}
    (h : ∃ ε₀ η r₀ : ℝ, 0 < ε₀ ∧ 0 < η ∧ 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ → KatzTaoFurstenbergAt r s ε₀ η) :
    ∃ ε₀ η r₀ : ℝ, 0 < ε₀ ∧ 0 < η ∧ 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ → SeparatedFurstenbergAt r s ε₀ η := by
  obtain ⟨A, hA, hExtract⟩ := bounded_frostman_katz_tao_extraction
  obtain ⟨ε₀, η₀, R, hε₀, hη₀, hR, hcore⟩ := h
  let η := η₀ / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hηle : η ≤ η₀ := by dsimp [η]; linarith
  obtain ⟨R₁, hR₁, hsmall⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity.exists_small_rpow
      (a := η) (B := 1 / 40) hη (by norm_num)
  obtain ⟨R₂, hR₂, hconst⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity.exists_small_monomial
      (a := 0) (b := -η₀) (C := A) (by linarith) (by linarith)
  refine ⟨ε₀, η, min (1 / 2) (min R (min R₁ R₂)), hε₀, hη, by positivity, ?_⟩
  intro r hr hrs P D hPf hPne hDf hPnorm hPsep hFr hDmem hlarge hsep hKT
  have hrhalf : r ≤ 1 / 2 := hrs.trans (min_le_left _ _)
  have hrone : r ≤ 1 := by linarith
  have hrR : r ≤ R := (hrs.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hrR₁ : r ≤ R₁ :=
    ((hrs.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hrR₂ : r ≤ R₂ :=
    ((hrs.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hC : 1 ≤ r ^ (-η) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hr hrone (show -η ≤ (0 : ℝ) by linarith)
  have hCmono : r ^ (-η) ≤ r ^ (-η₀) :=
    Real.rpow_le_rpow_of_exponent_ge hr hrone (by linarith)
  have hAmono : A ≤ r ^ (-η₀) := by
    simpa only [Real.rpow_zero, mul_one] using hconst r hr hrR₂
  obtain ⟨Q, hQP, hQ, hQne, hQmass, _, hQsep, _, hQcount⟩ :=
    hExtract r (r ^ (-η)) P hr hrhalf hC hPf hPne hPnorm hFr
  have hmass : r ^ (η₀ - 1) ≤ (Q.ncard : ℝ) := by
    apply le_trans _ hQmass
    rw [le_div_iff₀ (by positivity : 0 < 40 * r ^ (-η) * r)]
    have hid : r ^ (η₀ - 1) * (40 * r ^ (-η) * r) = 40 * r ^ η := by
      calc r ^ (η₀ - 1) * (40 * r ^ (-η) * r)
          = 40 * (r ^ (η₀ - 1) * r ^ (-η) * r ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = 40 * r ^ ((η₀ - 1) + (-η) + 1) := by
            rw [← Real.rpow_add hr, ← Real.rpow_add hr]
        _ = 40 * r ^ η := by
            congr 1
            congr 1
            dsimp [η]
            ring
    rw [hid]
    linarith [hsmall r hr hrR₁]
  let DQ := {q ∈ D | q.1 ∈ Q}
  have hDQ : DQ ⊆ D := fun _ hq => hq.1
  have hrow (p : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (hp : p ∈ Q) : {e | (p, e) ∈ DQ} = {e | (p, e) ∈ D} := by
    ext e
    simp only [DQ, Set.mem_ofPred_eq, hp, and_true]
  have hrowball (p : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (hp : p ∈ Q) (u : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (ρ : ℝ) :
      {e | (p, e) ∈ DQ ∧ dist e u ≤ ρ} = {e | (p, e) ∈ D ∧ dist e u ≤ ρ} := by
    ext e
    simp only [DQ, Set.mem_ofPred_eq, hp, and_true]
  obtain ⟨J, hJQ, hJsep, hJcard⟩ := hcore r hr hrR Q DQ hQ hQne (hDf.subset hDQ)
    (fun p hp => hPnorm p (hQP hp)) hQsep hmass
    (fun x ρ hρ => (hQcount x ρ hρ).trans
      (mul_le_mul_of_nonneg_right hAmono (div_nonneg (hr.le.trans hρ) hr.le)))
    (fun q hq => ⟨hq.2, (hDmem q hq.1).2⟩)
    (fun p hp => by
      rw [hrow p hp]
      exact (Real.rpow_le_rpow_of_exponent_ge hr hrone
        (show η - s ≤ η₀ - s by linarith)).trans (hlarge p (hQP hp)))
    (fun p e e' he he' hne => hsep p e e' he.1 he'.1 hne)
    (fun p hp u hu ρ hρ => by
      rw [hrowball p hp]
      exact (hKT p (hQP hp) u hu ρ hρ).trans
        (mul_le_mul_of_nonneg_right hCmono
          (Real.rpow_nonneg (div_nonneg (hr.le.trans hρ) hr.le) _)))
  exact ⟨J, hJQ.trans hDQ, hJsep, hJcard⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.fixed_high_of_katz_tao, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/FromKatzTao.lean:115-116, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem fixed_high_of_katz_tao (h : FixedKatzTaoCore) : FixedHighRangeSeparatedCore :=
  fun s hs hsone => fixed_separated_of_katz_tao (h s hs hsone)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.planar_frostman_separated_subset, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/FrostmanExtraction.lean:169-184, lib da2150fe199f.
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

/-- The normalized Frostman conclusion, without the additional absolute
small-ball bound. -/
theorem planar_frostman_separated_subset
    {r C : ℝ} {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hr : 0 < r) (hr1 : r ≤ 1) (hC : 1 ≤ C)
    (hP : P.Finite) (hPne : P.Nonempty)
    (hFr : ∀ (x : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ), r ≤ ρ →
      ((P ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ C * ρ * P.ncard) :
    ∃ Q ⊆ P, Q.Finite ∧ Q.Nonempty ∧
      1 / (40 * C * r) ≤ (Q.ncard : ℝ) ∧
      (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → r ≤ dist x y) ∧
      ∀ (x : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ), r ≤ ρ →
        ((Q ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ 1440 * C * ρ * Q.ncard := by
  obtain ⟨Q, hQP, hQ, hQne, hmass, hsep, hfr, _⟩ :=
    planar_frostman_separated_subset_with_local_bound hr hr1 hC hP hPne hFr
  exact ⟨Q, hQP, hQ, hQne, hmass, hsep, hfr⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.furstenberg_of_separated, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/SeparatedFurstenberg.lean:36-104, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0444 (o141, commit 89688bb).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The separated-point version implies the literal Furstenberg child of o141. -/
theorem furstenberg_of_separated
    (h : ∀ ε : ℝ, 0 < ε → ∃ ε₀ η r₀ : ℝ, 0 < ε₀ ∧ 0 < η ∧ 0 < r₀ ∧
      ∀ r σ : ℝ, 0 < r → r ≤ r₀ → 1 / 4 ≤ σ → σ ≤ 1 - ε →
        SeparatedFurstenbergAt r σ ε₀ η) :
    ∀ ε : ℝ, 0 < ε → ∃ ε₀ η r₀ : ℝ, 0 < ε₀ ∧ 0 < η ∧ 0 < r₀ ∧
      ∀ r σ : ℝ, 0 < r → r ≤ r₀ → 1 / 4 ≤ σ → σ ≤ 1 - ε →
      ∀ (P : Set FPlane) (D : Set (FPlane × FPlane)), P.Finite → P.Nonempty → D.Finite →
      (∀ p ∈ P, ‖p‖ ≤ 4) →
      (∀ (x : FPlane) (ρ : ℝ), r ≤ ρ →
        ((P ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ r ^ (-η) * ρ * P.ncard) →
      (∀ q ∈ D, q.1 ∈ P ∧ ‖q.2‖ = 1) →
      (∀ p ∈ P, r ^ (η - σ) ≤ ({e | (p, e) ∈ D}.ncard : ℝ)) →
      (∀ p e e', (p, e) ∈ D → (p, e') ∈ D → e ≠ e' → r ≤ dist e e') →
      (∀ p ∈ P, ∀ u : FPlane, ‖u‖ = 1 → ∀ ρ : ℝ, r ≤ ρ →
        ({e | (p, e) ∈ D ∧ dist e u ≤ ρ}.ncard : ℝ) ≤ r ^ (-η) * (ρ / r) ^ σ) →
      ∃ J ⊆ D, (∀ q ∈ J, ∀ q' ∈ J, q ≠ q' →
        (r ≤ dist q.2 q'.2 ∧ r ≤ dist q.2 (-q'.2)) ∨
          r ≤ |inner ℝ (q.1 - q'.1) q.2|) ∧
        r ^ (-(2 * σ) - ε₀) ≤ (J.ncard : ℝ) := by
  intro ε hε
  obtain ⟨ε₀, ηA, rA, hε₀, hηA, hrA, hA⟩ := h ε hε
  let η := ηA / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hηle : η ≤ ηA := by dsimp [η]; linarith
  obtain ⟨rC, hrC, hsmall⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity.exists_small_monomial
      (a := -η) (b := -ηA) (C := 1440) (by dsimp [η]; linarith) (by norm_num)
  refine ⟨ε₀, η, min 1 (min rA rC), hε₀, hη, by positivity, ?_⟩
  intro r σ hr hr0 hσ0 hσ1 P D hP hPne hD hPnorm hFr hDmem hbush hsep hKT
  have hr1 : r ≤ 1 := hr0.trans (min_le_left _ _)
  have hrrA : r ≤ rA := (hr0.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hrrC : r ≤ rC := (hr0.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hC1 : 1 ≤ r ^ (-η) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hr hr1 (show -η ≤ (0 : ℝ) by linarith)
  have hCmono : r ^ (-η) ≤ r ^ (-ηA) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  have hconstant : 1440 * r ^ (-η) ≤ r ^ (-ηA) := hsmall r hr hrrC
  obtain ⟨Q, hQP, hQ, hQne, _, hQsep, hQFr⟩ :=
    planar_frostman_separated_subset hr hr1 hC1 hP hPne hFr
  let DQ := {q ∈ D | q.1 ∈ Q}
  have hDQ : DQ ⊆ D := fun _ hq => hq.1
  have hrow (p : FPlane) (hp : p ∈ Q) : {e | (p, e) ∈ DQ} = {e | (p, e) ∈ D} := by
    ext e
    simp only [DQ, Set.mem_ofPred_eq, hp, and_true]
  have hrowball (p : FPlane) (hp : p ∈ Q) (u : FPlane) (ρ : ℝ) :
      {e | (p, e) ∈ DQ ∧ dist e u ≤ ρ} = {e | (p, e) ∈ D ∧ dist e u ≤ ρ} := by
    ext e
    simp only [DQ, Set.mem_ofPred_eq, hp, and_true]
  have hQFr' : ∀ (x : FPlane) (ρ : ℝ), r ≤ ρ →
      ((Q ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ r ^ (-ηA) * ρ * Q.ncard := by
    intro x ρ hρ
    apply (hQFr x ρ hρ).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hconstant (hr.le.trans hρ)) (Nat.cast_nonneg _)
  obtain ⟨J, hJQ, hJsep, hJcount⟩ := hA r σ hr hrrA hσ0 hσ1 Q DQ hQ hQne
    (hD.subset hDQ) (fun p hp => hPnorm p (hQP hp)) hQsep hQFr'
    (fun q hq => ⟨hq.2, (hDmem q hq.1).2⟩)
    (fun p hp => by
      rw [hrow p hp]
      exact (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith : η - σ ≤ ηA - σ)).trans
        (hbush p (hQP hp)))
    (fun p e e' he he' hne => hsep p e e' he.1 he'.1 hne)
    (fun p hp u hu ρ hρ => by
      rw [hrowball p hp]
      exact (hKT p (hQP hp) u hu ρ hρ).trans
        (mul_le_mul_of_nonneg_right hCmono (Real.rpow_nonneg ((div_pos (hr.trans_le hρ) hr).le) _)))
  exact ⟨J, hJQ.trans hDQ, hJsep, hJcount⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.E2, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/Removal.lean:17-18, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The plane. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.StripSep, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/StripCode.lean:20-22, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Separation of strip labels `(p, e)`. -/
def StripSep (r : ℝ) (x y : E2 × E2) : Prop :=
  (r ≤ dist x.2 y.2 ∧ r ≤ dist x.2 (-y.2)) ∨ r ≤ |inner ℝ (x.1 - y.1) x.2|

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.NormSep, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/Bushes.lean:23-24, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Separation of unit normals up to sign. -/
def NormSep (s : ℝ) (e e' : E2) : Prop := s ≤ dist e e' ∧ s ≤ dist e (-e')

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.card_Icc_floor_le, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/StripCode.lean:89-100, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma card_Icc_floor_le {x : ℝ} (hx : 0 ≤ x) :
    ((Finset.Icc ⌊-x⌋ ⌊x⌋).card : ℝ) ≤ 2 * x + 2 := by
  rw [Int.card_Icc]
  have hle : ⌊-x⌋ ≤ ⌊x⌋ := Int.floor_le_floor (by linarith)
  have hnn : 0 ≤ ⌊x⌋ + 1 - ⌊-x⌋ := by omega
  have hcast : (((⌊x⌋ + 1 - ⌊-x⌋).toNat : ℕ) : ℝ) = ((⌊x⌋ + 1 - ⌊-x⌋ : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
  rw [hcast]
  push_cast
  have h1 := Int.floor_le x
  have h2 := Int.sub_one_lt_floor (-x)
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.sgnCode, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/Bushes.lean:85-86, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- `1` for nonnegative reals, `0` otherwise. -/
noncomputable def sgnCode (a : ℝ) : ℤ := if 0 ≤ a then 1 else 0

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.normalCode, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/Bushes.lean:99-103, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The code of a unit vector: its frame (which coordinate is small), the sign of
the other coordinate, and the small coordinate at resolution `t`. -/
noncomputable def normalCode (t : ℝ) (e : E2) : ℤ × ℤ × ℤ :=
  if (e 0) ^ 2 ≤ 1 / 2 then (0, sgnCode (e 1), ⌊e 0 / t⌋)
  else (1, sgnCode (e 0), ⌊e 1 / t⌋)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.ax0, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/StripCount.lean:16-17, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The first coordinate axis. -/
noncomputable def ax0 : E2 := !₂[1, 0]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.ax1, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/StripCount.lean:18-19, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The second coordinate axis. -/
noncomputable def ax1 : E2 := !₂[0, 1]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.floor_close, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/StripCode.lean:24-32, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma floor_close {x x' s : ℝ} (hs : 0 < s) (h : ⌊x / s⌋ = ⌊x' / s⌋) : |x - x'| < s := by
  have h1 := Int.floor_le (x / s)
  have h2 := Int.lt_floor_add_one (x / s)
  have h3 := Int.floor_le (x' / s)
  have h4 := Int.lt_floor_add_one (x' / s)
  rw [h] at h1 h2
  have : |x / s - x' / s| < 1 := by rw [abs_sub_lt_iff]; constructor <;> linarith
  rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at this
  exact this

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.inner_coords, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/Geometry.lean:16-18, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma inner_coords (x y : E2) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.norm_sq_coords, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/Geometry.lean:20-21, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma norm_sq_coords (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.rot, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/Geometry.lean:23-24, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The rotation by a right angle. -/
noncomputable def rot (u : E2) : E2 := !₂[-(u 1), u 0]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.rot_one, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/Geometry.lean:27-27, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma rot_one (u : E2) : rot u 1 = u 0 := rfl

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count

attribute [local simp] Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count.rot_one


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.rot_zero, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/Geometry.lean:26-26, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma rot_zero (u : E2) : rot u 0 = -(u 1) := rfl

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count

attribute [local simp] Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count.rot_zero


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.norm_sq_frame, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/Geometry.lean:29-36, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Pythagoras in the frame `(u, rot u)`. -/
lemma norm_sq_frame {u : E2} (hu : ‖u‖ = 1) (x : E2) :
    ‖x‖ ^ 2 = (inner ℝ x u) ^ 2 + (inner ℝ x (rot u)) ^ 2 := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_coords, hu]; norm_num
  rw [norm_sq_coords, inner_coords, inner_coords, rot_zero, rot_one]
  have : (x 0 * u 0 + x 1 * u 1) ^ 2 + (x 0 * -u 1 + x 1 * u 0) ^ 2 =
      (x 0 ^ 2 + x 1 ^ 2) * (u 0 ^ 2 + u 1 ^ 2) := by ring
  rw [this, hu2, mul_one]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.frame_close, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/Geometry.lean:38-66, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Two unit vectors nearly orthogonal to `u` and on the same side of it are close. -/
lemma frame_close {u e e' : E2} (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (he' : ‖e'‖ = 1)
    (ha : (inner ℝ e u) ^ 2 ≤ 1 / 2) (ha' : (inner ℝ e' u) ^ 2 ≤ 1 / 2)
    (hb : 0 ≤ inner ℝ e (rot u) * inner ℝ e' (rot u)) :
    ‖e - e'‖ ^ 2 ≤ 3 * (inner ℝ e u - inner ℝ e' u) ^ 2 := by
  have h1 := norm_sq_frame hu e
  have h2 := norm_sq_frame hu e'
  have h3 := norm_sq_frame hu (e - e')
  rw [he] at h1; rw [he'] at h2
  rw [inner_sub_left, inner_sub_left] at h3
  set a := inner ℝ e u
  set b := inner ℝ e (rot u)
  set a' := inner ℝ e' u
  set b' := inner ℝ e' (rot u)
  rw [h3]
  have key : (b - b') ^ 2 * (b + b') ^ 2 = (a - a') ^ 2 * (a + a') ^ 2 := by
    have : b ^ 2 - b' ^ 2 = a' ^ 2 - a ^ 2 := by nlinarith
    calc (b - b') ^ 2 * (b + b') ^ 2 = (b ^ 2 - b' ^ 2) ^ 2 := by ring
      _ = (a' ^ 2 - a ^ 2) ^ 2 := by rw [this]
      _ = (a - a') ^ 2 * (a + a') ^ 2 := by ring
  have hbb : 1 ≤ (b + b') ^ 2 := by nlinarith
  have haa : (a + a') ^ 2 ≤ 2 := by nlinarith [sq_nonneg (a - a')]
  have hd : 0 ≤ (b - b') ^ 2 := sq_nonneg _
  have : (b - b') ^ 2 ≤ 2 * (a - a') ^ 2 := by
    calc (b - b') ^ 2 ≤ (b - b') ^ 2 * (b + b') ^ 2 := le_mul_of_one_le_right hd hbb
      _ = (a - a') ^ 2 * (a + a') ^ 2 := key
      _ ≤ (a - a') ^ 2 * 2 := mul_le_mul_of_nonneg_left haa (sq_nonneg _)
      _ = 2 * (a - a') ^ 2 := by ring
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.inner_ax0, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/StripCount.lean:27-28, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma inner_ax0 (e : E2) : inner ℝ e ax0 = e 0 := by
  rw [inner_coords]; simp [ax0]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.inner_ax1, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/StripCount.lean:30-31, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma inner_ax1 (e : E2) : inner ℝ e ax1 = e 1 := by
  rw [inner_coords]; simp [ax1]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.inner_rot_ax0, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/Bushes.lean:105-106, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma inner_rot_ax0 (e : E2) : inner ℝ e (rot ax0) = e 1 := by
  rw [inner_coords]; simp [rot, ax0]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.inner_rot_ax1, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/Bushes.lean:108-109, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma inner_rot_ax1 (e : E2) : inner ℝ e (rot ax1) = -(e 0) := by
  rw [inner_coords]; simp [rot, ax1]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.mul_nonneg_of_sgnCode_eq, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/Bushes.lean:88-94, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma mul_nonneg_of_sgnCode_eq {a a' : ℝ} (h : sgnCode a = sgnCode a') : 0 ≤ a * a' := by
  unfold sgnCode at h
  split_ifs at h with h1 h2 h2
  · exact mul_nonneg h1 h2
  · norm_num at h
  · norm_num at h
  · exact (mul_pos_of_neg_of_neg (not_le.mp h1) (not_le.mp h2)).le

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.norm_ax0, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/StripCount.lean:21-22, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma norm_ax0 : ‖ax0‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [ax0]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.norm_ax1, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/StripCount.lean:24-25, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma norm_ax1 : ‖ax1‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [ax1]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.normalCode_close, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/Bushes.lean:111-144, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma normalCode_close {t : ℝ} (ht : 0 < t) {e e' : E2} (he : ‖e‖ = 1) (he' : ‖e'‖ = 1)
    (h : normalCode t e = normalCode t e') : ‖e - e'‖ < 2 * t := by
  have hsq : ∀ f : E2, ‖f‖ = 1 → f 0 ^ 2 + f 1 ^ 2 = 1 := by
    intro f hf; rw [← norm_sq_coords, hf]; norm_num
  have h0 := hsq e he
  have h0' := hsq e' he'
  have hfin : ∀ a a' : ℝ, |a - a'| < t → ‖e - e'‖ ^ 2 ≤ 3 * (a - a') ^ 2 → ‖e - e'‖ < 2 * t := by
    intro a a' hlt hle
    have : (a - a') ^ 2 < t ^ 2 := by
      rw [← sq_abs]; exact pow_lt_pow_left₀ hlt (abs_nonneg _) two_ne_zero
    by_contra hcon
    have := not_lt.mp hcon
    nlinarith [norm_nonneg (e - e')]
  unfold normalCode at h
  split_ifs at h with h1 h2 h2
  · simp only [Prod.mk.injEq] at h
    obtain ⟨-, hs, hf⟩ := h
    apply hfin (e 0) (e' 0) (floor_close ht hf)
    have hc := frame_close norm_ax0 he he' (by rw [inner_ax0]; exact h1)
      (by rw [inner_ax0]; exact h2)
      (by rw [inner_rot_ax0, inner_rot_ax0]; exact mul_nonneg_of_sgnCode_eq hs)
    rwa [inner_ax0, inner_ax0] at hc
  · simp at h
  · simp at h
  · simp only [Prod.mk.injEq] at h
    obtain ⟨-, hs, hf⟩ := h
    apply hfin (e 1) (e' 1) (floor_close ht hf)
    have h1' : e 1 ^ 2 ≤ 1 / 2 := by have := not_le.mp h1; linarith
    have h2' : e' 1 ^ 2 ≤ 1 / 2 := by have := not_le.mp h2; linarith
    have hb : 0 ≤ inner ℝ e (rot ax1) * inner ℝ e' (rot ax1) := by
      rw [inner_rot_ax1, inner_rot_ax1, neg_mul_neg]; exact mul_nonneg_of_sgnCode_eq hs
    have hc := frame_close norm_ax1 he he' (by rw [inner_ax1]; exact h1')
      (by rw [inner_ax1]; exact h2') hb
    rwa [inner_ax1, inner_ax1] at hc

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.sgnCode_mem, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/Bushes.lean:96-97, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma sgnCode_mem (a : ℝ) : sgnCode a ∈ Finset.Icc (0 : ℤ) 1 := by
  unfold sgnCode; split_ifs <;> simp

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.normalCode_mem_box, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/Bushes.lean:146-167, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma normalCode_mem_box {t : ℝ} (ht : 0 < t) {e : E2} (he : ‖e‖ = 1) :
    normalCode t e ∈ (Finset.Icc (0 : ℤ) 1 ×ˢ (Finset.Icc (0 : ℤ) 1 ×ˢ
      Finset.Icc ⌊-(1 / t)⌋ ⌊1 / t⌋)) := by
  have h := norm_sq_coords e
  rw [he] at h
  have hb0 : |e 0| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (e 1)]
  have hb1 : |e 1| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (e 0)]
  have hfl : ∀ a : ℝ, |a| ≤ 1 → ⌊-(1 / t)⌋ ≤ ⌊a / t⌋ ∧ ⌊a / t⌋ ≤ ⌊1 / t⌋ := by
    intro a ha
    constructor
    · apply Int.floor_le_floor; rw [← neg_div]
      exact div_le_div_of_nonneg_right (abs_le.mp ha).1 ht.le
    · apply Int.floor_le_floor
      exact div_le_div_of_nonneg_right (abs_le.mp ha).2 ht.le
  unfold normalCode
  split_ifs
  · simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨by norm_num, Finset.mem_Icc.mp (sgnCode_mem _), hfl _ hb0⟩
  · simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨by norm_num, Finset.mem_Icc.mp (sgnCode_mem _), hfl _ hb1⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.card_le_of_normSep, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/Bushes.lean:169-196, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Separated (up to sign) unit vectors are few. -/
lemma card_le_of_normSep {s : ℝ} (hs : 0 < s) (F : Finset E2) (hF : ∀ e ∈ F, ‖e‖ = 1)
    (hsep : (F : Set E2).Pairwise (NormSep s)) : (F.card : ℝ) ≤ 4 * (4 / s + 2) := by
  set t := s / 2 with htdef
  have ht : 0 < t := by positivity
  let box : Finset (ℤ × ℤ × ℤ) := Finset.Icc (0 : ℤ) 1 ×ˢ (Finset.Icc (0 : ℤ) 1 ×ˢ
      Finset.Icc ⌊-(1 / t)⌋ ⌊1 / t⌋)
  have hmaps : Set.MapsTo (normalCode t) (F : Set E2) (box : Set (ℤ × ℤ × ℤ)) :=
    fun e he => normalCode_mem_box ht (hF e he)
  have hinj : Set.InjOn (normalCode t) (F : Set E2) := by
    intro e he e' he' hcode
    by_contra hne
    have := hsep he he' hne
    have hc := normalCode_close ht (hF e he) (hF e' he') hcode
    have : s ≤ ‖e - e'‖ := by rw [← dist_eq_norm]; exact this.1
    linarith
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  have hbox : (box.card : ℝ) ≤ 4 * (4 / s + 2) := by
    simp only [box, Finset.card_product]
    push_cast
    have h1 : ((Finset.Icc (0 : ℤ) 1).card : ℝ) = 2 := by simp
    have h3 : ((Finset.Icc ⌊-(1 / t)⌋ ⌊1 / t⌋).card : ℝ) ≤ 2 * (1 / t) + 2 :=
      card_Icc_floor_le (by positivity)
    rw [h1]
    have : 2 * (1 / t) + 2 = 4 / s + 2 := by rw [htdef]; field_simp; ring
    rw [this] at h3
    nlinarith
  exact (Nat.cast_le.mpr hcard).trans hbox

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.exists_maximal_normSep, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/Bushes.lean:198-240, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A finite maximal separated subset. -/
lemma exists_maximal_normSep (H : Set E2) (hH : ∀ e ∈ H, ‖e‖ = 1) {s : ℝ} (hs : 0 < s) :
    ∃ D : Finset E2, (D : Set E2) ⊆ H ∧ (D : Set E2).Pairwise (NormSep s) ∧
      ∀ e ∈ H, ∃ e' ∈ D, dist e e' < s ∨ dist e (-e') < s := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 4 * (4 / s + 2) < N := exists_nat_gt _
  let Q : ℕ → Prop := fun n => ∃ D : Finset E2, (D : Set E2) ⊆ H ∧
    (D : Set E2).Pairwise (NormSep s) ∧ D.card = n
  have hQ0 : Q 0 := ⟨∅, by simp, by simp, rfl⟩
  have hQN : ∀ n, Q n → n ≤ N := by
    rintro n ⟨D, hDH, hDsep, rfl⟩
    have := card_le_of_normSep hs D (fun e he => hH e (hDH he)) hDsep
    exact_mod_cast (this.trans hN.le)
  set m := Nat.findGreatest Q N with hmdef
  have hQm : Q m := Nat.findGreatest_spec (P := Q) (Nat.zero_le N) hQ0
  obtain ⟨D, hDH, hDsep, hDcard⟩ := hQm
  refine ⟨D, hDH, hDsep, ?_⟩
  intro e he
  by_contra hcon
  push Not at hcon
  have heD : e ∉ D := by
    intro heD
    have h := (hcon e heD).1
    simp at h
    linarith
  have hQ : Q (m + 1) := by
    refine ⟨insert e D, ?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.coe_insert] at hx
      rcases hx with rfl | hx
      · exact he
      · exact hDH hx
    · rw [Finset.coe_insert]
      apply Set.Pairwise.insert hDsep
      intro b hb _
      obtain ⟨h1, h2⟩ := hcon b hb
      refine ⟨⟨h1, h2⟩, ?_, ?_⟩
      · rw [dist_comm]; exact h1
      · have : dist b (-e) = dist e (-b) := by
          rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
        rw [this]; exact h2
    · rw [Finset.card_insert_of_notMem heD, hDcard]
  have := Nat.le_findGreatest (hQN (m + 1) hQ) hQ
  omega

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.exists_maximal_pairwise, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/Maximal.lean:15-41, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma exists_maximal_pairwise {α : Type*} (D : Finset α) (R : α → α → Prop) :
    ∃ J : Finset α, J ⊆ D ∧ (∀ x ∈ J, ∀ y ∈ J, x ≠ y → R x y) ∧
      ∀ q ∈ D, q ∉ J → ∃ j ∈ J, ¬ R q j ∨ ¬ R j q := by
  classical
  let Q : ℕ → Prop := fun n => ∃ J : Finset α, J ⊆ D ∧
    (∀ x ∈ J, ∀ y ∈ J, x ≠ y → R x y) ∧ J.card = n
  have hQ0 : Q 0 := ⟨∅, by simp, by simp, rfl⟩
  have hQN : ∀ n, Q n → n ≤ D.card := by
    rintro n ⟨J, hJD, _, rfl⟩
    exact Finset.card_le_card hJD
  have hQm : Q (Nat.findGreatest Q D.card) := Nat.findGreatest_spec (P := Q) (Nat.zero_le _) hQ0
  obtain ⟨J, hJD, hJpair, hJcard⟩ := hQm
  refine ⟨J, hJD, hJpair, ?_⟩
  intro q hq hqJ
  by_contra hcon
  push Not at hcon
  have hQ : Q (J.card + 1) := by
    refine ⟨insert q J, Finset.insert_subset hq hJD, ?_, Finset.card_insert_of_notMem hqJ⟩
    intro x hx y hy hxy
    rw [Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact (hcon y hy).1
    · exact (hcon x hx).2
    · exact hJpair x hx y hy hxy
  have := Nat.le_findGreatest (hQN _ hQ) hQ
  omega

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.low_range_arith, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/LowRange.lean:23-44, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma low_range_arith {a d P0 Pn Dj Dn Jn Nb KT F lam : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hPn : 0 < Pn) (hNb : 0 < Nb) (hKT : 0 < KT) (hF : 0 < F) (hlam : 0 < lam)
    (h1 : Pn * Nb ≤ Dn) (h2 : Dn ≤ a * Dj) (h3 : Dj ≤ P0 * (2 * KT))
    (h4 : P0 ≤ d * (F * lam * Pn)) (h5 : d * (Nb / (4 * KT)) ≤ Jn) :
    Nb ^ 2 / (8 * KT ^ 2 * F * lam) ≤ a * Jn := by
  have k1 : a * Dj ≤ a * (P0 * (2 * KT)) := mul_le_mul_of_nonneg_left h3 ha
  have k2 : a * (P0 * (2 * KT)) ≤ a * ((d * (F * lam * Pn)) * (2 * KT)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (by positivity)) ha
  have k3 : Pn * Nb ≤ Pn * (2 * KT * F * lam * (a * d)) := by nlinarith
  have k4 : Nb ≤ 2 * KT * F * lam * (a * d) := le_of_mul_le_mul_left k3 hPn
  have k5 : a * (d * (Nb / (4 * KT))) ≤ a * Jn := mul_le_mul_of_nonneg_left h5 ha
  have k6 : a * (d * (Nb / (4 * KT))) = (a * d) * Nb / (4 * KT) := by ring
  rw [k6, div_le_iff₀ (by positivity)] at k5
  have k8 : Nb * Nb ≤ (2 * KT * F * lam * (a * d)) * Nb := mul_le_mul_of_nonneg_right k4 hNb.le
  have k9 : (2 * KT * F * lam) * ((a * d) * Nb) ≤ (2 * KT * F * lam) * (a * Jn * (4 * KT)) :=
    mul_le_mul_of_nonneg_left k5 (by positivity)
  rw [div_le_iff₀ (by positivity)]
  calc Nb ^ 2 = Nb * Nb := by ring
    _ ≤ (2 * KT * F * lam * (a * d)) * Nb := k8
    _ = (2 * KT * F * lam) * ((a * d) * Nb) := by ring
    _ ≤ (2 * KT * F * lam) * (a * Jn * (4 * KT)) := k9
    _ = a * Jn * (8 * KT ^ 2 * F * lam) := by ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.ncard_eq_sum_fibers, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/Counting.lean:52-75, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Fibres: the size of a relation is the sum of the sizes of its rows. -/
lemma ncard_eq_sum_fibers {α β : Type*} {G : Set α} (hG : G.Finite)
    {H : Set (α × β)} (hHfin : H.Finite) (hH : ∀ p ∈ H, p.1 ∈ G) :
    (H.ncard : ℝ) = ∑ b ∈ hG.toFinset, ({b' | (b, b') ∈ H}.ncard : ℝ) := by
  have h1 : H.ncard = hHfin.toFinset.card := Set.ncard_eq_toFinset_card H hHfin
  have h2 := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := hHfin.toFinset)
    (t := hG.toFinset) (fun p hp => by
      simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at hp ⊢; exact hH p hp)
  rw [h1, h2]
  push_cast
  apply Finset.sum_congr rfl
  intro b _
  have : ({b' | (b, b') ∈ H} : Set β).ncard = (hHfin.toFinset.filter (fun p => p.1 = b)).card := by
    rw [← Set.ncard_coe_finset]
    have himg : ((hHfin.toFinset.filter (fun p => p.1 = b) : Finset (α × β)) : Set (α × β)) =
        (fun b' => (b, b')) '' {b' | (b, b') ∈ H} := by
      ext ⟨x, y⟩
      simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨hp, rfl⟩; exact ⟨y, hp, rfl, rfl⟩
      · rintro ⟨z, hz, rfl, rfl⟩; exact ⟨hz, rfl⟩
    rw [himg, Set.ncard_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)]
  exact_mod_cast this.symm

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.inner_lt_of_close, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/Bushes.lean:74-83, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma inner_lt_of_close {v e e' : E2} {w ρ : ℝ} (hv : ‖v‖ ≤ 8) (h : |inner ℝ v e| < w)
    (hee : ‖e - e'‖ ≤ ρ) : |inner ℝ v e'| < w + 8 * ρ := by
  have h1 : inner ℝ v e' = inner ℝ v e - inner ℝ v (e - e') := by
    rw [inner_sub_right]; ring
  have h2 : |inner ℝ v (e - e')| ≤ 8 * ρ := by
    calc |inner ℝ v (e - e')| ≤ ‖v‖ * ‖e - e'‖ := abs_real_inner_le_norm _ _
      _ ≤ 8 * ρ := mul_le_mul hv hee (norm_nonneg _) (by norm_num)
  rw [h1]
  calc |inner ℝ v e - inner ℝ v (e - e')| ≤ |inner ℝ v e| + |inner ℝ v (e - e')| := abs_sub _ _
    _ < w + 8 * ρ := by linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.norm_le_eight_of_norm_le_four, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/Geometry.lean:70-72, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma norm_le_eight_of_norm_le_four {x y : E2} (hx : ‖x‖ ≤ 4) (hy : ‖y‖ ≤ 4) : ‖x - y‖ ≤ 8 := by
  calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    _ ≤ 8 := by linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.near_of_not_stripSep, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/LowRangeGeom.lean:61-95, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma near_of_not_stripSep {q j : E2 × E2} {r : ℝ} (hq4 : ‖q.1‖ ≤ 4) (hj4 : ‖j.1‖ ≤ 4)
    (h : q = j ∨ ¬ StripSep r q j ∨ ¬ StripSep r j q) (hr : 0 < r) :
    |inner ℝ (q.1 - j.1) j.2| < 9 * r ∧ (dist q.2 j.2 < r ∨ dist q.2 (-j.2) < r) := by
  have h8 : ‖q.1 - j.1‖ ≤ 8 := norm_le_eight_of_norm_le_four hq4 hj4
  rcases h with rfl | h | h
  · refine ⟨by simp; linarith, Or.inl (by simp; linarith)⟩
  · unfold StripSep at h
    push Not at h
    obtain ⟨hn, hoff⟩ := h
    have hn' : dist q.2 j.2 < r ∨ dist q.2 (-j.2) < r := by
      by_cases h1 : r ≤ dist q.2 j.2
      · exact Or.inr (hn h1)
      · exact Or.inl (not_le.mp h1)
    refine ⟨?_, hn'⟩
    rcases hn' with h2 | h2
    · have h2' : ‖q.2 - j.2‖ ≤ r := by simpa [dist_eq_norm] using h2.le
      have := inner_lt_of_close (e' := j.2) h8 hoff h2'
      linarith
    · have h2' : ‖q.2 - -j.2‖ ≤ r := by simpa [dist_eq_norm] using h2.le
      have := inner_lt_of_close (e' := -j.2) h8 hoff h2'
      rw [inner_neg_right, abs_neg] at this
      linarith
  · unfold StripSep at h
    push Not at h
    obtain ⟨hn, hoff⟩ := h
    refine ⟨?_, ?_⟩
    · rw [show q.1 - j.1 = -(j.1 - q.1) by abel, inner_neg_left, abs_neg]
      linarith
    · by_cases h1 : r ≤ dist j.2 q.2
      · right
        have := hn h1
        have heq : dist q.2 (-j.2) = dist j.2 (-q.2) := by
          rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
        rw [heq]; exact this
      · left; rw [dist_comm]; exact not_le.mp h1

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_bush_line_count.normals_close_of_long_vector, obligation o157, Submission/Obl/wz_furstenberg_bush_line_count/LowRangeGeom.lean:17-59, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma normals_close_of_long_vector {v e f : E2} {a b lam : ℝ} (hlam : 0 < lam)
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hv : lam ≤ ‖v‖)
    (hve : |inner ℝ v e| < a) (hvf : |inner ℝ v f| < b)
    (ha : (a / lam) ^ 2 ≤ 1 / 2) (hb : (b / lam) ^ 2 ≤ 1 / 2) :
    ‖e - f‖ ^ 2 < 3 * ((a + b) / lam) ^ 2 ∨ ‖e - -f‖ ^ 2 < 3 * ((a + b) / lam) ^ 2 := by
  have hv0 : 0 < ‖v‖ := lt_of_lt_of_le hlam hv
  set u : E2 := ‖v‖⁻¹ • v with hudef
  have hu : ‖u‖ = 1 := by rw [hudef, norm_smul, norm_inv, norm_norm]; field_simp
  have hcoef : ∀ g : E2, ∀ c : ℝ, |inner ℝ v g| < c → |inner ℝ g u| < c / lam := by
    intro g c hg
    rw [hudef, inner_smul_right, real_inner_comm, abs_mul, abs_inv, abs_norm]
    have hc0 : 0 ≤ c := le_trans (abs_nonneg _) hg.le
    calc ‖v‖⁻¹ * |inner ℝ v g| ≤ lam⁻¹ * |inner ℝ v g| :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hlam hv) (abs_nonneg _)
      _ < lam⁻¹ * c := mul_lt_mul_of_pos_left hg (inv_pos.mpr hlam)
      _ = c / lam := by rw [inv_mul_eq_div]
  have hea := hcoef e a hve
  have hfb := hcoef f b hvf
  have hsq : ∀ g : E2, ∀ c : ℝ, |inner ℝ g u| < c / lam → (c / lam) ^ 2 ≤ 1 / 2 →
      (inner ℝ g u) ^ 2 ≤ 1 / 2 := by
    intro g c h1 h2
    have := abs_nonneg (inner ℝ g u)
    rw [← sq_abs]; nlinarith
  have hdiff : ∀ x y : ℝ, |x| < a / lam → |y| < b / lam → (x - y) ^ 2 < ((a + b) / lam) ^ 2 := by
    intro x y hx hy
    have h1 : |x - y| < (a + b) / lam := by
      calc |x - y| ≤ |x| + |y| := abs_sub _ _
        _ < a / lam + b / lam := add_lt_add hx hy
        _ = (a + b) / lam := by ring
    rw [← sq_abs]; exact pow_lt_pow_left₀ h1 (abs_nonneg _) two_ne_zero
  by_cases hside : 0 ≤ inner ℝ e (rot u) * inner ℝ f (rot u)
  · left
    have hc := frame_close hu he hf (hsq e a hea ha) (hsq f b hfb hb) hside
    have := hdiff _ _ hea hfb
    linarith
  · right
    have hnf : ‖-f‖ = 1 := by rw [norm_neg, hf]
    have hfb' : |inner ℝ (-f) u| < b / lam := by rw [inner_neg_left, abs_neg]; exact hfb
    have hside' : 0 ≤ inner ℝ e (rot u) * inner ℝ (-f) (rot u) := by
      rw [inner_neg_left]; nlinarith
    have hc := frame_close hu he hnf (hsq e a hea ha) (hsq (-f) b hfb' hb) hside'
    have := hdiff _ _ hea hfb'
    linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count

end WZAdaptation
