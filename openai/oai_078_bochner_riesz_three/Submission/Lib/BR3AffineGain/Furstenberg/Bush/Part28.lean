-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part28.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part27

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
attribute [local simp] Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count.rot_one Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count.rot_zero Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.rot_one Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.rot_zero Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs.rot_one Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs.rot_zero
-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.le_rpow_neg_of_le_rpow, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/TubeTwoEnds.lean:30-36, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem le_rpow_neg_of_le_rpow {X c δ : ℝ} (hX : 0 < X) (hc : 0 < c) (hδ : 0 < δ)
    (h : δ ≤ X ^ (-(1 / c))) : X ≤ δ ^ (-c) := by
  have h1 := Real.rpow_le_rpow_of_nonpos hδ h (by linarith : -c ≤ 0)
  rw [← Real.rpow_mul hX.le] at h1
  have e : -(1 / c) * -c = 1 := by field_simp
  rw [e, Real.rpow_one] at h1
  exact h1

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.tubeKD, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/BridgeThin.lean:30-32, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The constant of the thinned tube model. -/
noncomputable def tubeKD (K₀ q b β d D : ℝ) : ℝ :=
  K₀ * (9 / q) ^ (1 + b) * 8 ^ β * 64 * D / d ^ 3

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.numerics_core, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/TubeTwoEnds.lean:38-96, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The numerical core: all losses are powers of `Q` (for `K₀, A, 1/d`) and `P = 1/q`. -/
theorem numerics_core {b β K₀ A d Q P q Dn : ℝ} (hβ : 0 < β) (hQ : 1 ≤ Q)
    (hP : 1 ≤ P) (hq : 0 < q) (hqP : 1 / q = P)
    (hK₀1 : 1 ≤ K₀) (hK₀ : K₀ ≤ Q) (hA0 : 0 ≤ A) (hA : A ≤ Q) (hd0 : 0 < d) (hdQ : 1 / d ≤ Q)
    (hDn0 : 0 ≤ Dn) (hDn : Dn ≤ (813 * Q * P) ^ 2) :
    (4 * tubeKD (K₀ + 4 * A / d ^ 2) q b β (d / 2) Dn * (2 * (1 + 8 / q) ^ 2) ^ β) *
        2 ^ (1 + b) ≤
      (4 * 5 * 9 ^ (1 + b) * 8 ^ β * 64 * 813 ^ 2 * 8 * 162 ^ β * 2 ^ (1 + b)) *
        (Q ^ 8 * P ^ (3 + b + 2 * β)) := by
  have hP0 : 0 < P := by linarith
  have hQ0 : 0 < Q := by linarith
  have hid : 0 < 1 / d := by positivity
  -- the factors
  have hK' : K₀ + 4 * A / d ^ 2 ≤ 5 * Q ^ 3 := by
    have e : 4 * A / d ^ 2 = 4 * A * (1 / d) ^ 2 := by field_simp
    have h1 : A * (1 / d) ^ 2 ≤ Q * Q ^ 2 :=
      mul_le_mul hA (pow_le_pow_left₀ hid.le hdQ 2) (by positivity) hQ0.le
    have h2 : Q ≤ Q ^ 3 := by
      calc Q = Q ^ 1 := (pow_one Q).symm
        _ ≤ Q ^ 3 := pow_le_pow_right₀ hQ (by norm_num)
    rw [e]
    nlinarith
  have hK'0 : 0 ≤ K₀ + 4 * A / d ^ 2 := by positivity
  have h9 : (9 / q) ^ (1 + b) = 9 ^ (1 + b) * P ^ (1 + b) := by
    rw [show 9 / q = 9 * P by rw [← hqP]; ring]
    exact Real.mul_rpow (by norm_num) hP0.le
  have hd3 : 1 / (d / 2) ^ 3 ≤ 8 * Q ^ 3 := by
    have e : 1 / (d / 2) ^ 3 = 8 * (1 / d) ^ 3 := by field_simp; norm_num
    rw [e]
    have := pow_le_pow_left₀ hid.le hdQ 3
    linarith
  have hbeta : (2 * (1 + 8 / q) ^ 2) ^ β ≤ 162 ^ β * P ^ (2 * β) := by
    have hle : 2 * (1 + 8 / q) ^ 2 ≤ 162 * P ^ (2 : ℝ) := by
      rw [show 8 / q = 8 * P by rw [← hqP]; ring, Real.rpow_two]
      nlinarith
    calc (2 * (1 + 8 / q) ^ 2) ^ β ≤ (162 * P ^ (2 : ℝ)) ^ β :=
          Real.rpow_le_rpow (by positivity) hle hβ.le
      _ = 162 ^ β * P ^ (2 * β) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hP0.le]
  have hexp : P ^ (3 + b + 2 * β) = P ^ (1 + b) * P ^ 2 * P ^ (2 * β) := by
    rw [show (3 + b + 2 * β) = (1 + b) + 2 + 2 * β by ring, Real.rpow_add hP0,
      Real.rpow_add hP0, Real.rpow_two]
  -- assemble
  unfold tubeKD
  have hrw : (4 * ((K₀ + 4 * A / d ^ 2) * (9 / q) ^ (1 + b) * 8 ^ β * 64 * Dn / (d / 2) ^ 3) *
      (2 * (1 + 8 / q) ^ 2) ^ β) * 2 ^ (1 + b) =
      4 * (K₀ + 4 * A / d ^ 2) * (9 / q) ^ (1 + b) * 8 ^ β * 64 * Dn * (1 / (d / 2) ^ 3) *
        (2 * (1 + 8 / q) ^ 2) ^ β * 2 ^ (1 + b) := by ring
  rw [hrw, h9, hexp]
  have h8 : (0 : ℝ) ≤ 8 ^ β := by positivity
  have h2b : (0 : ℝ) ≤ 2 ^ (1 + b) := by positivity
  have h9b : (0 : ℝ) ≤ 9 ^ (1 + b) * P ^ (1 + b) := by positivity
  calc 4 * (K₀ + 4 * A / d ^ 2) * (9 ^ (1 + b) * P ^ (1 + b)) * 8 ^ β * 64 * Dn *
        (1 / (d / 2) ^ 3) * (2 * (1 + 8 / q) ^ 2) ^ β * 2 ^ (1 + b)
      ≤ 4 * (5 * Q ^ 3) * (9 ^ (1 + b) * P ^ (1 + b)) * 8 ^ β * 64 * (813 * Q * P) ^ 2 *
        (8 * Q ^ 3) * (162 ^ β * P ^ (2 * β)) * 2 ^ (1 + b) := by
        gcongr
    _ = (4 * 5 * 9 ^ (1 + b) * 8 ^ β * 64 * 813 ^ 2 * 8 * 162 ^ β * 2 ^ (1 + b)) *
        (Q ^ 8 * (P ^ (1 + b) * P ^ 2 * P ^ (2 * β))) := by ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.sq_813_aux, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/TubeTwoEnds.lean:99-100, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem sq_813_aux {x : ℝ} (hx : 1 ≤ x) : (810 * x + 2) ^ 2 + 1 ≤ (813 * x) ^ 2 := by
  nlinarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.caseA_numerics, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/TubeTwoEnds.lean:102-225, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem caseA_numerics {b β ζ : ℝ} (hb : 0 < b) (hβ : 0 < β) (hζ : 0 < ζ) :
    ∃ η δ₁ : ℝ, 0 < η ∧ 0 < δ₁ ∧ δ₁ ≤ 1 / 2 ∧ 6 * η / β ≤ 1 / 2 ∧
    ∀ δ K₀ A d ι r Δs : ℝ, 0 < δ → δ ≤ δ₁ → 1 ≤ K₀ → K₀ ≤ δ ^ (-η) → 0 ≤ A → A ≤ δ ^ (-η) →
      δ ^ η ≤ d → 0 < r → ι ≤ K₀ * r → 0 < Δs → δ ≤ 9 / 8 * ι / Δs →
      (4 * tubeKD (K₀ + 4 * A / d ^ 2) (δ ^ (6 * η / β)) b β (d / 2)
          (⌈(18 * δ / (δ ^ (6 * η / β) * (r / (10 * (4 * Δs)))) + 2) ^ 2⌉₊ : ℝ) *
          (2 * (1 + 8 / δ ^ (6 * η / β)) ^ 2) ^ β) * 2 ^ (1 + b) ≤ δ ^ (-ζ) ∧
      4 ≤ δ ^ (-(ζ / 2)) ∧ 256 * A * (δ ^ (6 * η / β)) ^ β ≤ d ^ 4 ∧ δ ≤ δ ^ (6 * η / β) ∧
      δ ^ (6 * η / β) ≤ 1 := by
  set κ : ℝ := 8 + 6 * (3 + b + 2 * β) / β with hκ
  have hκpos : 0 < κ := by positivity
  set C : ℝ := 4 * 5 * 9 ^ (1 + b) * 8 ^ β * 64 * 813 ^ 2 * 8 * 162 ^ β * 2 ^ (1 + b) with hC
  have hCpos : 0 < C := by positivity
  set η : ℝ := min (ζ / (2 * κ)) (β / 12) with hη
  have hηpos : 0 < η := lt_min (by positivity) (by positivity)
  have hηκ : η * κ ≤ ζ / 2 := by
    have h1 : η ≤ ζ / (2 * κ) := min_le_left _ _
    calc η * κ ≤ ζ / (2 * κ) * κ := mul_le_mul_of_nonneg_right h1 hκpos.le
      _ = ζ / 2 := by field_simp
  have hθ : 6 * η / β ≤ 1 / 2 := by
    have h1 : η ≤ β / 12 := min_le_right _ _
    rw [div_le_iff₀ hβ]; linarith
  have hθ0 : 0 ≤ 6 * η / β := by positivity
  set δ₁ : ℝ := min (1 / 2) (min (C ^ (-(1 / (ζ / 2))))
    (min ((256 : ℝ) ^ (-(1 / η))) ((4 : ℝ) ^ (-(1 / (ζ / 2)))))) with hδ₁
  have hδ₁pos : 0 < δ₁ := by
    refine lt_min (by norm_num) (lt_min (Real.rpow_pos_of_pos hCpos _)
      (lt_min (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)))
  refine ⟨η, δ₁, hηpos, hδ₁pos, min_le_left _ _, hθ, ?_⟩
  intro δ K₀ A d ι r Δs hδ hδδ₁ hK₀1 hK₀ hA0 hA hdlo hr hιr hΔs hδι
  have hδ1 : δ ≤ 1 := by linarith [min_le_left (1 / 2 : ℝ) (min (C ^ (-(1 / (ζ / 2))))
    (min ((256 : ℝ) ^ (-(1 / η))) ((4 : ℝ) ^ (-(1 / (ζ / 2))))))]
  have hδC : δ ≤ C ^ (-(1 / (ζ / 2))) :=
    hδδ₁.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ256 : δ ≤ (256 : ℝ) ^ (-(1 / η)) :=
    hδδ₁.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ4 : δ ≤ (4 : ℝ) ^ (-(1 / (ζ / 2))) :=
    hδδ₁.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hCδ : C ≤ δ ^ (-(ζ / 2)) := le_rpow_neg_of_le_rpow hCpos (by positivity) hδ hδC
  have h256 : 256 ≤ δ ^ (-η) := le_rpow_neg_of_le_rpow (by norm_num) hηpos hδ hδ256
  have h4 : 4 ≤ δ ^ (-(ζ / 2)) := le_rpow_neg_of_le_rpow (by norm_num) (by positivity) hδ hδ4
  set θ : ℝ := 6 * η / β with hθdef
  set q : ℝ := δ ^ θ with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hδ _
  have hq1 : q ≤ 1 := Real.rpow_le_one hδ.le hδ1 hθ0
  have hδq : δ ≤ q := by
    have := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (show θ ≤ 1 by linarith)
    rwa [Real.rpow_one] at this
  set Q : ℝ := δ ^ (-η) with hQ
  set P : ℝ := δ ^ (-θ) with hP
  have hQ1 : 1 ≤ Q := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have hP1 : 1 ≤ P := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have hqP : 1 / q = P := by rw [hq, hP, Real.rpow_neg hδ.le, one_div]
  have hd0 : 0 < d := lt_of_lt_of_le (Real.rpow_pos_of_pos hδ _) hdlo
  have hdQ : 1 / d ≤ Q := by
    rw [hQ, Real.rpow_neg hδ.le, ← one_div]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hδ _) hdlo
  have hDn : (⌈(18 * δ / (q * (r / (10 * (4 * Δs)))) + 2) ^ 2⌉₊ : ℝ) ≤ (813 * Q * P) ^ 2 := by
    have hx : 18 * δ / (q * (r / (10 * (4 * Δs)))) ≤ 810 * Q * P := by
      have e : 18 * δ / (q * (r / (10 * (4 * Δs)))) = 720 * (δ * Δs) * (1 / q) / r := by
        field_simp; ring
      rw [e, hqP]
      have h1 : δ * Δs ≤ 9 / 8 * ι := by
        rw [le_div_iff₀ hΔs] at hδι; linarith
      have h2 : 720 * (δ * Δs) * P ≤ 810 * K₀ * r * P := by
        have : 720 * (δ * Δs) ≤ 810 * K₀ * r := by nlinarith
        exact mul_le_mul_of_nonneg_right this (by linarith)
      rw [div_le_iff₀ hr]
      have h3 : 810 * K₀ * r * P ≤ 810 * Q * P * r := by
        have := mul_le_mul_of_nonneg_right hK₀ (show 0 ≤ 810 * r * P by positivity)
        linarith
      linarith
    have hx0 : 0 ≤ 18 * δ / (q * (r / (10 * (4 * Δs)))) := by positivity
    have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (18 * δ / (q * (r / (10 * (4 * Δs)))) + 2) ^ 2
      by positivity)
    have hQP : 1 ≤ Q * P := one_le_mul_of_one_le_of_one_le hQ1 hP1
    have hsq : (18 * δ / (q * (r / (10 * (4 * Δs)))) + 2) ^ 2 ≤ (810 * Q * P + 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h813 := sq_813_aux hQP
    have e1 : 810 * Q * P = 810 * (Q * P) := by ring
    have e2 : 813 * Q * P = 813 * (Q * P) := by ring
    rw [e1] at hsq; rw [e2]
    linarith
  have hcore := numerics_core (b := b) (β := β) (K₀ := K₀) (A := A) (d := d) hβ hQ1 hP1 hq0 hqP
    hK₀1 hK₀ hA0 hA hd0 hdQ (by positivity) hDn
  have hpow : Q ^ 8 * P ^ (3 + b + 2 * β) = δ ^ (-(η * κ)) := by
    rw [hQ, hP, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le, ← Real.rpow_mul hδ.le,
      ← Real.rpow_add hδ]
    congr 1
    rw [hκ, hθdef]; field_simp; ring
  have hmono : δ ^ (-(η * κ)) ≤ δ ^ (-(ζ / 2)) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  refine ⟨?_, h4, ?_, hδq, hq1⟩
  · calc _ ≤ C * (Q ^ 8 * P ^ (3 + b + 2 * β)) := hcore
      _ ≤ δ ^ (-(ζ / 2)) * δ ^ (-(ζ / 2)) := by
          rw [hpow]
          exact mul_le_mul hCδ hmono (Real.rpow_pos_of_pos hδ _).le (Real.rpow_pos_of_pos hδ _).le
      _ = δ ^ (-ζ) := by rw [← Real.rpow_add hδ]; ring_nf
  · have hqb : q ^ β = δ ^ (6 * η) := by
      rw [hq, ← Real.rpow_mul hδ.le, hθdef]; congr 1; field_simp
    rw [hqb]
    have hd4 : δ ^ (4 * η) ≤ d ^ 4 := by
      rw [show 4 * η = η * (4 : ℕ) by push_cast; ring, Real.rpow_mul hδ.le, Real.rpow_natCast]
      exact pow_le_pow_left₀ (Real.rpow_pos_of_pos hδ _).le hdlo 4
    have hsplit : δ ^ (6 * η) = δ ^ η * δ ^ η * δ ^ (4 * η) := by
      rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]; ring_nf
    have hAη : A * δ ^ η ≤ 1 := by
      have : A * δ ^ η ≤ δ ^ (-η) * δ ^ η :=
        mul_le_mul_of_nonneg_right hA (Real.rpow_pos_of_pos hδ _).le
      rw [← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero] at this
      exact this
    have h256η : 256 * δ ^ η ≤ 1 := by
      have : 256 * δ ^ η ≤ δ ^ (-η) * δ ^ η :=
        mul_le_mul_of_nonneg_right h256 (Real.rpow_pos_of_pos hδ _).le
      rw [← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero] at this
      exact this
    rw [hsplit]
    have hp1 : 0 ≤ δ ^ η := (Real.rpow_pos_of_pos hδ _).le
    have hp4 : 0 ≤ δ ^ (4 * η) := (Real.rpow_pos_of_pos hδ _).le
    calc 256 * A * (δ ^ η * δ ^ η * δ ^ (4 * η))
        = (A * δ ^ η) * (256 * δ ^ η) * δ ^ (4 * η) := by ring
      _ ≤ 1 * 1 * δ ^ (4 * η) := by gcongr
      _ = δ ^ (4 * η) := by ring
      _ ≤ d ^ 4 := hd4

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.Meets, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Bridge.lean:31-33, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The line `l` meets the column at `x` up to `δ`. -/
def Meets (Yc : ℝ → Finset ℝ) (δ : ℝ) (x : ℝ) (l : ℝ × ℝ) : Prop :=
  ∃ y ∈ Yc x, |lineHeight l x - y| ≤ δ

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.hgt, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Charts.lean:20-21, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Copied from workspace o222, branch x0658 (commit 1206391), Charts.lean; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Set Metric
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The heights of the line with codes `w` at position `τ`. -/
def hgt (w : ℝ × ℝ) (τ : ℝ) : ℝ := (1 - τ) * w.1 + τ * w.2

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.tubeKD_bounds, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/BridgeThin.lean:34-84, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem tubeKD_bounds {K₀ q b β d D : ℝ} (hK₀ : 1 ≤ K₀) (hq : 0 < q) (hq1 : q ≤ 1) (hb : 0 < b)
    (hβ : 0 ≤ β) (hd : 0 < d) (hd1 : d ≤ 1) (hD : 1 ≤ D) :
    K₀ * (9 / q) ^ (1 + b) * (64 * D / d ^ 3) ≤ tubeKD K₀ q b β d D ∧
    K₀ * (64 * D / d ^ 3) ≤ tubeKD K₀ q b β d D ∧
    K₀ * 8 ^ β * (64 * D / d ^ 2) ≤ tubeKD K₀ q b β d D ∧
    16 * D / d ≤ tubeKD K₀ q b β d D ∧ 1 ≤ tubeKD K₀ q b β d D := by
  have h9q : 1 ≤ 9 / q := by rw [le_div_iff₀ hq]; linarith
  have hA : 1 ≤ (9 / q) ^ (1 + b) := Real.one_le_rpow h9q (by linarith)
  have hB : 1 ≤ (8 : ℝ) ^ β := Real.one_le_rpow (by norm_num) hβ
  have hd3 : 0 < d ^ 3 := by positivity
  have hd2 : 0 < d ^ 2 := by positivity
  have hd32 : d ^ 3 ≤ d ^ 2 := by nlinarith
  have hd21 : d ^ 2 ≤ d := by nlinarith
  have hT : tubeKD K₀ q b β d D = K₀ * (9 / q) ^ (1 + b) * 8 ^ β * (64 * D / d ^ 3) := by
    unfold tubeKD; ring
  have hX : 0 ≤ 64 * D / d ^ 3 := by positivity
  have hAB : 1 ≤ (9 / q) ^ (1 + b) * 8 ^ β := one_le_mul_of_one_le_of_one_le hA hB
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hT]
    have e : K₀ * (9 / q) ^ (1 + b) * 8 ^ β * (64 * D / d ^ 3) =
        (K₀ * (9 / q) ^ (1 + b) * (64 * D / d ^ 3)) * 8 ^ β := by ring
    rw [e]; exact le_mul_of_one_le_right (by positivity) hB
  · rw [hT]
    have e : K₀ * (9 / q) ^ (1 + b) * 8 ^ β * (64 * D / d ^ 3) =
        (K₀ * (64 * D / d ^ 3)) * ((9 / q) ^ (1 + b) * 8 ^ β) := by ring
    rw [e]; exact le_mul_of_one_le_right (by positivity) hAB
  · rw [hT]
    have h1 : 64 * D / d ^ 2 ≤ 64 * D / d ^ 3 :=
      div_le_div_of_nonneg_left (by positivity) hd3 hd32
    have h2 : K₀ * 8 ^ β * (64 * D / d ^ 2) ≤ K₀ * 8 ^ β * (64 * D / d ^ 3) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have e : K₀ * (9 / q) ^ (1 + b) * 8 ^ β * (64 * D / d ^ 3) =
        (K₀ * 8 ^ β * (64 * D / d ^ 3)) * (9 / q) ^ (1 + b) := by ring
    rw [e]
    exact h2.trans (le_mul_of_one_le_right (by positivity) hA)
  · rw [hT]
    have h1 : 16 * D / d ≤ 64 * D / d ^ 3 := by
      rw [div_le_div_iff₀ hd hd3]; nlinarith
    have hKAB : 1 ≤ K₀ * ((9 / q) ^ (1 + b) * 8 ^ β) := one_le_mul_of_one_le_of_one_le hK₀ hAB
    have e : K₀ * (9 / q) ^ (1 + b) * 8 ^ β * (64 * D / d ^ 3) =
        (64 * D / d ^ 3) * (K₀ * ((9 / q) ^ (1 + b) * 8 ^ β)) := by ring
    rw [e]
    exact h1.trans (le_mul_of_one_le_right hX hKAB)
  · rw [hT]
    have h1 : 1 ≤ 64 * D / d ^ 3 := by
      rw [le_div_iff₀ hd3]; nlinarith
    have hKAB : 1 ≤ K₀ * ((9 / q) ^ (1 + b) * 8 ^ β) := one_le_mul_of_one_le_of_one_le hK₀ hAB
    have e : K₀ * (9 / q) ^ (1 + b) * 8 ^ β * (64 * D / d ^ 3) =
        (64 * D / d ^ 3) * (K₀ * ((9 / q) ^ (1 + b) * 8 ^ β)) := by ring
    rw [e]
    exact h1.trans (le_mul_of_one_le_right hX hKAB)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.graph_square_expansion, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GraphSquareExpansion.lean:16-193, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nonconcentrated_dot_products
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nonconcentrated_dot_products
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- A nearly full graph in two small separated coordinate sets expands in
some positively nonconcentrated direction, assuming only a square-count
Frostman exponent greater than one for the graph itself. The dense subset
whose projection expands may depend on the direction. -/
theorem graph_square_expansion (ε b β : ℝ) (hε : 0 < ε) (hb : 0 < b) (hβ : 0 < β) :
    ∃ η δ₀ : ℝ, 0 < η ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ α γ τ C : ℝ, 0 < δ → δ ≤ δ₀ → 0 ≤ α → α ≤ 1 - ε →
        1 + b ≤ γ → β ≤ τ → 1 ≤ C → C ≤ δ ^ (-η) →
        ∀ (G : Finset (ℝ × ℝ)) (S : Finset ℝ), G.Nonempty → S.Nonempty →
          (∀ p ∈ G, |p.1| ≤ 4 ∧ |p.2| ≤ 4) →
          RectangleFrostman δ C γ G → Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman δ C τ S →
          (∀ t ∈ S, t ∈ Set.Icc (0 : ℝ) 1) →
          (∀ a ∈ G.image Prod.fst, ∀ a' ∈ G.image Prod.fst, a ≠ a' → δ ≤ dist a a') →
          (∀ a ∈ G.image Prod.snd, ∀ a' ∈ G.image Prod.snd, a ≠ a' → δ ≤ dist a a') →
          ((G.image Prod.fst).card : ℝ) ≤ δ ^ (-α - η) →
          ((G.image Prod.snd).card : ℝ) ≤ δ ^ (-α - η) →
          δ ^ (η - 2 * α) ≤ (G.card : ℝ) →
          ∃ t ∈ S, ∀ H : Finset (ℝ × ℝ), H ⊆ G →
            δ ^ η * (G.card : ℝ) ≤ (H.card : ℝ) →
            Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.CoverLower δ ((fun p : ℝ × ℝ => p.1 + t * p.2) '' (↑H : Set (ℝ × ℝ)))
              (δ ^ (-α - η)) := by
  exact Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP.graph_square_expansion
    ε b β hε hb hβ


end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.wz_square_frostman_graph_projection, obligation o223, Submission/Obl/wz_square_frostman_graph_projection.lean:15-58, lib da2150fe199f.
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem Submission.Lib.BR3AffineGain.Furstenberg.Bush.Global.wz_square_frostman_graph_projection : ∀ e b β : ℝ, 0 < e → 0 < b → 0 < β → ∃ ζ δ₀ : ℝ, 0 < ζ ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ α C : ℝ, 0 < δ → δ ≤ δ₀ → 0 ≤ α → α ≤ 1 - e → 1 ≤ C → C ≤ δ ^ (-ζ) → ∀ (G : Set (ℝ × ℝ)) (S : Set ℝ), G.Finite → G.Nonempty → S.Finite → S.Nonempty → (∀ p ∈ G, |p.1| ≤ 4 ∧ |p.2| ≤ 4) → (∀ x y ρ : ℝ, δ ≤ ρ → ({p ∈ G | dist p.1 x ≤ ρ ∧ dist p.2 y ≤ ρ}.ncard : ℝ) ≤ C * ρ ^ (1 + b) * G.ncard) → (∀ x ρ : ℝ, δ ≤ ρ → ((S ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ C * ρ ^ β * S.ncard) → (∀ t ∈ S, t ∈ Set.Icc (0 : ℝ) 1) → (∀ a ∈ Prod.fst '' G, ∀ a' ∈ Prod.fst '' G, a ≠ a' → δ ≤ dist a a') → (∀ a ∈ Prod.snd '' G, ∀ a' ∈ Prod.snd '' G, a ≠ a' → δ ≤ dist a a') → ((Prod.fst '' G).ncard : ℝ) ≤ δ ^ (-α - ζ) → ((Prod.snd '' G).ncard : ℝ) ≤ δ ^ (-α - ζ) → δ ^ (ζ - 2 * α) ≤ (G.ncard : ℝ) → ∃ t ∈ S, ∀ H : Set (ℝ × ℝ), H ⊆ G → δ ^ ζ * G.ncard ≤ (H.ncard : ℝ) → ∀ (m : ℕ) (cc : Fin m → ℝ), (fun p : ℝ × ℝ => p.1 + t * p.2) '' H ⊆ (⋃ j, Metric.closedBall (cc j) δ) → δ ^ (-α - ζ) ≤ (m : ℝ) := by
  classical
  intro e b β he hb hβ
  obtain ⟨ζ, δ₀, hζ, hδ₀, hδ₀1, hproject⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_square_frostman_graph_projection.SP.graph_square_expansion e b β he hb hβ
  refine ⟨ζ, δ₀, hζ, hδ₀, hδ₀1, ?_⟩
  intro δ α C hδ hδsmall hα hαmax hC hCmax G S hGfin hGne hSfin hSne
    hbound hGF hSF hSunit hAsep hBsep hAc hBc hGc
  lift G to Finset (ℝ × ℝ) using hGfin
  lift S to Finset ℝ using hSfin
  have hGF' : Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP.RectangleFrostman
      δ C (1 + b) G := by
    intro x y ρ hρ
    have hh := hGF x y ρ hρ
    have heq : {p ∈ (↑G : Set (ℝ × ℝ)) | dist p.1 x ≤ ρ ∧ dist p.2 y ≤ ρ} =
        ↑(G.filter (fun p => dist p.1 x ≤ ρ ∧ dist p.2 y ≤ ρ)) := by
      ext p
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
    rw [heq, Set.ncard_coe_finset, Set.ncard_coe_finset] at hh
    exact hh
  have hSF' : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman
      δ C β S := by
    intro x ρ hρ
    have hh := hSF x ρ hρ
    have heq : (↑S : Set ℝ) ∩ Metric.closedBall x ρ =
        ↑(S.filter (fun t => dist t x ≤ ρ)) := by
      ext t
      simp only [Set.mem_inter_iff, Finset.mem_coe, Metric.mem_closedBall, Finset.mem_filter]
    rw [heq, Set.ncard_coe_finset, Set.ncard_coe_finset] at hh
    exact hh
  obtain ⟨t, ht, hexpand⟩ := hproject δ α (1 + b) β C hδ hδsmall hα hαmax
    le_rfl le_rfl hC hCmax G S
    (by simpa only [Finset.coe_nonempty] using hGne)
    (by simpa only [Finset.coe_nonempty] using hSne)
    hbound hGF' hSF' hSunit
    (by simpa only [← Finset.coe_image, Finset.mem_coe] using hAsep)
    (by simpa only [← Finset.coe_image, Finset.mem_coe] using hBsep)
    (by simpa only [← Finset.coe_image, Set.ncard_coe_finset] using hAc)
    (by simpa only [← Finset.coe_image, Set.ncard_coe_finset] using hBc)
    (by simpa only [Set.ncard_coe_finset] using hGc)
  refine ⟨t, ht, ?_⟩
  intro H hHG hH m cc hcover
  lift H to Finset (ℝ × ℝ) using G.finite_toSet.subset hHG
  exact hexpand H hHG (by simpa only [Set.ncard_coe_finset] using hH) m cc hcover




-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.graph_data_false, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Contradiction.lean:21-55, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Graph data at a small scale contradict the accepted projection theorem. -/
theorem graph_data_false {e b β : ℝ} (he : 0 < e) (hb : 0 < b) (hβ : 0 < β) :
    ∃ ζ δ₀ : ℝ, 0 < ζ ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ¬ ∃ α C : ℝ, 0 ≤ α ∧ α ≤ 1 - e ∧ 1 ≤ C ∧ C ≤ δ ^ (-ζ) ∧
        ∃ (G : Set (ℝ × ℝ)) (S : Set ℝ), G.Finite ∧ G.Nonempty ∧ S.Finite ∧ S.Nonempty ∧
          (∀ p ∈ G, |p.1| ≤ 4 ∧ |p.2| ≤ 4) ∧
          (∀ x y ρ : ℝ, δ ≤ ρ →
            ({p ∈ G | dist p.1 x ≤ ρ ∧ dist p.2 y ≤ ρ}.ncard : ℝ) ≤ C * ρ ^ (1 + b) * G.ncard) ∧
          (∀ x ρ : ℝ, δ ≤ ρ → ((S ∩ Metric.closedBall x ρ).ncard : ℝ) ≤ C * ρ ^ β * S.ncard) ∧
          (∀ t ∈ S, t ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ a ∈ Prod.fst '' G, ∀ a' ∈ Prod.fst '' G, a ≠ a' → δ ≤ dist a a') ∧
          (∀ a ∈ Prod.snd '' G, ∀ a' ∈ Prod.snd '' G, a ≠ a' → δ ≤ dist a a') ∧
          ((Prod.fst '' G).ncard : ℝ) ≤ δ ^ (-α - ζ) ∧
          ((Prod.snd '' G).ncard : ℝ) ≤ δ ^ (-α - ζ) ∧
          δ ^ (ζ - 2 * α) ≤ (G.ncard : ℝ) ∧
          (∀ t ∈ S, ∃ H : Set (ℝ × ℝ), H ⊆ G ∧ δ ^ ζ * G.ncard ≤ (H.ncard : ℝ) ∧
            ∃ (m : ℕ) (cc : Fin m → ℝ),
              (fun p : ℝ × ℝ => p.1 + t * p.2) '' H ⊆ (⋃ j, Metric.closedBall (cc j) δ) ∧
              (m : ℝ) ≤ δ ^ (-α - ζ / 2)) := by
  obtain ⟨ζ, δ₀, hζ, hδ₀, hδ₀1, hproject⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.Global.wz_square_frostman_graph_projection e b β he hb hβ
  refine ⟨ζ, min δ₀ (1 / 2), hζ, lt_min hδ₀ (by norm_num), (min_le_right _ _).trans (by norm_num),
    ?_⟩
  intro δ hδ hδδ₀
  rintro ⟨α, C, hα, hαmax, hC, hCmax, G, S, hGfin, hGne, hSfin, hSne, hGbound, hGsquare,
    hScount, hSunit, hAsep, hBsep, hAsize, hBsize, hGsize, hsmallproj⟩
  obtain ⟨t, ht, hlarge⟩ :=
    hproject δ α C hδ (hδδ₀.trans (min_le_left _ _)) hα hαmax hC hCmax G S hGfin hGne hSfin hSne
      hGbound hGsquare hScount hSunit hAsep hBsep hAsize hBsize hGsize
  obtain ⟨H, hHG, hHdense, m, cc, hcover, hm⟩ := hsmallproj t ht
  have hlower := hlarge H hHG hHdense m cc hcover
  have hδ1 : δ < 1 := lt_of_le_of_lt (hδδ₀.trans (min_le_right _ _)) (by norm_num)
  have hstrict : δ ^ (-α - ζ / 2) < δ ^ (-α - ζ) :=
    Real.rpow_lt_rpow_of_exponent_gt hδ hδ1 (by linarith)
  exact (not_lt_of_ge hlower) (hm.trans_lt hstrict)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.chartMap, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Charts.lean:30-35, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Copied from workspace o222, branch x0658 (commit 1206391), Charts.lean; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Set Metric
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The signed coordinate swaps. -/
def chartMap : Fin 4 → ℝ × ℝ → ℝ × ℝ
  | 0, w => (w.1, w.2)
  | 1, w => (w.2, w.1)
  | 2, w => (w.2, -w.1)
  | 3, w => (w.1, -w.2)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.chartMap_bound, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Charts.lean:204-206, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Copied from workspace o222, branch x0658 (commit 1206391), Charts.lean; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Set Metric
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma chartMap_bound (c : Fin 4) {w : ℝ × ℝ} (h : |w.1| ≤ 7 / 2 ∧ |w.2| ≤ 7 / 2) :
    |(chartMap c w).1| ≤ 7 / 2 ∧ |(chartMap c w).2| ≤ 7 / 2 := by
  fin_cases c <;> simp only [chartMap, abs_neg] <;> first | exact h | exact ⟨h.2, h.1⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.chartMap_dist, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Charts.lean:140-145, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Copied from workspace o222, branch x0658 (commit 1206391), Charts.lean; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Set Metric
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma chartMap_dist (c : Fin 4) (w w' : ℝ × ℝ) :
    dist (chartMap c w) (chartMap c w') = dist w w' := by
  fin_cases c <;> simp only [chartMap, Prod.dist_eq, Real.dist_eq]
  · rw [max_comm]
  · rw [max_comm, show -w.1 - -w'.1 = -(w.1 - w'.1) by ring, abs_neg]
  · rw [show -w.2 - -w'.2 = -(w.2 - w'.2) by ring, abs_neg]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.chartMap_fibers, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Charts.lean:166-194, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Copied from workspace o222, branch x0658 (commit 1206391), Charts.lean; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Set Metric
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Fibers of chart coordinates. -/
lemma chartMap_fibers (c : Fin 4) {δ F : ℝ} (W : Finset (ℝ × ℝ)) (Y0 Y1 : Finset ℝ)
    (hY0 : (Y0.card : ℝ) ≤ F) (hY1 : (Y1.card : ℝ) ≤ F)
    (hW0 : ∀ w ∈ W, ∃ y ∈ Y0, |w.1 - y| ≤ δ) (hW1 : ∀ w ∈ W, ∃ y ∈ Y1, |w.2 - y| ≤ δ) :
    ∃ Z0 Z1 : Finset ℝ, (Z0.card : ℝ) ≤ F ∧ (Z1.card : ℝ) ≤ F ∧
      (∀ w ∈ W, ∃ y ∈ Z0, |(chartMap c w).1 - y| ≤ δ) ∧
      (∀ w ∈ W, ∃ y ∈ Z1, |(chartMap c w).2 - y| ≤ δ) := by
  classical
  have hneg : ∀ (Y : Finset ℝ), (∀ w ∈ W, ∃ y ∈ Y, |w.1 - y| ≤ δ) →
      ∀ w ∈ W, ∃ y ∈ Y.image Neg.neg, |-w.1 - y| ≤ δ := by
    intro Y hY w hw
    obtain ⟨y, hy, h⟩ := hY w hw
    refine ⟨-y, Finset.mem_image_of_mem _ hy, ?_⟩
    rw [show -w.1 - -y = -(w.1 - y) by ring, abs_neg]; exact h
  have hneg2 : ∀ (Y : Finset ℝ), (∀ w ∈ W, ∃ y ∈ Y, |w.2 - y| ≤ δ) →
      ∀ w ∈ W, ∃ y ∈ Y.image Neg.neg, |-w.2 - y| ≤ δ := by
    intro Y hY w hw
    obtain ⟨y, hy, h⟩ := hY w hw
    refine ⟨-y, Finset.mem_image_of_mem _ hy, ?_⟩
    rw [show -w.2 - -y = -(w.2 - y) by ring, abs_neg]; exact h
  have hc0 : ((Y0.image Neg.neg).card : ℝ) ≤ F :=
    le_trans (by exact_mod_cast Finset.card_image_le) hY0
  have hc1 : ((Y1.image Neg.neg).card : ℝ) ≤ F :=
    le_trans (by exact_mod_cast Finset.card_image_le) hY1
  fin_cases c <;> simp only [chartMap]
  · exact ⟨Y0, Y1, hY0, hY1, hW0, hW1⟩
  · exact ⟨Y1, Y0, hY1, hY0, hW1, hW0⟩
  · exact ⟨Y1, Y0.image Neg.neg, hY1, hc0, hW1, hneg Y0 hW0⟩
  · exact ⟨Y0, Y1.image Neg.neg, hY0, hc1, hW0, hneg2 Y1 hW1⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.chartMap_injective, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Charts.lean:147-151, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Copied from workspace o222, branch x0658 (commit 1206391), Charts.lean; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Set Metric
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma chartMap_injective (c : Fin 4) : Function.Injective (chartMap c) := by
  intro w w' h
  have := chartMap_dist c w w'
  rw [h, dist_self] at this
  exact dist_eq_zero.mp this.symm

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.chartMap_square, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Charts.lean:153-164, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Copied from workspace o222, branch x0658 (commit 1206391), Charts.lean; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Set Metric
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The preimage of a coordinate square under a chart map is a coordinate square. -/
lemma chartMap_square (c : Fin 4) (x y ρ : ℝ) :
    ∃ x' y' : ℝ, ∀ w : ℝ × ℝ,
      (|(chartMap c w).1 - x| ≤ ρ ∧ |(chartMap c w).2 - y| ≤ ρ) ↔
        (|w.1 - x'| ≤ ρ ∧ |w.2 - y'| ≤ ρ) := by
  fin_cases c <;> simp only [chartMap]
  · exact ⟨x, y, fun w => Iff.rfl⟩
  · exact ⟨y, x, fun w => And.comm⟩
  · refine ⟨-y, x, fun w => ?_⟩
    rw [show -w.1 - y = -(w.1 - -y) by ring, abs_neg, And.comm]
  · refine ⟨x, -y, fun w => ?_⟩
    rw [show -w.2 - y = -(w.2 - -y) by ring, abs_neg]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.chartScale, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Charts.lean:44-49, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Copied from workspace o222, branch x0658 (commit 1206391), Charts.lean; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Set Metric
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The interpolation factor in each chart. -/
def chartScale : Fin 4 → ℝ → ℝ
  | 0, τ => 1 - τ
  | 1, τ => τ
  | 2, τ => τ
  | 3, τ => 1 - τ

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.region, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Charts.lean:23-28, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Copied from workspace o222, branch x0658 (commit 1206391), Charts.lean; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Set Metric
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The four regions: `0 : [0,1/2]`, `1 : (1/2,1]`, `2 : (1,∞)`, `3 : (-∞,0)`. -/
def region : Fin 4 → ℝ → Prop
  | 0, τ => 0 ≤ τ ∧ τ ≤ 1 / 2
  | 1, τ => 1 / 2 < τ ∧ τ ≤ 1
  | 2, τ => 1 < τ
  | 3, τ => τ < 0

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.chartScale_ge, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Charts.lean:60-62, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Copied from workspace o222, branch x0658 (commit 1206391), Charts.lean; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Set Metric
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma chartScale_ge (c : Fin 4) {τ : ℝ} (h : region c τ) : 1 / 2 ≤ chartScale c τ := by
  fin_cases c <;> simp only [region, chartScale] at h ⊢ <;>
    first | linarith [h.1, h.2] | linarith [h]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.chartSlope, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Charts.lean:37-42, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Copied from workspace o222, branch x0658 (commit 1206391), Charts.lean; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Set Metric
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The slope parameter in each chart. -/
noncomputable def chartSlope : Fin 4 → ℝ → ℝ
  | 0, τ => τ / (1 - τ)
  | 1, τ => (1 - τ) / τ
  | 2, τ => (τ - 1) / τ
  | 3, τ => -τ / (1 - τ)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.chartSlope_dist, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Charts.lean:99-138, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Copied from workspace o222, branch x0658 (commit 1206391), Charts.lean; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Set Metric
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Inverse Lipschitz bound for the slope on a bounded part of a region. -/
lemma chartSlope_dist (c : Fin 4) {B τ τ' : ℝ} (hB : 1 ≤ B) (h : region c τ)
    (h' : region c τ') (hb : |τ| ≤ B) (hb' : |τ'| ≤ B) :
    |τ - τ'| ≤ (1 + B) ^ 2 * |chartSlope c τ - chartSlope c τ'| := by
  rw [abs_le] at hb hb'
  have hBB : (1 : ℝ) ≤ (1 + B) ^ 2 := by nlinarith
  fin_cases c <;> simp only [region] at h h' <;> simp only [chartSlope]
  · have h1 : 0 < 1 - τ := by linarith [h.2]
    have h1' : 0 < 1 - τ' := by linarith [h'.2]
    have e : τ / (1 - τ) - τ' / (1 - τ') = (τ - τ') / ((1 - τ) * (1 - τ')) := by
      field_simp; ring
    rw [e, abs_div, abs_of_pos (mul_pos h1 h1')]
    have hp : (1 - τ) * (1 - τ') ≤ 1 := by nlinarith [h.1, h'.1]
    rw [mul_div_assoc']
    rw [le_div_iff₀ (mul_pos h1 h1')]
    nlinarith [abs_nonneg (τ - τ')]
  · have h1 : 0 < τ := by linarith [h.1]
    have h1' : 0 < τ' := by linarith [h'.1]
    have e : (1 - τ) / τ - (1 - τ') / τ' = (τ' - τ) / (τ * τ') := by
      field_simp; ring
    rw [e, abs_div, abs_of_pos (mul_pos h1 h1'), abs_sub_comm τ' τ]
    have hp : τ * τ' ≤ 1 := by nlinarith [h.2, h'.2]
    rw [mul_div_assoc', le_div_iff₀ (mul_pos h1 h1')]
    nlinarith [abs_nonneg (τ - τ')]
  · have h1 : 0 < τ := by linarith
    have h1' : 0 < τ' := by linarith
    have e : (τ - 1) / τ - (τ' - 1) / τ' = (τ - τ') / (τ * τ') := by
      field_simp; ring
    rw [e, abs_div, abs_of_pos (mul_pos h1 h1')]
    have hp : τ * τ' ≤ (1 + B) ^ 2 := by nlinarith
    rw [mul_div_assoc', le_div_iff₀ (mul_pos h1 h1')]
    nlinarith [abs_nonneg (τ - τ')]
  · have h1 : 0 < 1 - τ := by linarith
    have h1' : 0 < 1 - τ' := by linarith
    have e : -τ / (1 - τ) - -τ' / (1 - τ') = (τ' - τ) / ((1 - τ) * (1 - τ')) := by
      field_simp; ring
    rw [e, abs_div, abs_of_pos (mul_pos h1 h1'), abs_sub_comm τ' τ]
    have hp : (1 - τ) * (1 - τ') ≤ (1 + B) ^ 2 := by nlinarith
    rw [mul_div_assoc', le_div_iff₀ (mul_pos h1 h1')]
    nlinarith [abs_nonneg (τ - τ')]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.chartSlope_mem, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Charts.lean:79-97, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Copied from workspace o222, branch x0658 (commit 1206391), Charts.lean; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Set Metric
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma chartSlope_mem (c : Fin 4) {τ : ℝ} (h : region c τ) :
    chartSlope c τ ∈ Icc (0 : ℝ) 1 := by
  fin_cases c <;> simp only [region] at h <;> simp only [chartSlope, mem_Icc]
  · have h1 : 0 < 1 - τ := by linarith [h.2]
    constructor
    · exact div_nonneg h.1 h1.le
    · rw [div_le_one h1]; linarith [h.2]
  · have h1 : 0 < τ := by linarith [h.1]
    constructor
    · exact div_nonneg (by linarith [h.2]) h1.le
    · rw [div_le_one h1]; linarith [h.1]
  · have h1 : 0 < τ := by linarith
    constructor
    · exact div_nonneg (by linarith) h1.le
    · rw [div_le_one h1]; linarith
  · have h1 : 0 < 1 - τ := by linarith
    constructor
    · exact div_nonneg (by linarith) h1.le
    · rw [div_le_one h1]; linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.chart_identity, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Charts.lean:64-77, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Copied from workspace o222, branch x0658 (commit 1206391), Charts.lean; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Set Metric
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma chart_identity (c : Fin 4) {τ : ℝ} (h : region c τ) (w : ℝ × ℝ) :
    hgt w τ = chartScale c τ * ((chartMap c w).1 + chartSlope c τ * (chartMap c w).2) := by
  fin_cases c <;> simp only [region] at h <;>
    simp only [hgt, chartScale, chartMap, chartSlope]
  · have : (1 - τ) ≠ 0 := by linarith [h.2]
    field_simp
  · have : τ ≠ 0 := by linarith [h.1]
    field_simp
    ring
  · have : τ ≠ 0 := by linarith
    field_simp
    ring
  · have : (1 - τ) ≠ 0 := by linarith
    field_simp

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.rd, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Rounding.lean:14-15, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Copied from workspace o222, branch x0658 (commit 1206391), Rounding.lean; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Rounding down to the grid `δ ℤ`. -/
noncomputable def rd (δ x : ℝ) : ℝ := (⌊x / δ⌋ : ℝ) * δ

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.lt_rd_add, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Rounding.lean:25-29, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Copied from workspace o222, branch x0658 (commit 1206391), Rounding.lean; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma lt_rd_add {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : x < rd δ x + δ := by
  have h := Int.lt_floor_add_one (x / δ)
  have := mul_lt_mul_of_pos_right h hδ
  rw [div_mul_cancel₀ x hδ.ne', add_mul, one_mul] at this
  exact this

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.rd_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Rounding.lean:20-23, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Copied from workspace o222, branch x0658 (commit 1206391), Rounding.lean; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma rd_le {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : rd δ x ≤ x := by
  have h := Int.floor_le (x / δ)
  have := mul_le_mul_of_nonneg_right h hδ.le
  rwa [div_mul_cancel₀ x hδ.ne'] at this

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.abs_sub_rd_lt, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Rounding.lean:31-35, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Copied from workspace o222, branch x0658 (commit 1206391), Rounding.lean; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma abs_sub_rd_lt {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : |x - rd δ x| < δ := by
  have h1 := rd_le hδ x
  have h2 := lt_rd_add hδ x
  rw [abs_lt]
  constructor <;> linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.abs_rd_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Rounding.lean:37-42, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Copied from workspace o222, branch x0658 (commit 1206391), Rounding.lean; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma abs_rd_le {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : |rd δ x| ≤ |x| + δ := by
  have h := abs_sub_rd_lt hδ x
  have : |rd δ x| ≤ |x| + |x - rd δ x| := by
    calc |rd δ x| = |x - (x - rd δ x)| := by ring_nf
      _ ≤ |x| + |x - rd δ x| := abs_sub _ _
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.rd_mono, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Rounding.lean:55-58, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Copied from workspace o222, branch x0658 (commit 1206391), Rounding.lean; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma rd_mono {δ : ℝ} (hδ : 0 < δ) {x y : ℝ} (h : x ≤ y) : rd δ x ≤ rd δ y := by
  unfold rd
  have : ⌊x / δ⌋ ≤ ⌊y / δ⌋ := Int.floor_mono (div_le_div_of_nonneg_right h hδ.le)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hδ.le

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.rd_mem_three, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/Rounding.lean:60-87, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Copied from workspace o222, branch x0658 (commit 1206391), Rounding.lean; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Points within `δ` of `y` round to one of three grid points. -/
lemma rd_mem_three {δ : ℝ} (hδ : 0 < δ) {x y : ℝ} (h : |x - y| ≤ δ) :
    rd δ x ∈ ({rd δ (y - δ), rd δ (y - δ) + δ, rd δ (y - δ) + 2 * δ} : Finset ℝ) := by
  rw [abs_le] at h
  have hlo : rd δ (y - δ) ≤ rd δ x := rd_mono hδ (by linarith)
  have hk : ∃ k : ℤ, rd δ x - rd δ (y - δ) = (k : ℝ) * δ := by
    refine ⟨⌊x / δ⌋ - ⌊(y - δ) / δ⌋, ?_⟩
    simp only [rd, Int.cast_sub]
    ring
  obtain ⟨k, hk⟩ := hk
  have hup : rd δ x < rd δ (y - δ) + 3 * δ := by
    have h1 := rd_le hδ x
    have h2 := lt_rd_add hδ (y - δ)
    linarith
  have hk0 : (0 : ℝ) ≤ k * δ := by linarith
  have hk3 : (k : ℝ) * δ < 3 * δ := by linarith
  have hk0' : (0 : ℝ) ≤ k := by
    by_contra hc
    have hc' : (k : ℝ) < 0 := lt_of_not_ge hc
    nlinarith
  have hk3' : (k : ℝ) < 3 := by
    by_contra hc
    have hc' : (3 : ℝ) ≤ k := le_of_not_gt hc
    nlinarith
  have hk0'' : 0 ≤ k := by exact_mod_cast hk0'
  have hk3'' : k < 3 := by exact_mod_cast hk3'
  have hx : rd δ x = rd δ (y - δ) + (k : ℝ) * δ := by linarith
  interval_cases k <;> simp [hx]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.card_rd_image_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/ChartedEndgame.lean:43-65, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Copied from workspace o222, branch x0658 (commit 1206391), ChartedEndgame.lean; namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Set Metric
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The rounded first coordinates of points near a fiber of size `F` number at most `3F`. -/
lemma card_rd_image_le {δ : ℝ} (hδ : 0 < δ) {W : Finset (ℝ × ℝ)} (f : ℝ × ℝ → ℝ)
    (Y : Finset ℝ) (hY : ∀ w ∈ W, ∃ y ∈ Y, |f w - y| ≤ δ) :
    (W.image (fun w => rd δ (f w))).card ≤ 3 * Y.card := by
  classical
  have hsub : W.image (fun w => rd δ (f w)) ⊆
      Y.biUnion (fun y => ({rd δ (y - δ), rd δ (y - δ) + δ, rd δ (y - δ) + 2 * δ} :
        Finset ℝ)) := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y, hy, hwy⟩ := hY w hw
    exact Finset.mem_biUnion.mpr ⟨y, hy, rd_mem_three hδ hwy⟩
  calc (W.image (fun w => rd δ (f w))).card
      ≤ (Y.biUnion (fun y => ({rd δ (y - δ), rd δ (y - δ) + δ, rd δ (y - δ) + 2 * δ} :
          Finset ℝ))).card := Finset.card_le_card hsub
    _ ≤ ∑ y ∈ Y, ({rd δ (y - δ), rd δ (y - δ) + δ, rd δ (y - δ) + 2 * δ} :
          Finset ℝ).card := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ Y, 3 := by
        apply Finset.sum_le_sum
        intro y _
        exact (Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    _ = 3 * Y.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData

end WZAdaptation
