-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part11.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part10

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
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.collision_card_by_second_coordinates, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ScalarCollisionCounts.lean:11-25, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias collision_card_by_second_coordinates := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.collision_card_by_second_coordinates

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.real_separated_two_radius_card, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RealSeparatedCounts.lean:36-40, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias real_separated_two_radius_card := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.real_separated_two_radius_card

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.near_scalar_collision_count, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ScalarCollisionCounts.lean:27-86, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias near_scalar_collision_count := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.near_scalar_collision_count

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.relation_count_near_far, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/NearFarCounting.lean:26-68, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias relation_count_near_far := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.relation_count_near_far

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.small_projection_scalar_count, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/SmallProjectionScalars.lean:10-86, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias small_projection_scalar_count := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.small_projection_scalar_count

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.small_projection_family_cover, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ScalarFamilyCover.lean:13-56, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped Pointwise
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Any finite family of small-projection scalars has a small cover. -/
theorem small_projection_family_cover (A S : Finset ℝ) {δ q C σ K : ℝ}
    (hδ : 0 < δ) (hδq : δ ≤ q) (hq1 : q ≤ 1) (hC : 0 ≤ C) (hK : 0 < K)
    (hA : A.Nonempty) (hAF : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman δ C σ A)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b)
    (hbudget : 12 * K * C * q ^ σ ≤ 1)
    (hsmall : ∀ t ∈ S, Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.SmallScalarProjection δ A K t) :
    Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealCoverBound δ S ((12 * K / q) * (A.card : ℝ)) := by
  classical
  have hq : 0 < q := hδ.trans_le hδq
  obtain ⟨m, cc, hcS, hcsep, hcover⟩ := exists_separated_cover S.finite_toSet.totallyBounded hδ
  let T := Finset.univ.image cc
  have hTS : T ⊆ S := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    exact hcS i
  have hTsep : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → δ ≤ dist a b := by
    intro a ha b hb hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    exact (hcsep i j (fun hij => hne (hij ▸ rfl))).le
  have hccinj : Function.Injective cc := by
    intro i j hij
    by_contra hne
    have hh := hcsep i j hne
    rw [hij, dist_self] at hh
    linarith
  have hTc : T.card = m := by
    rw [Finset.card_image_iff.mpr (fun i _ j _ hij => hccinj hij)]
    simp
  have hf (t : ℝ) (ht : t ∈ T) : ∃ (n : ℕ) (centers : Fin n → ℝ),
      Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Covers δ ((fun p : ℝ × ℝ => p.1 + t * p.2) '' (↑(A ×ˢ A) : Set (ℝ × ℝ))) centers ∧
        (n : ℝ) ≤ K * (A.card : ℝ) := by
    obtain ⟨n, centers, hc, hn⟩ := hsmall t (hTS ht)
    refine ⟨n, centers, ?_, hn⟩
    rintro x ⟨p, hp, rfl⟩
    exact hc (Finset.add_mem_add (Finset.mem_product.mp hp).1
      (Finset.mem_image.mpr ⟨p.2, (Finset.mem_product.mp hp).2, rfl⟩))
  have hh := small_projection_scalar_count A T hδ hδq hq1 hC hK hA hAF hsep hTsep hbudget hf
  rw [hTc] at hh
  refine ⟨m, cc, hcover, ?_⟩
  have hd : (m : ℝ) ≤ (12 * K * (A.card : ℝ)) / q :=
    (le_div_iff₀ hq).mpr (by nlinarith)
  convert hd using 1 <;> ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.product_sum_scalar_cover, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ScalarFamilyCover.lean:82-97, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped Pointwise
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A family with small scalar projections has small two-product entropy,
provided the near-collision budget holds for the enlarged projection bound. -/
theorem product_sum_scalar_cover (A S : Finset ℝ) {δ c q C σ K : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (hK : 0 < K)
    (hδq : δ ≤ q) (hq1 : q ≤ 1) (hC : 0 ≤ C)
    (hA : A.Nonempty) (hAF : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman δ C σ A)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b)
    (hS : ∀ s ∈ S, c ≤ s ∧ s ≤ 1)
    (hbase : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.SmallScalarProjection δ A K 1)
    (hsmall : ∀ s ∈ S, Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.SmallScalarProjection δ A K s)
    (hbudget : 12 * (9 * (6 * (K + 144 * K ^ 2 / c + 144 * K ^ 2 / c)) ^ 3) * C * q ^ σ ≤ 1) :
    Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealCoverBound δ (S * S + S * S)
      ((12 * (9 * (6 * (K + 144 * K ^ 2 / c + 144 * K ^ 2 / c)) ^ 3) / q) * (A.card : ℝ)) := by
  apply small_projection_family_cover A (S * S + S * S) hδ hδq hq1 hC (by positivity)
    hA hAF hsep hbudget
  exact product_sum_scalar_small A S hδ hc hK.le hA hsep hS hbase hsmall

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.scalarAlgebraBound, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ScalarSelfSum.lean:36-40, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped Pointwise
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A uniform bound used to close a family of initial scalars under the
sum of two products. -/
noncomputable def scalarAlgebraBound (c K : ℝ) : ℝ :=
  let B := 144 * K ^ 2 / c
  9 * (6 * (B + 144 * B ^ 2 / c + 144 * B ^ 2 / c)) ^ 3

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.product_sum_scalar_cover_of_family, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ScalarSelfSum.lean:45-66, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped Pointwise
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem product_sum_scalar_cover_of_family (A S : Finset ℝ) {δ c q C σ K : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (hc1 : c ≤ 1) (hK : 1 ≤ K)
    (hδq : δ ≤ q) (hq1 : q ≤ 1) (hC : 0 ≤ C)
    (hA : A.Nonempty) (hS : S.Nonempty) (hAF : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman δ C σ A)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b)
    (hSb : ∀ s ∈ S, c ≤ s ∧ s ≤ 1)
    (hsmall : ∀ s ∈ S, Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.SmallScalarProjection δ A K s)
    (hbudget : 12 * scalarAlgebraBound c K * C * q ^ σ ≤ 1) :
    Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealCoverBound δ (S * S + S * S)
      ((12 * scalarAlgebraBound c K / q) * (A.card : ℝ)) := by
  have hKp : 0 < K := lt_of_lt_of_le (by norm_num) hK
  let B := 144 * K ^ 2 / c
  have hB : 0 < B := by dsimp [B]; positivity
  have hKB : K ≤ B := by
    apply (le_div_iff₀ hc).mpr
    nlinarith
  obtain ⟨u, hu⟩ := hS
  have hbase : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.SmallScalarProjection δ A B 1 := by
    have hh := (hsmall u hu).self_sum hδ (hc.trans_le (hSb u hu).1) (hSb u hu).2 hKp.le hA hsep
    exact hh.weaken (div_le_div_of_nonneg_left (by positivity) hc (hSb u hu).1)
  exact product_sum_scalar_cover A S hδ hc hB hδq hq1 hC hA hAF hsep hSb hbase
    (fun s hs => (hsmall s hs).weaken hKB) hbudget

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.scalar_algebra_bound_pos, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ScalarSelfSum.lean:42-43, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped Pointwise
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem scalar_algebra_bound_pos {c K : ℝ} (hc : 0 < c) (hK : 0 < K) :
    0 < scalarAlgebraBound c K := by unfold scalarAlgebraBound; positivity

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.scalar_algebra_power_bound, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ScalarExpansionNumerics.lean:7-48, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The algebraic closure of small projections costs a fixed power of the
initial error, including the lower cutoff on the initial scalars. -/
theorem scalar_algebra_power_bound {δ κ K : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hκ : 0 < κ) (hK : 0 ≤ K) (hKb : K ≤ δ ^ (-κ))
    (hconst : 52488 ≤ δ ^ (-κ)) :
    scalarAlgebraBound (δ ^ (100 * κ)) K ≤ δ ^ (-1000 * κ) := by
  let B := 144 * K ^ 2 / δ ^ (100 * κ)
  have h144 : (144 : ℝ) ≤ δ ^ (-κ) := (by norm_num : (144 : ℝ) ≤ 52488).trans hconst
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hBb : B ≤ δ ^ (-103 * κ) := by
    calc
      B ≤ δ ^ (-κ) * (δ ^ (-κ)) ^ 2 / δ ^ (100 * κ) := by dsimp [B]; gcongr
      _ = δ ^ (-103 * κ) := by
        rw [← Real.rpow_mul_natCast hδ.le, ← Real.rpow_add hδ, ← Real.rpow_sub hδ]
        congr 1
        norm_num
        ring
  have hD : 144 * B ^ 2 / δ ^ (100 * κ) ≤ δ ^ (-307 * κ) := by
    calc
      144 * B ^ 2 / δ ^ (100 * κ) ≤
          δ ^ (-κ) * (δ ^ (-103 * κ)) ^ 2 / δ ^ (100 * κ) := by gcongr
      _ = δ ^ (-307 * κ) := by
        rw [← Real.rpow_mul_natCast hδ.le, ← Real.rpow_add hδ, ← Real.rpow_sub hδ]
        congr 1
        norm_num
        ring
  have hB' : B ≤ δ ^ (-307 * κ) := hBb.trans
    (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
  have hs : B + 144 * B ^ 2 / δ ^ (100 * κ) + 144 * B ^ 2 / δ ^ (100 * κ) ≤
      3 * δ ^ (-307 * κ) := by linarith
  calc
    scalarAlgebraBound (δ ^ (100 * κ)) K ≤ 9 * (6 * (3 * δ ^ (-307 * κ))) ^ 3 := by
      change 9 * (6 * (B + 144 * B ^ 2 / δ ^ (100 * κ) + 144 * B ^ 2 / δ ^ (100 * κ))) ^ 3 ≤ _
      gcongr
    _ = 52488 * δ ^ (-921 * κ) := by
      rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hδ.le]
      norm_num only [Nat.cast_ofNat]
      rw [show (-307 : ℝ) * κ * 3 = -921 * κ by ring]
      ring
    _ ≤ δ ^ (-κ) * δ ^ (-921 * κ) := mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = δ ^ (-922 * κ) := by rw [← Real.rpow_add hδ]; congr 1; ring
    _ ≤ δ ^ (-1000 * κ) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.scalar_cutoff_budget, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ScalarExpansionNumerics.lean:86-105, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A power cutoff near zero discards at most half of a Frostman set. -/
theorem scalar_cutoff_budget {δ κ σ C : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 10000) (hσ : 1 / 2 ≤ σ)
    (hC : C ≤ δ ^ (-κ)) (hconst : 52488 ≤ δ ^ (-κ)) :
    δ ≤ δ ^ (100 * κ) ∧ δ ^ (100 * κ) ≤ 1 ∧
      C * (δ ^ (100 * κ)) ^ σ ≤ 1 / 2 := by
  refine ⟨?_, Real.rpow_le_one hδ.le hδ1 (by positivity), ?_⟩
  · simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith : 100 * κ ≤ 1)
  · have hh := mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hδ.le κ)
    have hid : δ ^ (-κ) * δ ^ κ = 1 := by rw [← Real.rpow_add hδ]; simp
    rw [hid] at hh
    calc
      C * (δ ^ (100 * κ)) ^ σ ≤ δ ^ (-κ) * (δ ^ (100 * κ)) ^ σ := by gcongr
      _ = δ ^ (100 * κ * σ - κ) := by
        rw [← Real.rpow_mul hδ.le, ← Real.rpow_add hδ]
        congr 1
        ring
      _ ≤ δ ^ κ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by nlinarith)
      _ ≤ 1 / 2 := by nlinarith [Real.rpow_pos_of_pos hδ κ]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.scalar_expansion_collision_budget, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ScalarExpansionNumerics.lean:50-70, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A much coarser intermediate distance makes the near-collision budget
small enough for every exponent at least one half. -/
theorem scalar_expansion_collision_budget {δ κ σ C H : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 10000)
    (hσ : 1 / 2 ≤ σ) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hCb : C ≤ δ ^ (-κ)) (hHb : H ≤ δ ^ (-1000 * κ))
    (hconst : 52488 ≤ δ ^ (-κ)) :
    δ ≤ δ ^ (4000 * κ) ∧ δ ^ (4000 * κ) ≤ 1 ∧
      12 * H * C * (δ ^ (4000 * κ)) ^ σ ≤ 1 := by
  have h12 : (12 : ℝ) ≤ δ ^ (-κ) := (by norm_num : (12 : ℝ) ≤ 52488).trans hconst
  refine ⟨?_, Real.rpow_le_one hδ.le hδ1 (by positivity), ?_⟩
  · simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith : 4000 * κ ≤ 1)
  · calc
      12 * H * C * (δ ^ (4000 * κ)) ^ σ ≤
          δ ^ (-κ) * δ ^ (-1000 * κ) * δ ^ (-κ) * (δ ^ (4000 * κ)) ^ σ := by gcongr
      _ = δ ^ (4000 * κ * σ - 1002 * κ) := by
        rw [← Real.rpow_mul hδ.le, ← Real.rpow_add hδ, ← Real.rpow_add hδ, ← Real.rpow_add hδ]
        congr 1
        ring
      _ ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by nlinarith)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.scalar_expansion_cover_upper, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ScalarExpansionNumerics.lean:72-84, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem scalar_expansion_cover_upper {δ κ σ H N : ℝ}
    (hδ : 0 < δ) (hH : 0 ≤ H) (hN : 0 ≤ N)
    (hHb : H ≤ δ ^ (-1000 * κ)) (hNb : N ≤ δ ^ (-σ - κ))
    (hconst : 52488 ≤ δ ^ (-κ)) :
    (12 * H / δ ^ (4000 * κ)) * N ≤ δ ^ (-σ - 5002 * κ) := by
  have h12 : (12 : ℝ) ≤ δ ^ (-κ) := (by norm_num : (12 : ℝ) ≤ 52488).trans hconst
  calc
    (12 * H / δ ^ (4000 * κ)) * N ≤
        (δ ^ (-κ) * δ ^ (-1000 * κ) / δ ^ (4000 * κ)) * δ ^ (-σ - κ) := by gcongr
    _ = δ ^ (-σ - 5002 * κ) := by
      rw [← Real.rpow_add hδ, ← Real.rpow_sub hδ, ← Real.rpow_add hδ]
      congr 1
      ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.cartesian_scalar_expansion, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/CartesianScalarExpansion.lean:10-84, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped Pointwise
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A Cartesian product has a projection with a uniform power gain in any
normalized Frostman family of scalars of the same exponent. -/
theorem cartesian_scalar_expansion (ε : ℝ) (hε : 0 < ε) :
    ∃ η δ₀ : ℝ, 0 < η ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ σ C : ℝ, 0 < δ → δ ≤ δ₀ → 1 / 2 ≤ σ → σ ≤ 1 - ε →
        1 ≤ C → C ≤ δ ^ (-η) →
        ∀ A S : Finset ℝ, A.Nonempty → S.Nonempty →
          (∀ s ∈ S, s ∈ Set.Icc (0 : ℝ) 1) →
          Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman δ C σ A → Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman δ C σ S →
          (∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b) →
          (A.card : ℝ) ≤ δ ^ (-σ - η) →
          ∃ t ∈ S, Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.CoverLower δ
            ((fun p : ℝ × ℝ => p.1 + t * p.2) '' (↑(A ×ˢ A) : Set (ℝ × ℝ)))
            (δ ^ (-η) * (A.card : ℝ)) := by
  classical
  obtain ⟨ηS, g, rS, hηS, hg, hrS, hrS1, hexpand⟩ := product_sum_growth ε hε
  let κ := min (ηS / 2) (min (g / 10000) (1 / 10000))
  have hκ : 0 < κ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hκη : 2 * κ ≤ ηS := by have := min_le_left (ηS / 2) (min (g / 10000) (1 / 10000)); dsimp [κ]; linarith
  have hκg : 10000 * κ ≤ g := by
    have hh := (min_le_right (ηS / 2) (min (g / 10000) (1 / 10000))).trans (min_le_left _ _)
    dsimp [κ]
    linarith
  have hκ1 : κ ≤ 1 / 10000 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨dC, hdC, hdC1, hconstants⟩ := exists_power_bound 52488 hκ
  refine ⟨κ, min rS (min dC (1 / 2)), hκ, lt_min hrS (lt_min hdC (by norm_num)),
    (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num)), ?_⟩
  intro δ σ C hδ hδs hσ hσmax hC hCb A S hAne hSne hS hAF hSF hsep hcard
  have hδr : δ ≤ rS := hδs.trans (min_le_left _ _)
  have hδC : δ ≤ dC := hδs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδhalf : δ ≤ 1 / 2 := hδs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ1 : δ ≤ 1 := by linarith
  have hδlt : δ < 1 := by linarith
  have hconst : 52488 ≤ δ ^ (-κ) := hconstants δ hδ hδC
  have hcut := scalar_cutoff_budget hδ hδ1 hκ hκ1 hσ hCb hconst
  obtain ⟨B, hBS, hBne, hBlow, hBcard, hBF⟩ :=
    hSF.trim_zero hδ (by linarith) hcut.1 hSne (fun s hs => (hS s hs).1) hcut.2.2
  have hBunit (s : ℝ) (hs : s ∈ B) : s ∈ Set.Icc (0 : ℝ) 1 := hS s (hBS hs)
  have h2C : 2 * C ≤ δ ^ (-ηS) := by
    calc
      2 * C ≤ δ ^ (-κ) * δ ^ (-κ) :=
        mul_le_mul ((by norm_num : (2 : ℝ) ≤ 52488).trans hconst) hCb (by linarith) (by positivity)
      _ = δ ^ (-2 * κ) := by rw [← Real.rpow_add hδ]; congr 1; ring
      _ ≤ δ ^ (-ηS) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hBlower := hexpand δ σ (2 * C) hδ hδr hσ hσmax (by linarith) h2C B hBne hBunit hBF
  by_contra hgood
  have hsmall (s : ℝ) (hs : s ∈ B) : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.SmallScalarProjection δ A (δ ^ (-κ)) s := by
    have hnot : ¬ Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.CoverLower δ
        ((fun p : ℝ × ℝ => p.1 + s * p.2) '' (↑(A ×ˢ A) : Set (ℝ × ℝ)))
        (δ ^ (-κ) * (A.card : ℝ)) := fun h => hgood ⟨s, hBS hs, h⟩
    unfold Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.CoverLower at hnot
    push_neg at hnot
    obtain ⟨m, cc, hc, hm⟩ := hnot
    refine ⟨m, cc, ?_, hm.le⟩
    intro x hx
    obtain ⟨a, ha, y, hy, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact hc ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  let H := scalarAlgebraBound (δ ^ (100 * κ)) (δ ^ (-κ))
  have hH : 0 < H := scalar_algebra_bound_pos (by positivity) (by positivity)
  have hHb : H ≤ δ ^ (-1000 * κ) := scalar_algebra_power_bound hδ hδ1 hκ
    (by positivity) le_rfl hconst
  have hbudget := scalar_expansion_collision_budget hδ hδ1 hκ hκ1 hσ
    (by linarith) hH.le hCb hHb hconst
  have hK : 1 ≤ δ ^ (-κ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  obtain ⟨m, cc, hcov, hm⟩ := product_sum_scalar_cover_of_family A B hδ
    (by positivity : 0 < δ ^ (100 * κ)) hcut.2.1 hK hbudget.1 hbudget.2.1
    (by linarith) hAne hBne hAF hsep
    (fun s hs => ⟨hBlow s hs, (hBunit s hs).2⟩) hsmall hbudget.2.2
  have hcount : δ ^ (-σ - g) ≤ (m : ℝ) := hBlower m cc hcov
  have hupper : (m : ℝ) ≤ δ ^ (-σ - 5002 * κ) := hm.trans
    (scalar_expansion_cover_upper hδ hH.le (Nat.cast_nonneg _) hHb hcard hconst)
  have hstrict : δ ^ (-σ - 5002 * κ) < δ ^ (-σ - g) :=
    Real.rpow_lt_rpow_of_exponent_gt hδ hδlt (by linarith)
  exact (not_le_of_gt hstrict) (hcount.trans hupper)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.rectangular_card_ratio, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RectangularNumerics.lean:19-24, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias rectangular_card_ratio := Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP.rectangular_card_ratio

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.rectangular_scalar_power_budget, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RectangularNumerics.lean:26-40, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias rectangular_scalar_power_budget := Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP.rectangular_scalar_power_budget

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.rectangular_scalar_transfer, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RectangularScalarTransfer.lean:52-84, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias rectangular_scalar_transfer := Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP.rectangular_scalar_transfer

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.rectangular_scalar_expansion, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RectangularScalarExpansion.lean:8-84, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped Pointwise
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The Cartesian projection gain also holds for two different factors
with comparable entropy exponents. -/
theorem rectangular_scalar_expansion (ε : ℝ) (hε : 0 < ε) :
    ∃ η δ₀ : ℝ, 0 < η ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ σ C : ℝ, 0 < δ → δ ≤ δ₀ → 1 / 2 ≤ σ → σ ≤ 1 - ε →
        1 ≤ C → C ≤ δ ^ (-η) →
        ∀ A B S : Finset ℝ, A.Nonempty → B.Nonempty → S.Nonempty →
          (∀ s ∈ S, s ∈ Set.Icc (0 : ℝ) 1) →
          Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman δ C σ A → Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman δ C σ B → Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman δ C σ S →
          (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → δ ≤ dist a a') →
          (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → δ ≤ dist b b') →
          (A.card : ℝ) ≤ δ ^ (-σ - η) → (B.card : ℝ) ≤ δ ^ (-σ - η) →
          ∃ t ∈ S, Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.CoverLower δ
            ((fun p : ℝ × ℝ => p.1 + t * p.2) '' (↑(A ×ˢ B) : Set (ℝ × ℝ)))
            (δ ^ (-η) * (A.card : ℝ)) := by
  classical
  obtain ⟨θ, rP, hθ, hrP, hrP1, hproject⟩ := cartesian_scalar_expansion ε hε
  let κ := min (θ / 1000) (1 / 10000)
  have hκ : 0 < κ := lt_min (by positivity) (by norm_num)
  have hκθ : 1000 * κ ≤ θ := by have := min_le_left (θ / 1000) (1 / 10000); dsimp [κ]; linarith
  have hκ1 : κ ≤ 1 / 10000 := min_le_right _ _
  obtain ⟨dC, hdC, hdC1, hconstants⟩ := exists_power_bound 52488 hκ
  refine ⟨κ, min rP (min dC (1 / 2)), hκ, lt_min hrP (lt_min hdC (by norm_num)),
    (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num)), ?_⟩
  intro δ σ C hδ hδs hσ hσmax hC hCb A B S hAne hBne hSne hS hAF hBF hSF hAsep hBsep hAc hBc
  have hδP : δ ≤ rP := hδs.trans (min_le_left _ _)
  have hδC : δ ≤ dC := hδs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδhalf : δ ≤ 1 / 2 := hδs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ1 : δ ≤ 1 := by linarith
  have hδlt : δ < 1 := by linarith
  have hconst : 52488 ≤ δ ^ (-κ) := hconstants δ hδ hδC
  have hcut := scalar_cutoff_budget hδ hδ1 hκ hκ1 hσ hCb hconst
  obtain ⟨c, hc, d, hd, hcd⟩ := hSF.exists_separated_pair hSne hcut.1
    (hcut.2.2.trans_lt (by norm_num))
  let a := S.max' hSne
  have haS : a ∈ S := Finset.max'_mem S hSne
  have hmax (s : ℝ) (hs : s ∈ S) : s ≤ a := Finset.le_max' S s hs
  have halow : δ ^ (100 * κ) ≤ a := hcd.trans (abs_le.mpr
    ⟨by linarith [(hS c hc).1, hmax d hd], by linarith [(hS d hd).1, hmax c hc]⟩)
  have ha : 0 < a := (Real.rpow_pos_of_pos hδ _).trans_le halow
  have ha1 : a ≤ 1 := (hS a haS).2
  let T := S.image (fun s => s / a)
  have hTne : T.Nonempty := hSne.image _
  have hTunit (t : ℝ) (ht : t ∈ T) : t ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨div_nonneg (hS s hs).1 ha.le, (div_le_one ha).mpr (hmax s hs)⟩
  have hTF : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman δ C σ T :=
    Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP.RealFiniteFrostman.div_image_same_scale
      hSF hδ ha ha1
  have hCθ : C ≤ δ ^ (-θ) := hCb.trans
    (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
  have hBcθ : (B.card : ℝ) ≤ δ ^ (-σ - θ) := hBc.trans
    (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
  obtain ⟨v, hv, hvcount⟩ := hproject δ σ C hδ hδP hσ hσmax hC hCθ B T hBne hTne
    hTunit hBF hTF hBsep hBcθ
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
  by_contra hgood
  have hsmall (s : ℝ) (hs : s ∈ S) :
      Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealCoverBound δ (A + Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage s B) (δ ^ (-κ) * (A.card : ℝ)) := by
    have hnot : ¬ Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.CoverLower δ
        ((fun p : ℝ × ℝ => p.1 + s * p.2) '' (↑(A ×ˢ B) : Set (ℝ × ℝ)))
        (δ ^ (-κ) * (A.card : ℝ)) := fun h => hgood ⟨s, hs, h⟩
    unfold Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.CoverLower at hnot
    push_neg at hnot
    obtain ⟨m, cc, hc, hm⟩ := hnot
    exact ⟨m, cc, by rwa [rectangular_projection_image] at hc, hm.le⟩
  obtain ⟨m, cc, hc, hm⟩ := rectangular_scalar_transfer A B hδ ha ha1 (by positivity)
    hAne hAsep (hsmall a haS) (hsmall t ht)
  have hratio : (A.card : ℝ) ≤ δ ^ (-2 * κ) * (B.card : ℝ) :=
    rectangular_card_ratio hδ hAc (hBF.card_power_lower hδ hBne hCb)
  have hupper : (m : ℝ) ≤ δ ^ (-105 * κ) * (B.card : ℝ) := hm.trans
    (rectangular_scalar_power_budget hδ halow (Nat.cast_nonneg _) (Nat.cast_nonneg _) hratio
      ((by norm_num : (108 : ℝ) ≤ 52488).trans hconst))
  rw [rectangular_projection_image] at hvcount
  have hlower := hvcount m cc hc
  have hBp : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr hBne
  have hstrict : δ ^ (-105 * κ) * (B.card : ℝ) < δ ^ (-θ) * (B.card : ℝ) :=
    mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_exponent_gt hδ hδlt (by linarith)) hBp
  exact (not_le_of_gt hstrict) (hlower.trans hupper)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.transfer_budget, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/DenseFamily.lean:87-166, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped Pointwise
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem transfer_budget {δ κ nA nB a0 b0 : ℝ} (hδ : 0 < δ)
    (hnA : 0 < nA) (hnB : 0 < nB) (hratio : nA ≤ δ ^ (-(2 * κ)) * nB)
    (ha0 : δ ^ κ * nA / 6 ≤ a0) (hb0 : δ ^ κ * nB / 4 ≤ b0) :
    241864704 * (23887872 * δ ^ (-(14 * κ)) * nA) ^ 5 /
      ((δ ^ (4 * κ)) ^ 4 * ((δ ^ (2 * κ) / 24) ^ 2 * nA / 2) *
        ((δ ^ (2 * κ) / 24) ^ 2 * nB / 2) * a0 * b0) ≤
      transferConst * δ ^ (-(100 * κ)) * nA := by
  have hD : 0 < δ ^ κ := Real.rpow_pos_of_pos hδ κ
  -- rewrite all powers in terms of `D = δ ^ κ`
  have e14 : δ ^ (-(14 * κ)) = ((δ ^ κ) ^ 14)⁻¹ := by
    rw [Real.rpow_neg hδ.le, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    congr 2
    push_cast
    ring
  have e4 : δ ^ (4 * κ) = (δ ^ κ) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    congr 1
    push_cast
    ring
  have e2 : δ ^ (2 * κ) = (δ ^ κ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    congr 1
    push_cast
    ring
  have em2 : δ ^ (-(2 * κ)) = ((δ ^ κ) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hδ.le, e2]
  have e100 : δ ^ (-(100 * κ)) = ((δ ^ κ) ^ 100)⁻¹ := by
    rw [Real.rpow_neg hδ.le, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    congr 2
    push_cast
    ring
  rw [e14, e4, e2, e100]
  rw [em2] at hratio
  set D := δ ^ κ with hDdef
  have hD1 : 0 < D := hD
  -- lower bounds for the denominator factors
  have ha0' : 0 < a0 := lt_of_lt_of_le (by positivity) ha0
  have hb0' : 0 < b0 := lt_of_lt_of_le (by positivity) hb0
  have hnB' : D ^ 2 * nA ≤ nB := by
    have h := mul_le_mul_of_nonneg_left hratio (by positivity : (0 : ℝ) ≤ D ^ 2)
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at h
    linarith
  have hden : (D ^ 4) ^ 4 * ((D ^ 2 / 24) ^ 2 * nA / 2) * ((D ^ 2 / 24) ^ 2 * nB / 2) *
        (D * nA / 6) * (D * nB / 4) ≤
      (D ^ 4) ^ 4 * ((D ^ 2 / 24) ^ 2 * nA / 2) * ((D ^ 2 / 24) ^ 2 * nB / 2) * a0 * b0 := by
    have hp : 0 ≤ (D ^ 4) ^ 4 * ((D ^ 2 / 24) ^ 2 * nA / 2) * ((D ^ 2 / 24) ^ 2 * nB / 2) := by
      positivity
    have h1 := mul_le_mul ha0 hb0 (by positivity) ha0'.le
    calc (D ^ 4) ^ 4 * ((D ^ 2 / 24) ^ 2 * nA / 2) * ((D ^ 2 / 24) ^ 2 * nB / 2) *
          (D * nA / 6) * (D * nB / 4)
        = ((D ^ 4) ^ 4 * ((D ^ 2 / 24) ^ 2 * nA / 2) * ((D ^ 2 / 24) ^ 2 * nB / 2)) *
          ((D * nA / 6) * (D * nB / 4)) := by ring
      _ ≤ ((D ^ 4) ^ 4 * ((D ^ 2 / 24) ^ 2 * nA / 2) * ((D ^ 2 / 24) ^ 2 * nB / 2)) *
          (a0 * b0) := mul_le_mul_of_nonneg_left h1 hp
      _ = _ := by ring
  have hden0 : 0 < (D ^ 4) ^ 4 * ((D ^ 2 / 24) ^ 2 * nA / 2) * ((D ^ 2 / 24) ^ 2 * nB / 2) *
      (D * nA / 6) * (D * nB / 4) := by positivity
  calc 241864704 * (23887872 * (D ^ 14)⁻¹ * nA) ^ 5 /
        ((D ^ 4) ^ 4 * ((D ^ 2 / 24) ^ 2 * nA / 2) * ((D ^ 2 / 24) ^ 2 * nB / 2) * a0 * b0)
      ≤ 241864704 * (23887872 * (D ^ 14)⁻¹ * nA) ^ 5 /
        ((D ^ 4) ^ 4 * ((D ^ 2 / 24) ^ 2 * nA / 2) * ((D ^ 2 / 24) ^ 2 * nB / 2) *
          (D * nA / 6) * (D * nB / 4)) :=
        div_le_div_of_nonneg_left (by positivity) hden0 hden
    _ = transferConst * (D ^ 96)⁻¹ * nA * (nA / nB) ^ 2 := by
        unfold transferConst
        field_simp
        ring
    _ ≤ transferConst * (D ^ 96)⁻¹ * nA * ((D ^ 2)⁻¹) ^ 2 := by
        have hq : nA / nB ≤ (D ^ 2)⁻¹ := by
          rw [div_le_iff₀ hnB]
          calc nA = (D ^ 2)⁻¹ * (D ^ 2 * nA) := by field_simp
            _ ≤ (D ^ 2)⁻¹ * nB := mul_le_mul_of_nonneg_left hnB' (by positivity)
        have hq0 : 0 ≤ nA / nB := by positivity
        have := pow_le_pow_left₀ hq0 hq 2
        have hc : 0 ≤ transferConst * (D ^ 96)⁻¹ * nA := by
          have := transferConst_pos
          positivity
        exact mul_le_mul_of_nonneg_left this hc
    _ = transferConst * (D ^ 100)⁻¹ * nA := by
        field_simp

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

end WZAdaptation
