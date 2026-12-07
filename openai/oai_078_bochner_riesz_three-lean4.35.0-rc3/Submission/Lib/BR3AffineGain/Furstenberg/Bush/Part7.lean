-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part7.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part6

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
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.popular_overlap, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/PopularOverlap.lean:14-180, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem popular_overlap {ι X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (S : Finset ι) (A : Finset X) (B : Finset Y) (Af : ι → Finset X) (Bf : ι → Finset Y)
    (hS : S.Nonempty) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAf : ∀ t ∈ S, Af t ⊆ A) (hBf : ∀ t ∈ S, Bf t ⊆ B) {c : ℝ} (hc : 0 < c)
    (hcard : ∀ t ∈ S, c * (A.card : ℝ) * (B.card : ℝ) ≤ ((Af t).card : ℝ) * ((Bf t).card : ℝ)) :
    ∃ t₀ ∈ S, ∃ S' ⊆ S, c ^ 2 * (S.card : ℝ) / 2 ≤ (S'.card : ℝ) ∧
      ∀ t ∈ S', c ^ 2 * (A.card : ℝ) / 2 ≤ ((Af t₀ ∩ Af t).card : ℝ) ∧
        c ^ 2 * (B.card : ℝ) / 2 ≤ ((Bf t₀ ∩ Bf t).card : ℝ) := by
  classical
  have hnA : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hnB : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hnS : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  -- the multiplicity of a pair
  let n : X × Y → ℝ := fun p => ∑ t ∈ S, (if p.1 ∈ Af t ∧ p.2 ∈ Bf t then (1 : ℝ) else 0)
  have hcardAB (t : ι) (ht : t ∈ S) : ((Af t).card : ℝ) * ((Bf t).card : ℝ) =
      ∑ p ∈ A ×ˢ B, (if p.1 ∈ Af t ∧ p.2 ∈ Bf t then (1 : ℝ) else 0) := by
    rw [Finset.sum_product]
    have hA' : ((Af t).card : ℝ) = ∑ x ∈ A, (if x ∈ Af t then (1 : ℝ) else 0) := by
      rw [Finset.sum_boole]
      congr 2
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨hAf t ht h, h⟩, fun h => h.2⟩
    have hB' : ((Bf t).card : ℝ) = ∑ y ∈ B, (if y ∈ Bf t then (1 : ℝ) else 0) := by
      rw [Finset.sum_boole]
      congr 2
      ext y
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨hBf t ht h, h⟩, fun h => h.2⟩
    rw [hA', hB', Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    by_cases hx : x ∈ Af t <;> by_cases hy : y ∈ Bf t <;> simp [hx, hy]
  have hinter (t t' : ι) (ht : t ∈ S) :
      ((Af t ∩ Af t').card : ℝ) * ((Bf t ∩ Bf t').card : ℝ) =
        ∑ p ∈ A ×ˢ B, (if p.1 ∈ Af t ∧ p.2 ∈ Bf t then (1 : ℝ) else 0) *
          (if p.1 ∈ Af t' ∧ p.2 ∈ Bf t' then (1 : ℝ) else 0) := by
    rw [Finset.sum_product]
    have hA' : ((Af t ∩ Af t').card : ℝ) =
        ∑ x ∈ A, (if x ∈ Af t ∧ x ∈ Af t' then (1 : ℝ) else 0) := by
      rw [Finset.sum_boole]
      congr 2
      ext x
      simp only [Finset.mem_filter, Finset.mem_inter]
      exact ⟨fun h => ⟨hAf t ht h.1, h⟩, fun h => h.2⟩
    have hB' : ((Bf t ∩ Bf t').card : ℝ) =
        ∑ y ∈ B, (if y ∈ Bf t ∧ y ∈ Bf t' then (1 : ℝ) else 0) := by
      rw [Finset.sum_boole]
      congr 2
      ext y
      simp only [Finset.mem_filter, Finset.mem_inter]
      exact ⟨fun h => ⟨hBf t ht h.1, h⟩, fun h => h.2⟩
    rw [hA', hB', Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    by_cases hx : x ∈ Af t <;> by_cases hx' : x ∈ Af t' <;> by_cases hy : y ∈ Bf t <;>
      by_cases hy' : y ∈ Bf t' <;> simp [hx, hx', hy, hy']
  -- first moment
  have hsum1 : c * (S.card : ℝ) * ((A.card : ℝ) * (B.card : ℝ)) ≤ ∑ p ∈ A ×ˢ B, n p := by
    calc c * (S.card : ℝ) * ((A.card : ℝ) * (B.card : ℝ))
        = ∑ t ∈ S, c * (A.card : ℝ) * (B.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ t ∈ S, ((Af t).card : ℝ) * ((Bf t).card : ℝ) := Finset.sum_le_sum hcard
      _ = ∑ t ∈ S, ∑ p ∈ A ×ˢ B, (if p.1 ∈ Af t ∧ p.2 ∈ Bf t then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl (fun t ht => hcardAB t ht)
      _ = ∑ p ∈ A ×ˢ B, n p := Finset.sum_comm
  -- second moment
  have hsum2 : ∑ p ∈ A ×ˢ B, n p ^ 2 =
      ∑ t ∈ S, ∑ t' ∈ S, ((Af t ∩ Af t').card : ℝ) * ((Bf t ∩ Bf t').card : ℝ) := by
    have h1 : ∀ p ∈ A ×ˢ B, n p ^ 2 = ∑ t ∈ S, ∑ t' ∈ S,
        (if p.1 ∈ Af t ∧ p.2 ∈ Bf t then (1 : ℝ) else 0) *
          (if p.1 ∈ Af t' ∧ p.2 ∈ Bf t' then (1 : ℝ) else 0) := by
      intro p _
      simp only [n, pow_two, Finset.sum_mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun t' _ => (hinter t t' ht).symm)
  have hcs : (∑ p ∈ A ×ˢ B, n p) ^ 2 ≤ ((A ×ˢ B).card : ℝ) * ∑ p ∈ A ×ˢ B, n p ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [Finset.card_product, Nat.cast_mul] at hcs
  have hsec : c ^ 2 * (S.card : ℝ) ^ 2 * ((A.card : ℝ) * (B.card : ℝ)) ≤
      ∑ t ∈ S, ∑ t' ∈ S, ((Af t ∩ Af t').card : ℝ) * ((Bf t ∩ Bf t').card : ℝ) := by
    rw [← hsum2]
    have hAB : 0 < (A.card : ℝ) * (B.card : ℝ) := by positivity
    have h0 : 0 ≤ c * (S.card : ℝ) * ((A.card : ℝ) * (B.card : ℝ)) := by positivity
    have h2 := pow_le_pow_left₀ h0 hsum1 2
    have h3 : (c * (S.card : ℝ) * ((A.card : ℝ) * (B.card : ℝ))) ^ 2 ≤
        ((A.card : ℝ) * (B.card : ℝ)) * ∑ p ∈ A ×ˢ B, n p ^ 2 := h2.trans hcs
    have e : (c * (S.card : ℝ) * ((A.card : ℝ) * (B.card : ℝ))) ^ 2 =
        ((A.card : ℝ) * (B.card : ℝ)) *
          (c ^ 2 * (S.card : ℝ) ^ 2 * ((A.card : ℝ) * (B.card : ℝ))) := by ring
    rw [e] at h3
    exact le_of_mul_le_mul_left h3 hAB
  -- a popular index
  have hexists : ∃ t₀ ∈ S, c ^ 2 * (S.card : ℝ) * ((A.card : ℝ) * (B.card : ℝ)) ≤
      ∑ t ∈ S, ((Af t₀ ∩ Af t).card : ℝ) * ((Bf t₀ ∩ Bf t).card : ℝ) := by
    apply Finset.exists_le_of_sum_le hS
    rw [Finset.sum_const, nsmul_eq_mul]
    calc (S.card : ℝ) * (c ^ 2 * (S.card : ℝ) * ((A.card : ℝ) * (B.card : ℝ)))
        = c ^ 2 * (S.card : ℝ) ^ 2 * ((A.card : ℝ) * (B.card : ℝ)) := by ring
      _ ≤ _ := hsec
  obtain ⟨t₀, ht₀, hpop⟩ := hexists
  refine ⟨t₀, ht₀, S.filter (fun t => c ^ 2 * ((A.card : ℝ) * (B.card : ℝ)) / 2 ≤
      ((Af t₀ ∩ Af t).card : ℝ) * ((Bf t₀ ∩ Bf t).card : ℝ)), Finset.filter_subset _ _, ?_, ?_⟩
  · -- size of the popular set
    set S' := S.filter (fun t => c ^ 2 * ((A.card : ℝ) * (B.card : ℝ)) / 2 ≤
      ((Af t₀ ∩ Af t).card : ℝ) * ((Bf t₀ ∩ Bf t).card : ℝ)) with hS'
    have hsplit := Finset.sum_filter_add_sum_filter_not S
      (fun t => c ^ 2 * ((A.card : ℝ) * (B.card : ℝ)) / 2 ≤
        ((Af t₀ ∩ Af t).card : ℝ) * ((Bf t₀ ∩ Bf t).card : ℝ))
      (fun t => ((Af t₀ ∩ Af t).card : ℝ) * ((Bf t₀ ∩ Bf t).card : ℝ))
    have hin : ∑ t ∈ S', ((Af t₀ ∩ Af t).card : ℝ) * ((Bf t₀ ∩ Bf t).card : ℝ) ≤
        (S'.card : ℝ) * ((A.card : ℝ) * (B.card : ℝ)) := by
      calc ∑ t ∈ S', ((Af t₀ ∩ Af t).card : ℝ) * ((Bf t₀ ∩ Bf t).card : ℝ)
          ≤ ∑ t ∈ S', (A.card : ℝ) * (B.card : ℝ) := by
            apply Finset.sum_le_sum
            intro t _
            have h1 : ((Af t₀ ∩ Af t).card : ℝ) ≤ A.card := by
              exact_mod_cast Finset.card_le_card (Finset.inter_subset_left.trans (hAf t₀ ht₀))
            have h2 : ((Bf t₀ ∩ Bf t).card : ℝ) ≤ B.card := by
              exact_mod_cast Finset.card_le_card (Finset.inter_subset_left.trans (hBf t₀ ht₀))
            exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        _ = (S'.card : ℝ) * ((A.card : ℝ) * (B.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hout : ∑ t ∈ S.filter (fun t => ¬ c ^ 2 * ((A.card : ℝ) * (B.card : ℝ)) / 2 ≤
          ((Af t₀ ∩ Af t).card : ℝ) * ((Bf t₀ ∩ Bf t).card : ℝ)),
          ((Af t₀ ∩ Af t).card : ℝ) * ((Bf t₀ ∩ Bf t).card : ℝ) ≤
        (S.card : ℝ) * (c ^ 2 * ((A.card : ℝ) * (B.card : ℝ)) / 2) := by
      calc _ ≤ ∑ t ∈ S.filter (fun t => ¬ c ^ 2 * ((A.card : ℝ) * (B.card : ℝ)) / 2 ≤
            ((Af t₀ ∩ Af t).card : ℝ) * ((Bf t₀ ∩ Bf t).card : ℝ)),
            c ^ 2 * ((A.card : ℝ) * (B.card : ℝ)) / 2 :=
            Finset.sum_le_sum (fun t ht => (not_le.mp (Finset.mem_filter.mp ht).2).le)
        _ = ((S.filter _).card : ℝ) * (c ^ 2 * ((A.card : ℝ) * (B.card : ℝ)) / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (S.card : ℝ) * (c ^ 2 * ((A.card : ℝ) * (B.card : ℝ)) / 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast Finset.card_filter_le _ _
    have hAB : 0 < (A.card : ℝ) * (B.card : ℝ) := by positivity
    have key : c ^ 2 * (S.card : ℝ) / 2 * ((A.card : ℝ) * (B.card : ℝ)) ≤
        (S'.card : ℝ) * ((A.card : ℝ) * (B.card : ℝ)) := by
      rw [← hS'] at hsplit
      nlinarith
    exact le_of_mul_le_mul_right key hAB
  · intro t ht
    have h := (Finset.mem_filter.mp ht).2
    have ht' := (Finset.mem_filter.mp ht).1
    have h1 : ((Af t₀ ∩ Af t).card : ℝ) ≤ A.card := by
      exact_mod_cast Finset.card_le_card (Finset.inter_subset_left.trans (hAf t₀ ht₀))
    have h2 : ((Bf t₀ ∩ Bf t).card : ℝ) ≤ B.card := by
      exact_mod_cast Finset.card_le_card (Finset.inter_subset_left.trans (hBf t₀ ht₀))
    have h1' : 0 ≤ ((Af t₀ ∩ Af t).card : ℝ) := Nat.cast_nonneg _
    have h2' : 0 ≤ ((Bf t₀ ∩ Bf t).card : ℝ) := Nat.cast_nonneg _
    constructor
    · have : c ^ 2 * ((A.card : ℝ) * (B.card : ℝ)) / 2 ≤
          ((Af t₀ ∩ Af t).card : ℝ) * (B.card : ℝ) :=
        h.trans (mul_le_mul_of_nonneg_left h2 h1')
      have e : c ^ 2 * ((A.card : ℝ) * (B.card : ℝ)) / 2 =
          c ^ 2 * (A.card : ℝ) / 2 * (B.card : ℝ) := by ring
      rw [e] at this
      exact le_of_mul_le_mul_right this hnB
    · have : c ^ 2 * ((A.card : ℝ) * (B.card : ℝ)) / 2 ≤
          (A.card : ℝ) * ((Bf t₀ ∩ Bf t).card : ℝ) :=
        h.trans (mul_le_mul_of_nonneg_right h1 h2')
      have e : c ^ 2 * ((A.card : ℝ) * (B.card : ℝ)) / 2 =
          (A.card : ℝ) * (c ^ 2 * (B.card : ℝ) / 2) := by ring
      rw [e] at this
      exact le_of_mul_le_mul_left this hnA

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.RealCoverBound.comm_sum, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ProjectionTransfer.lean:24-27, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped Pointwise
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem RealCoverBound.comm_sum {δ M : ℝ} {A B : Finset ℝ} (h : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealCoverBound δ (A + B) M) :
    Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealCoverBound δ (B + A) M := by
  rw [add_comm]
  exact h

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.RealCoverBound.nonneg, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RealCoverAlgebra.lean:12-14, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias RealCoverBound.nonneg := Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP.RealCoverBound.nonneg

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.RealCoverBound.of_subset_sum, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ProjectionTransfer.lean:20-22, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped Pointwise
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem RealCoverBound.of_subset_sum {δ M : ℝ} {A A' B B' : Finset ℝ} (h : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealCoverBound δ (A + B) M)
    (hA : A' ⊆ A) (hB : B' ⊆ B) : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealCoverBound δ (A' + B') M :=
  h.mono (Finset.add_subset_add hA hB) le_rfl

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.cover_of_grid_sum, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RealRuzsaSum.lean:9-28, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias cover_of_grid_sum := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.cover_of_grid_sum

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.realGridIndex_sum_mem, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/GridQuantization.lean:31-48, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias realGridIndex_sum_mem := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex_sum_mem

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.grid_sums_of_cover, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/GridQuantization.lean:57-78, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias grid_sums_of_cover := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.grid_sums_of_cover

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.grid_mixed_sum_card_le, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/MixedPlunnecke.lean:9-26, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias grid_mixed_sum_card_le := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.grid_mixed_sum_card_le

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.real_ruzsa_sum, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RealRuzsaSum.lean:30-55, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias real_ruzsa_sum := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.real_ruzsa_sum

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.RealCoverBound.ruzsa, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ProjectionTransfer.lean:29-46, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped Pointwise
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- `real_ruzsa_sum` in the `Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealCoverBound` form, with a lower bound for the middle grid. -/
theorem RealCoverBound.ruzsa {δ M N g : ℝ} (hδ : 0 < δ) (hg : 0 < g) {A B C : Finset ℝ}
    (hAB : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealCoverBound δ (A + B) M) (hBC : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealCoverBound δ (B + C) N)
    (hBg : g ≤ ((B.image (Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ)).card : ℝ)) :
    Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealCoverBound δ (A + C) (36 * M * N / g) := by
  obtain ⟨m, ca, hca, hm⟩ := hAB
  obtain ⟨n, cc, hcc, hn⟩ := hBC
  obtain ⟨k, centers, hcov, hk⟩ := real_ruzsa_sum hδ A B C ca cc hca hcc
  refine ⟨k, centers, hcov, ?_⟩
  rw [le_div_iff₀ hg]
  have h1 : (k : ℝ) * g ≤ (k : ℝ) * ((B.image (Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ)).card : ℝ) :=
    mul_le_mul_of_nonneg_left hBg (Nat.cast_nonneg _)
  have h2 : 36 * (m : ℝ) * (n : ℝ) ≤ 36 * M * N := by
    have hM : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    have hN : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have : (m : ℝ) * n ≤ M * N := mul_le_mul hm hn hN (hM.trans hm)
    linarith
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.Covers.mono_radius, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/Basic.lean:29-33, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias Covers.mono_radius := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Covers.mono_radius

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.Covers.real_scale, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RealCoverAlgebra.lean:42-50, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias Covers.real_scale := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.Covers.real_scale

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.Covers.refine, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RealCover.lean:48-56, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias Covers.refine := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Covers.refine

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.real_closedBall_mul_cover, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RealCover.lean:8-35, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias real_closedBall_mul_cover := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.real_closedBall_mul_cover

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.real_closedBall_radius_cover, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RadiusTransfer.lean:8-30, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias real_closedBall_radius_cover := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.real_closedBall_radius_cover

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.Covers.refine_radius, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RadiusTransfer.lean:32-38, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias Covers.refine_radius := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Covers.refine_radius

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.RealCoverBound.scale, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RealCoverAlgebra.lean:62-74, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias RealCoverBound.scale := Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP.RealCoverBound.scale

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.RealCoverBound.scale_contract, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RealCoverAlgebra.lean:52-60, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias RealCoverBound.scale_contract := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealCoverBound.scale_contract

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.grid_card_eq_of_separated, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ProjectionTransfer.lean:48-51, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped Pointwise
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem grid_card_eq_of_separated {δ : ℝ} (hδ : 0 < δ) {A : Finset ℝ}
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b) :
    ((A.image (Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ)).card : ℝ) = (A.card : ℝ) := by
  rw [Finset.card_image_of_injOn (realGridIndex_injective hδ hsep)]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.realScalarImage_add, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ScalarAlgebra.lean:14-28, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias realScalarImage_add := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage_add

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.nsmul_grid_approximation, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/GridIteratedSums.lean:8-35, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias nsmul_grid_approximation := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.nsmul_grid_approximation

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.cover_of_grid_nsmul_sub_nsmul, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/GridIteratedSums.lean:37-58, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias cover_of_grid_nsmul_sub_nsmul := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.cover_of_grid_nsmul_sub_nsmul

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.scaled_separated_cover_lower, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ScaledGridCount.lean:10-44, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias scaled_separated_cover_lower := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.scaled_separated_cover_lower

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.scaled_grid_card_lower, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ScaledGridCount.lean:46-56, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias scaled_grid_card_lower := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.scaled_grid_card_lower

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.projection_transfer, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ProjectionTransfer.lean:53-170, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped Pointwise
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Transfer of a small projection.** Constants: with `M` bounding both covers,
`#(A₀ ∩ A₁) ≥ a`, `#(B₀ ∩ B₁) ≥ b`, `τ ≤ t₀, t ≤ 1`, the sum `A₀ + t B₀` has a cover of
size `241864704 * M ^ 5 / (τ ^ 4 * a * b * #A₀ * #B₀)`. -/
theorem projection_transfer {δ M τ t₀ t a b : ℝ} (hδ : 0 < δ) (hτ : 0 < τ)
    (ht₀ : τ ≤ t₀) (ht₀1 : t₀ ≤ 1) (ht : τ ≤ t) (ht1 : t ≤ 1) (ha : 0 < a) (hb : 0 < b)
    {A₀ B₀ A₁ B₁ : Finset ℝ} (hA₀ : A₀.Nonempty) (hB₀ : B₀.Nonempty)
    (hA₀sep : ∀ x ∈ A₀, ∀ y ∈ A₀, x ≠ y → δ ≤ dist x y)
    (hB₀sep : ∀ x ∈ B₀, ∀ y ∈ B₀, x ≠ y → δ ≤ dist x y)
    (h₀ : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealCoverBound δ (A₀ + Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage t₀ B₀) M)
    (h₁ : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealCoverBound δ (A₁ + Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage t B₁) M)
    (hX : a ≤ ((A₀ ∩ A₁).card : ℝ)) (hY : b ≤ ((B₀ ∩ B₁).card : ℝ)) :
    Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealCoverBound δ (A₀ + Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage t B₀)
      (241864704 * M ^ 5 / (τ ^ 4 * a * b * (A₀.card : ℝ) * (B₀.card : ℝ))) := by
  classical
  have ht₀p : 0 < t₀ := hτ.trans_le ht₀
  have htp : 0 < t := hτ.trans_le ht
  have hM : 0 ≤ M := Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP.RealCoverBound.nonneg h₀
  have hnA : (0 : ℝ) < A₀.card := by exact_mod_cast hA₀.card_pos
  have hnB : (0 : ℝ) < B₀.card := by exact_mod_cast hB₀.card_pos
  -- grids
  have hgB₀ : t₀ * (B₀.card : ℝ) / 4 ≤
      (((Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage t₀ B₀).image (Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ)).card : ℝ) := by
    have h := scaled_grid_card_lower hδ ht₀p ht₀1 B₀ hB₀sep
    simp only [Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage]
    linarith
  have hgA₀ : (A₀.card : ℝ) ≤
      (((Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage (1 / t₀) A₀).image (Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ)).card : ℝ) := by
    have hsep' : ∀ x ∈ Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage (1 / t₀) A₀, ∀ y ∈ Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage (1 / t₀) A₀,
        x ≠ y → δ ≤ dist x y := by
      intro x hx y hy hne
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
      have hne' : x' ≠ y' := fun h => hne (by rw [h])
      have h := hA₀sep x' hx' y' hy' hne'
      rw [Real.dist_eq] at h ⊢
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / t₀)]
      have h1 : 1 ≤ 1 / t₀ := by rw [le_div_iff₀ ht₀p]; linarith
      nlinarith [abs_nonneg (x' - y')]
    rw [grid_card_eq_of_separated hδ hsep']
    simp only [Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage]
    rw [Finset.card_image_of_injective _ (fun x y h => by
      have h' : (1 / t₀) * x = (1 / t₀) * y := h
      exact mul_left_cancel₀ (by positivity) h')]
  -- Step 1: A₀ + A₀
  have hAA : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealCoverBound δ (A₀ + A₀) (36 * M * M / (t₀ * (B₀.card : ℝ) / 4)) :=
    RealCoverBound.ruzsa hδ (by positivity) h₀ (Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP.RealCoverBound.comm_sum h₀) hgB₀
  -- Step 2: B₀ + B₀, through `A₀ / t₀`
  have hBA : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealCoverBound δ (B₀ + Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage (1 / t₀) A₀) (3 * (1 / t₀) * M) := by
    have h := RealCoverBound.scale hδ (u := 1 / t₀) (U := 1 / t₀)
      (by rw [le_div_iff₀ ht₀p]; linarith) (le_of_eq (abs_of_pos (by positivity))) h₀
    have heq : (A₀ + Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage t₀ B₀).image (fun x => 1 / t₀ * x) =
        Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage (1 / t₀) A₀ + B₀ := by
      have := realScalarImage_add (1 / t₀) A₀ (Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage t₀ B₀)
      simp only [Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage] at this ⊢
      rw [this, Finset.image_image]
      congr 1
      have hf : (fun x => 1 / t₀ * x) ∘ (fun x => t₀ * x) = id := by
        funext x
        simp only [Function.comp, id]
        field_simp
      rw [hf, Finset.image_id]
    rw [heq] at h
    exact (Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP.RealCoverBound.comm_sum h)
  have hBB : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealCoverBound δ (B₀ + B₀)
      (36 * (3 * (1 / t₀) * M) * (3 * (1 / t₀) * M) / (A₀.card : ℝ)) :=
    RealCoverBound.ruzsa hδ hnA hBA (Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP.RealCoverBound.comm_sum hBA) hgA₀
  -- Step 3: A₀ + t B₁, through `A₀ ∩ A₁`
  have hX0 : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealCoverBound δ (A₀ + (A₀ ∩ A₁)) (36 * M * M / (t₀ * (B₀.card : ℝ) / 4)) :=
    (Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP.RealCoverBound.of_subset_sum hAA) subset_rfl Finset.inter_subset_left
  have hX1 : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealCoverBound δ ((A₀ ∩ A₁) + Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage t B₁) M :=
    (Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP.RealCoverBound.of_subset_sum h₁) Finset.inter_subset_right subset_rfl
  have hXsep : ∀ x ∈ A₀ ∩ A₁, ∀ y ∈ A₀ ∩ A₁, x ≠ y → δ ≤ dist x y :=
    fun x hx y hy hne => hA₀sep x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1 hne
  have hgX : a ≤ (((A₀ ∩ A₁).image (Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ)).card : ℝ) := by
    rw [grid_card_eq_of_separated hδ hXsep]
    exact hX
  have hAtB₁ : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealCoverBound δ (A₀ + Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage t B₁)
      (36 * (36 * M * M / (t₀ * (B₀.card : ℝ) / 4)) * M / a) :=
    RealCoverBound.ruzsa hδ ha hX0 hX1 hgX
  -- Step 4: A₀ + t B₀, through `t (B₀ ∩ B₁)`
  have hY0 : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealCoverBound δ (A₀ + Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage t (B₀ ∩ B₁))
      (36 * (36 * M * M / (t₀ * (B₀.card : ℝ) / 4)) * M / a) := by
    apply (Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP.RealCoverBound.of_subset_sum hAtB₁) subset_rfl
    exact Finset.image_subset_image Finset.inter_subset_right
  have hY1 : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealCoverBound δ (Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage t (B₀ ∩ B₁) + Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage t B₀)
      (36 * (3 * (1 / t₀) * M) * (3 * (1 / t₀) * M) / (A₀.card : ℝ)) := by
    have h := RealCoverBound.scale_contract hδ.le (u := t)
      (by rw [abs_of_pos htp]; exact ht1) hBB
    have heq : (B₀ + B₀).image (fun x => t * x) = Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage t B₀ + Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage t B₀ := by
      have := realScalarImage_add t B₀ B₀
      simpa only [Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage] using this
    rw [heq] at h
    apply (Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP.RealCoverBound.of_subset_sum h) _ subset_rfl
    exact Finset.image_subset_image Finset.inter_subset_left
  have hYsep : ∀ x ∈ B₀ ∩ B₁, ∀ y ∈ B₀ ∩ B₁, x ≠ y → δ ≤ dist x y :=
    fun x hx y hy hne => hB₀sep x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1 hne
  have hgY : t * b / 4 ≤ (((Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage t (B₀ ∩ B₁)).image (Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ)).card : ℝ) := by
    have h := scaled_grid_card_lower hδ htp ht1 (B₀ ∩ B₁) hYsep
    have hb' : t * b ≤ t * ((B₀ ∩ B₁).card : ℝ) := mul_le_mul_of_nonneg_left hY htp.le
    simp only [Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage]
    linarith
  have hfinal := RealCoverBound.ruzsa hδ (by positivity) hY0 hY1 hgY
  apply hfinal.mono subset_rfl
  -- the constant
  have hτ4 : τ ^ 4 ≤ t * t₀ ^ 3 := by
    have h1 : τ ^ 3 ≤ t₀ ^ 3 := pow_le_pow_left₀ hτ.le ht₀ 3
    calc τ ^ 4 = τ * τ ^ 3 := by ring
      _ ≤ t * t₀ ^ 3 := mul_le_mul ht h1 (by positivity) htp.le
  have hid : 36 * (36 * (36 * M * M / (t₀ * (B₀.card : ℝ) / 4)) * M / a) *
      (36 * (3 * (1 / t₀) * M) * (3 * (1 / t₀) * M) / (A₀.card : ℝ)) / (t * b / 4) =
      241864704 * M ^ 5 / ((t * t₀ ^ 3) * a * b * (A₀.card : ℝ) * (B₀.card : ℝ)) := by
    field_simp
    ring
  rw [hid]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have hab : 0 < a * b * (A₀.card : ℝ) * (B₀.card : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_right hτ4 hab.le
  nlinarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.rectangular_projection_image, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RectangularScalarTransfer.lean:8-20, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias rectangular_projection_image := Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP.rectangular_projection_image

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.grid_power_lower, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ProductSumNumerics.lean:18-27, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias grid_power_lower := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.grid_power_lower

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.RealFiniteFrostman.card_power_lower, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RectangularNumerics.lean:6-17, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias RealFiniteFrostman.card_power_lower := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman.card_power_lower

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.RealFiniteFrostman.div_image_same_scale, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RectangularScalarTransfer.lean:22-50, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias RealFiniteFrostman.div_image_same_scale := Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP.RealFiniteFrostman.div_image_same_scale

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.RealFiniteFrostman.exists_separated_pair, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RealFrostmanPair.lean:6-21, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias RealFiniteFrostman.exists_separated_pair := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman.exists_separated_pair

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.SmallScalarProjection, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ScalarAlgebra.lean:11-12, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
noncomputable abbrev SmallScalarProjection := @Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.SmallScalarProjection

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.Covers.div_product_sum, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RealNormalization.lean:35-59, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias Covers.div_product_sum := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.Covers.div_product_sum

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

end WZAdaptation
