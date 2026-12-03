-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part6.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part5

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
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.RealFiniteFrostman.weaken, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/PopularScalarFamily.lean:9-14, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias RealFiniteFrostman.weaken := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman.weaken

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.commonNbhd, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/PathLemma.lean:43-45, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped BigOperators
section PathLemma
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The common neighbourhood of `x` and `x'` inside `B`. -/
def commonNbhd (B : Finset Y) (G : Finset (X × Y)) (x x' : X) : Finset Y :=
  B.filter (fun y => (x, y) ∈ G ∧ (x', y) ∈ G)

end PathLemma
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.badPairs, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/PathLemma.lean:78-81, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped BigOperators
section PathLemma
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Pairs of `S` with fewer than `θ` common neighbours. -/
noncomputable def badPairs (S : Finset X) (B : Finset Y) (G : Finset (X × Y)) (θ : ℝ) :
    Finset (X × X) :=
  (S ×ˢ S).filter (fun p => ((commonNbhd B G p.1 p.2).card : ℝ) < θ)

end PathLemma
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.card_filter_product_eq_sum, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/PathLemma.lean:26-30, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped BigOperators
section PathLemma
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

omit [DecidableEq X] [DecidableEq Y] in
theorem card_filter_product_eq_sum (s : Finset X) (t : Finset Y) (P : X × Y → Prop)
    [DecidablePred P] :
    ((s ×ˢ t).filter P).card = ∑ x ∈ s, (t.filter (fun y => P (x, y))).card := by
  rw [Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl (fun x _ => (Finset.card_filter _ _).symm)

end PathLemma
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.rightDeg, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/PathLemma.lean:74-76, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped BigOperators
section PathLemma
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The degree of `x` into `B`. -/
def rightDeg (B : Finset Y) (G : Finset (X × Y)) (x : X) : ℕ :=
  (B.filter (fun y => (x, y) ∈ G)).card

end PathLemma
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.card_eq_sum_rightDeg, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/PathLemma.lean:83-92, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped BigOperators
section PathLemma
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem card_eq_sum_rightDeg (A : Finset X) (B : Finset Y) (G : Finset (X × Y))
    (hG : G ⊆ A ×ˢ B) : (G.card : ℝ) = ∑ x ∈ A, (rightDeg B G x : ℝ) := by
  have hGeq : G = (A ×ˢ B).filter (fun q => q ∈ G) := by
    ext q
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨hG h, h⟩, fun h => h.2⟩
  have h1 : G.card = ((A ×ˢ B).filter (fun q => q ∈ G)).card := congrArg Finset.card hGeq
  rw [h1, card_filter_product_eq_sum]
  push_cast
  rfl

end PathLemma
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.leftNbhd, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/PathLemma.lean:39-41, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped BigOperators
section PathLemma
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The neighbourhood of `y` inside `S`. -/
def leftNbhd (S : Finset X) (G : Finset (X × Y)) (y : Y) : Finset X :=
  S.filter (fun x => (x, y) ∈ G)

end PathLemma
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.sum_card_filter_swap, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/PathLemma.lean:33-37, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped BigOperators
section PathLemma
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

omit [DecidableEq X] [DecidableEq Y] in
theorem sum_card_filter_swap (s : Finset X) (t : Finset Y) (P : X → Y → Prop)
    [∀ x y, Decidable (P x y)] :
    ∑ y ∈ t, (s.filter (fun x => P x y)).card = ∑ x ∈ s, (t.filter (fun y => P x y)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

end PathLemma
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.sum_card_pairs_filter, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/PathLemma.lean:47-72, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped BigOperators
section PathLemma
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Double counting of the pairs of left vertices with a common neighbour. -/
theorem sum_card_pairs_filter (S : Finset X) (B : Finset Y) (G : Finset (X × Y))
    (P : X → X → Prop) [∀ x x', Decidable (P x x')] :
    ∑ y ∈ B, (((leftNbhd S G y) ×ˢ (leftNbhd S G y)).filter (fun p => P p.1 p.2)).card =
      ∑ x ∈ S, ∑ x' ∈ S, if P x x' then (commonNbhd B G x x').card else 0 := by
  have h1 (y : Y) : (((leftNbhd S G y) ×ˢ (leftNbhd S G y)).filter (fun p => P p.1 p.2)).card =
      ∑ x ∈ S, ∑ x' ∈ S,
        if (x, y) ∈ G ∧ (x', y) ∈ G ∧ P x x' then 1 else 0 := by
    rw [Finset.card_filter, Finset.sum_product]
    simp only [leftNbhd, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    split_ifs with hx
    · refine Finset.sum_congr rfl (fun x' _ => ?_)
      by_cases hx' : (x', y) ∈ G <;> by_cases hp : P x x' <;> simp [hx, hx', hp]
    · symm
      apply Finset.sum_eq_zero
      intro x' _
      simp [hx]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x' _ => ?_)
  by_cases hp : P x x'
  · simp only [hp, ite_true, commonNbhd, Finset.card_filter, and_true]
  · simp [hp]

end PathLemma
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.bsg_popular_vertex, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/PathLemma.lean:94-216, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped BigOperators
section PathLemma
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Steps A and C of the graph lemma: a vertex `y0` whose neighbourhood `X2` among the
high-degree vertices is large and has few bad pairs. -/
theorem bsg_popular_vertex (A : Finset X) (B : Finset Y) (G : Finset (X × Y))
    (hG : G ⊆ A ×ˢ B) (hA : A.Nonempty) (hB : B.Nonempty) {α : ℝ} (hα : 0 < α)
    (hdense : α * (A.card : ℝ) * (B.card : ℝ) ≤ (G.card : ℝ)) :
    ∃ X2 : Finset X, X2 ⊆ A ∧ (∀ x ∈ X2, α * (B.card : ℝ) / 2 ≤ (rightDeg B G x : ℝ)) ∧
      α * (A.card : ℝ) / 3 ≤ (X2.card : ℝ) ∧
      (16 / α) * ((badPairs X2 B G (α ^ 3 / 128 * (B.card : ℝ))).card : ℝ) ≤
        (X2.card : ℝ) ^ 2 := by
  classical
  obtain ⟨nA, hnA⟩ : ∃ n : ℝ, n = (A.card : ℝ) := ⟨_, rfl⟩
  obtain ⟨nB, hnB⟩ : ∃ n : ℝ, n = (B.card : ℝ) := ⟨_, rfl⟩
  rw [← hnA, ← hnB] at hdense ⊢
  have hnA0 : 0 < nA := by rw [hnA]; exact_mod_cast hA.card_pos
  have hnB0 : 0 < nB := by rw [hnB]; exact_mod_cast hB.card_pos
  have hGsum := card_eq_sum_rightDeg A B G hG
  -- Step A
  obtain ⟨X1, hX1⟩ : ∃ S : Finset X, S = A.filter (fun x => α * nB / 2 ≤ (rightDeg B G x : ℝ)) :=
    ⟨_, rfl⟩
  have hX1A : X1 ⊆ A := hX1 ▸ Finset.filter_subset _ _
  have hX1deg : ∀ x ∈ X1, α * nB / 2 ≤ (rightDeg B G x : ℝ) := by
    intro x hx
    rw [hX1] at hx
    exact (Finset.mem_filter.mp hx).2
  have hX1sum : α * nA * nB / 2 ≤ ∑ x ∈ X1, (rightDeg B G x : ℝ) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not A
      (fun x => α * nB / 2 ≤ (rightDeg B G x : ℝ)) (fun x => (rightDeg B G x : ℝ))
    have hlow : ∑ x ∈ A.filter (fun x => ¬ α * nB / 2 ≤ (rightDeg B G x : ℝ)),
        (rightDeg B G x : ℝ) ≤ nA * (α * nB / 2) := by
      calc _ ≤ ∑ x ∈ A.filter (fun x => ¬ α * nB / 2 ≤ (rightDeg B G x : ℝ)), α * nB / 2 :=
            Finset.sum_le_sum (fun x hx => (not_le.mp (Finset.mem_filter.mp hx).2).le)
        _ = ((A.filter (fun x => ¬ α * nB / 2 ≤ (rightDeg B G x : ℝ))).card : ℝ) *
              (α * nB / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ nA * (α * nB / 2) := by
            gcongr
            rw [hnA]
            exact_mod_cast Finset.card_filter_le _ _
    rw [hX1]
    linarith
  -- Step C
  have hfsum : ∑ y ∈ B, ((leftNbhd X1 G y).card : ℝ) = ∑ x ∈ X1, (rightDeg B G x : ℝ) := by
    have h := sum_card_filter_swap X1 B (fun x y => (x, y) ∈ G)
    exact_mod_cast h
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = α ^ 3 / 128 * nB := ⟨_, rfl⟩
  have hsq : ∑ y ∈ B, ((leftNbhd X1 G y).card : ℝ) ^ 2 =
      ∑ x ∈ X1, ∑ x' ∈ X1, ((commonNbhd B G x x').card : ℝ) := by
    have h := sum_card_pairs_filter X1 B G (fun _ _ => True)
    simp only [Finset.filter_true, ite_true, Finset.card_product] at h
    have h' : ∑ y ∈ B, (((leftNbhd X1 G y).card * (leftNbhd X1 G y).card : ℕ) : ℝ) =
        ∑ x ∈ X1, ∑ x' ∈ X1, (((commonNbhd B G x x').card : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [← h']
    refine Finset.sum_congr rfl (fun y _ => ?_)
    push_cast
    ring
  have hbad : ∑ y ∈ B, ((badPairs (leftNbhd X1 G y) B G θ).card : ℝ) ≤ nA ^ 2 * θ := by
    have h := sum_card_pairs_filter X1 B G (fun x x' => ((commonNbhd B G x x').card : ℝ) < θ)
    have h' : ∑ y ∈ B, ((badPairs (leftNbhd X1 G y) B G θ).card : ℝ) =
        ∑ x ∈ X1, ∑ x' ∈ X1, ((if ((commonNbhd B G x x').card : ℝ) < θ then
          (commonNbhd B G x x').card else 0 : ℕ) : ℝ) := by
      simp only [badPairs]
      exact_mod_cast h
    rw [h']
    have hX1c : (X1.card : ℝ) ≤ nA := by rw [hnA]; exact_mod_cast Finset.card_le_card hX1A
    have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
    calc ∑ x ∈ X1, ∑ x' ∈ X1, ((if ((commonNbhd B G x x').card : ℝ) < θ then
          (commonNbhd B G x x').card else 0 : ℕ) : ℝ)
        ≤ ∑ x ∈ X1, ∑ x' ∈ X1, θ := by
          apply Finset.sum_le_sum
          intro x _
          apply Finset.sum_le_sum
          intro x' _
          by_cases hb : ((commonNbhd B G x x').card : ℝ) < θ
          · simp only [hb, ite_true]
            exact hb.le
          · simp only [hb, ite_false, Nat.cast_zero]
            exact hθ0
      _ = (X1.card : ℝ) ^ 2 * θ := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ nA ^ 2 * θ := by gcongr
  have hcs : (∑ y ∈ B, ((leftNbhd X1 G y).card : ℝ)) ^ 2 ≤
      nB * ∑ y ∈ B, ((leftNbhd X1 G y).card : ℝ) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := B) (f := fun y => ((leftNbhd X1 G y).card : ℝ))
    rw [hnB]
    simpa using this
  have hmain : ∑ y ∈ B, α ^ 2 * nA ^ 2 / 8 ≤ ∑ y ∈ B, (((leftNbhd X1 G y).card : ℝ) ^ 2 -
      (16 / α) * ((badPairs (leftNbhd X1 G y) B G θ).card : ℝ)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← hnB]
    have hfs : α * nA * nB / 2 ≤ ∑ y ∈ B, ((leftNbhd X1 G y).card : ℝ) := hfsum ▸ hX1sum
    have hsq2 : (α * nA * nB / 2) ^ 2 ≤ nB * ∑ y ∈ B, ((leftNbhd X1 G y).card : ℝ) ^ 2 :=
      (pow_le_pow_left₀ (by positivity) hfs 2).trans hcs
    have hlb : (16 / α) * ∑ y ∈ B, ((badPairs (leftNbhd X1 G y) B G θ).card : ℝ) ≤
        (16 / α) * (nA ^ 2 * θ) := mul_le_mul_of_nonneg_left hbad (by positivity)
    have hid : (16 / α) * (nA ^ 2 * θ) = nA ^ 2 * nB * (α ^ 2 / 8) := by
      rw [hθ]; field_simp; ring
    have hsq3 : nB * (α ^ 2 * nA ^ 2 / 4) ≤ ∑ y ∈ B, ((leftNbhd X1 G y).card : ℝ) ^ 2 := by
      have : nB * (nB * (α ^ 2 * nA ^ 2 / 4)) ≤
          nB * ∑ y ∈ B, ((leftNbhd X1 G y).card : ℝ) ^ 2 := by
        have e : nB * (nB * (α ^ 2 * nA ^ 2 / 4)) = (α * nA * nB / 2) ^ 2 := by ring
        rw [e]; exact hsq2
      exact le_of_mul_le_mul_left this hnB0
    have e2 : nB * (α ^ 2 * nA ^ 2 / 8) = nB * (α ^ 2 * nA ^ 2 / 4) - nA ^ 2 * nB * (α ^ 2 / 8) := by
      ring
    rw [e2]
    linarith
  obtain ⟨y0, hy0B, hy0⟩ := Finset.exists_le_of_sum_le hB hmain
  refine ⟨leftNbhd X1 G y0, (Finset.filter_subset _ _).trans hX1A,
    fun x hx => hX1deg x (Finset.mem_filter.mp hx).1, ?_, ?_⟩
  · have hbn : (0 : ℝ) ≤ (16 / α) * ((badPairs (leftNbhd X1 G y0) B G θ).card : ℝ) := by
      positivity
    have h9 : (α * nA / 3) ^ 2 ≤ ((leftNbhd X1 G y0).card : ℝ) ^ 2 := by
      have e : (α * nA / 3) ^ 2 = α ^ 2 * nA ^ 2 / 9 := by ring
      have : α ^ 2 * nA ^ 2 / 9 ≤ α ^ 2 * nA ^ 2 / 8 := by
        have : 0 ≤ α ^ 2 * nA ^ 2 := by positivity
        linarith
      linarith
    have hpos : 0 ≤ α * nA / 3 := by positivity
    exact (pow_le_pow_iff_left₀ hpos (Nat.cast_nonneg _) (by norm_num)).mp h9
  · rw [← hθ]
    have : 0 ≤ α ^ 2 * nA ^ 2 / 8 := by positivity
    linarith

end PathLemma
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.pathSet, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/PathLemma.lean:20-23, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped BigOperators
section PathLemma
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The paths `a – y – x – b` of length three in `G`, recorded as the pairs `(x, y)`. -/
def pathSet (A : Finset X) (B : Finset Y) (G : Finset (X × Y)) (a : X) (b : Y) :
    Finset (X × Y) :=
  (A ×ˢ B).filter (fun q => (a, q.2) ∈ G ∧ q ∈ G ∧ (q.1, b) ∈ G)

end PathLemma
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.bsg_path_lemma, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/PathLemma.lean:218-382, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped BigOperators
section PathLemma
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Graph lemma of Balog–Szemerédi–Gowers.** In a relation `G ⊆ A × B` of density `α`,
there are `A' ⊆ A` and `B' ⊆ B` of proportional size such that every pair of `A' × B'` is
joined by at least `α ^ 5 * #A * #B / 3072` paths of length three. -/
theorem bsg_path_lemma (A : Finset X) (B : Finset Y) (G : Finset (X × Y)) (hG : G ⊆ A ×ˢ B)
    (hA : A.Nonempty) (hB : B.Nonempty) {α : ℝ} (hα : 0 < α)
    (hdense : α * (A.card : ℝ) * (B.card : ℝ) ≤ (G.card : ℝ)) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, α * (A.card : ℝ) / 6 ≤ (A'.card : ℝ) ∧
      α * (B.card : ℝ) / 4 ≤ (B'.card : ℝ) ∧
      ∀ a ∈ A', ∀ b ∈ B',
        α ^ 5 * (A.card : ℝ) * (B.card : ℝ) / 3072 ≤ ((pathSet A B G a b).card : ℝ) := by
  classical
  obtain ⟨X2, hX2A, hX2deg, hX2low, hX2bad⟩ := bsg_popular_vertex A B G hG hA hB hα hdense
  obtain ⟨nA, hnA⟩ : ∃ n : ℝ, n = (A.card : ℝ) := ⟨_, rfl⟩
  obtain ⟨nB, hnB⟩ : ∃ n : ℝ, n = (B.card : ℝ) := ⟨_, rfl⟩
  rw [← hnA] at hX2low ⊢
  rw [← hnB] at hX2bad hX2deg ⊢
  have hnA0 : 0 < nA := by rw [hnA]; exact_mod_cast hA.card_pos
  have hnB0 : 0 < nB := by rw [hnB]; exact_mod_cast hB.card_pos
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = α ^ 3 / 128 * nB := ⟨_, rfl⟩
  rw [← hθ] at hX2bad
  obtain ⟨m2, hm2⟩ : ∃ m : ℝ, m = (X2.card : ℝ) := ⟨_, rfl⟩
  rw [← hm2] at hX2low hX2bad
  have hm2pos : 0 < m2 := lt_of_lt_of_le (by positivity) hX2low
  -- Step D
  let bc : X → ℕ := fun x => (X2.filter (fun x' => ((commonNbhd B G x x').card : ℝ) < θ)).card
  have hbcsum : ∑ x ∈ X2, (bc x : ℝ) = ((badPairs X2 B G θ).card : ℝ) := by
    have h := card_filter_product_eq_sum X2 X2
      (fun p => ((commonNbhd B G p.1 p.2).card : ℝ) < θ)
    simp only [badPairs]
    exact_mod_cast h.symm
  obtain ⟨A', hA'⟩ : ∃ S : Finset X, S = X2.filter (fun x => (bc x : ℝ) ≤ α * m2 / 8) :=
    ⟨_, rfl⟩
  have hA'X2 : A' ⊆ X2 := hA' ▸ Finset.filter_subset _ _
  have hA'bc : ∀ a ∈ A', (bc a : ℝ) ≤ α * m2 / 8 := by
    intro a ha
    rw [hA'] at ha
    exact (Finset.mem_filter.mp ha).2
  have hA'card : m2 / 2 ≤ (A'.card : ℝ) := by
    obtain ⟨R, hR⟩ : ∃ S : Finset X, S = X2.filter (fun x => ¬ (bc x : ℝ) ≤ α * m2 / 8) :=
      ⟨_, rfl⟩
    have hRA : (A'.card : ℝ) + (R.card : ℝ) = m2 := by
      rw [hA', hR, hm2]
      exact_mod_cast Finset.card_filter_add_card_filter_not _
    have hRsum : (R.card : ℝ) * (α * m2 / 8) ≤ ∑ x ∈ R, (bc x : ℝ) := by
      calc (R.card : ℝ) * (α * m2 / 8) = ∑ x ∈ R, α * m2 / 8 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ R, (bc x : ℝ) := by
            apply Finset.sum_le_sum
            intro x hx
            rw [hR] at hx
            exact (not_le.mp (Finset.mem_filter.mp hx).2).le
    have hRle : ∑ x ∈ R, (bc x : ℝ) ≤ ∑ x ∈ X2, (bc x : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (hR ▸ Finset.filter_subset _ _)
        (fun _ _ _ => Nat.cast_nonneg _)
    -- (16/α) * bad ≤ m2^2, so R * (α m2 / 8) ≤ α m2^2 / 16
    have hbad' : ((badPairs X2 B G θ).card : ℝ) ≤ α * m2 ^ 2 / 16 := by
      have h := hX2bad
      rw [div_mul_eq_mul_div, div_le_iff₀ hα] at h
      linarith
    have hR2 : (R.card : ℝ) * (α * m2 / 8) ≤ α * m2 ^ 2 / 16 := by linarith
    have hR3 : (R.card : ℝ) ≤ m2 / 2 := by
      have hαm : 0 < α * m2 := by positivity
      have e : α * m2 ^ 2 / 16 = (m2 / 2) * (α * m2 / 8) := by ring
      rw [e] at hR2
      exact le_of_mul_le_mul_right hR2 (by positivity)
    linarith
  have hA'low : α * nA / 6 ≤ (A'.card : ℝ) := by linarith
  -- Step E
  obtain ⟨B', hB'⟩ : ∃ S : Finset Y,
      S = B.filter (fun y => α * m2 / 4 ≤ ((leftNbhd X2 G y).card : ℝ)) := ⟨_, rfl⟩
  have hB'B : B' ⊆ B := hB' ▸ Finset.filter_subset _ _
  have hB'mem : ∀ y ∈ B', α * m2 / 4 ≤ ((leftNbhd X2 G y).card : ℝ) := by
    intro y hy
    rw [hB'] at hy
    exact (Finset.mem_filter.mp hy).2
  have hB'low : α * nB / 4 ≤ (B'.card : ℝ) := by
    have hsw : ∑ y ∈ B, ((leftNbhd X2 G y).card : ℝ) = ∑ x ∈ X2, (rightDeg B G x : ℝ) := by
      have h := sum_card_filter_swap X2 B (fun x y => (x, y) ∈ G)
      exact_mod_cast h
    have hlow : m2 * (α * nB / 2) ≤ ∑ x ∈ X2, (rightDeg B G x : ℝ) := by
      calc m2 * (α * nB / 2) = ∑ x ∈ X2, α * nB / 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, hm2]
        _ ≤ ∑ x ∈ X2, (rightDeg B G x : ℝ) := Finset.sum_le_sum hX2deg
    have hsplit := Finset.sum_filter_add_sum_filter_not B
      (fun y => α * m2 / 4 ≤ ((leftNbhd X2 G y).card : ℝ))
      (fun y => ((leftNbhd X2 G y).card : ℝ))
    rw [← hB'] at hsplit
    have hin : ∑ y ∈ B', ((leftNbhd X2 G y).card : ℝ) ≤ (B'.card : ℝ) * m2 := by
      calc ∑ y ∈ B', ((leftNbhd X2 G y).card : ℝ) ≤ ∑ y ∈ B', m2 := by
            apply Finset.sum_le_sum
            intro y _
            rw [hm2]
            exact_mod_cast Finset.card_filter_le _ _
        _ = (B'.card : ℝ) * m2 := by rw [Finset.sum_const, nsmul_eq_mul]
    have hout : ∑ y ∈ B.filter (fun y => ¬ α * m2 / 4 ≤ ((leftNbhd X2 G y).card : ℝ)),
        ((leftNbhd X2 G y).card : ℝ) ≤ nB * (α * m2 / 4) := by
      calc _ ≤ ∑ y ∈ B.filter (fun y => ¬ α * m2 / 4 ≤ ((leftNbhd X2 G y).card : ℝ)),
            α * m2 / 4 :=
            Finset.sum_le_sum (fun y hy => (not_le.mp (Finset.mem_filter.mp hy).2).le)
        _ = ((B.filter (fun y => ¬ α * m2 / 4 ≤
              ((leftNbhd X2 G y).card : ℝ))).card : ℝ) * (α * m2 / 4) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ nB * (α * m2 / 4) := by
            gcongr
            rw [hnB]
            exact_mod_cast Finset.card_filter_le _ _
    have hkey : m2 * (α * nB / 4) ≤ (B'.card : ℝ) * m2 := by nlinarith
    have hkey' : (α * nB / 4) * m2 ≤ (B'.card : ℝ) * m2 := by linarith
    exact le_of_mul_le_mul_right hkey' hm2pos
  -- Step F
  refine ⟨A', hA'X2.trans hX2A, B', hB'B, hA'low, hB'low, ?_⟩
  intro a ha b hb
  obtain ⟨Good, hGood⟩ : ∃ S : Finset X,
      S = (leftNbhd X2 G b).filter (fun x' => ¬ ((commonNbhd B G a x').card : ℝ) < θ) :=
    ⟨_, rfl⟩
  have hGoodcard : α * m2 / 8 ≤ (Good.card : ℝ) := by
    have hsplit : (((leftNbhd X2 G b).filter
          (fun x' => ((commonNbhd B G a x').card : ℝ) < θ)).card : ℝ) + (Good.card : ℝ) =
        ((leftNbhd X2 G b).card : ℝ) := by
      rw [hGood]
      exact_mod_cast Finset.card_filter_add_card_filter_not _
    have hsub : (leftNbhd X2 G b).filter (fun x' => ((commonNbhd B G a x').card : ℝ) < θ) ⊆
        X2.filter (fun x' => ((commonNbhd B G a x').card : ℝ) < θ) :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    have hle : (((leftNbhd X2 G b).filter
          (fun x' => ((commonNbhd B G a x').card : ℝ) < θ)).card : ℝ) ≤ (bc a : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have h1 := hB'mem b hb
    have h2 := hA'bc a ha
    linarith
  have hsubset : (Good ×ˢ B).filter (fun q => (a, q.2) ∈ G ∧ (q.1, q.2) ∈ G) ⊆
      pathSet A B G a b := by
    intro q hq
    obtain ⟨hqprod, hqa, hqG⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqprod
    rw [hGood] at hq1
    have hq1N : q.1 ∈ leftNbhd X2 G b := (Finset.mem_filter.mp hq1).1
    have hq1X2 : q.1 ∈ X2 := (Finset.mem_filter.mp hq1N).1
    have hq1b : (q.1, b) ∈ G := (Finset.mem_filter.mp hq1N).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hX2A hq1X2, hq2⟩, hqa, ?_, hq1b⟩
    simpa using hqG
  have hcount : ((Good ×ˢ B).filter (fun q => (a, q.2) ∈ G ∧ (q.1, q.2) ∈ G)).card =
      ∑ x' ∈ Good, (commonNbhd B G a x').card := by
    rw [card_filter_product_eq_sum]
    rfl
  have hcodeg : ∀ x' ∈ Good, θ ≤ ((commonNbhd B G a x').card : ℝ) := by
    intro x' hx'
    rw [hGood] at hx'
    exact not_lt.mp (Finset.mem_filter.mp hx').2
  have hsum : (Good.card : ℝ) * θ ≤ ((pathSet A B G a b).card : ℝ) := by
    calc (Good.card : ℝ) * θ = ∑ x' ∈ Good, θ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x' ∈ Good, ((commonNbhd B G a x').card : ℝ) := Finset.sum_le_sum hcodeg
      _ = (((Good ×ˢ B).filter (fun q => (a, q.2) ∈ G ∧ (q.1, q.2) ∈ G)).card : ℝ) := by
          rw [hcount]; push_cast; rfl
      _ ≤ ((pathSet A B G a b).card : ℝ) := by exact_mod_cast Finset.card_le_card hsubset
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have h1 : α * (α * nA / 3) / 8 ≤ (Good.card : ℝ) := by
    have : α * (α * nA / 3) / 8 ≤ α * m2 / 8 := by gcongr
    linarith
  have h2 : α * (α * nA / 3) / 8 * θ ≤ (Good.card : ℝ) * θ :=
    mul_le_mul_of_nonneg_right h1 hθ0
  have hid : α * (α * nA / 3) / 8 * θ = α ^ 5 * nA * nB / 3072 := by
    rw [hθ]; ring
  linarith

end PathLemma
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.factor_ratio_budget, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/DenseFamily.lean:20-36, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped Pointwise
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem factor_ratio_budget {δ κ σ C nA nB : ℝ} (hδ : 0 < δ) (hCb : C ≤ δ ^ (-κ))
    (_hnA : 0 < nA) (hnB : 0 < nB) (hnAb : nA ≤ δ ^ (-σ - κ)) (hnBl : 1 ≤ nB * C * δ ^ σ) :
    nA ≤ δ ^ (-(2 * κ)) * nB := by
  have hσp : 0 < δ ^ σ := Real.rpow_pos_of_pos hδ σ
  have h1 : nA * 1 ≤ δ ^ (-σ - κ) * (nB * C * δ ^ σ) :=
    mul_le_mul hnAb hnBl zero_le_one (by positivity)
  have h2 : δ ^ (-σ - κ) * (nB * C * δ ^ σ) ≤ δ ^ (-σ - κ) * (nB * δ ^ (-κ) * δ ^ σ) := by
    gcongr
  have h3 : δ ^ (-σ - κ) * (nB * δ ^ (-κ) * δ ^ σ) = δ ^ (-(2 * κ)) * nB := by
    have e : δ ^ (-σ - κ) * δ ^ (-κ) * δ ^ σ = δ ^ (-(2 * κ)) := by
      rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]
      congr 1
      ring
    calc δ ^ (-σ - κ) * (nB * δ ^ (-κ) * δ ^ σ) = (δ ^ (-σ - κ) * δ ^ (-κ) * δ ^ σ) * nB := by
          ring
      _ = δ ^ (-(2 * κ)) * nB := by rw [e]
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.transferConst, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/DenseFamily.lean:82-83, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped Pointwise
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The constant of `transfer_budget`. -/
noncomputable def transferConst : ℝ := 241864704 * 23887872 ^ 5 * 1327104 * 24

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.transferConst_pos, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/DenseFamily.lean:85-85, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped Pointwise
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem transferConst_pos : 0 < transferConst := by unfold transferConst; positivity

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.family_final_budget, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/DenseFamily.lean:168-185, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped Pointwise
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem family_final_budget {δ κ nA : ℝ} (hδ : 0 < δ) (hnA : 0 < nA)
    (hK : 6 * transferConst + 1 ≤ δ ^ (-(99 * κ))) :
    transferConst * δ ^ (-(100 * κ)) * nA < δ ^ (-(199 * κ)) * nA / 6 := by
  have e : δ ^ (-(199 * κ)) = δ ^ (-(99 * κ)) * δ ^ (-(100 * κ)) := by
    rw [← Real.rpow_add hδ]
    congr 1
    ring
  rw [e]
  have hp : 0 < δ ^ (-(100 * κ)) * nA := mul_pos (Real.rpow_pos_of_pos hδ _) hnA
  have hT := transferConst_pos
  have h1 : transferConst * 6 < δ ^ (-(99 * κ)) := by linarith
  have h2 := mul_lt_mul_of_pos_right h1 hp
  have e2 : δ ^ (-(99 * κ)) * δ ^ (-(100 * κ)) * nA / 6 =
      δ ^ (-(99 * κ)) * (δ ^ (-(100 * κ)) * nA) / 6 := by ring
  rw [e2, lt_div_iff₀ (by norm_num : (0 : ℝ) < 6)]
  calc transferConst * δ ^ (-(100 * κ)) * nA * 6 =
      transferConst * 6 * (δ ^ (-(100 * κ)) * nA) := by ring
    _ < _ := h2

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.path_cover_budget, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/DenseFamily.lean:38-80, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped Pointwise
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem path_cover_budget {δ κ nA nB m t : ℝ} (hδ : 0 < δ)
    (_hnA : 0 < nA) (hnB : 0 < nB) (hratio : nA ≤ δ ^ (-(2 * κ)) * nB)
    (hm0 : 0 ≤ m) (hm : m ≤ δ ^ (-κ) * nA) (ht : δ ^ (4 * κ) ≤ t) :
    7776 * m ^ 3 / (δ ^ (5 * κ) * nA * nB / 3072 * t) ≤ 23887872 * δ ^ (-(14 * κ)) * nA := by
  have hm3 : m ^ 3 ≤ δ ^ (-(3 * κ)) * nA ^ 3 := by
    have h := pow_le_pow_left₀ hm0 hm 3
    have e : (δ ^ (-κ) * nA) ^ 3 = δ ^ (-(3 * κ)) * nA ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
      congr 2
      push_cast
      ring
    linarith
  have hden : δ ^ (9 * κ) * nA * nB / 3072 ≤ δ ^ (5 * κ) * nA * nB / 3072 * t := by
    have e : δ ^ (9 * κ) = δ ^ (5 * κ) * δ ^ (4 * κ) := by
      rw [← Real.rpow_add hδ]
      congr 1
      ring
    rw [e]
    have : δ ^ (5 * κ) * δ ^ (4 * κ) * nA * nB / 3072 =
        δ ^ (5 * κ) * nA * nB / 3072 * δ ^ (4 * κ) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  have hden0 : 0 < δ ^ (9 * κ) * nA * nB / 3072 := by positivity
  calc 7776 * m ^ 3 / (δ ^ (5 * κ) * nA * nB / 3072 * t)
      ≤ 7776 * m ^ 3 / (δ ^ (9 * κ) * nA * nB / 3072) :=
        div_le_div_of_nonneg_left (by positivity) hden0 hden
    _ ≤ 7776 * (δ ^ (-(3 * κ)) * nA ^ 3) / (δ ^ (9 * κ) * nA * nB / 3072) := by
        gcongr
    _ = 23887872 * (δ ^ (-(3 * κ)) / δ ^ (9 * κ)) * nA * (nA / nB) := by
        field_simp
        ring
    _ ≤ 23887872 * (δ ^ (-(3 * κ)) / δ ^ (9 * κ)) * nA * δ ^ (-(2 * κ)) := by
        gcongr
        rw [div_le_iff₀ hnB]
        linarith
    _ = 23887872 * δ ^ (-(14 * κ)) * nA := by
        have e : δ ^ (-(3 * κ)) / δ ^ (9 * κ) * δ ^ (-(2 * κ)) = δ ^ (-(14 * κ)) := by
          rw [← Real.rpow_sub hδ, ← Real.rpow_add hδ]
          congr 1
          ring
        calc 23887872 * (δ ^ (-(3 * κ)) / δ ^ (9 * κ)) * nA * δ ^ (-(2 * κ))
            = 23887872 * (δ ^ (-(3 * κ)) / δ ^ (9 * κ) * δ ^ (-(2 * κ))) * nA := by ring
          _ = 23887872 * δ ^ (-(14 * κ)) * nA := by rw [e]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.cover_of_grid_image, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/PathCover.lean:19-31, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped Pointwise
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A finite set of reals is covered by closed `δ`-balls centred at its occupied grid cells. -/
theorem cover_of_grid_image {δ : ℝ} (hδ : 0 < δ) (Z : Finset ℝ) :
    Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealCoverBound δ Z ((Z.image (Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ)).card : ℝ) := by
  classical
  let W := Z.image (Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ)
  let e := Fintype.equivFin W
  refine ⟨Fintype.card W, fun i => δ * ((e.symm i).1 : ℝ), ?_, by simp [W]⟩
  intro x hx
  have hw : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ x ∈ W := Finset.mem_image_of_mem _ hx
  refine Set.mem_iUnion.mpr ⟨e ⟨_, hw⟩, ?_⟩
  simp only [Equiv.symm_apply_apply, Metric.mem_closedBall, Real.dist_eq]
  have h := realGridIndex_error hδ x
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.grid_image_card_le_cover, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/GridCoverCard.lean:8-35, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Each real cover ball meets at most a fixed number of occupied grid cells. -/
theorem grid_image_card_le_cover {δ : ℝ} (hδ : 0 < δ) (A : Finset ℝ)
    {m : ℕ} (cc : Fin m → ℝ) (hcov : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Covers δ (↑A : Set ℝ) cc) :
    ((A.image (Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ)).card : ℝ) ≤ 6 * (m : ℝ) := by
  classical
  let D (i : Fin m) := Finset.Icc (Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ (cc i) - 2) (Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ (cc i) + 3)
  let S := Finset.univ.biUnion D
  have hcard (i : Fin m) : (D i).card = 6 := by
    simp only [D, Int.card_Icc]
    omega
  have hS : S.card ≤ 6 * m := by
    have hh := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin m))) (t := D)
    simpa only [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.mul_comm] using hh
  have hsub : A.image (Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ) ⊆ S := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov ha)
    have hea := realGridIndex_error hδ a
    have hec := realGridIndex_error hδ (cc i)
    have hdist := abs_le.mp (show |a - cc i| ≤ δ by simpa only [Metric.mem_closedBall, Real.dist_eq] using hi)
    have hlo : (Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ (cc i) : ℝ) - 2 ≤ (Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ a : ℝ) := by nlinarith
    have hhi : (Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ a : ℝ) ≤ (Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ (cc i) : ℝ) + 3 := by nlinarith
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_univ _, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
    · exact_mod_cast hlo
    · exact_mod_cast hhi
  exact_mod_cast (Finset.card_le_card hsub).trans hS

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.realGridIndex_injective, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/GridQuantization.lean:18-29, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias realGridIndex_injective := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex_injective

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.real_separated_ball_card, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RealSeparatedCounts.lean:6-34, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias real_separated_ball_card := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.real_separated_ball_card

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.grid_fiber_card_le, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/PathCover.lean:33-55, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped Pointwise
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A `δ`-separated set meets an affine preimage `{y | ⌊(a + s y) / δ⌋ = i}` in at most
`1 / s + 2` points. -/
theorem grid_fiber_card_le {δ s a : ℝ} (hδ : 0 < δ) (hs : 0 < s) (S : Finset ℝ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y) (i : ℤ) :
    ((S.filter (fun y => Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ (a + s * y) = i)).card : ℝ) ≤ 1 / s + 2 := by
  have hball : ∀ y ∈ S.filter (fun y => Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ (a + s * y) = i),
      dist y ((δ * i + δ / 2 - a) / s) ≤ δ / 2 / s := by
    intro y hy
    have hi := (Finset.mem_filter.mp hy).2
    have h := realGridIndex_error hδ (a + s * y)
    rw [hi] at h
    have e : y - (δ * i + δ / 2 - a) / s = (a + s * y - δ * i - δ / 2) / s := by
      field_simp
      ring
    rw [Real.dist_eq, e, abs_div, abs_of_pos hs]
    apply div_le_div_of_nonneg_right _ hs.le
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h := real_separated_ball_card hδ (by positivity) _
    (fun x hx y hy hne => hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne)
    hball
  have e : 2 * (δ / 2 / s) + 2 * δ = (1 / s + 2) * δ := by field_simp
  rw [e] at h
  exact le_of_mul_le_mul_right h hδ

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.pathTriples, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/PathCover.lean:57-61, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped Pointwise
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The triples of grid cells of the three projected edges of the paths from `a` to `b`. -/
noncomputable def pathTriples (A B : Finset ℝ) (G : Finset (ℝ × ℝ)) (δ t a b : ℝ) :
    Finset (ℤ × ℤ × ℤ) :=
  (pathSet A B G a b).image (fun q => (Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ (a + t * q.2),
    Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ (q.1 + t * q.2), Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ (q.1 + t * b)))

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.pathSet_card_le_triples, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/PathCover.lean:74-137, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped Pointwise
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Few paths share a triple of grid cells: `#paths ≤ (9 / t) * #triples`. -/
theorem pathSet_card_le_triples (A B : Finset ℝ) (G : Finset (ℝ × ℝ)) {δ t a b : ℝ}
    (hδ : 0 < δ) (ht : 0 < t) (ht1 : t ≤ 1)
    (hAsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ dist x y)
    (hBsep : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → δ ≤ dist x y) :
    ((pathSet A B G a b).card : ℝ) * t ≤ 9 * ((pathTriples A B G δ t a b).card : ℝ) := by
  classical
  let f : ℝ × ℝ → ℤ × ℤ × ℤ := fun q => (Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ (a + t * q.2),
    Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ (q.1 + t * q.2), Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ (q.1 + t * b))
  have hcard := Finset.card_eq_sum_card_image f (pathSet A B G a b)
  have hfib : ∀ τ ∈ (pathSet A B G a b).image f,
      (((pathSet A B G a b).filter (fun q => f q = τ)).card : ℝ) * t ≤ 9 := by
    intro τ _
    have hsub : (pathSet A B G a b).filter (fun q => f q = τ) ⊆
        (A.filter (fun x => Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ (t * b + 1 * x) = τ.2.2)) ×ˢ
          (B.filter (fun y => Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ (a + t * y) = τ.1)) := by
      intro q hq
      obtain ⟨hqP, hqf⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqAB, _, _, _⟩ := Finset.mem_filter.mp hqP
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqAB
      have h1 : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ (a + t * q.2) = τ.1 := by rw [← hqf]
      have h3 : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ (q.1 + t * b) = τ.2.2 := by rw [← hqf]
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hq1, ?_⟩,
        Finset.mem_filter.mpr ⟨hq2, h1⟩⟩
      rw [← h3]
      ring_nf
    have hA := grid_fiber_card_le (a := t * b) hδ one_pos A hAsep τ.2.2
    have hB := grid_fiber_card_le (a := a) hδ ht B hBsep τ.1
    have hle : (((pathSet A B G a b).filter (fun q => f q = τ)).card : ℝ) ≤
        ((A.filter (fun x => Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ (t * b + 1 * x) = τ.2.2)).card : ℝ) *
          ((B.filter (fun y => Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ (a + t * y) = τ.1)).card : ℝ) := by
      rw [← Nat.cast_mul, ← Finset.card_product]
      exact_mod_cast Finset.card_le_card hsub
    have hBt : ((B.filter (fun y => Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ (a + t * y) = τ.1)).card : ℝ) * t ≤ 3 := by
      have : (1 / t + 2) * t ≤ 3 := by
        field_simp
        linarith
      calc _ ≤ (1 / t + 2) * t := mul_le_mul_of_nonneg_right hB ht.le
        _ ≤ 3 := this
    have hA3 : ((A.filter (fun x => Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ (t * b + 1 * x) = τ.2.2)).card : ℝ) ≤ 3 := by
      have : (1 : ℝ) / 1 + 2 = 3 := by norm_num
      linarith
    calc (((pathSet A B G a b).filter (fun q => f q = τ)).card : ℝ) * t
        ≤ ((A.filter (fun x => Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ (t * b + 1 * x) = τ.2.2)).card : ℝ) *
          ((B.filter (fun y => Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ (a + t * y) = τ.1)).card : ℝ) * t :=
          mul_le_mul_of_nonneg_right hle ht.le
      _ = ((A.filter (fun x => Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ (t * b + 1 * x) = τ.2.2)).card : ℝ) *
          (((B.filter (fun y => Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ (a + t * y) = τ.1)).card : ℝ) * t) := by ring
      _ ≤ 3 * 3 := by
          apply mul_le_mul hA3 hBt (by positivity) (by norm_num)
      _ = 9 := by norm_num
  have hsum : ((pathSet A B G a b).card : ℝ) * t =
      ∑ τ ∈ (pathSet A B G a b).image f,
        (((pathSet A B G a b).filter (fun q => f q = τ)).card : ℝ) * t := by
    rw [← Finset.sum_mul]
    congr 1
    exact_mod_cast hcard
  rw [hsum]
  calc ∑ τ ∈ (pathSet A B G a b).image f,
        (((pathSet A B G a b).filter (fun q => f q = τ)).card : ℝ) * t
      ≤ ∑ τ ∈ (pathSet A B G a b).image f, (9 : ℝ) := Finset.sum_le_sum hfib
    _ = 9 * ((pathTriples A B G δ t a b).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        rfl

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.pathTriples_disjoint, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/PathCover.lean:139-181, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped Pointwise
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Path triples of two sums in grid cells at distance at least four are disjoint. -/
theorem pathTriples_disjoint (A B : Finset ℝ) (G : Finset (ℝ × ℝ)) {δ t a b a' b' : ℝ}
    (hδ : 0 < δ) (hfar : 4 ≤ |Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ (a + t * b) - Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ (a' + t * b')|) :
    Disjoint (pathTriples A B G δ t a b) (pathTriples A B G δ t a' b') := by
  rw [Finset.disjoint_left]
  intro τ h1 h2
  obtain ⟨q, _, hq⟩ := Finset.mem_image.mp h1
  obtain ⟨q', _, hq'⟩ := Finset.mem_image.mp h2
  have e := hq.trans hq'.symm
  simp only [Prod.mk.injEq] at e
  obtain ⟨ei, ej, ek⟩ := e
  -- the sums lie within `3δ` of each other
  have g1 := realGridIndex_error hδ (a + t * q.2)
  have g2 := realGridIndex_error hδ (q.1 + t * q.2)
  have g3 := realGridIndex_error hδ (q.1 + t * b)
  have g1' := realGridIndex_error hδ (a' + t * q'.2)
  have g2' := realGridIndex_error hδ (q'.1 + t * q'.2)
  have g3' := realGridIndex_error hδ (q'.1 + t * b')
  rw [ei] at g1
  rw [ej] at g2
  rw [ek] at g3
  have hclose : |(a + t * b) - (a' + t * b')| < 3 * δ := by
    rw [abs_lt]
    constructor <;> nlinarith
  have w1 := realGridIndex_error hδ (a + t * b)
  have w2 := realGridIndex_error hδ (a' + t * b')
  set w := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ (a + t * b)
  set w' := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ (a' + t * b')
  have hw : |((w - w' : ℤ) : ℝ)| < 4 := by
    rw [Int.cast_sub, abs_lt]
    rw [abs_lt] at hclose
    constructor
    · by_contra hc
      have hc' := not_lt.mp hc
      nlinarith
    · by_contra hc
      have hc' := not_lt.mp hc
      nlinarith
  have hw' : |w - w'| < 4 := by
    have := hw
    rw [← Int.cast_abs] at this
    exact_mod_cast this
  omega

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.pathTriples_subset, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/PathCover.lean:63-72, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped Pointwise
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem pathTriples_subset (A B : Finset ℝ) (G : Finset (ℝ × ℝ)) (δ t a b : ℝ) :
    pathTriples A B G δ t a b ⊆
      (G.image (fun g => Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ (g.1 + t * g.2))) ×ˢ
        ((G.image (fun g => Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ (g.1 + t * g.2))) ×ˢ
          (G.image (fun g => Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ (g.1 + t * g.2)))) := by
  intro τ hτ
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hτ
  obtain ⟨_, h1, h2, h3⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ h1,
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ h2, Finset.mem_image_of_mem _ h3⟩⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.realScalarImage, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ScalarAlgebra.lean:9-9, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
noncomputable abbrev realScalarImage := @Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.path_projection_cover, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/PathCover.lean:183-287, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped Pointwise
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Projections of the full product from paths.** If every pair of `A' × B'` is joined by
`P` paths of length three in `G ⊆ A × B`, and the projection `x + t y` of `G` is covered by
`m` balls of radius `δ`, then `A' + t B'` is covered by `7776 m ^ 3 / (P t)` such balls. -/
theorem path_projection_cover (A B : Finset ℝ) (G : Finset (ℝ × ℝ)) (A' B' : Finset ℝ)
    {δ t P : ℝ} (hδ : 0 < δ) (ht : 0 < t) (ht1 : t ≤ 1) (hP : 0 < P)
    (hAsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ dist x y)
    (hBsep : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → δ ≤ dist x y)
    (hpaths : ∀ a ∈ A', ∀ b ∈ B', P ≤ ((pathSet A B G a b).card : ℝ))
    {m : ℕ} (c : Fin m → ℝ)
    (hcov : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Covers δ ((fun p : ℝ × ℝ => p.1 + t * p.2) '' (↑G : Set (ℝ × ℝ))) c) :
    Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealCoverBound δ (A' + Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage t B') (7776 * (m : ℝ) ^ 3 / (P * t)) := by
  classical
  obtain ⟨WG, hWG⟩ : ∃ S : Finset ℤ, S = G.image (fun g => Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ (g.1 + t * g.2)) :=
    ⟨_, rfl⟩
  have hWGc : (WG.card : ℝ) ≤ 6 * (m : ℝ) := by
    have hcov' : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Covers δ (↑(G.image (fun p : ℝ × ℝ => p.1 + t * p.2)) : Set ℝ) c := by
      rw [Finset.coe_image]
      exact hcov
    have h := grid_image_card_le_cover hδ (G.image (fun p : ℝ × ℝ => p.1 + t * p.2)) c hcov'
    rw [Finset.image_image] at h
    rw [hWG]
    exact h
  obtain ⟨W, hW⟩ : ∃ S : Finset ℤ, S = (A' + Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage t B').image (Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ) :=
    ⟨_, rfl⟩
  have hrep : ∀ w ∈ W, ∃ ab : ℝ × ℝ, ab.1 ∈ A' ∧ ab.2 ∈ B' ∧
      Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ (ab.1 + t * ab.2) = w := by
    intro w hw
    rw [hW] at hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨a, ha, u, hu, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨(a, b), ha, hb, rfl⟩
  choose! rep hrepA hrepB hrepw using hrep
  have htri : ∀ w ∈ W,
      P * t / 9 ≤ ((pathTriples A B G δ t (rep w).1 (rep w).2).card : ℝ) := by
    intro w hw
    have h1 := hpaths _ (hrepA w hw) _ (hrepB w hw)
    have h2 := pathSet_card_le_triples A B G (a := (rep w).1) (b := (rep w).2) hδ ht ht1
      hAsep hBsep
    have h3 : P * t ≤ ((pathSet A B G (rep w).1 (rep w).2).card : ℝ) * t :=
      mul_le_mul_of_nonneg_right h1 ht.le
    linarith
  have hclass : ∀ r : ℤ,
      ((W.filter (fun w => w % 4 = r)).card : ℝ) * (P * t / 9) ≤ (WG.card : ℝ) ^ 3 := by
    intro r
    have hdisj : (↑(W.filter (fun w => w % 4 = r)) : Set ℤ).PairwiseDisjoint
        (fun w => pathTriples A B G δ t (rep w).1 (rep w).2) := by
      intro w hw w' hw' hne
      have hw1 := Finset.mem_filter.mp hw
      have hw1' := Finset.mem_filter.mp hw'
      apply pathTriples_disjoint A B G hδ
      rw [hrepw w hw1.1, hrepw w' hw1'.1]
      have h1 := hw1.2
      have h2 := hw1'.2
      rw [le_abs]
      omega
    have hcardU := Finset.card_biUnion hdisj
    have hsubU : (W.filter (fun w => w % 4 = r)).biUnion
        (fun w => pathTriples A B G δ t (rep w).1 (rep w).2) ⊆ WG ×ˢ (WG ×ˢ WG) := by
      intro τ hτ
      obtain ⟨w, _, hτw⟩ := Finset.mem_biUnion.mp hτ
      rw [hWG]
      exact pathTriples_subset A B G δ t _ _ hτw
    have hle : (((W.filter (fun w => w % 4 = r)).biUnion
        (fun w => pathTriples A B G δ t (rep w).1 (rep w).2)).card : ℝ) ≤
          (WG.card : ℝ) ^ 3 := by
      have h := Finset.card_le_card hsubU
      rw [Finset.card_product, Finset.card_product] at h
      have h' : (((W.filter (fun w => w % 4 = r)).biUnion
          (fun w => pathTriples A B G δ t (rep w).1 (rep w).2)).card : ℝ) ≤
            ((WG.card * (WG.card * WG.card) : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at h'
      linarith [show (WG.card : ℝ) ^ 3 = (WG.card : ℝ) * ((WG.card : ℝ) * (WG.card : ℝ)) by ring]
    calc ((W.filter (fun w => w % 4 = r)).card : ℝ) * (P * t / 9)
        = ∑ w ∈ W.filter (fun w => w % 4 = r), P * t / 9 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ W.filter (fun w => w % 4 = r),
            ((pathTriples A B G δ t (rep w).1 (rep w).2).card : ℝ) :=
          Finset.sum_le_sum (fun w hw => htri w (Finset.mem_filter.mp hw).1)
      _ = (((W.filter (fun w => w % 4 = r)).biUnion
            (fun w => pathTriples A B G δ t (rep w).1 (rep w).2)).card : ℝ) := by
          rw [hcardU]
          push_cast
          rfl
      _ ≤ (WG.card : ℝ) ^ 3 := hle
  have hWsum : (W.card : ℝ) =
      ∑ r ∈ Finset.Ico (0 : ℤ) 4, ((W.filter (fun w => w % 4 = r)).card : ℝ) := by
    have h := Finset.card_eq_sum_card_fiberwise (f := fun w : ℤ => w % 4) (s := W)
      (t := Finset.Ico (0 : ℤ) 4) (by
        intro w _
        simp only [Finset.coe_Ico, Set.mem_Ico]
        omega)
    exact_mod_cast h
  have hWbound : (W.card : ℝ) * (P * t / 9) ≤ 4 * (WG.card : ℝ) ^ 3 := by
    rw [hWsum, Finset.sum_mul]
    calc ∑ r ∈ Finset.Ico (0 : ℤ) 4, ((W.filter (fun w => w % 4 = r)).card : ℝ) * (P * t / 9)
        ≤ ∑ r ∈ Finset.Ico (0 : ℤ) 4, (WG.card : ℝ) ^ 3 := Finset.sum_le_sum (fun r _ => hclass r)
      _ = 4 * (WG.card : ℝ) ^ 3 := by simp
  have hcovW := cover_of_grid_image hδ (A' + Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage t B')
  rw [← hW] at hcovW
  apply Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealCoverBound.mono hcovW subset_rfl
  have hPt : 0 < P * t := by positivity
  rw [le_div_iff₀ hPt]
  have hm : (WG.card : ℝ) ^ 3 ≤ (6 * (m : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hWGc 3
  nlinarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

end WZAdaptation
