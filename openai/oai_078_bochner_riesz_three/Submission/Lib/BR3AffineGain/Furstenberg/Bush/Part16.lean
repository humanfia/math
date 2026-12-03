-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part16.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part15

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
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.DenseWindowLeaf, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseAFromDensity.lean:15-37, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The remaining density input, on the original fine pins and the actual
window objects. All geometric and numerical consequences are supplied by
`caseALeaf_of_density`. -/
def DenseWindowLeaf (s : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ ε' : ℝ, 0 < ε' ∧ ∃ N₀ : ℕ,
    ∀ n : ℕ, N₀ ≤ n → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r ε₀ ε κ : ℝ) (P : Finset E2) (D S J₀ : Finset (E2 × E2))
        (cls : E2 × E2 → E2 × E2) (J₁ : ℕ → Finset (E2 × E2))
        (tb : ℕ → E2 × E2 → E2 × E2),
        0 < r → r ≤ r₀ → 0 < ε₀ → ε₀ ≤ ε' → 0 < ε → ε ≤ ε' → 0 < κ → κ ≤ ε' →
        HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb →
        ∀ d : ℝ, 0 ≤ d → ∀ p₀ ∈ S.image Prod.fst, ∀ h a : ℕ,
          0 < h → h < a → a ≤ n →
          (∀ i : ℕ, h ≤ i → i ≤ a → ptProfile r n S h - s * h ≤ ptProfile r n S i - s * i) →
          (∀ t : ℕ, t ≤ n → |bushProfile r n S p₀ t - s * t| ≤ d * n) →
          ∃ T ∈ S.image (fun q => tb h (tb a (cls q))),
            r ^ (3 * d + e) * (((windowPins S cls tb a h T).image
              (tubeCol (tubeAxis T) (palScale r n h / 2))).card : ℝ) *
              (windowLines S cls tb a h T).card ≤
            ((((windowPins S cls tb a h T).image (tubeCol (tubeAxis T) (palScale r n h / 2))) ×ˢ
              windowLines S cls tb a h T).filter (fun p : ℝ × (E2 × E2) =>
                ∃ x ∈ windowPins S cls tb a h T, windowPin S cls tb a h T p.2 x ∧
                  tubeCol (tubeAxis T) (palScale r n h / 2) x = p.1)).card

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.cellPins, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/CellEnergy.lean:36-39, lib da2150fe199f.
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

/-- The pins of the class `j` among `U` that lie in the cell `c`. -/
noncomputable def cellPins (D : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2) (U : Finset E2)
    (cell : E2 → ι) (j : E2 × E2) (c : ι) : Finset E2 :=
  (pinsOf D cls j ∩ U).filter (fun p => cell p = c)

end Cells
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.cellsHit_subset_tubeCells, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/DenseTube.lean:36-42, lib da2150fe199f.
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

theorem cellsHit_subset_tubeCells (D : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2)
    (U : Finset E2) (cell : E2 → ι) (J₀ : Finset (E2 × E2)) (tube : E2 × E2 → τ)
    {j : E2 × E2} (hj : j ∈ J₀) :
    cellsHit D cls U cell j ⊆ tubeCells D cls U cell J₀ tube (tube j) := by
  classical
  intro c hc
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩, hc⟩

end DenseTube
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.sum_classes_eq_sum_tubes, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/DenseTube.lean:44-50, lib da2150fe199f.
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

/-- Summing over classes is summing over tubes of the sums over their classes. -/
theorem sum_classes_eq_sum_tubes (J₀ : Finset (E2 × E2)) (tube : E2 × E2 → τ) (f : E2 × E2 → ℝ) :
    ∑ j ∈ J₀, f j = ∑ t ∈ J₀.image tube, ∑ j ∈ J₀.filter (fun j => tube j = t), f j := by
  classical
  rw [Finset.sum_image']
  intro _j _hj
  rfl

end DenseTube
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.exists_dense_tube, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/DenseTube.lean:52-102, lib da2150fe199f.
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

/-- **A dense coarse tube.**  If the classes meet at least `L > 0` cells in total while
`∑_j #tubeCells (tube j) ≤ U`, then some coarse tube holding a class has class/cell density at
least `L / U`. -/
theorem exists_dense_tube (D : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2) (U : Finset E2)
    (cell : E2 → ι) (J₀ : Finset (E2 × E2)) (tube : E2 × E2 → τ) {L Ub : ℝ} (hL : 0 < L)
    (hlow : L ≤ ∑ j ∈ J₀, ((cellsHit D cls U cell j).card : ℝ))
    (hup : ∑ j ∈ J₀, ((tubeCells D cls U cell J₀ tube (tube j)).card : ℝ) ≤ Ub) :
    ∃ t ∈ J₀.image tube,
      (L / Ub) * ∑ j ∈ J₀.filter (fun j => tube j = t),
          ((tubeCells D cls U cell J₀ tube t).card : ℝ) ≤
        ∑ j ∈ J₀.filter (fun j => tube j = t), ((cellsHit D cls U cell j).card : ℝ) := by
  classical
  have hUpos : 0 < Ub := by
    have h0 : 0 ≤ ∑ j ∈ J₀, ((tubeCells D cls U cell J₀ tube (tube j)).card : ℝ) :=
      Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    by_contra hU
    push Not at hU
    have hle : ∑ j ∈ J₀, ((cellsHit D cls U cell j).card : ℝ) ≤
        ∑ j ∈ J₀, ((tubeCells D cls U cell J₀ tube (tube j)).card : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      exact_mod_cast Finset.card_le_card (cellsHit_subset_tubeCells D cls U cell J₀ tube hj)
    linarith
  by_contra hno
  push Not at hno
  -- every tube is sparse, so the total is below `L`
  have hsum : ∑ j ∈ J₀, ((cellsHit D cls U cell j).card : ℝ) <
      (L / Ub) * ∑ j ∈ J₀, ((tubeCells D cls U cell J₀ tube (tube j)).card : ℝ) := by
    rw [sum_classes_eq_sum_tubes J₀ tube (fun j => ((cellsHit D cls U cell j).card : ℝ)),
      sum_classes_eq_sum_tubes J₀ tube
        (fun j => ((tubeCells D cls U cell J₀ tube (tube j)).card : ℝ)), Finset.mul_sum]
    have hne : (J₀.image tube).Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty, Finset.image_eq_empty] at he
      rw [he, Finset.sum_empty] at hlow
      linarith
    apply Finset.sum_lt_sum_of_nonempty hne
    intro t ht
    have hrw : ∑ j ∈ J₀.filter (fun j => tube j = t),
        ((tubeCells D cls U cell J₀ tube (tube j)).card : ℝ) =
        ∑ j ∈ J₀.filter (fun j => tube j = t), ((tubeCells D cls U cell J₀ tube t).card : ℝ) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]
    rw [hrw]
    exact hno t ht
  have hfinal : (L / Ub) * ∑ j ∈ J₀, ((tubeCells D cls U cell J₀ tube (tube j)).card : ℝ) ≤ L := by
    calc (L / Ub) * ∑ j ∈ J₀, ((tubeCells D cls U cell J₀ tube (tube j)).card : ℝ)
        ≤ (L / Ub) * Ub := mul_le_mul_of_nonneg_left hup (div_nonneg hL.le hUpos.le)
      _ = L := by field_simp
  linarith

end DenseTube
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.high_degree_mass_bound, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/HighDegreePruning.lean:7-38, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A second moment for the number of cells controls the incidence mass
in coarse tubes of large degree.  The only weight assumption is an upper
bound per occupied cell; shared arcs between pins are not assumed. -/
theorem high_degree_mass_bound {τ : Type*} (T : Finset τ) (c w : τ → ℝ)
    {W E B : ℝ} (hW : 0 ≤ W) (hB : 0 < B)
    (hc : ∀ t ∈ T, 0 ≤ c t)
    (hw : ∀ t ∈ T, w t ≤ W * c t)
    (hsecond : ∑ t ∈ T, c t ^ 2 ≤ E) :
    ∑ t ∈ T.filter (fun t => B < c t), w t ≤ W * E / B := by
  classical
  have hratio : 0 ≤ W / B := div_nonneg hW hB.le
  calc
    ∑ t ∈ T.filter (fun t => B < c t), w t
        ≤ ∑ t ∈ T.filter (fun t => B < c t), (W / B) * c t ^ 2 := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨htT, htB⟩ := Finset.mem_filter.mp ht
      have hdegree : c t ≤ c t ^ 2 / B := by
        rw [le_div_iff₀ hB]
        nlinarith only [hc t htT, htB]
      calc
        w t ≤ W * c t := hw t htT
        _ ≤ W * (c t ^ 2 / B) := mul_le_mul_of_nonneg_left hdegree hW
        _ = (W / B) * c t ^ 2 := by ring
    _ = (W / B) * ∑ t ∈ T.filter (fun t => B < c t), c t ^ 2 := by
      rw [Finset.mul_sum]
    _ ≤ (W / B) * ∑ t ∈ T, c t ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hratio
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun t _ _ => sq_nonneg (c t))
    _ ≤ (W / B) * E := mul_le_mul_of_nonneg_left hsecond hratio
    _ = W * E / B := by ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.retained_mass_of_second_moment, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/HighDegreePruning.lean:40-58, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Remove high-degree coarse tubes with a controlled incidence loss. -/
theorem retained_mass_of_second_moment {τ : Type*} (T : Finset τ) (c w : τ → ℝ)
    {W E B : ℝ} (hW : 0 ≤ W) (hB : 0 < B)
    (hc : ∀ t ∈ T, 0 ≤ c t)
    (hw : ∀ t ∈ T, w t ≤ W * c t)
    (hsecond : ∑ t ∈ T, c t ^ 2 ≤ E) :
    ∑ t ∈ T, w t ≤ (∑ t ∈ T.filter (fun t => c t ≤ B), w t) + W * E / B := by
  classical
  have hsplit : ∑ t ∈ T, w t =
      (∑ t ∈ T.filter (fun t => c t ≤ B), w t) +
        ∑ t ∈ T.filter (fun t => B < c t), w t := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : c t ≤ B
    · simp [ht, not_lt_of_ge ht]
    · simp [ht, lt_of_not_ge ht]
  rw [hsplit]
  exact add_le_add le_rfl (high_degree_mass_bound T c w hW hB hc hw hsecond)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.half_mass_of_second_moment, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/HighDegreePruning.lean:60-73, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The standard half-incidence choice of cutoff. -/
theorem half_mass_of_second_moment {τ : Type*} (T : Finset τ) (c w : τ → ℝ)
    {W E B : ℝ} (hW : 0 ≤ W) (hB : 0 < B)
    (hc : ∀ t ∈ T, 0 ≤ c t)
    (hw : ∀ t ∈ T, w t ≤ W * c t)
    (hsecond : ∑ t ∈ T, c t ^ 2 ≤ E)
    (hbudget : 2 * W * E ≤ B * ∑ t ∈ T, w t) :
    (∑ t ∈ T, w t) / 2 ≤ ∑ t ∈ T.filter (fun t => c t ≤ B), w t := by
  classical
  have hmass := retained_mass_of_second_moment T c w hW hB hc hw hsecond
  have hcost : W * E / B ≤ (∑ t ∈ T, w t) / 2 := by
    rw [div_le_iff₀ hB]
    nlinarith only [hbudget]
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.card_pins_eq_sum_cellPins, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/CellEnergy.lean:53-63, lib da2150fe199f.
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

/-- The pins of `j` in `U` are the union of their cell pieces. -/
theorem card_pins_eq_sum_cellPins (D : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2)
    (U : Finset E2) (cell : E2 → ι) (j : E2 × E2) :
    ((pinsOf D cls j ∩ U).card : ℝ) =
      ∑ c ∈ U.image cell, ((cellPins D cls U cell j c).card : ℝ) := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (f := cell) (s := pinsOf D cls j ∩ U)
    (t := U.image cell) (fun p hp => Finset.mem_image.mpr ⟨p, (Finset.mem_inter.mp hp).2, rfl⟩)
  rw [h]
  push_cast
  rfl

end Cells
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.cellPins_eq_empty_of_not_mem, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/CellEnergy.lean:65-73, lib da2150fe199f.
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

/-- A cell piece is empty outside the cells hit. -/
theorem cellPins_eq_empty_of_not_mem (D : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2)
    (U : Finset E2) (cell : E2 → ι) (j : E2 × E2) {c : ι}
    (hc : c ∉ cellsHit D cls U cell j) : cellPins D cls U cell j c = ∅ := by
  classical
  apply Finset.eq_empty_of_forall_notMem
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  exact hc (Finset.mem_image.mpr ⟨p, hp'.1, hp'.2⟩)

end Cells
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.cellsHit_subset, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/CellEnergy.lean:46-51, lib da2150fe199f.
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

theorem cellsHit_subset (D : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2) (U : Finset E2)
    (cell : E2 → ι) (j : E2 × E2) : cellsHit D cls U cell j ⊆ U.image cell := by
  classical
  intro c hc
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
  exact Finset.mem_image.mpr ⟨p, (Finset.mem_inter.mp hp).2, rfl⟩

end Cells
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.sum_cells_eq_sum_hit, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/CellEnergy.lean:75-84, lib da2150fe199f.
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

/-- For one class: the sum over all cells equals the sum over the cells hit. -/
theorem sum_cells_eq_sum_hit (D : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2)
    (U : Finset E2) (cell : E2 → ι) (j : E2 × E2) (f : ℕ → ℝ) (hf : f 0 = 0) :
    ∑ c ∈ U.image cell, f (cellPins D cls U cell j c).card =
      ∑ c ∈ cellsHit D cls U cell j, f (cellPins D cls U cell j c).card := by
  classical
  symm
  apply Finset.sum_subset (cellsHit_subset D cls U cell j)
  intro c _ hc
  rw [cellPins_eq_empty_of_not_mem D cls U cell j hc, Finset.card_empty, hf]

end Cells
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.incidences_sq_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/CellEnergy.lean:86-112, lib da2150fe199f.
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

/-- **Cauchy–Schwarz over (class, cell) pairs.** -/
theorem incidences_sq_le (D : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2) (J₀ : Finset (E2 × E2))
    (U : Finset E2) (cell : E2 → ι) :
    (∑ j ∈ J₀, ((pinsOf D cls j ∩ U).card : ℝ)) ^ 2 ≤
      (∑ j ∈ J₀, ((cellsHit D cls U cell j).card : ℝ)) *
        ∑ j ∈ J₀, ∑ c ∈ U.image cell, ((cellPins D cls U cell j c).card : ℝ) ^ 2 := by
  classical
  set S := J₀.sigma (fun j => cellsHit D cls U cell j) with hS
  set x : (Σ _ : E2 × E2, ι) → ℝ := fun jc => ((cellPins D cls U cell jc.1 jc.2).card : ℝ) with hx
  have hsum : ∑ j ∈ J₀, ((pinsOf D cls j ∩ U).card : ℝ) = ∑ jc ∈ S, x jc := by
    rw [hS, Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro j _
    rw [card_pins_eq_sum_cellPins D cls U cell j]
    exact sum_cells_eq_sum_hit D cls U cell j (fun n => (n : ℝ)) (by simp)
  have hsq : ∑ j ∈ J₀, ∑ c ∈ U.image cell, ((cellPins D cls U cell j c).card : ℝ) ^ 2 =
      ∑ jc ∈ S, x jc ^ 2 := by
    rw [hS, Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro j _
    exact sum_cells_eq_sum_hit D cls U cell j (fun n => (n : ℝ) ^ 2) (by simp)
  have hcard : (S.card : ℝ) = ∑ j ∈ J₀, ((cellsHit D cls U cell j).card : ℝ) := by
    rw [hS, Finset.card_sigma]
    push_cast
    rfl
  rw [hsum, hsq, ← hcard]
  exact sq_sum_le_card_mul_sum_sq

end Cells
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.exists_dense_cell_tube, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/DenseCellTube.lean:21-141, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **A dense tube among the tubes with few cells.** -/
theorem exists_dense_cell_tube {ι τ : Type*} [DecidableEq ι] [DecidableEq τ]
    (D : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2) (U : Finset E2)
    (cell : E2 → ι) (J₀ : Finset (E2 × E2)) (tube : E2 × E2 → τ)
    {W E Bc Ecell : ℝ} (hW : 0 ≤ W) (hBc : 0 < Bc) (hEc : 0 < Ecell)
    (hI : 0 < ∑ j ∈ J₀, ((pinsOf D cls j ∩ U).card : ℝ))
    (hweight : ∀ t ∈ J₀.image tube,
      (∑ j ∈ J₀.filter (fun j => tube j = t), ((pinsOf D cls j ∩ U).card : ℝ)) ≤
        W * (tubeCells D cls U cell J₀ tube t).card)
    (hsecond : (∑ t ∈ J₀.image tube, ((tubeCells D cls U cell J₀ tube t).card : ℝ) ^ 2) ≤ E)
    (hbudget : 2 * W * E ≤ Bc * ∑ j ∈ J₀, ((pinsOf D cls j ∩ U).card : ℝ))
    (henergy : (∑ j ∈ J₀, ∑ c ∈ U.image cell, ((cellPins D cls U cell j c).card : ℝ) ^ 2) ≤
      Ecell) :
    ∃ t ∈ J₀.image tube, ((tubeCells D cls U cell J₀ tube t).card : ℝ) ≤ Bc ∧
      (∑ j ∈ J₀, ((pinsOf D cls j ∩ U).card : ℝ)) ^ 2 / (4 * Bc * J₀.card * Ecell) *
          (((J₀.filter (fun j => tube j = t)).card : ℝ) *
            (tubeCells D cls U cell J₀ tube t).card) ≤
        ∑ j ∈ J₀.filter (fun j => tube j = t), ((cellsHit D cls U cell j).card : ℝ) := by
  classical
  let deg (t : τ) : ℝ := (tubeCells D cls U cell J₀ tube t).card
  let w (j : E2 × E2) : ℝ := (pinsOf D cls j ∩ U).card
  let mass (t : τ) : ℝ := ∑ j ∈ J₀.filter (fun j => tube j = t), w j
  obtain ⟨I, hIdef⟩ : ∃ I : ℝ, I = ∑ j ∈ J₀, w j := ⟨_, rfl⟩
  let J := J₀.filter (fun j => deg (tube j) ≤ Bc)
  have hJJ : J ⊆ J₀ := Finset.filter_subset _ _
  have htotal : ∑ t ∈ J₀.image tube, mass t = I := by
    rw [hIdef]; exact (sum_classes_eq_sum_tubes J₀ tube w).symm
  have hT : J.image tube = (J₀.image tube).filter (fun t => deg t ≤ Bc) := by
    ext t
    simp only [J, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨j, ⟨hj, hd⟩, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, hd⟩
    · rintro ⟨⟨j, hj, rfl⟩, hd⟩
      exact ⟨j, ⟨hj, hd⟩, rfl⟩
  have hfiber : ∀ t ∈ (J₀.image tube).filter (fun t => deg t ≤ Bc),
      J.filter (fun j => tube j = t) = J₀.filter (fun j => tube j = t) := by
    intro t ht
    have htB := (Finset.mem_filter.mp ht).2
    ext j
    simp only [J, Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · rintro ⟨hj, hjt⟩
      exact ⟨⟨hj, by rwa [hjt]⟩, hjt⟩
  have hretained : ∑ t ∈ (J₀.image tube).filter (fun t => deg t ≤ Bc), mass t =
      ∑ j ∈ J, w j := by
    rw [sum_classes_eq_sum_tubes J tube w, hT]
    apply Finset.sum_congr rfl
    intro t ht
    rw [hfiber t ht]
  have hkeep := half_mass_of_second_moment (J₀.image tube) deg mass hW hBc
    (fun _ _ => Nat.cast_nonneg _) hweight hsecond (by rw [htotal, hIdef]; exact hbudget)
  rw [htotal, hretained] at hkeep
  -- the retained classes: Cauchy–Schwarz
  have hcs := incidences_sq_le D cls J U cell
  have henJ : (∑ j ∈ J, ∑ c ∈ U.image cell, ((cellPins D cls U cell j c).card : ℝ) ^ 2) ≤
      Ecell := le_trans (Finset.sum_le_sum_of_subset_of_nonneg hJJ
        (fun _ _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))) henergy
  have hIJ0 : 0 < ∑ j ∈ J, w j := by linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (∑ j ∈ J, w j) ^ 2 / Ecell := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; exact div_pos (pow_pos hIJ0 2) hEc
  have hlow : L ≤ ∑ j ∈ J, ((cellsHit D cls U cell j).card : ℝ) := by
    rw [hL, div_le_iff₀ hEc]
    refine hcs.trans ?_
    exact mul_le_mul_of_nonneg_left henJ
      (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
  -- tube cells of the retained classes
  have htc : ∀ j ∈ J, tubeCells D cls U cell J tube (tube j) =
      tubeCells D cls U cell J₀ tube (tube j) := by
    intro j hj
    have hmem : tube j ∈ (J₀.image tube).filter (fun t => deg t ≤ Bc) :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem tube (hJJ hj), (Finset.mem_filter.mp hj).2⟩
    unfold tubeCells
    rw [hfiber _ hmem]
  have hup : ∑ j ∈ J, ((tubeCells D cls U cell J tube (tube j)).card : ℝ) ≤ Bc * J₀.card := by
    calc ∑ j ∈ J, ((tubeCells D cls U cell J tube (tube j)).card : ℝ)
        ≤ ∑ _j ∈ J, Bc := Finset.sum_le_sum (fun j hj => by
          rw [htc j hj]; exact (Finset.mem_filter.mp hj).2)
      _ = Bc * J.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ Bc * J₀.card := mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (Finset.card_le_card hJJ)) hBc.le
  obtain ⟨t, ht, hdense⟩ := exists_dense_tube D cls U cell J tube hL0 hlow hup
  have htm : t ∈ (J₀.image tube).filter (fun t => deg t ≤ Bc) := by rw [← hT]; exact ht
  have hfib := hfiber t htm
  have htcells : tubeCells D cls U cell J tube t = tubeCells D cls U cell J₀ tube t := by
    unfold tubeCells; rw [hfib]
  have hIeq : (∑ j ∈ J₀, ((pinsOf D cls j ∩ U).card : ℝ)) = I := hIdef.symm
  refine ⟨t, (Finset.mem_filter.mp htm).1, (Finset.mem_filter.mp htm).2, ?_⟩
  rw [hIeq]
  rw [hfib, htcells] at hdense
  rw [Finset.sum_const, nsmul_eq_mul] at hdense
  -- compare the densities
  have hJ0card : (0 : ℝ) < J₀.card := by
    have : J₀.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty] at hI
      exact lt_irrefl _ hI
    exact_mod_cast this.card_pos
  have hratio : I ^ 2 / (4 * Bc * J₀.card * Ecell) ≤ L / (Bc * J₀.card) := by
    rw [hL, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hI0' : 0 ≤ I := by rw [hIdef]; exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    have hsq : (I / 2) ^ 2 ≤ (∑ j ∈ J, w j) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hkeep 2
    have : I ^ 2 * (Ecell * (Bc * J₀.card)) = 4 * ((I / 2) ^ 2 * (Ecell * (Bc * J₀.card))) := by
      ring
    rw [this]
    have h4 : (∑ j ∈ J, w j) ^ 2 * (4 * Bc * J₀.card * Ecell) =
        4 * ((∑ j ∈ J, w j) ^ 2 * (Ecell * (Bc * J₀.card))) := by ring
    rw [h4]
    have hpos : 0 ≤ Ecell * (Bc * J₀.card) := by positivity
    nlinarith
  have hnn : 0 ≤ ((J₀.filter (fun j => tube j = t)).card : ℝ) *
      (tubeCells D cls U cell J₀ tube t).card := by positivity
  calc I ^ 2 / (4 * Bc * J₀.card * Ecell) *
        (((J₀.filter (fun j => tube j = t)).card : ℝ) * (tubeCells D cls U cell J₀ tube t).card)
      ≤ L / (Bc * J₀.card) *
        (((J₀.filter (fun j => tube j = t)).card : ℝ) * (tubeCells D cls U cell J₀ tube t).card) :=
        mul_le_mul_of_nonneg_right hratio hnn
    _ ≤ _ := hdense

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.profile_sum_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/DenseCellTube.lean:144-153, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The profile sum is at most `B^(e - m₀)` when every term has exponent at least `m₀`. -/
theorem profile_sum_le {B e m₀ : ℝ} (hB : 1 < B) {S : Finset ℕ} (f : ℕ → ℝ)
    (hS : (S.card : ℝ) ≤ B ^ e) (hf : ∀ i ∈ S, m₀ ≤ f i) :
    ∑ i ∈ S, B ^ (-(f i)) ≤ B ^ (e - m₀) := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  calc ∑ i ∈ S, B ^ (-(f i)) ≤ ∑ _i ∈ S, B ^ (-m₀) := Finset.sum_le_sum (fun i hi =>
        Real.rpow_le_rpow_of_exponent_le hB.le (by linarith [hf i hi]))
    _ = S.card * B ^ (-m₀) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ B ^ e * B ^ (-m₀) := mul_le_mul_of_nonneg_right hS (Real.rpow_nonneg hB0.le _)
    _ = B ^ (e - m₀) := by rw [← Real.rpow_add hB0]; ring_nf

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.dense_cell_tube_of_profiles, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/DenseCellTube.lean:155-247, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Case A density at a right-min window.** Under the counting hypotheses of x0651's
`profile_witness_of_tube_energy`, if `h` is a right-min of `G - s·id` on `[h, a]` and the bush
profile is near-linear (`|F t - s t| ≤ dn`), some tube with at most `2 W E / I` cells has
(class, cell) density at least `B^-(3 dn + 9 e) / 8`. -/
theorem dense_cell_tube_of_profiles {ι τ : Type*} [DecidableEq ι] [DecidableEq τ]
    (D J : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2)
    (P : Finset E2) (cell : E2 → ι) (tube : E2 × E2 → τ) (F G : ℕ → ℝ)
    {h a : ℕ} (hha : h ≤ a) {B N e W E s dn : ℝ} (hB : 1 < B) (hW : 0 < W) (hE : 0 < E)
    (hweight : ∀ t ∈ J.image tube,
      (∑ j ∈ J.filter (fun j => tube j = t), ((pinsOf D cls j ∩ P).card : ℝ)) ≤
        W * (tubeCells D cls P cell J tube t).card)
    (hsecond : (∑ t ∈ J.image tube, ((tubeCells D cls P cell J tube t).card : ℝ) ^ 2) ≤ E)
    (hWprofile : W ≤ B ^ (N - G h + F a - F h + e))
    (hEprofile : E ≤ B ^ (2 * G h + e))
    (hclasses : (J.card : ℝ) ≤ B ^ (2 * F a + e))
    (hI : B ^ (N + F a - e) ≤ ∑ j ∈ J, ((pinsOf D cls j ∩ P).card : ℝ))
    (henergy : (∑ j ∈ J, ∑ c ∈ P.image cell, ((cellPins D cls P cell j c).card : ℝ) ^ 2) ≤
      B ^ (2 * N + F a + 2 * e) * ∑ i ∈ Finset.Icc h a, B ^ (-(G i + F (a - i))))
    (hpalette : ((Finset.Icc h a).card : ℝ) ≤ B ^ e)
    (hright : ∀ i ∈ Finset.Icc h a, G h - s * h ≤ G i - s * i)
    (hFa : F a ≤ s * a + dn) (hFh : s * h - dn ≤ F h)
    (hFlow : ∀ i ∈ Finset.Icc h a, s * ((a - i : ℕ) : ℝ) - dn ≤ F (a - i)) :
    ∃ t ∈ J.image tube, ((tubeCells D cls P cell J tube t).card : ℝ) ≤
        2 * W * E / ∑ j ∈ J, ((pinsOf D cls j ∩ P).card : ℝ) ∧
      B ^ (-(3 * dn + 9 * e)) / 8 *
          (((J.filter (fun j => tube j = t)).card : ℝ) * (tubeCells D cls P cell J tube t).card) ≤
        ∑ j ∈ J.filter (fun j => tube j = t), ((cellsHit D cls P cell j).card : ℝ) := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  set I := ∑ j ∈ J, ((pinsOf D cls j ∩ P).card : ℝ) with hIdef
  have hI0 : 0 < I := lt_of_lt_of_le (Real.rpow_pos_of_pos hB0 _) hI
  set m₀ : ℝ := G h - s * h + s * a - dn with hm₀
  have hterm : ∀ i ∈ Finset.Icc h a, m₀ ≤ G i + F (a - i) := by
    intro i hi
    have hia : i ≤ a := (Finset.mem_Icc.mp hi).2
    have h1 := hright i hi
    have h2 := hFlow i hi
    have hcast : ((a - i : ℕ) : ℝ) = (a : ℝ) - i := by push_cast [hia]; ring
    rw [hcast] at h2
    rw [hm₀]; nlinarith
  have hsum := profile_sum_le hB (fun i => G i + F (a - i)) hpalette hterm
  set Ecell := B ^ (2 * N + F a + 2 * e) * B ^ (e - m₀) with hEcell
  have hEc0 : 0 < Ecell := by rw [hEcell]; exact mul_pos (Real.rpow_pos_of_pos hB0 _) (Real.rpow_pos_of_pos hB0 _)
  have henergy' : (∑ j ∈ J, ∑ c ∈ P.image cell, ((cellPins D cls P cell j c).card : ℝ) ^ 2) ≤
      Ecell := henergy.trans (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hB0.le _))
  have hBc : 0 < 2 * W * E / I := div_pos (mul_pos (mul_pos two_pos hW) hE) hI0
  obtain ⟨t, ht, hcells, hdense⟩ := exists_dense_cell_tube D cls P cell J tube hW.le hBc hEc0
    hI0 hweight hsecond (by rw [div_mul_cancel₀ _ hI0.ne']) henergy'
  refine ⟨t, ht, hcells, le_trans ?_ hdense⟩
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  -- the density constant
  have hJpos : (0 : ℝ) < J.card := by
    have : J.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hIdef, hne, Finset.sum_empty] at hI0
      exact lt_irrefl _ hI0
    exact_mod_cast this.card_pos
  have hform : I ^ 2 / (4 * (2 * W * E / I) * J.card * Ecell) =
      I ^ 3 / (8 * W * E * J.card * Ecell) := by
    field_simp; ring
  have hden : 0 < 8 * W * E * J.card * Ecell := by
    have := mul_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 8) hW) hE) hJpos) hEc0
    exact this
  rw [hform, div_le_div_iff₀ (by norm_num) hden]
  -- `B^-(3dn+9e) · 8 W E #J Ecell ≤ 8 I³`
  have hX : W * E * J.card * Ecell ≤
      B ^ (N - G h + F a - F h + e) * B ^ (2 * G h + e) * B ^ (2 * F a + e) * Ecell := by
    have h1 := mul_le_mul hWprofile hEprofile hE.le (Real.rpow_nonneg hB0.le _)
    have h2 := mul_le_mul h1 hclasses (Nat.cast_nonneg _)
      (mul_nonneg (Real.rpow_nonneg hB0.le _) (Real.rpow_nonneg hB0.le _))
    exact mul_le_mul_of_nonneg_right h2 hEc0.le
  have hI3 : B ^ (3 * (N + F a - e)) ≤ I ^ 3 := by
    rw [show 3 * (N + F a - e) = (N + F a - e) * (3 : ℕ) by push_cast; ring,
      Real.rpow_mul hB0.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.rpow_pos_of_pos hB0 _).le hI 3
  have hexp : -(3 * dn + 9 * e) + ((N - G h + F a - F h + e) + (2 * G h + e) + (2 * F a + e) +
      ((2 * N + F a + 2 * e) + (e - m₀))) ≤ 3 * (N + F a - e) := by
    rw [hm₀]; nlinarith
  have hcomb : B ^ (-(3 * dn + 9 * e)) *
      (B ^ (N - G h + F a - F h + e) * B ^ (2 * G h + e) * B ^ (2 * F a + e) * Ecell) ≤
      B ^ (3 * (N + F a - e)) := by
    rw [hEcell, ← Real.rpow_add hB0, ← Real.rpow_add hB0, ← Real.rpow_add hB0,
      ← Real.rpow_add hB0, ← Real.rpow_add hB0]
    exact Real.rpow_le_rpow_of_exponent_le hB.le hexp
  have hBpos : 0 ≤ B ^ (-(3 * dn + 9 * e)) := Real.rpow_nonneg hB0.le _
  calc B ^ (-(3 * dn + 9 * e)) * (8 * W * E * J.card * Ecell)
      = 8 * (B ^ (-(3 * dn + 9 * e)) * (W * E * J.card * Ecell)) := by ring
    _ ≤ 8 * (B ^ (-(3 * dn + 9 * e)) *
        (B ^ (N - G h + F a - F h + e) * B ^ (2 * G h + e) * B ^ (2 * F a + e) * Ecell)) := by
        gcongr
    _ ≤ 8 * B ^ (3 * (N + F a - e)) := by gcongr
    _ ≤ 8 * I ^ 3 := by gcongr
    _ = I ^ 3 * 8 := by ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.tube_mass_le_of_cell_bound, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/PrunedEnergy.lean:43-78, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open scoped BigOperators
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A uniform pin-class incidence bound in each cell gives the weight
bound used to discard coarse tubes with too many cells. -/
theorem tube_mass_le_of_cell_bound {ι τ : Type*} [DecidableEq ι] [DecidableEq τ]
    (D : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2) (U : Finset E2)
    (cell : E2 → ι) (J₀ : Finset (E2 × E2)) (tube : E2 × E2 → τ) (t : τ)
    {W : ℝ}
    (hcell : ∀ c ∈ tubeCells D cls U cell J₀ tube t,
      (∑ j ∈ J₀.filter (fun j => tube j = t), ((cellPins D cls U cell j c).card : ℝ)) ≤ W) :
    (∑ j ∈ J₀.filter (fun j => tube j = t), ((pinsOf D cls j ∩ U).card : ℝ)) ≤
      W * (tubeCells D cls U cell J₀ tube t).card := by
  classical
  let T := tubeCells D cls U cell J₀ tube t
  let mass (c : ι) : ℝ :=
    ∑ j ∈ J₀.filter (fun j => tube j = t), ((cellPins D cls U cell j c).card : ℝ)
  have hTU : T ⊆ U.image cell := by
    intro c hc
    obtain ⟨j, hj, hcj⟩ := Finset.mem_biUnion.mp hc
    exact cellsHit_subset D cls U cell j hcj
  have hzero : ∀ c ∈ U.image cell, c ∉ T → mass c = 0 := by
    intro c _ hc
    apply Finset.sum_eq_zero
    intro j hj
    have hnot : c ∉ cellsHit D cls U cell j := fun hcj =>
      hc (Finset.mem_biUnion.mpr ⟨j, hj, hcj⟩)
    rw [cellPins_eq_empty_of_not_mem D cls U cell j hnot]
    simp
  have hsum : (∑ c ∈ T, mass c) = ∑ c ∈ U.image cell, mass c :=
    Finset.sum_subset hTU hzero
  calc
    (∑ j ∈ J₀.filter (fun j => tube j = t), ((pinsOf D cls j ∩ U).card : ℝ)) =
        ∑ c ∈ U.image cell, mass c := by
      simp_rw [card_pins_eq_sum_cellPins D cls U cell]
      exact Finset.sum_comm
    _ = ∑ c ∈ T, mass c := hsum.symm
    _ ≤ ∑ _c ∈ T, W := Finset.sum_le_sum hcell
    _ = W * T.card := by simp [mul_comm]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.bush_nonempty, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyWeights.lean:74-80, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped BigOperators
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem HighConfig.bush_nonempty
    (H : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb)
    {p₀ : E2} (hp₀ : p₀ ∈ S.image Prod.fst) : (bushOf S p₀).Nonempty := by
  obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hp₀
  refine ⟨q.2, ?_⟩
  rw [mem_bushOf, ← hqp]
  exact hq

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.cell_energy_eq, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/CellEnergy.lean:114-146, lib da2150fe199f.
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

/-- Inside one cell, `∑_j #(cellPins j c)²` counts the common classes of pairs of pins. -/
theorem cell_energy_eq (D : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2) (J₀ : Finset (E2 × E2))
    (U : Finset E2) (cell : E2 → ι) (c : ι) :
    ∑ j ∈ J₀, ((cellPins D cls U cell j c).card : ℝ) ^ 2 =
      ∑ p ∈ U.filter (fun p => cell p = c), ∑ p' ∈ U.filter (fun p => cell p = c),
        ((J₀.filter (fun j => p ∈ pinsOf D cls j ∧ p' ∈ pinsOf D cls j)).card : ℝ) := by
  classical
  set V := U.filter (fun p => cell p = c) with hV
  have hpiece : ∀ j, cellPins D cls U cell j c = V.filter (fun p => p ∈ pinsOf D cls j) := by
    intro j
    ext p
    simp only [cellPins, hV, Finset.mem_filter, Finset.mem_inter]
    tauto
  have hsq : ∀ j ∈ J₀, ((cellPins D cls U cell j c).card : ℝ) ^ 2 =
      ∑ p ∈ V, ∑ p' ∈ V,
        (if p ∈ pinsOf D cls j ∧ p' ∈ pinsOf D cls j then (1 : ℝ) else 0) := by
    intro j _
    rw [hpiece j, sq, Finset.card_filter, Nat.cast_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro p' _
    by_cases h1 : p ∈ pinsOf D cls j <;> by_cases h2 : p' ∈ pinsOf D cls j <;> simp [h1, h2]
  rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p' _
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

end Cells
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.cell_pair_sum_eq, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/PaletteEnergy.lean:68-83, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o222/x0720 Columns/PaletteEnergy.lean (ccadf1f, 8169359).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Sum cellwise pair weights by starting at each pin once. -/
theorem cell_pair_sum_eq {X ι : Type*} [DecidableEq ι]
    (P : Finset X) (cell : X → ι) (w : X → X → ℝ) :
    (∑ c ∈ P.image cell, ∑ p ∈ P.filter (fun p => cell p = c),
      ∑ q ∈ P.filter (fun q => cell q = c), w p q) =
      ∑ p ∈ P, ∑ q ∈ P.filter (fun q => cell q = cell p), w p q := by
  calc
    _ = ∑ c ∈ P.image cell, ∑ p ∈ P.filter (fun p => cell p = c),
        ∑ q ∈ P.filter (fun q => cell q = cell p), w p q := by
      apply Finset.sum_congr rfl
      intro c hc
      apply Finset.sum_congr rfl
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to
      (fun p hp => Finset.mem_image_of_mem cell hp) _

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.exists_distance_palette_shell, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/PaletteEnergy.lean:10-28, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o222/x0720 Columns/PaletteEnergy.lean (ccadf1f, 8169359).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Select the last ball of a finite palette containing a given distance.
The terminal ball includes the diagonal, so no separation is required. -/
theorem exists_distance_palette_shell (ρ : ℕ → ℝ) {h a : ℕ} (hha : h ≤ a)
    {d : ℝ} (hd : d ≤ ρ h) :
    ∃ i ∈ Finset.Icc h a, d ≤ ρ i ∧ (i = a ∨ ρ (i + 1) < d) := by
  let S := (Finset.Icc h a).filter fun i => d ≤ ρ i
  have hS : S.Nonempty := ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hha⟩, hd⟩⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image S id hS
  obtain ⟨hiI, hdρ⟩ := Finset.mem_filter.mp hi
  refine ⟨i, hiI, hdρ, ?_⟩
  by_cases hia : i = a
  · exact Or.inl hia
  · right
    by_contra hno
    have hiS : i + 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hiI; omega), le_of_not_gt hno⟩
    have := hmax (i + 1) hiS
    change i + 1 ≤ i at this
    omega

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.row_weight_le_palette, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/PaletteEnergy.lean:30-66, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o222/x0720 Columns/PaletteEnergy.lean (ccadf1f, 8169359).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Sum a pair weight using bounds on a finite palette of balls and shells. -/
theorem row_weight_le_palette {X : Type*} [PseudoMetricSpace X]
    (P Q : Finset X) (hQP : Q ⊆ P) (p : X) (ρ M k : ℕ → ℝ) (w : X → ℝ)
    {h a : ℕ} (hha : h ≤ a)
    (hQ : ∀ q ∈ Q, dist p q ≤ ρ h)
    (hk : ∀ i ∈ Finset.Icc h a, 0 ≤ k i)
    (hM : ∀ i ∈ Finset.Icc h a,
      ((P.filter fun q => dist p q ≤ ρ i).card : ℝ) ≤ M i)
    (hw : ∀ q ∈ Q, ∀ i ∈ Finset.Icc h a, dist p q ≤ ρ i →
      (i = a ∨ ρ (i + 1) < dist p q) → w q ≤ k i) :
    ∑ q ∈ Q, w q ≤ ∑ i ∈ Finset.Icc h a, M i * k i := by
  have hpoint : ∀ q ∈ Q,
      w q ≤ ∑ i ∈ Finset.Icc h a, if dist p q ≤ ρ i then k i else 0 := by
    intro q hq
    obtain ⟨i, hi, hdi, hishell⟩ := exists_distance_palette_shell ρ hha (hQ q hq)
    calc
      w q ≤ k i := hw q hq i hi hdi hishell
      _ = (if dist p q ≤ ρ i then k i else 0) := by simp only [hdi, ite_true]
      _ ≤ _ := by
        apply Finset.single_le_sum (f := fun i => if dist p q ≤ ρ i then k i else 0) _ hi
        intro j hj
        split_ifs
        · exact hk j hj
        · exact le_rfl
  calc
    ∑ q ∈ Q, w q ≤ ∑ q ∈ Q, ∑ i ∈ Finset.Icc h a,
        if dist p q ≤ ρ i then k i else 0 := Finset.sum_le_sum hpoint
    _ = ∑ i ∈ Finset.Icc h a, ((Q.filter fun q => dist p q ≤ ρ i).card : ℝ) * k i := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_right _ (hk i hi)
      exact (Nat.cast_le.mpr (Finset.card_le_card (Finset.monotone_filter_left _ hQP))).trans (hM i hi)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.cell_energy_le_palette, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/PaletteEnergy.lean:85-114, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o222/x0720 Columns/PaletteEnergy.lean (ccadf1f, 8169359).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Finite-palette upper bound for the second moment of class/cell degrees.
This accepts any actual common-class shell bounds. -/
theorem cell_energy_le_palette {ι : Type*} [DecidableEq ι]
    (D J : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2)
    (P : Finset E2) (cell : E2 → ι) (ρ M k : ℕ → ℝ)
    {h a : ℕ} (hha : h ≤ a)
    (hdiam : ∀ p ∈ P, ∀ q ∈ P, cell p = cell q → dist p q ≤ ρ h)
    (hk : ∀ i ∈ Finset.Icc h a, 0 ≤ k i)
    (hM : ∀ p ∈ P, ∀ i ∈ Finset.Icc h a,
      ((P.filter fun q => dist p q ≤ ρ i).card : ℝ) ≤ M i)
    (hpair : ∀ p ∈ P, ∀ q ∈ P, ∀ i ∈ Finset.Icc h a, dist p q ≤ ρ i →
      (i = a ∨ ρ (i + 1) < dist p q) →
      ((J.filter fun j => p ∈ pinsOf D cls j ∧ q ∈ pinsOf D cls j).card : ℝ) ≤ k i) :
    (∑ j ∈ J, ∑ c ∈ P.image cell, ((cellPins D cls P cell j c).card : ℝ) ^ 2) ≤
      P.card * ∑ i ∈ Finset.Icc h a, M i * k i := by
  rw [Finset.sum_comm]
  simp_rw [cell_energy_eq]
  rw [cell_pair_sum_eq]
  calc
    _ ≤ ∑ _p ∈ P, ∑ i ∈ Finset.Icc h a, M i * k i := by
      apply Finset.sum_le_sum
      intro p hp
      apply row_weight_le_palette P _ (Finset.filter_subset _ _) p ρ M k _ hha
      · intro q hq
        exact hdiam p hp q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2.symm
      · exact hk
      · exact hM p hp
      · intro q hq i hi hd hs
        exact hpair p hp q (Finset.mem_filter.mp hq).1 i hi hd hs
    _ = _ := by simp

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.sharedNormals, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/ClassPairs.lean:40-43, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The normals at `p` of the labels whose class also contains `p'`. -/
noncomputable def sharedNormals (D : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2) (p p' : E2) :
    Finset E2 :=
  (bushOf D p).filter (fun e => p' ∈ pinsOf D cls (cls (p, e)))

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.coarse_shared_inner, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/CoarsePairs.lean:47-85, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o222/x0720 Columns/CoarsePairs.lean (ccadf1f, 8169359).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Geometry of assigned coarse classes, with room for two successive
class assignments. No separation assumption on the classes is needed. -/
theorem coarse_shared_inner {R : ℝ} {D : Finset (E2 × E2)}
    {cls : E2 × E2 → E2 × E2}
    (hgeo : ∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 32 * R ∧
      (dist q.2 (cls q).2 < R ∨ dist q.2 (-(cls q).2) < R))
    {p p' e : E2} (hp : ‖p‖ ≤ 4) (hp' : ‖p'‖ ≤ 4)
    (he : e ∈ sharedNormals D cls p p') :
    |inner ℝ (p - p') e| < 72 * R := by
  obtain ⟨hb, hshare⟩ := Finset.mem_filter.mp he
  obtain ⟨e', he', hcls⟩ := mem_pinsOf.mp hshare
  have h₁ := hgeo (p, e) (mem_bushOf.mp hb)
  have h₂ := hgeo (p', e') he'
  rw [hcls] at h₂
  let n := (cls (p, e)).2
  have hcoarse : |inner ℝ (p - p') n| < 64 * R := by
    have hid : p - p' = (p - (cls (p, e)).1) - (p' - (cls (p, e)).1) := by abel
    rw [hid, inner_sub_left]
    exact (abs_sub _ _).trans_lt (by dsimp [n]; linarith [h₁.1, h₂.1])
  have hnorm : ‖p - p'‖ ≤ 8 := (norm_sub_le _ _).trans (by linarith)
  have hperturb : ∀ f : E2, ‖e - f‖ < R →
      |inner ℝ (p - p') (e - f)| ≤ 8 * R := by
    intro f hf
    have hR : 0 ≤ R := (norm_nonneg _).trans hf.le
    calc
      |inner ℝ (p - p') (e - f)| ≤ ‖p - p'‖ * ‖e - f‖ := abs_real_inner_le_norm _ _
      _ ≤ 8 * R := mul_le_mul hnorm hf.le (norm_nonneg _) (by norm_num)
  rcases h₁.2 with ha | ha
  · have hid : inner ℝ (p - p') e = inner ℝ (p - p') n + inner ℝ (p - p') (e - n) := by
      rw [inner_sub_right]; ring
    rw [dist_eq_norm] at ha
    rw [hid]
    exact (abs_add_le _ _).trans_lt (by linarith [hperturb n ha])
  · have hid : inner ℝ (p - p') e = -inner ℝ (p - p') n + inner ℝ (p - p') (e - -n) := by
      rw [inner_sub_right, inner_neg_right]; ring
    rw [dist_eq_norm] at ha
    rw [hid]
    have hh := hperturb (-n) ha
    exact (abs_add_le _ _).trans_lt (by rw [abs_neg]; linarith)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.normals_close_of_long_vector, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/LowRangeGeom.lean:17-59, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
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

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.unit_normals_two_caps, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/CoarsePairs.lean:15-45, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o222/x0720 Columns/CoarsePairs.lean (ccadf1f, 8169359).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A finite family of unit normals almost perpendicular to a long vector
lies in two antipodal caps. -/
theorem unit_normals_two_caps (E : Finset E2) {v : E2} {A d : ℝ}
    (hA : 0 < A) (hd : 2 * A ≤ d) (hv : d ≤ ‖v‖)
    (hunit : ∀ e ∈ E, ‖e‖ = 1)
    (hinner : ∀ e ∈ E, |inner ℝ v e| < A) :
    ∃ u : E2, ‖u‖ = 1 ∧ ∀ e ∈ E,
      dist e u ≤ 4 * A / d ∨ dist e (-u) ≤ 4 * A / d := by
  have hdpos : 0 < d := by linarith
  by_cases hE : E.Nonempty
  · obtain ⟨u, hu⟩ := hE
    refine ⟨u, hunit u hu, ?_⟩
    intro e he
    have hratio : (A / d) ^ 2 ≤ 1 / 2 := by
      have hle : A / d ≤ 1 / 2 := by rw [div_le_iff₀ hdpos]; linarith
      have hnonneg : 0 ≤ A / d := by positivity
      nlinarith
    have hh := normals_close_of_long_vector hdpos (hunit e he) (hunit u hu) hv
      (hinner e he) (hinner u hu) hratio hratio
    have heq : (A + A) / d = 2 * (A / d) := by ring
    have heq' : 4 * A / d = 4 * (A / d) := by ring
    rw [heq] at hh
    rw [heq', dist_eq_norm, dist_eq_norm]
    have hpos : 0 < A / d := by positivity
    rcases hh with hh | hh
    · left
      nlinarith [sq_nonneg (‖e - u‖ - 4 * (A / d))]
    · right
      nlinarith [sq_nonneg (‖e - -u‖ - 4 * (A / d))]
  · obtain ⟨u, hu⟩ : ∃ u : E2, ‖u‖ = 1 := exists_norm_eq E2 zero_le_one
    exact ⟨u, hu, fun e he => (hE ⟨e, he⟩).elim⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns

end WZAdaptation
