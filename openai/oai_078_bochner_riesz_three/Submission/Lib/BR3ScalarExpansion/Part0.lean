import Mathlib

/-! Allowed LOT-tree reuse. Each declaration below retains the attribution
returned by `lot search --global --use`; owned namespaces have been renamed. -/

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.Covers, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/Basic.lean:11-14, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Set Metric
open scoped NNReal ENNReal

/-- A finite cover in the convention of the frozen theorem. -/
def Covers {X : Type*} [PseudoMetricSpace X] (r : ℝ) (S : Set X)
    {m : ℕ} (c : Fin m → X) : Prop :=
  S ⊆ ⋃ j, Metric.closedBall (c j) r

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.CoverLower, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/Basic.lean:16-18, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Set Metric
open scoped NNReal ENNReal

/-- A real lower bound for the number of closed balls in any finite cover. -/
def CoverLower {X : Type*} [PseudoMetricSpace X] (r : ℝ) (S : Set X) (N : ℝ) : Prop :=
  ∀ (m : ℕ) (c : Fin m → X), Covers r S c → N ≤ (m : ℝ)

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.exists_power_bound, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/PowerBudget.lean:5-26, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

/-- Any fixed constant can be absorbed by a positive power reserve at a
sufficiently small, explicitly positive scale. -/
theorem exists_power_bound (C : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → C ≤ δ ^ (-s) := by
  by_cases hC : C ≤ 1
  · refine ⟨1, zero_lt_one, le_rfl, ?_⟩
    intro δ hδ hδ1
    exact hC.trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith))
  have hCpos : 0 < C := zero_lt_one.trans (lt_of_not_ge hC)
  let d : ℝ := (C⁻¹) ^ s⁻¹
  have hd : 0 < d := Real.rpow_pos_of_pos (inv_pos.mpr hCpos) _
  refine ⟨min 1 d, lt_min zero_lt_one hd, min_le_left _ _, ?_⟩
  intro δ hδ hδ₀
  have hp : δ ^ s ≤ C⁻¹ := by
    calc δ ^ s ≤ d ^ s :=
        Real.rpow_le_rpow hδ.le (hδ₀.trans (min_le_right _ _)) hs.le
      _ = C⁻¹ := Real.rpow_inv_rpow (inv_nonneg.mpr hCpos.le) hs.ne'
  rw [Real.rpow_neg hδ.le, inv_eq_one_div]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hδ s)).mpr
  calc C * δ ^ s ≤ C * C⁻¹ := mul_le_mul_of_nonneg_left hp hCpos.le
    _ = 1 := mul_inv_cancel₀ hCpos.ne'

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealFiniteFrostman, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/CartesianFrostman.lean:30-32, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

def RealFiniteFrostman (δ C σ : ℝ) (A : Finset ℝ) : Prop :=
  ∀ x r : ℝ, δ ≤ r →
    ((A.filter (fun a => dist a x ≤ r)).card : ℝ) ≤ C * r ^ σ * (A.card : ℝ)

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealFiniteFrostman.lower_exponent, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealFrostmanExponent.lean:11-26, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

/-- Lowering a nonnegative Frostman exponent preserves the bound, including
radii larger than one. -/
theorem RealFiniteFrostman.lower_exponent {δ C σ τ : ℝ} {A : Finset ℝ}
    (hF : RealFiniteFrostman δ C τ A) (hδ : 0 < δ) (hC : 1 ≤ C)
    (hσ : 0 ≤ σ) (hστ : σ ≤ τ) : RealFiniteFrostman δ C σ A := by
  intro x r hr
  have hrp : 0 < r := hδ.trans_le hr
  by_cases hr1 : r ≤ 1
  · exact (hF x r hr).trans (by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hrp hr1 hστ) (by linarith))
  · have hpow : 1 ≤ r ^ σ := Real.one_le_rpow (le_of_not_ge hr1) hσ
    have hc : 1 ≤ C * r ^ σ := by nlinarith
    have hn : ((A.filter (fun a => dist a x ≤ r)).card : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le A _
    exact hn.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg A.card : (0 : ℝ) ≤ A.card))

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealFiniteFrostman.subset, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealFrostmanTruncation.lean:10-28, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

/-- Passing to a positive proportion subset costs the reciprocal proportion
in normalized Frostman control. -/
theorem RealFiniteFrostman.subset {δ C σ d : ℝ} {A B : Finset ℝ}
    (h : RealFiniteFrostman δ C σ A) (hδ : 0 < δ) (hC : 0 ≤ C) (hd : 0 < d)
    (hBA : B ⊆ A) (hsize : d * (A.card : ℝ) ≤ (B.card : ℝ)) :
    RealFiniteFrostman δ (C / d) σ B := by
  classical
  intro x r hr
  have hrp : 0 < r := hδ.trans_le hr
  have hsub : B.filter (fun b => dist b x ≤ r) ⊆ A.filter (fun a => dist a x ≤ r) := by
    intro b hb
    exact Finset.mem_filter.mpr ⟨hBA (Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2⟩
  have hn : (A.card : ℝ) ≤ (B.card : ℝ) / d := (le_div_iff₀ hd).mpr (by nlinarith)
  calc
    ((B.filter (fun b => dist b x ≤ r)).card : ℝ) ≤
        ((A.filter (fun a => dist a x ≤ r)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ C * r ^ σ * (A.card : ℝ) := h x r hr
    _ ≤ C * r ^ σ * ((B.card : ℝ) / d) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by ring

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealFiniteFrostman.trim_zero, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealFrostmanTruncation.lean:30-65, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

/-- The small initial interval can be discarded while retaining at least
half the points and normalized Frostman control. -/
theorem RealFiniteFrostman.trim_zero {δ C σ c : ℝ} {A : Finset ℝ}
    (h : RealFiniteFrostman δ C σ A) (hδ : 0 < δ) (hC : 0 ≤ C) (hδc : δ ≤ c)
    (hA : A.Nonempty) (hpos : ∀ a ∈ A, 0 ≤ a) (hsmall : C * c ^ σ ≤ 1 / 2) :
    ∃ B : Finset ℝ, B ⊆ A ∧ B.Nonempty ∧
      (∀ b ∈ B, c ≤ b) ∧ (A.card : ℝ) ≤ 2 * (B.card : ℝ) ∧
      RealFiniteFrostman δ (2 * C) σ B := by
  classical
  let B := A.filter (fun a => c ≤ a)
  let N := A.filter (fun a => dist a 0 ≤ c)
  have hBA : B ⊆ A := Finset.filter_subset _ _
  have hsub : A ⊆ B ∪ N := by
    intro a ha
    by_cases hca : c ≤ a
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, hca⟩)
    · apply Finset.mem_union_right _
      refine Finset.mem_filter.mpr ⟨ha, ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hpos a ha)]
      exact (lt_of_not_ge hca).le
  have hcard : (A.card : ℝ) ≤ (B.card : ℝ) + (N.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hN : (N.card : ℝ) ≤ (A.card : ℝ) / 2 := by
    have hh := h 0 c hδc
    have hm := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg A.card : (0 : ℝ) ≤ A.card)
    dsimp [N]
    nlinarith
  have hBsize : (A.card : ℝ) ≤ 2 * (B.card : ℝ) := by linarith
  have hBne : B.Nonempty := by
    have hAp : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
    apply Finset.card_pos.mp
    have hBp : (0 : ℝ) < B.card := by linarith
    exact_mod_cast hBp
  refine ⟨B, hBA, hBne, fun b hb => (Finset.mem_filter.mp hb).2, hBsize, ?_⟩
  have hh := h.subset hδ hC (by norm_num : (0 : ℝ) < 1 / 2) hBA (by linarith)
  convert hh using 1 <;> ring

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealFiniteFrostman.weaken, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/PopularScalarFamily.lean:13-18, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

theorem RealFiniteFrostman.weaken {δ C D σ : ℝ} {A : Finset ℝ}
    (h : RealFiniteFrostman δ C σ A) (hδ : 0 < δ) (hCD : C ≤ D) :
    RealFiniteFrostman δ D σ A := by
  intro x r hr
  have hrp : 0 < r := hδ.trans_le hr
  exact (h x r hr).trans (by gcongr)

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealCoverBound, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealCoverAlgebra.lean:12-14, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- An upper bound for a finite real set's external covering number. -/
def RealCoverBound (δ : ℝ) (A : Finset ℝ) (M : ℝ) : Prop :=
  ∃ (m : ℕ) (cc : Fin m → ℝ), Covers δ (↑A : Set ℝ) cc ∧ (m : ℝ) ≤ M

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.realScalarImage, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarAlgebra.lean:13-13, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

noncomputable def realScalarImage (u : ℝ) (A : Finset ℝ) : Finset ℝ := A.image (fun a => u * a)

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.SmallScalarProjection, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarAlgebra.lean:15-16, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

def SmallScalarProjection (δ : ℝ) (A : Finset ℝ) (K t : ℝ) : Prop :=
  RealCoverBound δ (A + realScalarImage t A) (K * (A.card : ℝ))

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.realGridIndex, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GridQuantization.lean:11-11, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped BigOperators

noncomputable def realGridIndex (δ x : ℝ) : ℤ := ⌊x / δ⌋

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.realScalarImage_one, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarAlgebra.lean:39-41, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

theorem realScalarImage_one (A : Finset ℝ) : realScalarImage 1 A = A := by
  classical
  simp [realScalarImage]

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.realGridIndex_error, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GridQuantization.lean:13-19, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped BigOperators

theorem realGridIndex_error {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 ≤ x - δ * (realGridIndex δ x : ℝ) ∧ x - δ * (realGridIndex δ x : ℝ) < δ := by
  have hlo := mul_le_mul_of_nonneg_left (Int.floor_le (x / δ)) hδ.le
  have hhi := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (x / δ)) hδ
  rw [mul_div_cancel₀ _ hδ.ne'] at hlo hhi
  dsimp [realGridIndex]
  constructor <;> nlinarith

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.cover_of_grid_sum, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealRuzsaSum.lean:13-32, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- Centering a rounded sum halfway across its two-cell error interval
keeps the cover at the original radius. -/
theorem cover_of_grid_sum {δ : ℝ} (hδ : 0 < δ) (A B : Finset ℝ) :
    ∃ (m : ℕ) (cc : Fin m → ℝ), Covers δ (↑(A + B) : Set ℝ) cc ∧
      m = (A.image (realGridIndex δ) + B.image (realGridIndex δ)).card := by
  classical
  let D := A.image (realGridIndex δ) + B.image (realGridIndex δ)
  let e := Fintype.equivFin D
  let cc : Fin (Fintype.card D) → ℝ := fun i => δ * (((e.symm i).val : ℝ) + 1)
  refine ⟨Fintype.card D, cc, ?_, Fintype.card_coe _⟩
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
  have hab : realGridIndex δ a + realGridIndex δ b ∈ D := Finset.add_mem_add
    (Finset.mem_image.mpr ⟨a, ha, rfl⟩) (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
  refine Set.mem_iUnion.mpr ⟨e ⟨_, hab⟩, ?_⟩
  change dist (a + b) (δ * (((e.symm (e ⟨_, hab⟩)).val : ℝ) + 1)) ≤ δ
  rw [Equiv.symm_apply_apply, Real.dist_eq, Int.cast_add]
  have hA := realGridIndex_error hδ a
  have hB := realGridIndex_error hδ b
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.realGridIndex_sum_mem, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GridQuantization.lean:34-51, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped BigOperators

theorem realGridIndex_sum_mem {δ a b c : ℝ} (hδ : 0 < δ)
    (hc : dist (a + b) c ≤ δ) :
    realGridIndex δ a + realGridIndex δ b ∈
      Finset.Icc (realGridIndex δ c - 3) (realGridIndex δ c + 2) := by
  have hea := realGridIndex_error hδ a
  have heb := realGridIndex_error hδ b
  have hec := realGridIndex_error hδ c
  have hc' := abs_le.mp (show |a + b - c| ≤ δ by simpa only [Real.dist_eq] using hc)
  have hlo : (realGridIndex δ c : ℝ) - 3 ≤
      (realGridIndex δ a : ℝ) + (realGridIndex δ b : ℝ) := by
    nlinarith
  have hhi : (realGridIndex δ a : ℝ) + (realGridIndex δ b : ℝ) ≤
      (realGridIndex δ c : ℝ) + 2 := by
    nlinarith
  apply Finset.mem_Icc.mpr
  constructor
  · exact_mod_cast hlo
  · exact_mod_cast hhi

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.grid_sums_of_cover, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GridQuantization.lean:60-81, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped BigOperators

/-- A cover of a real sumset gives at most six integer sums per cover ball
when both summands are rounded down to the same grid. -/
theorem grid_sums_of_cover {δ : ℝ} (hδ : 0 < δ) (R : Finset (ℝ × ℝ))
    {m : ℕ} (cc : Fin m → ℝ)
    (hcov : Covers δ ((fun p : ℝ × ℝ => p.1 + p.2) '' (↑R : Set (ℝ × ℝ))) cc) :
    ∃ S : Finset ℤ, (S.card : ℝ) ≤ 6 * (m : ℝ) ∧
      ∀ p ∈ R, realGridIndex δ p.1 + realGridIndex δ p.2 ∈ S := by
  classical
  let D (i : Fin m) := Finset.Icc (realGridIndex δ (cc i) - 3) (realGridIndex δ (cc i) + 2)
  let S := Finset.univ.biUnion D
  have hcard (i : Fin m) : (D i).card = 6 := by
    simp only [D, Int.card_Icc]
    omega
  refine ⟨S, ?_, ?_⟩
  · have h := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin m))) (t := D)
    have hh : S.card ≤ 6 * m := by simpa only [hcard, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, Nat.mul_comm] using h
    exact_mod_cast hh
  · intro p hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov ⟨p, hp, rfl⟩)
    apply Finset.mem_biUnion.mpr
    exact ⟨i, Finset.mem_univ _, realGridIndex_sum_mem hδ hi⟩

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.grid_mixed_sum_card_le, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/MixedPlunnecke.lean:13-30, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- A cover of a mixed sum controls the corresponding integer sumset. -/
theorem grid_mixed_sum_card_le {δ : ℝ} (hδ : 0 < δ) (A B : Finset ℝ)
    {m : ℕ} (cc : Fin m → ℝ) (hcov : Covers δ (↑(A + B) : Set ℝ) cc) :
    ((A.image (realGridIndex δ) + B.image (realGridIndex δ)).card : ℝ) ≤ 6 * (m : ℝ) := by
  classical
  have hcov' : Covers δ ((fun p : ℝ × ℝ => p.1 + p.2) '' (↑(A ×ˢ B) : Set (ℝ × ℝ))) cc := by
    rintro x ⟨p, hp, rfl⟩
    exact hcov (Finset.add_mem_add (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2)
  obtain ⟨S, hSc, hS⟩ := grid_sums_of_cover hδ (A ×ˢ B) cc hcov'
  have hsub : A.image (realGridIndex δ) + B.image (realGridIndex δ) ⊆ S := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact hS (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩)
  have hc : ((A.image (realGridIndex δ) + B.image (realGridIndex δ)).card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hc.trans hSc

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.real_ruzsa_sum, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealRuzsaSum.lean:34-59, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- The additive form of Ruzsa's triangle inequality for real covers.
The middle set is measured by its occupied grid cells. -/
theorem real_ruzsa_sum {δ : ℝ} (hδ : 0 < δ) (A B C : Finset ℝ)
    {m n : ℕ} (ca : Fin m → ℝ) (cc : Fin n → ℝ)
    (hAB : Covers δ (↑(A + B) : Set ℝ) ca)
    (hBC : Covers δ (↑(B + C) : Set ℝ) cc) :
    ∃ (k : ℕ) (centers : Fin k → ℝ), Covers δ (↑(A + C) : Set ℝ) centers ∧
      (k : ℝ) * ((B.image (realGridIndex δ)).card : ℝ) ≤ 36 * (m : ℝ) * (n : ℝ) := by
  classical
  obtain ⟨k, centers, hcov, hk⟩ := cover_of_grid_sum hδ A C
  refine ⟨k, centers, hcov, ?_⟩
  have ht := Finset.ruzsa_triangle_inequality_add_add_add
    (A.image (realGridIndex δ)) (B.image (realGridIndex δ)) (C.image (realGridIndex δ))
  have ht' : (k : ℝ) * ((B.image (realGridIndex δ)).card : ℝ) ≤
      ((A.image (realGridIndex δ) + B.image (realGridIndex δ)).card : ℝ) *
        ((B.image (realGridIndex δ) + C.image (realGridIndex δ)).card : ℝ) := by
    rw [hk]
    exact_mod_cast ht
  have ha := grid_mixed_sum_card_le hδ A B ca hAB
  have hc := grid_mixed_sum_card_le hδ B C cc hBC
  calc
    _ ≤ ((A.image (realGridIndex δ) + B.image (realGridIndex δ)).card : ℝ) *
        ((B.image (realGridIndex δ) + C.image (realGridIndex δ)).card : ℝ) := ht'
    _ ≤ (6 * (m : ℝ)) * (6 * (n : ℝ)) :=
      mul_le_mul ha hc (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.nsmul_grid_approximation, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GridIteratedSums.lean:12-39, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- Rounding commutes with an iterated sum up to one mesh unit per summand. -/
theorem nsmul_grid_approximation {δ : ℝ} (hδ : 0 < δ) (B : Finset ℝ) (k : ℕ) :
    ∀ x ∈ k • B, ∃ z ∈ k • (B.image (realGridIndex δ)),
      dist x (δ * (z : ℝ)) ≤ (k : ℝ) * δ := by
  classical
  induction k with
  | zero =>
      intro x hx
      simp only [zero_nsmul, Finset.mem_zero] at hx
      subst x
      exact ⟨0, by simp, by simp⟩
  | succ k ih =>
      intro x hx
      rw [succ_nsmul] at hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
      obtain ⟨z, hz, hza⟩ := ih a ha
      refine ⟨z + realGridIndex δ b, ?_, ?_⟩
      · rw [succ_nsmul]
        exact Finset.add_mem_add hz (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
      · have hbδ : dist b (δ * (realGridIndex δ b : ℝ)) ≤ δ := by
          rw [Real.dist_eq, abs_of_nonneg (realGridIndex_error hδ b).1]
          exact (realGridIndex_error hδ b).2.le
        calc
          dist (a + b) (δ * ((z + realGridIndex δ b : ℤ) : ℝ)) =
              dist (a + b) (δ * (z : ℝ) + δ * (realGridIndex δ b : ℝ)) := by rw [Int.cast_add, mul_add]
          _ ≤ dist a (δ * (z : ℝ)) + dist b (δ * (realGridIndex δ b : ℝ)) := dist_add_add_le _ _ _ _
          _ ≤ (k : ℝ) * δ + δ := add_le_add hza hbδ
          _ = _ := by push_cast; ring

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.cover_of_grid_nsmul_sub_nsmul, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GridIteratedSums.lean:41-62, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- The integer sum-difference set indexes a real cover with an absolute
linear loss in its radius. -/
theorem cover_of_grid_nsmul_sub_nsmul {δ : ℝ} (hδ : 0 < δ) (B : Finset ℝ) (k l : ℕ) :
    ∃ (m : ℕ) (cc : Fin m → ℝ), Covers (((k + l : ℕ) : ℝ) * δ)
      (↑(k • B - l • B) : Set ℝ) cc ∧
      m = (k • (B.image (realGridIndex δ)) - l • (B.image (realGridIndex δ))).card := by
  classical
  let D := k • (B.image (realGridIndex δ)) - l • (B.image (realGridIndex δ))
  let e := Fintype.equivFin D
  let cc (i : Fin (Fintype.card D)) := δ * ((e.symm i).1 : ℝ)
  refine ⟨Fintype.card D, cc, ?_, Fintype.card_coe _⟩
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hx
  obtain ⟨z, hz, hza⟩ := nsmul_grid_approximation hδ B k a ha
  obtain ⟨w, hw, hwb⟩ := nsmul_grid_approximation hδ B l b hb
  have hzw : z - w ∈ D := Finset.sub_mem_sub hz hw
  refine Set.mem_iUnion.mpr ⟨e ⟨z - w, hzw⟩, ?_⟩
  change dist (a - b) (δ * ((e.symm (e ⟨z - w, hzw⟩)).1 : ℝ)) ≤ _
  rw [Equiv.symm_apply_apply, Int.cast_sub, mul_sub]
  have hh := dist_sub_sub_le a b (δ * (z : ℝ)) (δ * (w : ℝ))
  push_cast
  linarith

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_separated_projection_dichotomy.Covers, obligation o143, Submission/Obl/wz_separated_projection_dichotomy/Basic.lean:11-14, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_separated_projection_dichotomy
open Set Metric
open scoped NNReal ENNReal

/-- A finite cover in the convention of the frozen theorem. -/
def Covers {X : Type*} [PseudoMetricSpace X] (r : ℝ) (S : Set X)
    {m : ℕ} (c : Fin m → X) : Prop :=
  S ⊆ ⋃ j, Metric.closedBall (c j) r

end Submission.Lib.BR3ScalarExpansion.wz_separated_projection_dichotomy


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_separated_projection_dichotomy.card_le_cover_mul_fiber_bound, obligation o143, Submission/Obl/wz_separated_projection_dichotomy/CoverCounting.lean:8-23, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_separated_projection_dichotomy
open Set Metric
open scoped BigOperators

theorem card_le_cover_mul_fiber_bound {X Y : Type*} [PseudoMetricSpace Y]
    (T : Finset X) (f : X → Y) {ρ B : ℝ} {m : ℕ} {cc : Fin m → Y}
    (hcover : Covers ρ (f '' (↑T : Set X)) cc)
    (hbound : ∀ j, ((T.filter (fun x => dist (f x) (cc j) ≤ ρ)).card : ℝ) ≤ B) :
    (T.card : ℝ) ≤ (m : ℝ) * B := by
  classical
  let U (j : Fin m) := T.filter (fun x => dist (f x) (cc j) ≤ ρ)
  have hsub : T ⊆ Finset.univ.biUnion U := by
    intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcover ⟨x, hx, rfl⟩)
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx, hj⟩⟩
  have hc : (T.card : ℝ) ≤ ∑ j, ((U j).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)
  have hsum : (∑ j : Fin m, ((U j).card : ℝ)) ≤ ∑ _j : Fin m, B :=
    Finset.sum_le_sum (fun j _ => hbound j)
  exact hc.trans (by simpa using hsum)

end Submission.Lib.BR3ScalarExpansion.wz_separated_projection_dichotomy


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.realGridIndex_injective, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GridQuantization.lean:21-32, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped BigOperators

theorem realGridIndex_injective {δ : ℝ} (hδ : 0 < δ) {A : Finset ℝ}
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b) :
    Set.InjOn (realGridIndex δ) (↑A : Set ℝ) := by
  intro a ha b hb heq
  by_contra hab
  have hdist := hsep a ha b hb hab
  have hea := realGridIndex_error hδ a
  have heb := realGridIndex_error hδ b
  rw [heq] at hea
  rw [Real.dist_eq] at hdist
  have habs : |a - b| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
  exact (not_lt_of_ge hdist) habs

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.real_separated_ball_card, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealSeparatedCounts.lean:10-38, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

/-- An elementary interval packing bound with no integer rounding in the
conclusion. -/
theorem real_separated_ball_card {δ R c : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) (S : Finset ℝ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y)
    (hball : ∀ x ∈ S, dist x c ≤ R) :
    (S.card : ℝ) * δ ≤ 2 * R + 2 * δ := by
  classical
  let L : ℤ := ⌊(c - R) / δ⌋
  let U : ℤ := ⌊(c + R) / δ⌋
  have hLU : L ≤ U := Int.floor_mono (by apply div_le_div_of_nonneg_right _ hδ.le; linarith)
  have hsub : S.image (realGridIndex δ) ⊆ Finset.Icc L U := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have hh := abs_le.mp (show |x - c| ≤ R by simpa only [Real.dist_eq] using hball x hx)
    exact Finset.mem_Icc.mpr ⟨Int.floor_mono ((div_le_div_iff_of_pos_right hδ).mpr (by linarith)),
      Int.floor_mono ((div_le_div_iff_of_pos_right hδ).mpr (by linarith))⟩
  have hSc : (S.image (realGridIndex δ)).card = S.card :=
    Finset.card_image_iff.mpr (realGridIndex_injective hδ hsep)
  have hcard := Finset.card_le_card hsub
  rw [hSc, Int.card_Icc] at hcard
  have hcardZ : (S.card : ℤ) ≤ U - L + 1 := by omega
  have hcardR : (S.card : ℝ) ≤ (U : ℝ) - (L : ℝ) + 1 := by exact_mod_cast hcardZ
  have hlow := Int.lt_floor_add_one ((c - R) / δ)
  have hhigh := Int.floor_le ((c + R) / δ)
  change (c - R) / δ < (L : ℝ) + 1 at hlow
  change (U : ℝ) ≤ (c + R) / δ at hhigh
  have hlow' := (div_lt_iff₀ hδ).mp hlow
  have hhigh' := (le_div_iff₀ hδ).mp hhigh
  nlinarith [mul_le_mul_of_nonneg_right hcardR hδ.le]

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.scaled_separated_cover_lower, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScaledGridCount.lean:14-48, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- A contraction of a separated set retains a proportional number of
occupied cover balls. -/
theorem scaled_separated_cover_lower {δ u : ℝ} (hδ : 0 < δ) (hu : 0 < u) (hu1 : u ≤ 1)
    (A : Finset ℝ) (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b)
    {m : ℕ} (cc : Fin m → ℝ)
    (hc : Covers δ ((fun a : ℝ => u * a) '' (↑A : Set ℝ)) cc) :
    u * (A.card : ℝ) ≤ 4 * (m : ℝ) := by
  classical
  have hf (j : Fin m) :
      ((A.filter (fun a => dist (u * a) (cc j) ≤ δ)).card : ℝ) ≤ 4 / u := by
    let S := A.filter (fun a => dist (u * a) (cc j) ≤ δ)
    have hball (a : ℝ) (ha : a ∈ S) : dist a (cc j / u) ≤ δ / u := by
      have hd : dist (u * a) (cc j) = u * dist a (cc j / u) := by
        rw [Real.dist_eq, Real.dist_eq]
        calc
          |u * a - cc j| = |u * (a - cc j / u)| := by congr 1; field_simp
          _ = |u| * |a - cc j / u| := abs_mul _ _
          _ = u * |a - cc j / u| := by rw [abs_of_pos hu]
      have hh := (Finset.mem_filter.mp ha).2
      rw [hd] at hh
      apply (le_div_iff₀ hu).mpr
      nlinarith
    have hh := real_separated_ball_card hδ (by positivity : 0 ≤ δ / u) S
      (fun a ha b hb hne => hsep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne) hball
    have hm := mul_le_mul_of_nonneg_right hh hu.le
    have hid : (2 * (δ / u) + 2 * δ) * u = (2 + 2 * u) * δ := by field_simp <;> ring
    rw [hid] at hm
    apply (le_div_iff₀ hu).mpr
    have hmul : ((S.card : ℝ) * u) * δ ≤ 4 * δ := by
      nlinarith [mul_le_mul_of_nonneg_right hu1 hδ.le]
    exact (mul_le_mul_iff_left₀ hδ).mp hmul
  have hh := Submission.Lib.BR3ScalarExpansion.wz_separated_projection_dichotomy.card_le_cover_mul_fiber_bound A (fun a : ℝ => u * a) hc hf
  have hm := mul_le_mul_of_nonneg_left hh hu.le
  have hid : u * ((m : ℝ) * (4 / u)) = 4 * (m : ℝ) := by field_simp
  rwa [hid] at hm

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.scaled_grid_card_lower, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScaledGridCount.lean:50-60, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- Grid entropy loses at most the contraction factor, up to four. -/
theorem scaled_grid_card_lower {δ u : ℝ} (hδ : 0 < δ) (hu : 0 < u) (hu1 : u ≤ 1)
    (A : Finset ℝ) (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b) :
    u * (A.card : ℝ) ≤ 4 * (((A.image (fun a => u * a)).image (realGridIndex δ)).card : ℝ) := by
  classical
  obtain ⟨m, cc, hc, hm⟩ := cover_of_grid_nsmul_sub_nsmul hδ (A.image (fun a => u * a)) 1 0
  simp only [one_nsmul, zero_nsmul, sub_zero] at hc hm
  norm_num only at hc
  have hh := scaled_separated_cover_lower hδ hu hu1 A hsep cc (by
    simpa only [Finset.coe_image, one_mul] using hc)
  simpa only [hm] using hh

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.SmallScalarProjection.self_sum, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarSelfSum.lean:12-38, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- One small projection with a nonzero scalar already bounds the self-sum. -/
theorem SmallScalarProjection.self_sum {δ u K : ℝ} {A : Finset ℝ}
    (hδ : 0 < δ) (hu : 0 < u) (hu1 : u ≤ 1) (hK : 0 ≤ K)
    (hA : A.Nonempty) (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b)
    (ha : SmallScalarProjection δ A K u) :
    SmallScalarProjection δ A (144 * K ^ 2 / u) 1 := by
  classical
  obtain ⟨m, ca, hca, hm⟩ := ha
  have hcb : Covers δ (↑(realScalarImage u A + A) : Set ℝ) ca := by
    simpa only [add_comm] using hca
  obtain ⟨k, centers, hc, hk⟩ := real_ruzsa_sum hδ A (realScalarImage u A) A ca ca hca hcb
  refine ⟨k, centers, ?_, ?_⟩
  · simpa only [realScalarImage_one] using hc
  · have hG := scaled_grid_card_lower hδ hu hu1 A hsep
    have hAp : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
    have hprod : (m : ℝ) * (m : ℝ) ≤ (K * (A.card : ℝ)) * (K * (A.card : ℝ)) :=
      mul_le_mul hm hm (Nat.cast_nonneg _) (by positivity)
    have hfirst : (k : ℝ) * (u * (A.card : ℝ)) ≤ 4 * ((k : ℝ) *
        ((realScalarImage u A).image (realGridIndex δ)).card) := by
      have hh := mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg k)
      dsimp only [realScalarImage]
      convert hh using 1 <;> ring
    have hlast : ((k : ℝ) * u) * (A.card : ℝ) ≤
        (144 * K ^ 2 * (A.card : ℝ)) * (A.card : ℝ) := by nlinarith [hk, hprod]
    have hcancel := (mul_le_mul_iff_left₀ hAp).mp hlast
    have hdiv := (le_div_iff₀ hu).mpr hcancel
    convert hdiv using 1 <;> field_simp <;> ring

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.Covers.mono_set, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/Basic.lean:25-26, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Set Metric
open scoped NNReal ENNReal
section Cover
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
variable {r s N M : ℝ} {S T : Set X} {U : Set Y}

theorem Covers.mono_set {m : ℕ} {c : Fin m → X} (h : Covers r T c)
    (hST : S ⊆ T) : Covers r S c := hST.trans h

end Cover
end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealCoverBound.mono, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealCoverAlgebra.lean:20-23, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

theorem RealCoverBound.mono {δ M N : ℝ} {A B : Finset ℝ}
    (h : RealCoverBound δ B M) (hAB : A ⊆ B) (hMN : M ≤ N) : RealCoverBound δ A N := by
  obtain ⟨m, cc, hc, hm⟩ := h
  exact ⟨m, cc, hc.mono_set hAB, hm.trans hMN⟩

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.SmallScalarProjection.weaken, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarFamilyCover.lean:13-15, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

theorem SmallScalarProjection.weaken {δ K L t : ℝ} {A : Finset ℝ}
    (h : SmallScalarProjection δ A K t) (hKL : K ≤ L) : SmallScalarProjection δ A L t :=
  h.mono Finset.Subset.rfl (mul_le_mul_of_nonneg_right hKL (Nat.cast_nonneg _))

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.scalarClosureBound, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarClosure.lean:13-16, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

noncomputable def scalarClosureBound (c K : ℝ) : ℝ :=
  K + 288 * (9 * (6 * K) ^ 3) *
    (9 * (6 * (K + 144 * K ^ 2 / c + 144 * K ^ 2 / c)) ^ 3 +
      9 * (6 * (K + K + K)) ^ 3)

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.exists_separated_cover, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/Basic.lean:76-122, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Set Metric
open scoped NNReal ENNReal
section Cover
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
variable {r s N M : ℝ} {S T : Set X} {U : Set Y}

/-- A totally bounded set has a finite internal net whose distinct points have
distance strictly greater than the radius. -/
theorem exists_separated_cover (hS : TotallyBounded S) (hr : 0 < r) :
    ∃ (m : ℕ) (c : Fin m → X),
      (∀ i, c i ∈ S) ∧
      (∀ i j, i ≠ j → r < dist (c i) (c j)) ∧ Covers r S c := by
  classical
  let ε : ℝ≥0 := ⟨r, hr.le⟩
  have hε : ε / 2 ≠ 0 := by
    apply ne_of_gt
    exact div_pos hr (by norm_num)
  obtain ⟨A, hAS, hAfin, hAcov⟩ :=
    Metric.exists_finite_isCover_of_totallyBounded hε hS
  have hpack : Metric.packingNumber ε S ≠ ⊤ := by
    apply ne_top_of_le_ne_top hAfin.encard_lt_top.ne
    calc Metric.packingNumber ε S
        = Metric.packingNumber (2 * (ε / 2)) S := by congr 1; ring
      _ ≤ Metric.externalCoveringNumber (ε / 2) S :=
        Metric.packingNumber_two_mul_le_externalCoveringNumber _ _
      _ ≤ A.encard := hAcov.externalCoveringNumber_le_encard
  let D := Metric.maximalSeparatedSet ε S
  have hDfin : D.Finite := Set.encard_ne_top_iff.mp (by
    rw [Metric.encard_maximalSeparatedSet hpack]
    exact hpack)
  let : Fintype D := hDfin.fintype
  let e := Fintype.equivFin D
  let c : Fin (Fintype.card D) → X := fun i => (e.symm i).val
  refine ⟨Fintype.card D, c, ?_, ?_, ?_⟩
  · intro i
    exact Metric.maximalSeparatedSet_subset (e.symm i).property
  · intro i j hij
    have hcne : c i ≠ c j := by
      intro hc
      exact hij (e.symm.injective (Subtype.ext hc))
    have hdist := Metric.isSeparated_maximalSeparatedSet
      (ε := ε) (A := S) (e.symm i).property (e.symm j).property hcne
    have hreal := (ENNReal.toReal_lt_toReal (by simp) (edist_ne_top _ _)).mpr hdist
    rw [ENNReal.coe_toReal, ← dist_edist] at hreal
    exact hreal
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := Metric.isCover_maximalSeparatedSet hpack hx
    refine Set.mem_iUnion.mpr ⟨e ⟨y, hy⟩, ?_⟩
    have hxy' : dist x y ≤ r := by
      have hreal := ENNReal.toReal_mono (by simp) hxy
      rw [ENNReal.coe_toReal, ← dist_edist] at hreal
      exact hreal
    simpa [c, Metric.mem_closedBall] using hxy'

end Cover
end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.Covers.real_union, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealCoverAlgebra.lean:25-33, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

theorem Covers.real_union {δ : ℝ} {A B : Set ℝ} {m n : ℕ}
    {ca : Fin m → ℝ} {cb : Fin n → ℝ} (ha : Covers δ A ca) (hb : Covers δ B cb) :
    Covers δ (A ∪ B) (fun i : Fin (m + n) => Sum.elim ca cb (finSumFinEquiv.symm i)) := by
  intro x hx
  rcases hx with hx | hx
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ha hx)
    exact Set.mem_iUnion.mpr ⟨finSumFinEquiv (Sum.inl i), by simpa using hi⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hb hx)
    exact Set.mem_iUnion.mpr ⟨finSumFinEquiv (Sum.inr i), by simpa using hi⟩

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealCoverBound.union, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealCoverAlgebra.lean:35-44, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

theorem RealCoverBound.union {δ M N : ℝ} {A B : Finset ℝ}
    (ha : RealCoverBound δ A M) (hb : RealCoverBound δ B N) :
    RealCoverBound δ (A ∪ B) (M + N) := by
  classical
  obtain ⟨m, ca, hca, hm⟩ := ha
  obtain ⟨n, cb, hcb, hn⟩ := hb
  refine ⟨m + n, fun i => Sum.elim ca cb (finSumFinEquiv.symm i), ?_, ?_⟩
  · simpa only [Finset.coe_union] using Covers.real_union hca hcb
  · push_cast
    exact add_le_add hm hn

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.Covers.mono_radius, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/Basic.lean:28-32, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Set Metric
open scoped NNReal ENNReal
section Cover
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
variable {r s N M : ℝ} {S T : Set X} {U : Set Y}

theorem Covers.mono_radius {m : ℕ} {c : Fin m → X} (h : Covers r S c)
    (hrs : r ≤ s) : Covers s S c := by
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h hx)
  exact Set.mem_iUnion.mpr ⟨i, hi.trans hrs⟩

end Cover
end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.Covers.refine, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/RealCover.lean:47-55, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Set Metric

theorem Covers.refine {X : Type*} [PseudoMetricSpace X] {r R : ℝ} {S : Set X}
    {m n : ℕ} {c : Fin m → X} (h : Covers R S c)
    (d : Fin m → Fin n → X) (hd : ∀ i, Covers r (Metric.closedBall (c i) R) (d i)) :
    Covers r S (fun j : Fin (m * n) =>
      d (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) := by
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h hx)
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hd i hi)
  exact Set.mem_iUnion.mpr ⟨finProdFinEquiv (i, j), by simpa using hj⟩

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.real_closedBall_mul_cover, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/RealCover.lean:7-34, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Set Metric

/-- An interval of radius `(n+1)r` is covered by `n+1` closed intervals of radius `r`. -/
theorem real_closedBall_mul_cover (r : ℝ) (n : ℕ) :
    ∃ c : Fin (n + 1) → ℝ,
      Covers r (Metric.closedBall 0 (((n + 1 : ℕ) : ℝ) * r)) c := by
  induction n with
  | zero =>
      refine ⟨fun _ => 0, ?_⟩
      intro x hx
      exact Set.mem_iUnion.mpr ⟨0, by simpa using hx⟩
  | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      let d : Fin (n + 1 + 1) → ℝ := Fin.snoc (fun i => c i - r) (((n + 1 : ℕ) : ℝ) * r)
      refine ⟨d, ?_⟩
      intro x hx
      have hx' : -(((n + 2 : ℕ) : ℝ) * r) ≤ x ∧ x ≤ ((n + 2 : ℕ) : ℝ) * r := by
        simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] using hx
      by_cases hleft : x ≤ (n : ℝ) * r
      · have hxr : x + r ∈ Metric.closedBall 0 (((n + 1 : ℕ) : ℝ) * r) := by
          simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le, Nat.cast_add,
            Nat.cast_one, Nat.cast_ofNat] at hx' ⊢
          constructor <;> nlinarith
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hc hxr)
        refine Set.mem_iUnion.mpr ⟨i.castSucc, ?_⟩
        simpa [d, Metric.mem_closedBall, Real.dist_eq, sub_sub_eq_add_sub] using hi
      · refine Set.mem_iUnion.mpr ⟨Fin.last (n + 1), ?_⟩
        simp only [d, Fin.snoc_last, Metric.mem_closedBall, Real.dist_eq, abs_le,
          Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hx' ⊢
        constructor <;> nlinarith

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.real_closedBall_nine_cover, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/RealCover.lean:36-45, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Set Metric

theorem real_closedBall_nine_cover (r c : ℝ) :
    ∃ d : Fin 9 → ℝ, Covers r (Metric.closedBall c (9 * r)) d := by
  obtain ⟨u, hu⟩ := real_closedBall_mul_cover r 8
  refine ⟨fun i => c + u i, ?_⟩
  intro x hx
  have hx' : x - c ∈ Metric.closedBall 0 (((8 + 1 : ℕ) : ℝ) * r) := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hu hx')
  refine Set.mem_iUnion.mpr ⟨i, ?_⟩
  simpa [Metric.mem_closedBall, Real.dist_eq, sub_sub, add_comm] using hi

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.Covers.refine_nine, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/RealCover.lean:57-60, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Set Metric

theorem Covers.refine_nine {r : ℝ} {S : Set ℝ} {m : ℕ} {c : Fin m → ℝ}
    (h : Covers (9 * r) S c) : ∃ d : Fin (m * 9) → ℝ, Covers r S d := by
  choose d hd using fun i : Fin m => real_closedBall_nine_cover r (c i)
  exact ⟨_, h.refine d hd⟩

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.mixed_plunnecke_cover, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/MixedPlunnecke.lean:32-56, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- Plunnecke's inequality permits a different base set from the set being
iterated. The denominator is the number of occupied base grid cells. -/
theorem mixed_plunnecke_cover {δ : ℝ} (hδ : 0 < δ) (A B : Finset ℝ) (hA : A.Nonempty)
    {m : ℕ} (cc : Fin m → ℝ) (hcov : Covers δ (↑(A + B) : Set ℝ) cc) (k l : ℕ) :
    ∃ (n : ℕ) (centers : Fin n → ℝ),
      Covers (((k + l : ℕ) : ℝ) * δ) (↑(k • B - l • B) : Set ℝ) centers ∧
      (n : ℝ) ≤ (6 * (m : ℝ) / (A.image (realGridIndex δ)).card) ^ (k + l) *
        (A.image (realGridIndex δ)).card := by
  classical
  let G := A.image (realGridIndex δ)
  let H := B.image (realGridIndex δ)
  have hG : G.Nonempty := hA.image _
  have hGc : (0 : ℝ) < G.card := by exact_mod_cast Finset.card_pos.mpr hG
  have hsum := grid_mixed_sum_card_le hδ A B cc hcov
  obtain ⟨n, centers, hcover, hn⟩ := cover_of_grid_nsmul_sub_nsmul hδ B k l
  refine ⟨n, centers, hcover, ?_⟩
  rw [hn]
  have hp : ((k • H - l • H).card : ℝ) ≤
      (((G + H).card : ℝ) / (G.card : ℝ)) ^ (k + l) * (G.card : ℝ) := by
    have hh := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hG H k l
    have hh' := (NNRat.cast_le (K := ℝ)).mpr hh
    push_cast at hh'
    exact hh'
  apply hp.trans
  gcongr

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.mixed_plunnecke_nine, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/MixedPlunnecke.lean:58-84, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- For a separated base, a nine-term mixed expansion has a cover at the
original radius with an absolute factor nine. -/
theorem mixed_plunnecke_nine {δ K : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    (A B : Finset ℝ) (hA : A.Nonempty)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b)
    {m : ℕ} (cc : Fin m → ℝ) (hcov : Covers δ (↑(A + B) : Set ℝ) cc)
    (hm : (m : ℝ) ≤ K * (A.card : ℝ)) (k l : ℕ) (hkl : k + l ≤ 9) :
    ∃ (n : ℕ) (centers : Fin n → ℝ), Covers δ (↑(k • B - l • B) : Set ℝ) centers ∧
      (n : ℝ) ≤ 9 * (6 * K) ^ (k + l) * (A.card : ℝ) := by
  classical
  obtain ⟨n, centers, hc, hn⟩ := mixed_plunnecke_cover hδ A B hA cc hcov k l
  have hcard : (A.image (realGridIndex δ)).card = A.card :=
    Finset.card_image_iff.mpr (realGridIndex_injective hδ hsep)
  rw [hcard] at hn
  have hAp : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  have hquot : 6 * (m : ℝ) / (A.card : ℝ) ≤ 6 * K := by
    apply (div_le_iff₀ hAp).mpr
    nlinarith
  have hn' : (n : ℝ) ≤ (6 * K) ^ (k + l) * (A.card : ℝ) := by
    apply hn.trans
    gcongr
  have hc' : Covers (9 * δ) (↑(k • B - l • B) : Set ℝ) centers :=
    hc.mono_radius (mul_le_mul_of_nonneg_right (by exact_mod_cast hkl) hδ.le)
  obtain ⟨centers', hc''⟩ := hc'.refine_nine
  refine ⟨n * 9, centers', hc'', ?_⟩
  push_cast
  nlinarith

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.SmallScalarProjection.add, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarAlgebra.lean:76-106, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- Addition of two good scalars is controlled by mixed Plunnecke, once
the unscaled sumset is also small. -/
theorem SmallScalarProjection.add {δ u v K L M : ℝ} {A : Finset ℝ}
    (hδ : 0 < δ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hA : A.Nonempty) (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b)
    (hbase : SmallScalarProjection δ A K 1)
    (hu : SmallScalarProjection δ A L u) (hv : SmallScalarProjection δ A M v) :
    SmallScalarProjection δ A (9 * (6 * (K + L + M)) ^ 3) (u + v) := by
  classical
  let B := A ∪ realScalarImage u A ∪ realScalarImage v A
  have hb : RealCoverBound δ (A + B) ((K + L + M) * (A.card : ℝ)) := by
    have hh := (hbase.union hu).union hv
    rw [realScalarImage_one] at hh
    convert hh using 1
    · simp only [B, Finset.add_union]
    · ring
  obtain ⟨m, cc, hc, hm⟩ := hb
  obtain ⟨n, centers, hcover, hn⟩ := mixed_plunnecke_nine hδ (by positivity) A B hA hsep cc hc hm 3 0 (by norm_num)
  norm_num only at hn
  have hsub : A + realScalarImage (u + v) A ⊆ (3 : ℕ) • B - (0 : ℕ) • B := by
    intro x hx
    obtain ⟨a, ha, y, hy, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have haB : a ∈ B := Finset.mem_union_left _ (Finset.mem_union_left _ ha)
    have huB : u * b ∈ B := Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))
    have hvB : v * b ∈ B := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
    have hmem := Finset.add_mem_add (Finset.add_mem_add haB huB) hvB
    simpa only [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, one_nsmul, zero_nsmul,
      sub_zero, zero_add, add_mul, add_assoc] using hmem
  exact ⟨n, centers, hcover.mono_set hsub, hn⟩

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.Covers.real_scale, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealCoverAlgebra.lean:46-54, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

theorem Covers.real_scale {δ u : ℝ} {A : Set ℝ} {m : ℕ} {cc : Fin m → ℝ}
    (hc : Covers δ A cc) :
    Covers (|u| * δ) ((fun x : ℝ => u * x) '' A) (fun i => u * cc i) := by
  rintro x ⟨a, ha, rfl⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hc ha)
  refine Set.mem_iUnion.mpr ⟨i, ?_⟩
  change dist (u * a) (u * cc i) ≤ |u| * δ
  simpa only [Real.dist_eq, ← mul_sub, abs_mul] using
    mul_le_mul_of_nonneg_left hi (abs_nonneg u)

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealCoverBound.scale_contract, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealCoverAlgebra.lean:56-64, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

theorem RealCoverBound.scale_contract {δ M u : ℝ} {A : Finset ℝ}
    (hδ : 0 ≤ δ) (hu : |u| ≤ 1) (h : RealCoverBound δ A M) :
    RealCoverBound δ (A.image (fun x => u * x)) M := by
  classical
  obtain ⟨m, cc, hc, hm⟩ := h
  refine ⟨m, fun i => u * cc i, ?_, hm⟩
  have hs := Covers.real_scale (u := u) hc
  have hr : |u| * δ ≤ δ := by nlinarith
  simpa only [Finset.coe_image] using hs.mono_radius hr

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
