import Submission.Lib.BR3Incidence

noncomputable section

set_option linter.unusedVariables false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.Covers, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/Basic.lean:11-14, lib da2150fe199f.
namespace Submission.Obl.br3_bourgain_subset_projection.Counting
attribute [local instance] Classical.propDecidable
open Set Metric
open scoped NNReal ENNReal

/-- A finite cover in the convention of the frozen theorem. -/
def Covers {X : Type*} [PseudoMetricSpace X] (r : ℝ) (S : Set X)
    {m : ℕ} (c : Fin m → X) : Prop :=
  S ⊆ ⋃ j, Metric.closedBall (c j) r

end Submission.Obl.br3_bourgain_subset_projection.Counting

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.CoverLower, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/Basic.lean:16-18, lib da2150fe199f.
namespace Submission.Obl.br3_bourgain_subset_projection.Counting
attribute [local instance] Classical.propDecidable
open Set Metric
open scoped NNReal ENNReal

/-- A real lower bound for the number of closed balls in any finite cover. -/
def CoverLower {X : Type*} [PseudoMetricSpace X] (r : ℝ) (S : Set X) (N : ℝ) : Prop :=
  ∀ (m : ℕ) (c : Fin m → X), Covers r S c → N ≤ (m : ℝ)

end Submission.Obl.br3_bourgain_subset_projection.Counting

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.exists_power_bound, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/PowerBudget.lean:5-26, lib da2150fe199f.
namespace Submission.Obl.br3_bourgain_subset_projection.Counting
attribute [local instance] Classical.propDecidable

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

end Submission.Obl.br3_bourgain_subset_projection.Counting

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealCoverBound, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealCoverAlgebra.lean:12-14, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

/-- An upper bound for a finite real set's external covering number. -/
def RealCoverBound (δ : ℝ) (A : Finset ℝ) (M : ℝ) : Prop :=
  ∃ (m : ℕ) (cc : Fin m → ℝ), Covers δ (↑A : Set ℝ) cc ∧ (m : ℝ) ≤ M

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.Covers.mono_set, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/Basic.lean:25-26, lib da2150fe199f.
namespace Submission.Obl.br3_bourgain_subset_projection.Counting
attribute [local instance] Classical.propDecidable
open Set Metric
open scoped NNReal ENNReal
section Cover
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
variable {r s N M : ℝ} {S T : Set X} {U : Set Y}

theorem Covers.mono_set {m : ℕ} {c : Fin m → X} (h : Covers r T c)
    (hST : S ⊆ T) : Covers r S c := hST.trans h

end Cover
end Submission.Obl.br3_bourgain_subset_projection.Counting

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealCoverBound.mono, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealCoverAlgebra.lean:20-23, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

theorem RealCoverBound.mono {δ M N : ℝ} {A B : Finset ℝ}
    (h : RealCoverBound δ B M) (hAB : A ⊆ B) (hMN : M ≤ N) : RealCoverBound δ A N := by
  obtain ⟨m, cc, hc, hm⟩ := h
  exact ⟨m, cc, hc.mono_set hAB, hm.trans hMN⟩

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealFiniteFrostman, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/CartesianFrostman.lean:30-32, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

def RealFiniteFrostman (δ C σ : ℝ) (A : Finset ℝ) : Prop :=
  ∀ x r : ℝ, δ ≤ r →
    ((A.filter (fun a => dist a x ≤ r)).card : ℝ) ≤ C * r ^ σ * (A.card : ℝ)

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealFiniteFrostman.subset, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealFrostmanTruncation.lean:10-28, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealFiniteFrostman.trim_zero, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealFrostmanTruncation.lean:30-65, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealFiniteFrostman.weaken, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/PopularScalarFamily.lean:13-18, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

theorem RealFiniteFrostman.weaken {δ C D σ : ℝ} {A : Finset ℝ}
    (h : RealFiniteFrostman δ C σ A) (hδ : 0 < δ) (hCD : C ≤ D) :
    RealFiniteFrostman δ D σ A := by
  intro x r hr
  have hrp : 0 < r := hδ.trans_le hr
  exact (h x r hr).trans (by gcongr)

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealCoverBound.nonneg, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealCoverAlgebra.lean:16-18, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

theorem RealCoverBound.nonneg {δ M : ℝ} {A : Finset ℝ} (h : RealCoverBound δ A M) : 0 ≤ M := by
  obtain ⟨m, cc, hc, hm⟩ := h
  exact (Nat.cast_nonneg m).trans hm

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.realGridIndex, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GridQuantization.lean:11-11, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

noncomputable def realGridIndex (δ x : ℝ) : ℤ := ⌊x / δ⌋

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.realGridIndex_error, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GridQuantization.lean:13-19, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

theorem realGridIndex_error {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 ≤ x - δ * (realGridIndex δ x : ℝ) ∧ x - δ * (realGridIndex δ x : ℝ) < δ := by
  have hlo := mul_le_mul_of_nonneg_left (Int.floor_le (x / δ)) hδ.le
  have hhi := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (x / δ)) hδ
  rw [mul_div_cancel₀ _ hδ.ne'] at hlo hhi
  dsimp [realGridIndex]
  constructor <;> nlinarith

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.cover_of_grid_sum, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealRuzsaSum.lean:13-32, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.realGridIndex_sum_mem, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GridQuantization.lean:34-51, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.grid_sums_of_cover, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GridQuantization.lean:60-81, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.grid_mixed_sum_card_le, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/MixedPlunnecke.lean:13-30, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.real_ruzsa_sum, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealRuzsaSum.lean:34-59, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealCoverBound.ruzsa_sum_grid, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/CoverRuzsaBounds.lean:13-29, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

/-- Ruzsa's sum inequality with a real-valued lower bound for the middle
set's occupied grid cells. -/
theorem RealCoverBound.ruzsa_sum_grid {δ M N L : ℝ} {A B C : Finset ℝ}
    (hAB : RealCoverBound δ (A + B) M) (hBC : RealCoverBound δ (B + C) N)
    (hδ : 0 < δ) (hL : 0 < L)
    (hB : L ≤ ((B.image (realGridIndex δ)).card : ℝ)) :
    RealCoverBound δ (A + C) (36 * M * N / L) := by
  have hM := hAB.nonneg
  have hN := hBC.nonneg
  obtain ⟨m, ca, hca, hm⟩ := hAB
  obtain ⟨n, cb, hcb, hn⟩ := hBC
  obtain ⟨k, cc, hc, hk⟩ := real_ruzsa_sum hδ A B C ca cb hca hcb
  refine ⟨k, cc, hc, (le_div_iff₀ hL).mpr ?_⟩
  calc
    (k : ℝ) * L ≤ (k : ℝ) * ((B.image (realGridIndex δ)).card : ℝ) := by gcongr
    _ ≤ 36 * (m : ℝ) * (n : ℝ) := hk
    _ ≤ 36 * M * N := by gcongr

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.realScalarImage, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarAlgebra.lean:13-13, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

noncomputable def realScalarImage (u : ℝ) (A : Finset ℝ) : Finset ℝ := A.image (fun a => u * a)

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.nsmul_grid_approximation, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GridIteratedSums.lean:12-39, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.cover_of_grid_nsmul_sub_nsmul, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GridIteratedSums.lean:41-62, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_separated_projection_dichotomy.Covers, obligation o143, Submission/Obl/wz_separated_projection_dichotomy/Basic.lean:11-14, lib da2150fe199f.
namespace Submission.Obl.br3_bourgain_subset_projection.Dichotomy
attribute [local instance] Classical.propDecidable
open Set Metric
open scoped NNReal ENNReal

/-- A finite cover in the convention of the frozen theorem. -/
def Covers {X : Type*} [PseudoMetricSpace X] (r : ℝ) (S : Set X)
    {m : ℕ} (c : Fin m → X) : Prop :=
  S ⊆ ⋃ j, Metric.closedBall (c j) r

end Submission.Obl.br3_bourgain_subset_projection.Dichotomy

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_separated_projection_dichotomy.card_le_cover_mul_fiber_bound, obligation o143, Submission/Obl/wz_separated_projection_dichotomy/CoverCounting.lean:8-23, lib da2150fe199f.
namespace Submission.Obl.br3_bourgain_subset_projection.Dichotomy
attribute [local instance] Classical.propDecidable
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

end Submission.Obl.br3_bourgain_subset_projection.Dichotomy

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.realGridIndex_injective, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GridQuantization.lean:21-32, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.real_separated_ball_card, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealSeparatedCounts.lean:10-38, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.scaled_separated_cover_lower, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScaledGridCount.lean:14-48, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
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
  have hh := Submission.Obl.br3_bourgain_subset_projection.Dichotomy.card_le_cover_mul_fiber_bound A (fun a : ℝ => u * a) hc hf
  have hm := mul_le_mul_of_nonneg_left hh hu.le
  have hid : u * ((m : ℝ) * (4 / u)) = 4 * (m : ℝ) := by field_simp
  rwa [hid] at hm

end Submission.Obl.br3_bourgain_subset_projection.SP

