import Submission.Obl.br3_bourgain_subset_projection.SumProduct01

noncomputable section

set_option linter.unusedVariables false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.graphThreePaths, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GraphPathCounting.lean:24-26, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

noncomputable def graphThreePaths {I J : Type*} [Fintype I] [Fintype J]
    (R : I → J → Prop) (x : I) (b : J) : Finset (I × J) :=
  Finset.univ.filter (fun p => R x p.2 ∧ R p.1 p.2 ∧ R p.1 b)

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.sum_relation_degree, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/CommonNeighbors.lean:25-32, lib da2150fe199f.
namespace Submission.Obl.br3_bourgain_subset_projection.Counting
attribute [local instance] Classical.propDecidable
open scoped BigOperators

theorem sum_relation_degree {I J : Type*} [Fintype I] [Fintype J]
    (R : I → J → Prop) :
    (∑ j : J, ((Finset.univ.filter (fun i : I => R i j)).card : ℝ)) =
      ((Finset.univ.filter (fun p : I × J => R p.1 p.2)).card : ℝ) := by
  classical
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

end Submission.Obl.br3_bourgain_subset_projection.Counting

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.graphBadPairs, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GraphBadPairs.lean:20-22, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

noncomputable def graphBadPairs {I J : Type*} [Fintype J]
    (R : I → J → Prop) (Bad : J → J → Prop) (i : I) : Finset (J × J) :=
  Finset.univ.filter (fun p => R i p.1 ∧ R i p.2 ∧ Bad p.1 p.2)

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.graphCodegree, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GraphBadPairs.lean:17-18, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

noncomputable def graphCodegree {I J : Type*} [Fintype I] (R : I → J → Prop) (j k : J) : ℝ :=
  (Finset.univ.filter (fun i => R i j ∧ R i k)).card

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.graphRow, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GraphBadPairs.lean:14-15, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

noncomputable def graphRow {I J : Type*} [Fintype J] (R : I → J → Prop) (i : I) : Finset J :=
  Finset.univ.filter (R i)

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.graph_bad_pairs_row, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GraphBadPairs.lean:47-62, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

/-- Counting bad pairs in a row by their first endpoint. -/
theorem graph_bad_pairs_row {I J : Type*} [Fintype J]
    (R : I → J → Prop) (Bad : J → J → Prop) (i : I) :
    ((graphBadPairs R Bad i).card : ℝ) =
      ∑ j ∈ graphRow R i, (((graphRow R i).filter (Bad j)).card : ℝ) := by
  classical
  simp only [graphBadPairs, graphRow, Finset.card_eq_sum_ones, Finset.sum_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hr : R i j
  · simp only [hr, true_and, ite_true]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hk' : R i k <;> by_cases hbad : Bad j k <;> simp [hk', hbad]
  · simp [hr]

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.sum_filter_card_comm, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/NearFarCounting.lean:13-20, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

/-- Count a finite relation in either order. -/
theorem sum_filter_card_comm {I J : Type*} [Fintype I] [Fintype J] (R : I → J → Prop) :
    (∑ i, ((Finset.univ.filter (R i)).card : ℝ)) =
      ∑ j, ((Finset.univ.filter (fun i => R i j)).card : ℝ) := by
  classical
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact Finset.sum_comm

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.graph_bad_pairs_total, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GraphBadPairs.lean:24-45, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

/-- The total number of bad pairs in rows is at most their common-neighbor
threshold times the total number of possible pairs. -/
theorem graph_bad_pairs_total {I J : Type*} [Fintype I] [Fintype J]
    (R : I → J → Prop) (Bad : J → J → Prop) {T : ℝ} (hT : 0 ≤ T)
    (hbad : ∀ j k, Bad j k → graphCodegree R j k ≤ T) :
    (∑ i, ((graphBadPairs R Bad i).card : ℝ)) ≤ (Fintype.card J : ℝ) ^ 2 * T := by
  classical
  let Rel (i : I) (p : J × J) : Prop := R i p.1 ∧ R i p.2 ∧ Bad p.1 p.2
  have hcol (p : J × J) : ((Finset.univ.filter (fun i => Rel i p)).card : ℝ) ≤ T := by
    by_cases hp : Bad p.1 p.2
    · have hh := hbad p.1 p.2 hp
      simpa only [Rel, hp, and_true, graphCodegree] using hh
    · simp only [Rel, hp, and_false, Finset.filter_false, Finset.card_empty, Nat.cast_zero]
      exact hT
  have hswap : (∑ i, ((graphBadPairs R Bad i).card : ℝ)) =
      ∑ p : J × J, ((Finset.univ.filter (fun i => Rel i p)).card : ℝ) := by
    simpa only [graphBadPairs, Rel, Finset.card_eq_sum_ones, Finset.sum_filter,
      Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using sum_filter_card_comm Rel
  rw [hswap]
  calc
    _ ≤ ∑ _p : J × J, T := Finset.sum_le_sum (fun p _ => hcol p)
    _ = _ := by simp [pow_two]

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.graph_row_second_moment, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GraphBadPairs.lean:64-91, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

/-- Column degree lower bounds imply a row second-moment lower bound. -/
theorem graph_row_second_moment {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (R : I → J → Prop) {d : ℝ} (hd : 0 ≤ d)
    (hcol : ∀ j, d * (Fintype.card I : ℝ) ≤ ((Finset.univ.filter (fun i => R i j)).card : ℝ)) :
    d ^ 2 * (Fintype.card I : ℝ) * (Fintype.card J : ℝ) ^ 2 ≤
      ∑ i, ((graphRow R i).card : ℝ) ^ 2 := by
  classical
  have hN : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hsum : d * (Fintype.card I : ℝ) * (Fintype.card J : ℝ) ≤
      ∑ i, ((graphRow R i).card : ℝ) := by
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset J)) (fun j _ => hcol j)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
    have hswap := (sum_filter_card_comm R).symm
    have hs : (∑ j, ((Finset.univ.filter (fun i => R i j)).card : ℝ)) =
        ∑ i, ((graphRow R i).card : ℝ) := by
      simpa only [graphRow, Finset.card_eq_sum_ones, Finset.sum_filter,
        Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hswap
    rw [hs] at hh
    convert hh using 1 <;> ring
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ d * (Fintype.card I : ℝ) * (Fintype.card J : ℝ)) hsum 2
  have hcauchy := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset I))
    (f := fun i => ((graphRow R i).card : ℝ))
  simp only [Finset.card_univ] at hcauchy
  apply (mul_le_mul_iff_right₀ hN).mp
  calc
    (Fintype.card I : ℝ) * (d ^ 2 * (Fintype.card I : ℝ) * (Fintype.card J : ℝ) ^ 2) =
        (d * (Fintype.card I : ℝ) * (Fintype.card J : ℝ)) ^ 2 := by ring
    _ ≤ _ := hsq.trans hcauchy

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.graph_large_row_few_bad_pairs, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GraphRowSelection.lean:16-69, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

/-- Dependent random choice in a deterministic averaging form: some large
row has very few pairs with small common-neighbor count. -/
theorem graph_large_row_few_bad_pairs {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (R : I → J → Prop) {d : ℝ} (hd : 0 < d)
    (hcol : ∀ j, d * (Fintype.card I : ℝ) ≤ ((Finset.univ.filter (fun i => R i j)).card : ℝ)) :
    ∃ i : I, (d / 2) * (Fintype.card J : ℝ) ≤ ((graphRow R i).card : ℝ) ∧
      ((graphBadPairs R (fun j k => graphCodegree R j k <
        (d ^ 4 / 256) * (Fintype.card I : ℝ)) i).card : ℝ) ≤
          (d ^ 2 / 128) * ((graphRow R i).card : ℝ) ^ 2 := by
  classical
  let N : ℝ := Fintype.card I
  let M : ℝ := Fintype.card J
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have hM : 0 < M := by dsimp [M]; exact_mod_cast Fintype.card_pos
  let Bad (j k : J) := graphCodegree R j k < (d ^ 4 / 256) * N
  let b (i : I) : ℝ := (graphBadPairs R Bad i).card
  let D (i : I) : ℝ := (graphRow R i).card
  let coeff := 128 / d ^ 2
  let score (i : I) : ℝ := D i ^ 2 - coeff * b i
  have hc : 0 < coeff := by dsimp [coeff]; positivity
  have hb (i : I) : 0 ≤ b i := Nat.cast_nonneg _
  have hD (i : I) : 0 ≤ D i := Nat.cast_nonneg _
  have hbad : (∑ i, b i) ≤ M ^ 2 * ((d ^ 4 / 256) * N) :=
    graph_bad_pairs_total R Bad (by positivity) (fun j k h => h.le)
  have hsecond : d ^ 2 * N * M ^ 2 ≤ ∑ i, D i ^ 2 := graph_row_second_moment R hd.le hcol
  have hcoef : coeff * (M ^ 2 * ((d ^ 4 / 256) * N)) = (d ^ 2 / 2) * N * M ^ 2 := by
    dsimp [coeff]
    field_simp
    ring
  have hsum : (d ^ 2 / 2) * N * M ^ 2 ≤ ∑ i, score i := by
    have hh := mul_le_mul_of_nonneg_left hbad hc.le
    rw [hcoef] at hh
    simp only [score, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  obtain ⟨i, hi, hmax⟩ := Finset.univ.exists_max_image score Finset.univ_nonempty
  have hsumUpper : (∑ j, score j) ≤ N * score i := by
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun j hj => hmax j hj)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hh
  have hscore : (d ^ 2 / 2) * M ^ 2 ≤ score i := by
    apply (mul_le_mul_iff_right₀ hN).mp
    have hh := hsum.trans hsumUpper
    convert hh using 1 <;> ring
  have hnonneg : 0 ≤ score i := (by positivity : 0 ≤ (d ^ 2 / 2) * M ^ 2).trans hscore
  have hterm : coeff * b i ≤ D i ^ 2 := by dsimp [score] at hnonneg; linarith
  have hlarge : (d / 2) * M ≤ D i := by
    have hh : 0 ≤ coeff * b i := mul_nonneg hc.le (hb i)
    dsimp [score] at hscore
    nlinarith [hD i]
  have hsmall : b i ≤ (d ^ 2 / 128) * D i ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left hterm (sq_nonneg d)
    have hid : d ^ 2 * (coeff * b i) = 128 * b i := by dsimp [coeff]; field_simp
    rw [hid] at hh
    nlinarith
  exact ⟨i, hlarge, hsmall⟩

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.graph_three_paths_sum, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GraphPathCounting.lean:28-42, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

/-- Paths of length three are counted by their middle right vertex. -/
theorem graph_three_paths_sum {I J : Type*} [Fintype I] [Fintype J]
    (R : I → J → Prop) (x : I) (b : J) :
    ((graphThreePaths R x b).card : ℝ) = ∑ j ∈ graphRow R x, graphCodegree R b j := by
  simp only [graphThreePaths, graphRow, graphCodegree, Finset.card_eq_sum_ones,
    Finset.sum_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hx : R x j
  · simp only [hx, true_and, ite_true]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [and_comm]
  · simp [hx]

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.graph_three_paths_lower, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GraphPathCounting.lean:44-58, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

/-- A set of middle vertices with large codegrees gives many length-three paths. -/
theorem graph_three_paths_lower {I J : Type*} [Fintype I] [Fintype J]
    (R : I → J → Prop) (x : I) (b : J) (T : Finset J) {τ : ℝ}
    (hrow : ∀ j ∈ T, R x j) (hcommon : ∀ j ∈ T, τ ≤ graphCodegree R b j) :
    τ * (T.card : ℝ) ≤ ((graphThreePaths R x b).card : ℝ) := by
  rw [graph_three_paths_sum]
  calc
    τ * (T.card : ℝ) = ∑ _j ∈ T, τ := by simp; ring
    _ ≤ ∑ j ∈ T, graphCodegree R b j := Finset.sum_le_sum (fun j hj => hcommon j hj)
    _ ≤ ∑ j ∈ graphRow R x, graphCodegree R b j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrow j hj⟩
      · intro j hj hjT
        exact Nat.cast_nonneg _

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.finite_large_values_mass, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/FiniteValueSelection.lean:39-49, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

/-- Markov's bound in a form with no divisions. -/
theorem finite_large_values_mass {X : Type*} (S : Finset X) (f : X → ℝ) (t : ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x) :
    t * ((S.filter (fun x => t ≤ f x)).card : ℝ) ≤ ∑ x ∈ S, f x := by
  classical
  let T := S.filter (fun x => t ≤ f x)
  calc
    t * (T.card : ℝ) = ∑ _x ∈ T, t := by simp; ring
    _ ≤ ∑ x ∈ T, f x := Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2)
    _ ≤ ∑ x ∈ S, f x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun x hx _ => hf x hx)

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.prune_bad_neighbors, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GraphGoodNeighbors.lean:15-52, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

/-- If few ordered pairs are bad, a large subset has uniformly few bad
neighbors in the original set. -/
theorem prune_bad_neighbors {J : Type*} (U : Finset J) (Bad : J → J → Prop) {d : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hU : U.Nonempty)
    (hbad : (∑ j ∈ U, ((U.filter (Bad j)).card : ℝ)) ≤
      (d ^ 2 / 128) * (U.card : ℝ) ^ 2) :
    ∃ V : Finset J, V ⊆ U ∧ V.Nonempty ∧ (U.card : ℝ) ≤ 2 * (V.card : ℝ) ∧
      ∀ j ∈ V, ((U.filter (Bad j)).card : ℝ) ≤ (d / 16) * (U.card : ℝ) := by
  classical
  let N : ℝ := U.card
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Finset.card_pos.mpr hU
  let f (j : J) : ℝ := (U.filter (Bad j)).card
  let t := (d / 16) * N
  let L := U.filter (fun j => t ≤ f j)
  let V := U.filter (fun j => f j ≤ t)
  have ht : 0 < t := by dsimp [t]; positivity
  have hlarge : t * (L.card : ℝ) ≤ (d ^ 2 / 128) * N ^ 2 :=
    (finite_large_values_mass U f t (fun j _ => Nat.cast_nonneg _)).trans hbad
  have hL : (L.card : ℝ) ≤ (d / 8) * N := by
    apply (mul_le_mul_iff_right₀ ht).mp
    calc
      t * (L.card : ℝ) ≤ (d ^ 2 / 128) * N ^ 2 := hlarge
      _ = t * ((d / 8) * N) := by dsimp [t]; ring
  have hL' : (L.card : ℝ) ≤ N / 8 := hL.trans (by nlinarith)
  have hsub : U ⊆ V ∪ L := by
    intro j hj
    by_cases hv : f j ≤ t
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, hv⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, (lt_of_not_ge hv).le⟩)
  have hcard : N ≤ (V.card : ℝ) + (L.card : ℝ) := by
    dsimp only [N]
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hVcard : N ≤ 2 * (V.card : ℝ) := by linarith
  have hV : V.Nonempty := by
    apply Finset.card_pos.mp
    have hh : (0 : ℝ) < V.card := by linarith
    exact_mod_cast hh
  exact ⟨V, Finset.filter_subset _ _, hV, hVcard, fun j hj => (Finset.mem_filter.mp hj).2⟩

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.sum_finite_relation_card, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GraphPathCounting.lean:15-22, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

/-- Finite incidence counts can be summed from either side. -/
theorem sum_finite_relation_card {I J : Type*} (S : Finset I) (T : Finset J)
    (R : I → J → Prop) :
    (∑ i ∈ S, ((T.filter (R i)).card : ℝ)) =
      ∑ j ∈ T, ((S.filter (fun i => R i j)).card : ℝ) := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact Finset.sum_comm

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.graph_rectification_high_degree, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GraphRectificationHighDegree.lean:17-96, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

/-- A bipartite graph with uniformly large right degrees contains large
left and right sets with many length-three paths between every pair. -/
theorem graph_rectification_high_degree {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (R : I → J → Prop) {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hcol : ∀ j, d * (Fintype.card I : ℝ) ≤ ((Finset.univ.filter (fun i => R i j)).card : ℝ)) :
    ∃ (X : Finset I) (Y : Finset J), X.Nonempty ∧ Y.Nonempty ∧
      (d / 2) * (Fintype.card I : ℝ) ≤ (X.card : ℝ) ∧
      (d / 4) * (Fintype.card J : ℝ) ≤ (Y.card : ℝ) ∧
      ∀ x ∈ X, ∀ b ∈ Y,
        (d ^ 6 / 4096) * (Fintype.card I : ℝ) * (Fintype.card J : ℝ) ≤
          ((graphThreePaths R x b).card : ℝ) := by
  classical
  let N : ℝ := Fintype.card I
  let M : ℝ := Fintype.card J
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have hM : 0 < M := by dsimp [M]; exact_mod_cast Fintype.card_pos
  let Bad (j k : J) := graphCodegree R j k < (d ^ 4 / 256) * N
  obtain ⟨i₀, hUsize, hbad⟩ := graph_large_row_few_bad_pairs R hd hcol
  let U := graphRow R i₀
  have hU : U.Nonempty := by
    apply Finset.card_pos.mp
    have hh : (0 : ℝ) < U.card := (mul_pos (by positivity : 0 < d / 2) hM).trans_le hUsize
    exact_mod_cast hh
  have hbad' : (∑ j ∈ U, ((U.filter (Bad j)).card : ℝ)) ≤
      (d ^ 2 / 128) * (U.card : ℝ) ^ 2 := by
    change ((graphBadPairs R Bad i₀).card : ℝ) ≤ _ at hbad
    rw [graph_bad_pairs_row] at hbad
    exact hbad
  obtain ⟨Y, hYU, hY, hU2Y, hYbad⟩ := prune_bad_neighbors U Bad hd hd1 hU hbad'
  have hYp : (0 : ℝ) < Y.card := by exact_mod_cast Finset.card_pos.mpr hY
  have hYsize : (d / 4) * M ≤ (Y.card : ℝ) := by nlinarith
  let f (x : I) : ℝ := (Y.filter (R x)).card
  have hf (x : I) : 0 ≤ f x ∧ f x ≤ (Y.card : ℝ) := by
    constructor
    · exact Nat.cast_nonneg _
    · dsimp [f]
      exact_mod_cast Finset.card_filter_le Y (R x)
  have hysum : d * (Y.card : ℝ) * ((Finset.univ : Finset I).card : ℝ) ≤
      ∑ x : I, f x := by
    have hh := Finset.sum_le_sum (s := Y) (fun j _ => hcol j)
    simp only [Finset.sum_const, nsmul_eq_mul] at hh
    have hswap := sum_finite_relation_card (Finset.univ : Finset I) Y R
    rw [← hswap] at hh
    simp only [Finset.card_univ]
    convert hh using 1 <;> first | rfl | ring
  obtain ⟨X, hXuniv, hXsize, hXrow⟩ := finite_many_large_values (Finset.univ : Finset I) f hYp hd.le
    (fun x _ => hf x) hysum
  simp only [Finset.card_univ] at hXsize
  have hX : X.Nonempty := by
    apply Finset.card_pos.mp
    have hh : (0 : ℝ) < X.card := (mul_pos (by positivity : 0 < d / 2) hN).trans_le hXsize
    exact_mod_cast hh
  refine ⟨X, Y, hX, hY, hXsize, hYsize, ?_⟩
  intro x hx b hb
  let G := Y.filter (fun j => R x j ∧ ¬Bad b j)
  have hGsub : G ⊆ Y := Finset.filter_subset _ _
  have hGgood (j : J) (hj : j ∈ G) : R x j ∧ ¬Bad b j := (Finset.mem_filter.mp hj).2
  have hsub : Y.filter (R x) ⊆ G ∪ U.filter (Bad b) := by
    intro j hj
    have hjY := (Finset.mem_filter.mp hj).1
    have hjR := (Finset.mem_filter.mp hj).2
    by_cases hbad : Bad b j
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hYU hjY, hbad⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjY, hjR, hbad⟩)
  have hcard : f x ≤ (G.card : ℝ) + ((U.filter (Bad b)).card : ℝ) := by
    dsimp only [f]
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hGlow : (d / 8) * (U.card : ℝ) ≤ (G.card : ℝ) := by
    have hrow := hXrow x hx
    have hbadb := hYbad b hb
    have hscaled := mul_le_mul_of_nonneg_left hU2Y hd.le
    nlinarith
  have hcommon (j : J) (hj : j ∈ G) : (d ^ 4 / 256) * N ≤ graphCodegree R b j :=
    le_of_not_gt (hGgood j hj).2
  have hpaths := graph_three_paths_lower R x b G (fun j hj => (hGgood j hj).1) hcommon
  calc
    (d ^ 6 / 4096) * N * M = ((d ^ 4 / 256) * N) * ((d / 8) * ((d / 2) * M)) := by ring
    _ ≤ ((d ^ 4 / 256) * N) * ((d / 8) * (U.card : ℝ)) := by gcongr
    _ ≤ ((d ^ 4 / 256) * N) * (G.card : ℝ) := by gcongr
    _ ≤ _ := hpaths

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.graph_three_paths_restrict, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GraphRectification.lean:15-31, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

/-- Restricting the right vertices cannot increase the number of paths. -/
theorem graph_three_paths_restrict {I J : Type*} [Fintype I] [Fintype J]
    (R : I → J → Prop) (T : Finset J) (x : I) (b : T) :
    ((graphThreePaths (fun i (j : T) => R i j) x b).card : ℝ) ≤
      ((graphThreePaths R x (b : J)).card : ℝ) := by
  classical
  let φ (p : I × T) : I × J := (p.1, p.2)
  have hmap : ∀ p ∈ graphThreePaths (fun i (j : T) => R i j) x b,
      φ p ∈ graphThreePaths R x (b : J) := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
  have hinj : Set.InjOn φ (↑(graphThreePaths (fun i (j : T) => R i j) x b) : Set (I × T)) := by
    intro p hp q hq hpq
    apply Prod.ext
    · exact congrArg (fun p : I × J => p.1) hpq
    · exact Subtype.ext (congrArg (fun p : I × J => p.2) hpq)
  exact_mod_cast Finset.card_le_card_of_injOn φ hmap hinj

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.graph_rectification, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GraphRectification.lean:33-91, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

/-- A dense finite bipartite graph has large vertex subsets between which
every pair is joined by polynomially many paths of length three. -/
theorem graph_rectification {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (R : I → J → Prop) {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hdensity : d * (Fintype.card I : ℝ) * (Fintype.card J : ℝ) ≤
      ((Finset.univ.filter (fun p : I × J => R p.1 p.2)).card : ℝ)) :
    ∃ (X : Finset I) (Y : Finset J), X.Nonempty ∧ Y.Nonempty ∧
      (d / 4) * (Fintype.card I : ℝ) ≤ (X.card : ℝ) ∧
      (d ^ 2 / 16) * (Fintype.card J : ℝ) ≤ (Y.card : ℝ) ∧
      ∀ x ∈ X, ∀ b ∈ Y,
        (d ^ 7 / 524288) * (Fintype.card I : ℝ) * (Fintype.card J : ℝ) ≤
          ((graphThreePaths R x b).card : ℝ) := by
  classical
  have hN : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hM : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  let f (j : J) : ℝ := (Finset.univ.filter (fun i => R i j)).card
  have hf (j : J) : 0 ≤ f j ∧ f j ≤ (Fintype.card I : ℝ) := by
    constructor
    · exact Nat.cast_nonneg _
    · dsimp [f]
      exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset I) _).trans_eq Finset.card_univ
  have hsum : d * (Fintype.card I : ℝ) * ((Finset.univ : Finset J).card : ℝ) ≤ ∑ j : J, f j := by
    have hs := sum_relation_degree R
    simp only [Finset.card_univ]
    dsimp [f]
    rw [hs]
    exact hdensity
  obtain ⟨T, hTuniv, hTsize, hTcol⟩ := finite_many_large_values (Finset.univ : Finset J) f hN hd.le
    (fun j _ => hf j) hsum
  simp only [Finset.card_univ] at hTsize
  have hT : T.Nonempty := by
    apply Finset.card_pos.mp
    have hh : (0 : ℝ) < T.card := (mul_pos (by positivity : 0 < d / 2) hM).trans_le hTsize
    exact_mod_cast hh
  letI : Nonempty T := ⟨⟨hT.choose, hT.choose_spec⟩⟩
  let R' (i : I) (j : T) : Prop := R i (j : J)
  have hcols (j : T) : (d / 2) * (Fintype.card I : ℝ) ≤
      ((Finset.univ.filter (fun i => R' i j)).card : ℝ) := hTcol j j.2
  obtain ⟨X, Y₀, hX, hY₀, hXsize, hY₀size, hpaths⟩ :=
    graph_rectification_high_degree R' (by positivity : 0 < d / 2) (by linarith) hcols
  let Y := Y₀.image (fun j : T => (j : J))
  have hYcard : Y.card = Y₀.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hY : Y.Nonempty := hY₀.image _
  simp only [Fintype.card_coe] at hY₀size hpaths
  refine ⟨X, Y, hX, hY, ?_, ?_, ?_⟩
  · convert hXsize using 1 <;> ring
  · rw [hYcard]
    calc
      (d ^ 2 / 16) * (Fintype.card J : ℝ) = ((d / 2) / 4) * ((d / 2) * (Fintype.card J : ℝ)) := by ring
      _ ≤ ((d / 2) / 4) * (T.card : ℝ) := by gcongr
      _ ≤ _ := hY₀size
  · intro x hx b hb
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb
    have hp := (hpaths x hx b₀ hb₀).trans (graph_three_paths_restrict R T x b₀)
    apply le_trans _ hp
    calc
      (d ^ 7 / 524288) * (Fintype.card I : ℝ) * (Fintype.card J : ℝ) =
          ((d / 2) ^ 6 / 4096) * (Fintype.card I : ℝ) * ((d / 2) * (Fintype.card J : ℝ)) := by ring
      _ ≤ _ := by gcongr

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.Covers.prod, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/Basic.lean:34-43, lib da2150fe199f.
namespace Submission.Obl.br3_bourgain_subset_projection.Counting
attribute [local instance] Classical.propDecidable
open Set Metric
open scoped NNReal ENNReal
section Cover
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
variable {r s N M : ℝ} {S T : Set X} {U : Set Y}

theorem Covers.prod {m n : ℕ} {c : Fin m → X} {d : Fin n → Y}
    (hS : Covers r S c) (hU : Covers r U d) :
    Covers r (S ×ˢ U)
      (fun i : Fin (m * n) =>
        (c (finProdFinEquiv.symm i).1, d (finProdFinEquiv.symm i).2)) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hS hx)
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hU hy)
  refine Set.mem_iUnion.mpr ⟨finProdFinEquiv (i, j), ?_⟩
  simpa [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] using And.intro hi hj

end Cover
end Submission.Obl.br3_bourgain_subset_projection.Counting

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.exists_separated_cover, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/Basic.lean:76-122, lib da2150fe199f.
namespace Submission.Obl.br3_bourgain_subset_projection.Counting
attribute [local instance] Classical.propDecidable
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
end Submission.Obl.br3_bourgain_subset_projection.Counting

