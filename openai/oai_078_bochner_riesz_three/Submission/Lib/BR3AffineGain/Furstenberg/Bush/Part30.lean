-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part30.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part29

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
--   Submission.Obl.wz_nonconcentrated_dot_products.common_neighbor_identity, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/CommonNeighbors.lean:9-23, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nonconcentrated_dot_products
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The total number of common neighbors is the second moment of degrees. -/
theorem common_neighbor_identity {I J : Type*} [Fintype I] [Fintype J]
    (R : I → J → Prop) :
    (∑ j : J, ((Finset.univ.filter (fun i : I => R i j)).card : ℝ) ^ 2) =
      ∑ i : I, ∑ i' : I, ((Finset.univ.filter (fun j : J => R i j ∧ R i' j)).card : ℝ) := by
  classical
  have hind (i i' : I) (j : J) :
      (if R i j then (1 : ℝ) else 0) * (if R i' j then (1 : ℝ) else 0) =
      if R i j ∧ R i' j then 1 else 0 := by split_ifs <;> simp_all
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero, pow_two, Finset.sum_mul_sum, hind]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.dense_relation_common_neighbors, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/CommonNeighbors.lean:34-52, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nonconcentrated_dot_products
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A graph of density `d` has at least a `d^2` fraction of triples with
two edges sharing their right endpoint. -/
theorem dense_relation_common_neighbors {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty J] (R : I → J → Prop) {d : ℝ} (hd : 0 ≤ d)
    (hdensity : d * (Fintype.card I : ℝ) * (Fintype.card J : ℝ) ≤
      ((Finset.univ.filter (fun p : I × J => R p.1 p.2)).card : ℝ)) :
    d ^ 2 * (Fintype.card I : ℝ) ^ 2 * (Fintype.card J : ℝ) ≤
      ∑ i : I, ∑ i' : I, ((Finset.univ.filter (fun j : J => R i j ∧ R i' j)).card : ℝ) := by
  have hJpos : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have hcauchy := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset J))
    (f := fun j => ((Finset.univ.filter (fun i : I => R i j)).card : ℝ))
  rw [sum_relation_degree R, common_neighbor_identity R] at hcauchy
  have hsquare := pow_le_pow_left₀ (by positivity : 0 ≤ d *
    (Fintype.card I : ℝ) * (Fintype.card J : ℝ)) hdensity 2
  apply (mul_le_mul_iff_right₀ hJpos).mp
  calc (Fintype.card J : ℝ) * (d ^ 2 * (Fintype.card I : ℝ) ^ 2 * (Fintype.card J : ℝ)) =
        (d * (Fintype.card I : ℝ) * (Fintype.card J : ℝ)) ^ 2 := by ring
    _ ≤ ((Finset.univ.filter (fun p : I × J => R p.1 p.2)).card : ℝ) ^ 2 := hsquare
    _ ≤ _ := by simpa only [Finset.card_univ] using hcauchy

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Multiscale.dense_relation_avoiding_pair, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Multiscale/EndpointSelection.lean:51-97, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A dense relation has a large common neighborhood at a pair outside any
prescribed sparse relation. No symmetry of the excluded relation is needed. -/
theorem dense_relation_avoiding_pair {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (R : I → J → Prop) (Bad : I → I → Prop) {d : ℝ} (hd : 0 < d)
    (hdensity : d * (Fintype.card I : ℝ) * Fintype.card J ≤
      ((Finset.univ.filter (fun p : I × J => R p.1 p.2)).card : ℝ))
    (hbad : ∀ i, ((Finset.univ.filter (Bad i)).card : ℝ) ≤
      d ^ 2 / 4 * Fintype.card I) :
    ∃ i i', ¬ Bad i i' ∧ d ^ 2 / 2 * (Fintype.card J : ℝ) ≤
      ((Finset.univ.filter (fun j : J => R i j ∧ R i' j)).card : ℝ) := by
  classical
  let N : ℝ := Fintype.card I
  let M : ℝ := Fintype.card J
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have hM : 0 < M := by dsimp [M]; exact_mod_cast Fintype.card_pos
  let c (i i' : I) : ℝ := (Finset.univ.filter (fun j : J => R i j ∧ R i' j)).card
  have hc (i i' : I) : c i i' ≤ M := by
    dsimp [c, M]
    exact_mod_cast Finset.card_le_univ (Finset.univ.filter (fun j : J => R i j ∧ R i' j))
  have hlow := Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nonconcentrated_dot_products.dense_relation_common_neighbors
    R hd.le hdensity
  by_contra hn
  push Not at hn
  have hrow (i : I) : (∑ i', c i i') ≤ 3 * d ^ 2 / 4 * N * M := by
    have hp (i' : I) : c i i' ≤
        (if Bad i i' then M else 0) + d ^ 2 / 2 * M := by
      by_cases hb : Bad i i'
      · rw [ite_eq_left hb]
        exact (hc i i').trans (le_add_of_nonneg_right (by positivity))
      · rw [ite_eq_right hb, zero_add]
        exact (hn i i' hb).le
    calc
      (∑ i', c i i') ≤ ∑ i', ((if Bad i i' then M else 0) + d ^ 2 / 2 * M) :=
        Finset.sum_le_sum fun i' _ => hp i'
      _ = ((Finset.univ.filter (Bad i)).card : ℝ) * M + N * (d ^ 2 / 2 * M) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp [N]
      _ ≤ (d ^ 2 / 4 * N) * M + N * (d ^ 2 / 2 * M) :=
        add_le_add (mul_le_mul_of_nonneg_right (hbad i) hM.le) le_rfl
      _ = _ := by ring
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hu
  change d ^ 2 * N ^ 2 * M ≤ ∑ i, ∑ i', c i i' at hlow
  change (∑ i, ∑ i', c i i') ≤ N * (3 * d ^ 2 / 4 * N * M) at hu
  have hp : 0 < d ^ 2 * N ^ 2 * M := by positivity
  nlinarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Multiscale.dense_relation_high_right, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Multiscale/EndpointSelection.lean:9-49, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Removing right vertices with less than half the average degree preserves
half of the incidence density. -/
theorem dense_relation_high_right {I J : Type*} [Fintype I] [Fintype J]
    (R : I → J → Prop) {d : ℝ} (hd : 0 ≤ d)
    (hdensity : d * (Fintype.card I : ℝ) * Fintype.card J ≤
      ((Finset.univ.filter (fun p : I × J => R p.1 p.2)).card : ℝ)) :
    d / 2 * (Fintype.card I : ℝ) * Fintype.card J ≤
      ((Finset.univ.filter (fun p : I × J => R p.1 p.2 ∧
        d / 2 * (Fintype.card I : ℝ) ≤
          ((Finset.univ.filter (fun i : I => R i p.2)).card : ℝ))).card : ℝ) := by
  classical
  let n (j : J) : ℝ := (Finset.univ.filter (fun i : I => R i j)).card
  let R' (i : I) (j : J) := R i j ∧ d / 2 * (Fintype.card I : ℝ) ≤ n j
  have hn (j : J) : n j ≤
      ((Finset.univ.filter (fun i : I => R' i j)).card : ℝ) +
        d / 2 * (Fintype.card I : ℝ) := by
    by_cases hj : d / 2 * (Fintype.card I : ℝ) ≤ n j
    · simp only [R', hj, and_true]
      change n j ≤ n j + _
      have : 0 ≤ d / 2 * (Fintype.card I : ℝ) := by positivity
      linarith
    · simp only [R', hj, and_false, Finset.filter_false, Finset.card_empty,
        Nat.cast_zero, zero_add]
      exact (lt_of_not_ge hj).le
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hn j)
  rw [Finset.sum_add_distrib] at hs
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hsum := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.sum_relation_degree R
  have hsum' := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.sum_relation_degree R'
  change (∑ j, n j) = _ at hsum
  rw [hsum] at hs
  dsimp [R', n] at hs
  have hsum_eq : (∑ x : J, ((Finset.univ.filter (fun i : I =>
      R i x ∧ d / 2 * (Fintype.card I : ℝ) ≤ n x)).card : ℝ)) =
      ((Finset.univ.filter (fun p : I × J => R' p.1 p.2)).card : ℝ) := by
    simpa only [R', n] using hsum'
  rw [hsum_eq] at hs
  change d / 2 * (Fintype.card I : ℝ) * Fintype.card J ≤
    ((Finset.univ.filter (fun p : I × J => R' p.1 p.2)).card : ℝ)
  dsimp [R', n]
  nlinarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Multiscale.dense_endpoint_family, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Multiscale/EndpointSelection.lean:99-194, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Two separated columns retain a dense common line family. A positive
fraction of the remaining columns meets a positive fraction of that family.
The exclusion relation permits deleting neighborhoods of both endpoints. -/
theorem dense_endpoint_family {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (R : I → J → Prop) (Bad : I → I → Prop) {d : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1)
    (hdensity : d * (Fintype.card I : ℝ) * Fintype.card J ≤
      ((Finset.univ.filter (fun p : I × J => R p.1 p.2)).card : ℝ))
    (hbad : ∀ i, ((Finset.univ.filter (Bad i)).card : ℝ) ≤
      d ^ 2 / 16 * Fintype.card I) :
    ∃ i₀ i₁, ∃ G : Finset J, ∃ S : Finset I,
      ¬ Bad i₀ i₁ ∧
      (∀ j ∈ G, R i₀ j ∧ R i₁ j) ∧
      d ^ 2 / 8 * (Fintype.card J : ℝ) ≤ G.card ∧
      d / 4 * (Fintype.card I : ℝ) ≤ S.card ∧
      (∀ i ∈ S, ¬ Bad i₀ i ∧ ¬ Bad i₁ i ∧
        d / 8 * (G.card : ℝ) ≤ ((G.filter (R i)).card : ℝ)) := by
  classical
  let N : ℝ := Fintype.card I
  let M : ℝ := Fintype.card J
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have hM : 0 < M := by dsimp [M]; exact_mod_cast Fintype.card_pos
  let R' (i : I) (j : J) := R i j ∧ d / 2 * N ≤
    ((Finset.univ.filter (fun i : I => R i j)).card : ℝ)
  have hdense' : d / 2 * N * M ≤
      ((Finset.univ.filter (fun p : I × J => R' p.1 p.2)).card : ℝ) :=
    dense_relation_high_right R hd.le hdensity
  have hbad' (i : I) : ((Finset.univ.filter (Bad i)).card : ℝ) ≤
      (d / 2) ^ 2 / 4 * N := by
    simpa only [show (d / 2) ^ 2 / 4 = d ^ 2 / 16 by ring, N] using hbad i
  obtain ⟨i₀, i₁, hi, hG⟩ := dense_relation_avoiding_pair R' Bad
    (by positivity : 0 < d / 2) (by simpa only [N, M, R'] using hdense') hbad'
  let G := Finset.univ.filter (fun j : J => R' i₀ j ∧ R' i₁ j)
  have hGc : d ^ 2 / 8 * M ≤ (G.card : ℝ) := by
    simpa only [show (d / 2) ^ 2 / 2 = d ^ 2 / 8 by ring, M, G, R', N] using hG
  have hGp : 0 < (G.card : ℝ) := lt_of_lt_of_le (by positivity) hGc
  let S := Finset.univ.filter (fun i : I => ¬ Bad i₀ i ∧ ¬ Bad i₁ i ∧
    d / 8 * (G.card : ℝ) ≤ ((G.filter (R i)).card : ℝ))
  have hdeg (j : J) (hj : j ∈ G) : d / 2 * N ≤
      ((Finset.univ.filter (fun i : I => R i j)).card : ℝ) :=
    (Finset.mem_filter.mp hj).2.1.2
  have hlower : d / 2 * N * (G.card : ℝ) ≤
      ∑ i : I, ((G.filter (R i)).card : ℝ) := by
    have hh := Finset.sum_le_sum (s := G) (fun j hj => hdeg j hj)
    have hid : (∑ j ∈ G, ((Finset.univ.filter (fun i : I => R i j)).card : ℝ)) =
        ∑ i : I, ((G.filter (R i)).card : ℝ) := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [Finset.sum_comm]
    rw [hid] at hh
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm (G.card : ℝ)] using hh
  have hupper (i : I) : ((G.filter (R i)).card : ℝ) ≤
      (if Bad i₀ i then (G.card : ℝ) else 0) +
      (if Bad i₁ i then (G.card : ℝ) else 0) +
      (if i ∈ S then (G.card : ℝ) else 0) + d / 8 * (G.card : ℝ) := by
    have hb : ((G.filter (R i)).card : ℝ) ≤ (G.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le G (R i)
    by_cases h₀ : Bad i₀ i
    · rw [ite_eq_left h₀]
      have h₁ : 0 ≤ (if Bad i₁ i then (G.card : ℝ) else 0) := by split_ifs <;> positivity
      have h₂ : 0 ≤ (if i ∈ S then (G.card : ℝ) else 0) := by split_ifs <;> positivity
      have h₃ : 0 ≤ d / 8 * (G.card : ℝ) := by positivity
      linarith
    by_cases h₁ : Bad i₁ i
    · rw [ite_eq_right h₀, ite_eq_left h₁]
      have h₂ : 0 ≤ (if i ∈ S then (G.card : ℝ) else 0) := by split_ifs <;> positivity
      have h₃ : 0 ≤ d / 8 * (G.card : ℝ) := by positivity
      linarith
    by_cases hiS : i ∈ S
    · rw [ite_eq_right h₀, ite_eq_right h₁, ite_eq_left hiS]
      have h₃ : 0 ≤ d / 8 * (G.card : ℝ) := by positivity
      linarith
    · rw [ite_eq_right h₀, ite_eq_right h₁, ite_eq_right hiS]
      have hh : ¬ d / 8 * (G.card : ℝ) ≤ ((G.filter (R i)).card : ℝ) := by
        intro hh
        exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀, h₁, hh⟩)
      simpa only [zero_add] using (lt_of_not_ge hh).le
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hupper i)
  simp only [Finset.sum_add_distrib] at hu
  simp only [← Finset.sum_filter, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Finset.filter_mem_eq_inter, Finset.univ_inter] at hu
  have hb₀ := mul_le_mul_of_nonneg_right (hbad i₀) hGp.le
  have hb₁ := mul_le_mul_of_nonneg_right (hbad i₁) hGp.le
  have hdd : d ^ 2 ≤ d := by nlinarith
  have hdd' := mul_le_mul_of_nonneg_right hdd (mul_nonneg hN.le hGp.le)
  have hSc : d / 4 * N ≤ (S.card : ℝ) := by
    apply (mul_le_mul_iff_right₀ hGp).mp
    change _ ≤ (G.card : ℝ) * (S.card : ℝ)
    dsimp [N] at hlower ⊢
    nlinarith
  refine ⟨i₀, i₁, G, S, hi, ?_, hGc, hSc, ?_⟩
  · intro j hj
    exact ⟨(Finset.mem_filter.mp hj).2.1.1, (Finset.mem_filter.mp hj).2.2.1⟩
  · intro i hiS
    exact (Finset.mem_filter.mp hiS).2

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Multiscale.dense_endpoint_finset, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Multiscale/EndpointFinset.lean:21-103, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem dense_endpoint_finset {α β : Type*} (I : Finset α) (J : Finset β)
    (hI : I.Nonempty) (hJ : J.Nonempty) (R : α → β → Prop) (Bad : α → α → Prop) {d : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1)
    (hdensity : d * (I.card : ℝ) * J.card ≤ (((I ×ˢ J).filter (fun p => R p.1 p.2)).card : ℝ))
    (hbad : ∀ i ∈ I, ((I.filter (Bad i)).card : ℝ) ≤ d ^ 2 / 16 * I.card) :
    ∃ i₀ ∈ I, ∃ i₁ ∈ I, ∃ G : Finset β, G ⊆ J ∧ ∃ S : Finset α, S ⊆ I ∧
      ¬ Bad i₀ i₁ ∧ (∀ j ∈ G, R i₀ j ∧ R i₁ j) ∧
      d ^ 2 / 8 * (J.card : ℝ) ≤ G.card ∧ d / 4 * (I.card : ℝ) ≤ S.card ∧
      (∀ i ∈ S, ¬ Bad i₀ i ∧ ¬ Bad i₁ i ∧ d / 8 * (G.card : ℝ) ≤ ((G.filter (R i)).card : ℝ)) := by
  classical
  have : Nonempty I := ⟨⟨hI.choose, hI.choose_spec⟩⟩
  have : Nonempty J := ⟨⟨hJ.choose, hJ.choose_spec⟩⟩
  set R' : I → J → Prop := fun i j => R i.1 j.1 with hR'
  set Bad' : I → I → Prop := fun i i' => Bad i.1 i'.1 with hBad'
  have hcardI : (Fintype.card I : ℝ) = I.card := by simp
  have hcardJ : (Fintype.card J : ℝ) = J.card := by simp
  have hdens' : d * (Fintype.card I : ℝ) * Fintype.card J ≤
      ((Finset.univ.filter (fun p : I × J => R' p.1 p.2)).card : ℝ) := by
    rw [hcardI, hcardJ]
    refine hdensity.trans (le_of_eq ?_)
    norm_cast
    apply Finset.card_bij (fun (p : α × β) hp =>
      (⟨⟨p.1, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩,
        ⟨p.2, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2⟩⟩ : I × J))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hR']
      exact (Finset.mem_filter.mp hp).2
    · intro p hp p' hp' h
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
      exact Prod.ext h.1 h.2
    · intro q hq
      refine ⟨(q.1.1, q.2.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hR'] at hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨q.1.2, q.2.2⟩, hq⟩
  have hbad' : ∀ i : I, ((Finset.univ.filter (Bad' i)).card : ℝ) ≤
      d ^ 2 / 16 * Fintype.card I := by
    intro i
    rw [hcardI]
    refine le_trans (le_of_eq ?_) (hbad i.1 i.2)
    norm_cast
    apply Finset.card_bij (fun (i' : I) _ => i'.1)
    · intro i' hi'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hBad'] at hi'
      exact Finset.mem_filter.mpr ⟨i'.2, hi'⟩
    · intro a _ b _ h
      exact Subtype.ext h
    · intro x hx
      have hx' := Finset.mem_filter.mp hx
      refine ⟨⟨x, hx'.1⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hBad']
      exact hx'.2
  obtain ⟨i₀, i₁, G, S, hnb, hGR, hGcard, hScard, hS⟩ :=
    dense_endpoint_family R' Bad' hd hd1 hdens' hbad'
  refine ⟨i₀.1, i₀.2, i₁.1, i₁.2, G.map ⟨Subtype.val, Subtype.val_injective⟩, ?_,
    S.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, hnb, ?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨j', _, rfl⟩ := Finset.mem_map.mp hj
    exact j'.2
  · intro i hi
    obtain ⟨i', _, rfl⟩ := Finset.mem_map.mp hi
    exact i'.2
  · intro j hj
    obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hj
    exact hGR j' hj'
  · rw [Finset.card_map, ← hcardJ]; exact hGcard
  · rw [Finset.card_map, ← hcardI]; exact hScard
  · intro i hi
    obtain ⟨i', hi', rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨h1, h2, h3⟩ := hS i' hi'
    refine ⟨h1, h2, ?_⟩
    rw [Finset.card_map]
    refine h3.trans (le_of_eq ?_)
    norm_cast
    apply Finset.card_bij (fun (j : J) _ => j.1)
    · intro j hj
      have hj' := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_map_of_mem _ hj'.1, hj'.2⟩
    · intro a _ b _ h
      exact Subtype.ext h
    · intro x hx
      have hx' := Finset.mem_filter.mp hx
      obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hx'.1
      exact ⟨j', Finset.mem_filter.mpr ⟨hj', hx'.2⟩, rfl⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.tube_model_of_dense_columns_thin, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/BridgeThin.lean:162-461, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **The thinned bridge.**  Lines need only be `σ`-separated (sup metric on parameters). -/
theorem tube_model_of_dense_columns_thin {δ σ q d F K₀ b β : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hq : 0 < q) (hq1 : q ≤ 1) (hd : 0 < d) (hd1 : d ≤ 1)
    (hK₀ : 1 ≤ K₀) (hb : 0 < b) (hβ : 0 ≤ β)
    (L : Finset (ℝ × ℝ)) (I : Finset ℝ) (Yc : ℝ → Finset ℝ)
    (hLne : L.Nonempty) (hIne : I.Nonempty) (hIb : ∀ x ∈ I, |x| ≤ 4)
    (hLb : ∀ l ∈ L, ∀ x ∈ I, |lineHeight l x| ≤ 7 / 2)
    (hLsep : ∀ l ∈ L, ∀ l' ∈ L, l ≠ l' → σ ≤ dist l l')
    (hYc : ∀ x ∈ I, ((Yc x).card : ℝ) ≤ F)
    (hdens : d * (I.card : ℝ) * L.card ≤
      (((I ×ˢ L).filter (fun p => Meets Yc δ p.1 p.2)).card : ℝ))
    (hspread : ∀ x ∈ I, ((I.filter (fun x' => |x - x'| < q)).card : ℝ) ≤ d ^ 2 / 16 * I.card)
    (hIfr : ∀ z ρ : ℝ, δ ≤ ρ → ((I.filter (fun x => |x - z| ≤ ρ)).card : ℝ) ≤ K₀ * ρ ^ β * I.card)
    (hLfr : ∀ c a ρ : ℝ, δ ≤ ρ →
      ((L.filter (fun l => |l.1 - c| ≤ ρ ∧ |l.2 - a| ≤ ρ)).card : ℝ) ≤ K₀ * ρ ^ (1 + b) * L.card)
    (hquad : F ^ 2 ≤ K₀ * L.card) :
    ∃ (W : Finset (ℝ × ℝ)) (Y0 Y1 X : Finset ℝ) (Wx : ℝ → Finset (ℝ × ℝ)) (Yx : ℝ → Finset ℝ),
      W.Nonempty ∧ (∀ w ∈ W, |w.1| ≤ 7 / 2 ∧ |w.2| ≤ 7 / 2) ∧
      (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → δ ≤ dist w w') ∧
      (Y0.card : ℝ) ≤ F ∧ (Y1.card : ℝ) ≤ F ∧
      (∀ w ∈ W, ∃ y ∈ Y0, |w.1 - y| ≤ δ) ∧ (∀ w ∈ W, ∃ y ∈ Y1, |w.2 - y| ≤ δ) ∧
      (∀ x y ρ : ℝ, δ ≤ ρ →
        ((W.filter (fun w => |w.1 - x| ≤ ρ ∧ |w.2 - y| ≤ ρ)).card : ℝ) ≤
          tubeKD K₀ q b β d (⌈(18 * δ / (q * σ) + 2) ^ 2⌉₊ : ℝ) * ρ ^ (1 + b) * W.card) ∧
      F ^ 2 ≤ tubeKD K₀ q b β d (⌈(18 * δ / (q * σ) + 2) ^ 2⌉₊ : ℝ) * W.card ∧
      X.Nonempty ∧ (∀ τ ∈ X, |τ| ≤ 8 / q) ∧
      (∀ x ρ : ℝ, δ ≤ ρ →
        ((X.filter (fun τ => dist τ x ≤ ρ)).card : ℝ) ≤
          tubeKD K₀ q b β d (⌈(18 * δ / (q * σ) + 2) ^ 2⌉₊ : ℝ) * ρ ^ β * X.card) ∧
      (∀ τ ∈ X, Wx τ ⊆ W) ∧
      (∀ τ ∈ X, (W.card : ℝ) ≤
        tubeKD K₀ q b β d (⌈(18 * δ / (q * σ) + 2) ^ 2⌉₊ : ℝ) * (Wx τ).card) ∧
      (∀ τ ∈ X, ((Yx τ).card : ℝ) ≤ F) ∧
      (∀ τ ∈ X, ∀ w ∈ Wx τ, ∃ y ∈ Yx τ, |hgt w τ - y| ≤ δ) := by
  classical
  set Dn : ℕ := ⌈(18 * δ / (q * σ) + 2) ^ 2⌉₊ with hDn
  set D : ℝ := (Dn : ℝ) with hD
  have hD1 : 1 ≤ D := by
    have h2 : (1 : ℝ) ≤ (18 * δ / (q * σ) + 2) ^ 2 := by
      have : (2 : ℝ) ≤ 18 * δ / (q * σ) + 2 := by
        have : 0 ≤ 18 * δ / (q * σ) := by positivity
        linarith
      nlinarith
    exact h2.trans (Nat.le_ceil _)
  have hDpos : 0 < D := by linarith
  obtain ⟨hK1, hK2, hK3, hK4, hK5⟩ := tubeKD_bounds (β := β) hK₀ hq hq1 hb hβ hd hd1 hD1
  set Kt := tubeKD K₀ q b β d D with hKt
  -- endpoint selection
  obtain ⟨x₀, hx₀, x₁, hx₁, G, hGL, S, hSI, hnb, hGR, hGcard, hScard, hS⟩ :=
    dense_endpoint_finset I L hIne hLne (fun x l => Meets Yc δ x l) (fun x x' => |x - x'| < q)
      hd hd1 hdens (fun x hx => hspread x hx)
  push Not at hnb
  have hgap : q ≤ |x₁ - x₀| := by rw [abs_sub_comm]; exact hnb
  have hne : x₀ ≠ x₁ := by
    intro h; rw [h, sub_self, abs_zero] at hgap; linarith
  have hx₀b : |x₀| ≤ 4 := hIb x₀ hx₀
  have hne' : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hxx : ∀ x, x₀ + anchorParam x₀ x₁ x * (x₁ - x₀) = x := by
    intro x; simp only [anchorParam]; field_simp; ring
  -- greedy thinning of the codes
  set R : ℝ × ℝ → ℝ × ℝ → Prop :=
    fun l l' => dist (anchorCode x₀ x₁ l) (anchorCode x₀ x₁ l') < δ with hR
  set w : ℝ × ℝ → ℝ := fun l => ((S.filter (fun x => Meets Yc δ x l)).card : ℝ) with hw
  have hdeg : ∀ l ∈ G, (G.filter (R l)).card ≤ Dn := by
    intro l _
    have h := code_degree_le hδ hσ hq hq1 hgap hx₀b L G hGL hLsep l
    have h2 : ((G.filter (R l)).card : ℝ) ≤ Dn := h.trans (Nat.le_ceil _)
    exact_mod_cast h2
  obtain ⟨G₂, hG₂G, hG₂ind, hG₂w⟩ := greedy_thin R (fun l => by simp [hR, hδ])
    (fun l l' h => by simpa [hR, dist_comm] using h) Dn w (fun _ => Nat.cast_nonneg _) G hdeg
  -- incidence counts
  have hGpos : (0 : ℝ) < G.card := by
    have hLpos : (0 : ℝ) < L.card := by exact_mod_cast hLne.card_pos
    have : 0 < d ^ 2 / 8 * (L.card : ℝ) := by positivity
    linarith
  have hIpos : (0 : ℝ) < I.card := by exact_mod_cast hIne.card_pos
  have hSpos : (0 : ℝ) < S.card := by
    have : 0 < d / 4 * (I.card : ℝ) := by positivity
    linarith
  have hsumG : d / 8 * (G.card : ℝ) * S.card ≤ ∑ l ∈ G, w l := by
    rw [hw, sum_meets_swap]
    calc d / 8 * (G.card : ℝ) * S.card = ∑ _x ∈ S, d / 8 * (G.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ x ∈ S, ((G.filter (fun l => Meets Yc δ x l)).card : ℝ) :=
          Finset.sum_le_sum (fun x hx => (hS x hx).2.2)
  have hsumG₂ : d / (8 * D) * (G.card : ℝ) * S.card ≤ ∑ l ∈ G₂, w l := by
    have h := hsumG.trans hG₂w
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 8)] at h
    nlinarith
  have hwS : ∀ l, w l ≤ S.card := fun l => by
    simp only [hw]; exact_mod_cast Finset.card_filter_le _ _
  have hG₂pos : (0 : ℝ) < G₂.card := by
    have h1 : 0 < d / (8 * D) * (G.card : ℝ) * S.card := by positivity
    have h2 : ∑ l ∈ G₂, w l ≤ G₂.card * S.card := by
      calc ∑ l ∈ G₂, w l ≤ ∑ _l ∈ G₂, (S.card : ℝ) := Finset.sum_le_sum (fun l _ => hwS l)
        _ = G₂.card * S.card := by rw [Finset.sum_const, nsmul_eq_mul]
    by_contra h0
    push Not at h0
    have : (G₂.card : ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg _)
    rw [this, zero_mul] at h2
    linarith
  have hG₂ne : G₂.Nonempty := Finset.card_pos.mp (by exact_mod_cast hG₂pos)
  have hG₂big : d / (8 * D) * (G.card : ℝ) ≤ G₂.card := by
    have h2 : ∑ l ∈ G₂, w l ≤ G₂.card * S.card := by
      calc ∑ l ∈ G₂, w l ≤ ∑ _l ∈ G₂, (S.card : ℝ) := Finset.sum_le_sum (fun l _ => hwS l)
        _ = G₂.card * S.card := by rw [Finset.sum_const, nsmul_eq_mul]
    have := hsumG₂.trans h2
    exact le_of_mul_le_mul_right this hSpos
  -- heavy columns for the thinned family
  have hsum2 : d / (8 * D) * (S.card : ℝ) * G₂.card ≤
      ∑ x ∈ S, ((G₂.filter (fun l => Meets Yc δ x l)).card : ℝ) := by
    rw [← sum_meets_swap]
    have hGG : d / (8 * D) * (S.card : ℝ) * G₂.card ≤ d / (8 * D) * (G.card : ℝ) * S.card := by
      have hc : 0 ≤ d / (8 * D) := by positivity
      have hGG' : (G₂.card : ℝ) ≤ G.card := by exact_mod_cast Finset.card_le_card hG₂G
      have hcS : 0 ≤ d / (8 * D) * (S.card : ℝ) := mul_nonneg hc (Nat.cast_nonneg _)
      calc d / (8 * D) * (S.card : ℝ) * G₂.card ≤ d / (8 * D) * (S.card : ℝ) * G.card :=
            mul_le_mul_of_nonneg_left hGG' hcS
        _ = d / (8 * D) * (G.card : ℝ) * S.card := by ring
    exact hGG.trans hsumG₂
  have hheavy := many_heavy S (fun x => ((G₂.filter (fun l => Meets Yc δ x l)).card : ℝ))
    (c := d / (8 * D)) hG₂pos (fun x _ => by exact_mod_cast Finset.card_filter_le _ _) hsum2
  set S₂ := S.filter (fun x => d / (8 * D) / 2 * (G₂.card : ℝ) ≤
    ((G₂.filter (fun l => Meets Yc δ x l)).card : ℝ)) with hS₂
  have hS₂pos : (0 : ℝ) < S₂.card := by
    have : 0 < d / (8 * D) / 2 * (S.card : ℝ) := by positivity
    linarith
  have hS₂ne : S₂.Nonempty := Finset.card_pos.mp (by exact_mod_cast hS₂pos)
  have hS₂I : S₂ ⊆ I := fun x hx => hSI (Finset.mem_filter.mp hx).1
  -- injectivity of the code on the thinned family
  have hinj : Set.InjOn (anchorCode x₀ x₁) (↑G₂ : Set (ℝ × ℝ)) := by
    intro l hl l' hl' heq
    by_contra hll'
    have := hG₂ind l hl l' hl' hll'
    apply this
    simp only [hR, heq, dist_self, hδ]
  set W := G₂.image (anchorCode x₀ x₁) with hWdef
  have hWcard : W.card = G₂.card := Finset.card_image_of_injOn hinj
  -- size comparisons
  have hLW : (L.card : ℝ) ≤ 64 * D / d ^ 3 * W.card := by
    rw [hWcard]
    have h1 : d ^ 2 / 8 * (L.card : ℝ) ≤ G.card := hGcard
    have h2 : d / (8 * D) * (G.card : ℝ) ≤ G₂.card := hG₂big
    have h3 : d / (8 * D) * (d ^ 2 / 8 * (L.card : ℝ)) ≤ G₂.card :=
      le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
    have e : d / (8 * D) * (d ^ 2 / 8 * (L.card : ℝ)) = d ^ 3 / (64 * D) * L.card := by
      field_simp; ring
    rw [e] at h3
    have h4 := le_div_mul_of_mul_le (by positivity : (0 : ℝ) < d ^ 3 / (64 * D)) h3
    have e2 : 1 / (d ^ 3 / (64 * D)) = 64 * D / d ^ 3 := by field_simp
    rwa [e2] at h4
  have hIX : (I.card : ℝ) ≤ 64 * D / d ^ 2 * S₂.card := by
    have h1 : d / 4 * (I.card : ℝ) ≤ S.card := hScard
    have h2 : d / (8 * D) / 2 * (S.card : ℝ) ≤ S₂.card := hheavy
    have h3 : d / (8 * D) / 2 * (d / 4 * (I.card : ℝ)) ≤ S₂.card :=
      le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
    have e : d / (8 * D) / 2 * (d / 4 * (I.card : ℝ)) = d ^ 2 / (64 * D) * I.card := by
      field_simp; ring
    rw [e] at h3
    have h4 := le_div_mul_of_mul_le (by positivity : (0 : ℝ) < d ^ 2 / (64 * D)) h3
    have e2 : 1 / (d ^ 2 / (64 * D)) = 64 * D / d ^ 2 := by field_simp
    rwa [e2] at h4
  refine ⟨W, Yc x₀, Yc x₁, S₂.image (anchorParam x₀ x₁),
    fun τ => (G₂.filter (fun l => Meets Yc δ (x₀ + τ * (x₁ - x₀)) l)).image (anchorCode x₀ x₁),
    fun τ => Yc (x₀ + τ * (x₁ - x₀)), hG₂ne.image _, ?_, ?_, hYc x₀ hx₀, hYc x₁ hx₁, ?_, ?_,
    ?_, ?_, hS₂ne.image _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w' hw'
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hw'
    exact ⟨hLb l (hGL (hG₂G hl)) x₀ hx₀, hLb l (hGL (hG₂G hl)) x₁ hx₁⟩
  · intro w₁ hw₁ w₂ hw₂ hww
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hw₁
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp hw₂
    have hll' : l ≠ l' := fun h => hww (by rw [h])
    have := hG₂ind l hl l' hl' hll'
    simp only [hR, not_lt] at this
    exact this
  · intro w' hw'
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hw'
    exact (hGR l (hG₂G hl)).1
  · intro w' hw'
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hw'
    exact (hGR l (hG₂G hl)).2
  · -- square counts
    intro x y ρ hρ
    set c₀ := (y - x) / (x₁ - x₀) with hc₀
    set a₀ := x - c₀ * x₀ with ha₀
    have hsub : W.filter (fun w' => |w'.1 - x| ≤ ρ ∧ |w'.2 - y| ≤ ρ) ⊆
        (L.filter (fun l => |l.1 - c₀| ≤ 9 * ρ / q ∧ |l.2 - a₀| ≤ 9 * ρ / q)).image
          (anchorCode x₀ x₁) := by
      intro w' hw'
      obtain ⟨hwW, hw1, hw2⟩ := by simpa using hw'
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hwW
      refine Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨hGL (hG₂G hl), ?_⟩, rfl⟩
      have hx1' : lineHeight (c₀, a₀) x₀ = x := by
        simp only [lineHeight, ha₀]; ring
      have hy1' : lineHeight (c₀, a₀) x₁ = y := by
        simp only [lineHeight, ha₀, hc₀]; field_simp; ring
      have hu : |lineHeight l x₀ - lineHeight (c₀, a₀) x₀| ≤ ρ := by
        rw [hx1']; simpa [anchorCode] using hw1
      have hv : |lineHeight l x₁ - lineHeight (c₀, a₀) x₁| ≤ ρ := by
        rw [hy1']; simpa [anchorCode] using hw2
      exact anchorCode_close hq hq1 hgap hx₀b hu hv
    have hρpos : 0 < ρ := lt_of_lt_of_le hδ hρ
    have hρ' : δ ≤ 9 * ρ / q := hρ.trans (le_nine_mul_div hρpos.le hq hq1)
    have hcount := hLfr c₀ a₀ (9 * ρ / q) hρ'
    have e1 : (9 * ρ / q) ^ (1 + b) = (9 / q) ^ (1 + b) * ρ ^ (1 + b) := by
      rw [show 9 * ρ / q = (9 / q) * ρ by ring, Real.mul_rpow (by positivity) hρpos.le]
    calc ((W.filter (fun w' => |w'.1 - x| ≤ ρ ∧ |w'.2 - y| ≤ ρ)).card : ℝ)
        ≤ (((L.filter (fun l => |l.1 - c₀| ≤ 9 * ρ / q ∧ |l.2 - a₀| ≤ 9 * ρ / q)).image
            (anchorCode x₀ x₁)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ ((L.filter (fun l => |l.1 - c₀| ≤ 9 * ρ / q ∧ |l.2 - a₀| ≤ 9 * ρ / q)).card : ℝ) := by
          exact_mod_cast Finset.card_image_le
      _ ≤ K₀ * (9 * ρ / q) ^ (1 + b) * L.card := hcount
      _ = K₀ * (9 / q) ^ (1 + b) * ρ ^ (1 + b) * L.card := by rw [e1]; ring
      _ ≤ K₀ * (9 / q) ^ (1 + b) * ρ ^ (1 + b) * (64 * D / d ^ 3 * W.card) :=
          mul_le_mul_of_nonneg_left hLW (by positivity)
      _ = (K₀ * (9 / q) ^ (1 + b) * (64 * D / d ^ 3)) * ρ ^ (1 + b) * W.card := by ring
      _ ≤ Kt * ρ ^ (1 + b) * W.card := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right hK1 (by positivity)
  · calc F ^ 2 ≤ K₀ * L.card := hquad
      _ ≤ K₀ * (64 * D / d ^ 3 * W.card) := mul_le_mul_of_nonneg_left hLW (by linarith)
      _ = (K₀ * (64 * D / d ^ 3)) * W.card := by ring
      _ ≤ Kt * W.card := mul_le_mul_of_nonneg_right hK2 (Nat.cast_nonneg _)
  · intro τ hτ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hτ
    exact anchorParam_abs_le hq (hIb x (hS₂I hx)) hx₀b hgap
  · -- column Frostman
    intro z ρ hρ
    have hρpos : 0 < ρ := lt_of_lt_of_le hδ hρ
    set z' := x₀ + z * (x₁ - x₀) with hz'
    have hgap8 : |x₁ - x₀| ≤ 8 := by
      calc |x₁ - x₀| ≤ |x₁| + |x₀| := abs_sub _ _
        _ ≤ 8 := by linarith [hIb x₁ hx₁]
    have hsub : (S₂.image (anchorParam x₀ x₁)).filter (fun τ => dist τ z ≤ ρ) ⊆
        ((I.filter (fun x => |x - z'| ≤ 8 * ρ))).image (anchorParam x₀ x₁) := by
      intro τ hτ
      obtain ⟨hτS, hτz⟩ := Finset.mem_filter.mp hτ
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hτS
      refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hS₂I hx, ?_⟩, rfl⟩
      have hxz : x - z' = (anchorParam x₀ x₁ x - z) * (x₁ - x₀) := by
        simp only [anchorParam, hz']; field_simp; ring
      rw [hxz, abs_mul]
      rw [Real.dist_eq] at hτz
      calc |anchorParam x₀ x₁ x - z| * |x₁ - x₀| ≤ ρ * 8 :=
            mul_le_mul hτz hgap8 (abs_nonneg _) hρpos.le
        _ = 8 * ρ := by ring
    have hcount := hIfr z' (8 * ρ) (by linarith)
    have hXcard : ((S₂.image (anchorParam x₀ x₁)).card : ℝ) = S₂.card := by
      rw [Finset.card_image_of_injective _ (anchorParam_injective hne)]
    have e8 : (8 * ρ) ^ β = 8 ^ β * ρ ^ β := Real.mul_rpow (by norm_num) hρpos.le
    rw [hXcard]
    calc (((S₂.image (anchorParam x₀ x₁)).filter (fun τ => dist τ z ≤ ρ)).card : ℝ)
        ≤ (((I.filter (fun x => |x - z'| ≤ 8 * ρ)).image (anchorParam x₀ x₁)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ((I.filter (fun x => |x - z'| ≤ 8 * ρ)).card : ℝ) := by
          exact_mod_cast Finset.card_image_le
      _ ≤ K₀ * (8 * ρ) ^ β * I.card := hcount
      _ = K₀ * 8 ^ β * ρ ^ β * I.card := by rw [e8]; ring
      _ ≤ K₀ * 8 ^ β * ρ ^ β * (64 * D / d ^ 2 * S₂.card) :=
          mul_le_mul_of_nonneg_left hIX (by positivity)
      _ = (K₀ * 8 ^ β * (64 * D / d ^ 2)) * ρ ^ β * S₂.card := by ring
      _ ≤ Kt * ρ ^ β * S₂.card := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right hK3 (by positivity)
  · intro τ _ w' hw'
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hw'
    exact Finset.mem_image.mpr ⟨l, (Finset.mem_filter.mp hl).1, rfl⟩
  · intro τ hτ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hτ
    dsimp only
    rw [hxx]
    have hdeg2 := (Finset.mem_filter.mp hx).2
    have hcardimg : (((G₂.filter (fun l => Meets Yc δ x l)).image (anchorCode x₀ x₁)).card : ℝ) =
        ((G₂.filter (fun l => Meets Yc δ x l)).card : ℝ) := by
      rw [Finset.card_image_of_injOn (hinj.mono (fun l hl => (Finset.mem_filter.mp hl).1))]
    rw [hcardimg, hWcard]
    have hG8 : (G₂.card : ℝ) ≤ 16 * D / d * ((G₂.filter (fun l => Meets Yc δ x l)).card : ℝ) := by
      have h := le_div_mul_of_mul_le (by positivity : (0 : ℝ) < d / (8 * D) / 2) hdeg2
      have e : 1 / (d / (8 * D) / 2) = 16 * D / d := by field_simp; ring
      rwa [e] at h
    calc (G₂.card : ℝ) ≤ 16 * D / d * ((G₂.filter (fun l => Meets Yc δ x l)).card : ℝ) := hG8
      _ ≤ Kt * ((G₂.filter (fun l => Meets Yc δ x l)).card : ℝ) :=
          mul_le_mul_of_nonneg_right hK4 (Nat.cast_nonneg _)
  · intro τ hτ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hτ
    dsimp only
    rw [hxx]
    exact hYc x (hS₂I hx)
  · intro τ hτ w' hw'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hτ
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hw'
    have hl' := (Finset.mem_filter.mp hl).2
    dsimp only
    rw [hxx] at hl' ⊢
    obtain ⟨y, hy, hly⟩ := hl'
    refine ⟨y, hy, ?_⟩
    rw [hgt_anchorCode hne]
    exact hly

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.dense_columns_thin_false, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/BridgeThin.lean:463-505, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Case A in tube coordinates, with thinning.**  For positive `e, b, β` there are `ζ, δ₀` such
that `σ`-separated column-dense tube data at a scale `δ ≤ δ₀` with `F ≤ δ^(-(1-e))`,
`4 ≤ δ^(-ζ/2)` and `4 Kt (2 (1 + 8/q)²)^β 2^(1+b) ≤ δ^(-ζ)`, where
`Kt = tubeKD K₀ q b β d ⌈(18 δ/(q σ) + 2)²⌉`, cannot exist. -/
theorem dense_columns_thin_false {e b β : ℝ} (he : 0 < e) (hb : 0 < b) (hβ : 0 < β) :
    ∃ ζ δ₀ : ℝ, 0 < ζ ∧ 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧ ∀ (δ σ q d F K₀ : ℝ),
      0 < δ → δ ≤ δ₀ → 0 < σ → 0 < q → q ≤ 1 → 0 < d → d ≤ 1 → 1 ≤ K₀ → 1 ≤ F →
      F ≤ δ ^ (-(1 - e)) →
      (4 * tubeKD K₀ q b β d (⌈(18 * δ / (q * σ) + 2) ^ 2⌉₊ : ℝ) * (2 * (1 + 8 / q) ^ 2) ^ β) *
          2 ^ (1 + b) ≤ δ ^ (-ζ) →
      4 ≤ δ ^ (-(ζ / 2)) →
      ∀ (L : Finset (ℝ × ℝ)) (I : Finset ℝ) (Yc : ℝ → Finset ℝ),
      L.Nonempty → I.Nonempty → (∀ x ∈ I, |x| ≤ 4) →
      (∀ l ∈ L, ∀ x ∈ I, |lineHeight l x| ≤ 7 / 2) →
      (∀ l ∈ L, ∀ l' ∈ L, l ≠ l' → σ ≤ dist l l') →
      (∀ x ∈ I, ((Yc x).card : ℝ) ≤ F) →
      d * (I.card : ℝ) * L.card ≤
        (((I ×ˢ L).filter (fun p : ℝ × (ℝ × ℝ) => Meets Yc δ p.1 p.2)).card : ℝ) →
      (∀ x ∈ I, ((I.filter (fun x' => |x - x'| < q)).card : ℝ) ≤ d ^ 2 / 16 * I.card) →
      (∀ z ρ : ℝ, δ ≤ ρ → ((I.filter (fun x => |x - z| ≤ ρ)).card : ℝ) ≤ K₀ * ρ ^ β * I.card) →
      (∀ c a ρ : ℝ, δ ≤ ρ →
        ((L.filter (fun l => |l.1 - c| ≤ ρ ∧ |l.2 - a| ≤ ρ)).card : ℝ) ≤
          K₀ * ρ ^ (1 + b) * L.card) →
      F ^ 2 ≤ K₀ * L.card → False := by
  obtain ⟨ζ, δ₀, hζ, hδ₀, hδ₀2, hfalse⟩ := tube_model_false he hb hβ
  refine ⟨ζ, δ₀, hζ, hδ₀, hδ₀2, ?_⟩
  intro δ σ q d F K₀ hδ hδδ₀ hσ hq hq1 hd hd1 hK₀ hF hFe hloss h4 L I Yc hLne hIne hIb hLb hLsep
    hYc hdens hspread hIfr hLfr hquad
  obtain ⟨W, Y0, Y1, X, Wx, Yx, hWne, hWb, hWsep, hY0, hY1, hW0, hW1, hsq, hWbig, hXne, hXB,
    hXfr, hWx, hWxbig, hYx, hcovx⟩ :=
    tube_model_of_dense_columns_thin hδ hσ hq hq1 hd hd1 hK₀ hb hβ.le L I Yc hLne hIne hIb hLb
      hLsep hYc hdens hspread hIfr hLfr hquad
  have hD1 : (1 : ℝ) ≤ (⌈(18 * δ / (q * σ) + 2) ^ 2⌉₊ : ℝ) := by
    have h2 : (1 : ℝ) ≤ (18 * δ / (q * σ) + 2) ^ 2 := by
      have : (2 : ℝ) ≤ 18 * δ / (q * σ) + 2 := by
        have : 0 ≤ 18 * δ / (q * σ) := by positivity
        linarith
      nlinarith
    exact h2.trans (Nat.le_ceil _)
  obtain ⟨_, _, _, _, hKt⟩ := tubeKD_bounds (β := β) hK₀ hq hq1 hb hβ.le hd hd1 hD1
  have hB : 1 ≤ 8 / q := by rw [le_div_iff₀ hq]; linarith
  exact hfalse δ F _ (8 / q) hδ hδδ₀ hB hKt hF hFe hloss h4 W hWne hWb hWsep
    Y0 Y1 hY0 hY1 hW0 hW1 hsq hWbig X hXne hXB hXfr Wx hWx hWxbig Yx hYx hcovx

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.tubeLine_meets, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/TubeTransfer.lean:42-85, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Incidences become column meetings.** -/
theorem tubeLine_meets {v : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} (hv : ‖v‖ = 1) {cT aT lam ι w Δs μ : ℝ} (hlam : 0 < lam)
    (hw : 0 ≤ w) {j : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} (hjn : 1 / 2 ≤ |inner ℝ j.2 (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)|)
    (hslope : |(lineChart v j).1| ≤ Δs) {q : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} (hinc : |inner ℝ (q - j.1) j.2| ≤ ι)
    (col : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane → ℝ) (hcol : |col q - (pointChart v q).1| ≤ w)
    (hc : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane → ℝ) (hhc : |hc q - ((pointChart v q).2 - (aT + cT * col q)) / lam| ≤ μ) :
    |lineHeight (tubeLine v cT aT lam j) (col q) - hc q| ≤ (2 * ι + Δs * w) / lam + μ := by
  have hinc' := chart_incidence (p := j.1) (e := j.2) (q := q) hv (by norm_num : (0 : ℝ) < 1 / 2)
    hjn hinc
  have hpair : (j.1, j.2) = j := rfl
  rw [hpair] at hinc'
  have hι2 : ι / (1 / 2) = 2 * ι := by ring
  rw [hι2] at hinc'
  -- move from the point's abscissa to its column
  have hshift : |height (lineChart v j) (col q) - height (lineChart v j) (pointChart v q).1| ≤
      Δs * w := by
    simp only [height]
    have : (lineChart v j).1 * col q + (lineChart v j).2 -
        ((lineChart v j).1 * (pointChart v q).1 + (lineChart v j).2) =
        (lineChart v j).1 * (col q - (pointChart v q).1) := by ring
    rw [this, abs_mul]
    exact mul_le_mul hslope hcol (abs_nonneg _) (le_trans (abs_nonneg _) hslope)
  have hdiff : |height (lineChart v j) (col q) - (pointChart v q).2| ≤ 2 * ι + Δs * w := by
    calc |height (lineChart v j) (col q) - (pointChart v q).2|
        ≤ |height (lineChart v j) (col q) - height (lineChart v j) (pointChart v q).1| +
            |height (lineChart v j) (pointChart v q).1 - (pointChart v q).2| := abs_sub_le _ _ _
      _ ≤ Δs * w + 2 * ι := by
          rw [abs_sub_comm (height (lineChart v j) (pointChart v q).1)]
          linarith
      _ = 2 * ι + Δs * w := by ring
  rw [lineHeight_tubeLine v hlam.ne' j (col q)]
  have e : (height (lineChart v j) (col q) - (aT + cT * col q)) / lam - hc q =
      (height (lineChart v j) (col q) - (pointChart v q).2) / lam +
        (((pointChart v q).2 - (aT + cT * col q)) / lam - hc q) := by ring
  rw [e]
  calc |(height (lineChart v j) (col q) - (pointChart v q).2) / lam +
        (((pointChart v q).2 - (aT + cT * col q)) / lam - hc q)|
      ≤ |(height (lineChart v j) (col q) - (pointChart v q).2) / lam| +
          |((pointChart v q).2 - (aT + cT * col q)) / lam - hc q| := abs_add_le _ _
    _ ≤ (2 * ι + Δs * w) / lam + μ := by
        rw [abs_div, abs_of_pos hlam]
        have h2 : |((pointChart v q).2 - (aT + cT * col q)) / lam - hc q| ≤ μ := by
          rw [abs_sub_comm]; exact hhc
        exact add_le_add (div_le_div_of_nonneg_right hdiff hlam.le) h2

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.TubeCoordinates.rescale, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/TubeCoordinates/Basic.lean:83-84, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from workspace o157, branch x0572 (commit 9dec67f), TubeCoordinates/Basic.lean;
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Scaling only the transverse coordinate rescales both affine parameters. -/
noncomputable def rescale (Δ : ℝ) (l : ℝ × ℝ) : ℝ × ℝ := (l.1 / Δ, l.2 / Δ)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.TubeCoordinates.lineChart_separated, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/TubeCoordinates/NormalChart.lean:115-138, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from workspace o157, branch x0572 (commit 9dec67f), TubeCoordinates/NormalChart.lean;
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The strip separation in the frozen theorem implies ordinary metric
separation of affine line parameters on a transverse chart. -/
theorem lineChart_separated {v : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} {l l' : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} {r : ℝ}
    (hv : ‖v‖ = 1) (he : ‖l.2‖ = 1) (he' : ‖l'.2‖ = 1)
    (hp' : ‖l'.1‖ ≤ 4)
    (hw : 1 / 2 ≤ |inner ℝ l.2 (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)|)
    (hw' : 1 / 2 ≤ |inner ℝ l'.2 (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)|) (hsep : StripSep r l l') :
    r / 10 ≤ dist (lineChart v l) (lineChart v l') := by
  by_contra h
  have hlt : dist (lineChart v l) (lineChart v l') < r / 10 := lt_of_not_ge h
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hlt
  have hne : inner ℝ l.2 (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v) ≠ 0 := by
    intro h
    rw [h, abs_zero] at hw
    norm_num at hw
  rcases hsep with hdir | hoff
  · have hd := normal_distance_of_slope hv he he' (by norm_num : (0 : ℝ) < 1 / 2) hw hw'
    change (1 / 2 : ℝ) * dist l.2 l'.2 ≤ |(lineChart v l).1 - (lineChart v l').1| ∨
      (1 / 2 : ℝ) * dist l.2 (-l'.2) ≤ |(lineChart v l).1 - (lineChart v l').1| at hd
    rcases hd with hd | hd <;> linarith [dist_nonneg (x := lineChart v l) (y := lineChart v l')]
  · have hb := chart_offset_bound (p := l.1) (e' := l'.2) hv he hne hp'
    change |inner ℝ (l.1 - l'.1) l.2| ≤
      |(lineChart v l).2 - (lineChart v l').2| + 4 * |(lineChart v l).1 - (lineChart v l').1| at hb
    linarith [dist_nonneg (x := lineChart v l) (y := lineChart v l')]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.TubeCoordinates.rescale_dist, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/TubeCoordinates/NormalChart.lean:165-168, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from workspace o157, branch x0572 (commit 9dec67f), TubeCoordinates/NormalChart.lean;
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma rescale_dist {Δ : ℝ} (hΔ : 0 < Δ) (l l' : ℝ × ℝ) :
    dist (rescale Δ l) (rescale Δ l') = dist l l' / Δ := by
  simp only [Prod.dist_eq, rescale, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hΔ]
  exact max_div_div_right hΔ.le _ _

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.TubeCoordinates.rescaled_lineChart_separated, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/TubeCoordinates/NormalChart.lean:170-178, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from workspace o157, branch x0572 (commit 9dec67f), TubeCoordinates/NormalChart.lean;
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Anisotropic rescaling magnifies the separation of line parameters. -/
lemma rescaled_lineChart_separated {v : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} {l l' : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} {r Δ : ℝ}
    (hΔ : 0 < Δ) (hv : ‖v‖ = 1) (he : ‖l.2‖ = 1) (he' : ‖l'.2‖ = 1)
    (hp' : ‖l'.1‖ ≤ 4)
    (hw : 1 / 2 ≤ |inner ℝ l.2 (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)|)
    (hw' : 1 / 2 ≤ |inner ℝ l'.2 (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)|) (hsep : StripSep r l l') :
    r / (10 * Δ) ≤ dist (rescale Δ (lineChart v l)) (rescale Δ (lineChart v l')) := by
  rw [rescale_dist hΔ, ← div_div]
  exact div_le_div_of_nonneg_right (lineChart_separated hv he he' hp' hw hw' hsep) hΔ.le

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.tubeLine_separated, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/TubeTransfer.lean:87-100, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Separated labels give separated tube lines.** -/
theorem tubeLine_separated {v : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} (hv : ‖v‖ = 1) {cT aT lam r : ℝ} (hlam : 0 < lam)
    {l l' : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} (he : ‖l.2‖ = 1) (he' : ‖l'.2‖ = 1) (hp' : ‖l'.1‖ ≤ 4)
    (hw : 1 / 2 ≤ |inner ℝ l.2 (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)|) (hw' : 1 / 2 ≤ |inner ℝ l'.2 (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)|)
    (hsep : StripSep r l l') :
    r / (10 * lam) ≤ dist (tubeLine v cT aT lam l) (tubeLine v cT aT lam l') := by
  have h := rescaled_lineChart_separated hlam hv he he' hp' hw hw' hsep
  have e : dist (tubeLine v cT aT lam l) (tubeLine v cT aT lam l') =
      dist (rescale lam (lineChart v l)) (rescale lam (lineChart v l')) := by
    simp only [tubeLine, rescale, Prod.dist_eq, Real.dist_eq]
    congr 1
    · congr 1; field_simp; ring
    · congr 1; field_simp; ring
  rw [e]; exact h

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.coarse_tube_false, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/TubeTransfer.lean:112-231, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Case A for one coarse tube of the plane.**  For positive `e, b, β` there are `ζ, δ₀` such
that the following data cannot exist at a tube tolerance `δ = (2 ι + Δs w)/λ + μ ≤ δ₀`: separated
labels `J` with transverse normals and chart slopes at most `Δs`, pins `U` with a pin relation of
width `ι`, columns `col` and height codes `hc`, such that columns and labels are related with
density `d` through pins, the columns are spread and Frostman, the tube lines are Frostman, the
columns carry at most `F` height codes with `F² ≤ K₀ #J`, and the numerics of
`dense_columns_thin_false` hold with `σ = r / (10 λ)`. -/
theorem coarse_tube_false {e b β : ℝ} (he : 0 < e) (hb : 0 < b) (hβ : 0 < β) :
    ∃ ζ δ₀ : ℝ, 0 < ζ ∧ 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧
    ∀ (v : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (cT aT lam r ι w Δs μ q d F K₀ : ℝ), ‖v‖ = 1 → 0 < lam → 0 < r → 0 ≤ ι →
      0 ≤ w → 0 ≤ μ → 0 < q → q ≤ 1 → 0 < d → d ≤ 1 → 1 ≤ K₀ → 1 ≤ F →
      0 < (2 * ι + Δs * w) / lam + μ → (2 * ι + Δs * w) / lam + μ ≤ δ₀ →
      F ≤ ((2 * ι + Δs * w) / lam + μ) ^ (-(1 - e)) →
      (4 * tubeKD K₀ q b β d
          (⌈(18 * ((2 * ι + Δs * w) / lam + μ) / (q * (r / (10 * lam))) + 2) ^ 2⌉₊ : ℝ) *
          (2 * (1 + 8 / q) ^ 2) ^ β) * 2 ^ (1 + b) ≤ ((2 * ι + Δs * w) / lam + μ) ^ (-ζ) →
      4 ≤ ((2 * ι + Δs * w) / lam + μ) ^ (-(ζ / 2)) →
      ∀ (J : Finset (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane)) (U : Finset Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (pin : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane → Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane → Prop)
        (col hc : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane → ℝ),
      J.Nonempty → U.Nonempty →
      (∀ j ∈ J, ‖j.2‖ = 1 ∧ ‖j.1‖ ≤ 4 ∧ 1 / 2 ≤ |inner ℝ j.2 (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)| ∧
        |(lineChart v j).1| ≤ Δs) →
      (∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → StripSep r j j') →
      (∀ j ∈ J, ∀ x ∈ U, pin j x → |inner ℝ (x - j.1) j.2| ≤ ι) →
      (∀ x ∈ U, |col x - (pointChart v x).1| ≤ w ∧ |col x| ≤ 4) →
      (∀ x ∈ U, |hc x - ((pointChart v x).2 - (aT + cT * col x)) / lam| ≤ μ) →
      (∀ j ∈ J, ∀ y ∈ U.image col, |lineHeight (tubeLine v cT aT lam j) y| ≤ 7 / 2) →
      (∀ y ∈ U.image col, (((U.filter (fun x => col x = y)).image hc).card : ℝ) ≤ F) →
      d * ((U.image col).card : ℝ) * J.card ≤
        ((((U.image col) ×ˢ J).filter
          (fun p : ℝ × (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) => ∃ x ∈ U, pin p.2 x ∧ col x = p.1)).card : ℝ) →
      (∀ y ∈ U.image col, (((U.image col).filter (fun y' => |y - y'| < q)).card : ℝ) ≤
        d ^ 2 / 16 * (U.image col).card) →
      (∀ z ρ : ℝ, (2 * ι + Δs * w) / lam + μ ≤ ρ →
        (((U.image col).filter (fun y => |y - z| ≤ ρ)).card : ℝ) ≤
          K₀ * ρ ^ β * (U.image col).card) →
      (∀ c a ρ : ℝ, (2 * ι + Δs * w) / lam + μ ≤ ρ →
        ((J.filter (fun j => |(tubeLine v cT aT lam j).1 - c| ≤ ρ ∧
          |(tubeLine v cT aT lam j).2 - a| ≤ ρ)).card : ℝ) ≤ K₀ * ρ ^ (1 + b) * J.card) →
      F ^ 2 ≤ K₀ * J.card → False := by
  obtain ⟨ζ, δ₀, hζ, hδ₀, hδ₀2, hfalse⟩ := dense_columns_thin_false he hb hβ
  refine ⟨ζ, δ₀, hζ, hδ₀, hδ₀2, ?_⟩
  intro v cT aT lam r ι w Δs μ q d F K₀ hv hlam hr hι hw hμ hq hq1 hd hd1 hK₀ hF hδpos hδδ₀ hFe
    hloss h4 J U pin col hc hJne hUne hJ hJsep hpin hcol hhc hheight hYc hdens hspread hIfr hLfr hquad
  set δ := (2 * ι + Δs * w) / lam + μ with hδ
  set I := U.image col with hI
  set Yc : ℝ → Finset ℝ := fun y => (U.filter (fun x => col x = y)).image hc with hYcdef
  set T := tubeLine v cT aT lam with hT
  have hσ : 0 < r / (10 * lam) := by positivity
  -- tube lines are separated, hence the map is injective
  have hsepT : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → r / (10 * lam) ≤ dist (T j) (T j') := by
    intro j hj j' hj' hjj'
    obtain ⟨he1, -, hn1, -⟩ := hJ j hj
    obtain ⟨he2, hp2, hn2, -⟩ := hJ j' hj'
    exact tubeLine_separated hv hlam he1 he2 hp2 hn1 hn2 (hJsep j hj j' hj' hjj')
  have hinj : Set.InjOn T (↑J : Set (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane)) := by
    intro j hj j' hj' heq
    by_contra hne
    have := hsepT j hj j' hj' hne
    rw [heq, dist_self] at this
    linarith
  set L := J.image T with hL
  have hLcard : L.card = J.card := Finset.card_image_of_injOn hinj
  have hIne : I.Nonempty := hUne.image _
  refine hfalse δ (r / (10 * lam)) q d F K₀ hδpos hδδ₀ hσ hq hq1 hd hd1 hK₀ hF hFe hloss h4
    L I Yc (hJne.image _) hIne (fun y hy => ?_) ?_ ?_ hYc ?_ hspread hIfr ?_ ?_
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact (hcol x hx).2
  · intro l hl y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hl
    exact hheight j hj y hy
  · intro l hl l' hl' hll'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hl'
    have hjj' : j ≠ j' := fun h => hll' (by rw [h])
    exact hsepT j hj j' hj' hjj'
  · -- density transfers through the injective map
    rw [hLcard]
    refine hdens.trans ?_
    have hsub : ((I ×ˢ J).filter (fun p : ℝ × (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) =>
        ∃ x ∈ U, pin p.2 x ∧ col x = p.1)).image (fun p => (p.1, T p.2)) ⊆
        (I ×ˢ L).filter (fun p => Meets Yc δ p.1 p.2) := by
      intro p hp
      obtain ⟨⟨y, j⟩, hyj, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hyjprod, x, hx, hpinx, hcolx⟩ := Finset.mem_filter.mp hyj
      obtain ⟨hy, hj⟩ := Finset.mem_product.mp hyjprod
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, Finset.mem_image_of_mem _ hj⟩, ?_⟩
      obtain ⟨-, -, hn, hsl⟩ := hJ j hj
      have hm := tubeLine_meets hv hlam hw hn hsl (hpin j hj x hx hpinx) col (hcol x hx).1 hc
        (hhc x hx)
      refine ⟨hc x, ?_, ?_⟩
      · simp only [hYcdef]
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hcolx⟩, rfl⟩
      · simp only at hcolx ⊢
        rw [← hcolx]
        exact hm
    have hinj2 : Set.InjOn (fun p : ℝ × (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) => (p.1, T p.2))
        ↑((I ×ˢ J).filter (fun p : ℝ × (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane × Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) => ∃ x ∈ U, pin p.2 x ∧ col x = p.1)) := by
      intro p hp p' hp' heq
      simp only [Prod.mk.injEq] at heq
      have hpJ := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
      have hp'J := (Finset.mem_product.mp (Finset.mem_filter.mp hp').1).2
      exact Prod.ext heq.1 (hinj hpJ hp'J heq.2)
    rw [← Finset.card_image_of_injOn hinj2]
    exact_mod_cast Finset.card_le_card hsub
  · intro c a ρ hρ
    have hsubL : L.filter (fun l => |l.1 - c| ≤ ρ ∧ |l.2 - a| ≤ ρ) ⊆
        (J.filter (fun j => |(T j).1 - c| ≤ ρ ∧ |(T j).2 - a| ≤ ρ)).image T := by
      intro l hl
      obtain ⟨hlL, hlc⟩ := Finset.mem_filter.mp hl
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hlL
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hlc⟩, rfl⟩
    calc ((L.filter (fun l => |l.1 - c| ≤ ρ ∧ |l.2 - a| ≤ ρ)).card : ℝ)
        ≤ (((J.filter (fun j => |(T j).1 - c| ≤ ρ ∧ |(T j).2 - a| ≤ ρ)).image T).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsubL
      _ ≤ ((J.filter (fun j => |(T j).1 - c| ≤ ρ ∧ |(T j).2 - a| ≤ ρ)).card : ℝ) := by
          exact_mod_cast Finset.card_image_le
      _ ≤ K₀ * ρ ^ (1 + b) * J.card := hLfr c a ρ hρ
      _ = K₀ * ρ ^ (1 + b) * L.card := by rw [hLcard]
  · rw [hLcard]; exact hquad

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.TubeCoordinates.rounded, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/TubeCoordinates/Quantization.lean:12-13, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from workspace o157, branch x0572 (commit 9dec67f), TubeCoordinates/Quantization.lean;
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nonconcentrated_dot_products
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_square_frostman_graph_projection
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Rounding a height down to a fixed real grid. -/
noncomputable def rounded (h z : ℝ) : ℝ := h * (Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex h z : ℝ)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.tubeCode, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/ColumnCodes.lean:78-80, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The height code of a point. -/
noncomputable def tubeCode (v : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (cT aT lam μ w : ℝ) (x : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) : ℝ :=
  rounded μ ((pointChart v x).2 / lam) - (aT + cT * tubeCol v w x) / lam

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.TubeCoordinates.rounded_error, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/TubeCoordinates/Quantization.lean:15-17, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from workspace o157, branch x0572 (commit 9dec67f), TubeCoordinates/Quantization.lean;
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nonconcentrated_dot_products
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_square_frostman_graph_projection
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma rounded_error {h : ℝ} (hh : 0 < h) (z : ℝ) :
    0 ≤ z - rounded h z ∧ z - rounded h z < h :=
  Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex_error hh z

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.TubeCoordinates.rounded_separated, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/TubeCoordinates/Quantization.lean:26-42, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from workspace o157, branch x0572 (commit 9dec67f), TubeCoordinates/Quantization.lean;
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nonconcentrated_dot_products
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_square_frostman_graph_projection
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Distinct grid heights are separated by the grid mesh. -/
lemma rounded_separated {h z w : ℝ} (hh : 0 < h) (hne : rounded h z ≠ rounded h w) :
    h ≤ dist (rounded h z) (rounded h w) := by
  have hi : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex h z ≠ Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex h w := fun heq => hne (by simp [rounded, heq])
  rcases lt_or_gt_of_ne hi with hlt | hlt
  · have he : (Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex h z : ℝ) + 1 ≤ (Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex h w : ℝ) := by
      exact_mod_cast Int.add_one_le_iff.mpr hlt
    rw [Real.dist_eq, abs_sub_comm]
    apply le_trans _ (le_abs_self _)
    dsimp [rounded]
    nlinarith
  · have he : (Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex h w : ℝ) + 1 ≤ (Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex h z : ℝ) := by
      exact_mod_cast Int.add_one_le_iff.mpr hlt
    rw [Real.dist_eq]
    apply le_trans _ (le_abs_self _)
    dsimp [rounded]
    nlinarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates

end WZAdaptation
