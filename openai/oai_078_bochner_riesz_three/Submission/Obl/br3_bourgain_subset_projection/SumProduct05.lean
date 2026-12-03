import Submission.Obl.br3_bourgain_subset_projection.SumProduct04

noncomputable section

set_option linter.unusedVariables false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.local_sum_packing_count, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/LocalSumPacking.lean:15-58, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

/-- A local portion of a separated set and a coarse net in a summand
produce disjoint translated packets in a global sumset cover. -/
theorem local_sum_packing_count {δ r L x : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r)
    (A R : Finset ℝ) (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b)
    (hR : CoverLower (8 * r) (↑R : Set ℝ) L)
    {m : ℕ} (cc : Fin m → ℝ) (hcov : Covers (3 * δ) (↑(A + R) : Set ℝ) cc) :
    ((A.filter (fun a => dist a x ≤ r)).card : ℝ) * L ≤ 18 * (m : ℝ) := by
  classical
  have hr : 0 < r := hδ.trans_le hδr
  let U := A.filter (fun a => dist a x ≤ r)
  obtain ⟨V, hVU, hVsep, hVc⟩ := real_coarse_separated_subset U hδ (by positivity : 0 < 8 * δ)
    (fun a ha b hb hne => hsep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne)
  have hUV : (U.card : ℝ) ≤ 18 * (V.card : ℝ) := by
    convert hVc using 1 <;> field_simp <;> ring
  obtain ⟨n, z, hzR, hzsep, hzcover⟩ := exists_separated_cover R.finite_toSet.totallyBounded (by positivity : 0 < 8 * r)
  have hLn : L ≤ (n : ℝ) := hR n z hzcover
  let f (p : V × Fin n) := (p.1 : ℝ) + z p.2
  have hfsep (p q : V × Fin n) (hne : p ≠ q) : 2 * (3 * δ) < dist (f p) (f q) := by
    by_cases hsecond : p.2 = q.2
    · have hfirst : (p.1 : ℝ) ≠ (q.1 : ℝ) := by
        intro hh
        exact hne (Prod.ext (Subtype.ext hh) hsecond)
      have hh := hVsep p.1 p.1.property q.1 q.1.property hfirst
      simpa only [f, hsecond, dist_add_right] using (by linarith : 2 * (3 * δ) < dist (p.1 : ℝ) q.1)
    · have hz := hzsep p.2 q.2 hsecond
      have hp := (Finset.mem_filter.mp (hVU p.1.property)).2
      have hq := (Finset.mem_filter.mp (hVU q.1.property)).2
      have hdist : dist (p.1 : ℝ) q.1 ≤ 2 * r := by
        have hh := dist_triangle (p.1 : ℝ) x (q.1 : ℝ)
        rw [dist_comm x (q.1 : ℝ)] at hh
        linarith
      have hh := dist_triangle ((p.1 : ℝ) + z p.2) ((q.1 : ℝ) + z q.2) ((p.1 : ℝ) + z q.2)
      rw [dist_add_left, dist_add_right, dist_comm (q.1 : ℝ) (p.1 : ℝ)] at hh
      dsimp [f]
      linarith
  have hfcov : Covers (3 * δ) (Set.range f) cc := by
    rintro y ⟨p, rfl⟩
    exact hcov (Finset.add_mem_add (Finset.mem_filter.mp (hVU p.1.property)).1 (hzR p.2))
  have hprod := separated_indexed_card_le_cover f hfsep cc hfcov
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.cast_mul] at hprod
  calc
    (U.card : ℝ) * L ≤ (U.card : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hLn (Nat.cast_nonneg _)
    _ ≤ (18 * (V.card : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_right hUV (Nat.cast_nonneg _)
    _ ≤ 18 * (m : ℝ) := by nlinarith

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.frostman_of_small_sum, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarPacking.lean:28-54, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

/-- If adding a nonconcentrated set does not increase entropy much, the
other summand inherits its nonconcentration. -/
theorem frostman_of_small_sum (R S : Finset ℝ) {δ C β K : ℝ}
    (hδ : 0 < δ) (hC : 0 < C) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hK : 0 ≤ K) (hS : S.Nonempty) (hSF : RealFiniteFrostman δ C β S)
    (hRsep : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → δ ≤ dist a b)
    (hsmall : RealCoverBound (2 * δ) (R + S) (K * (R.card : ℝ))) :
    RealFiniteFrostman δ (144 * C * K) β R := by
  obtain ⟨m, cc, hc, hm⟩ := hsmall
  intro x ρ hδρ
  have hρ : 0 < ρ := hδ.trans_le hδρ
  have h8ρ : 0 < 8 * ρ := by positivity
  have hL := hSF.cover_lower hS hC h8ρ (by linarith)
  have hh := local_sum_packing_count (x := x) hδ hδρ R S hRsep hL cc
    (hc.mono_radius (by linarith : 2 * δ ≤ 3 * δ))
  have hp : 0 < C * (8 * ρ) ^ β := by positivity
  have hmul := mul_le_mul_of_nonneg_right hh hp.le
  rw [mul_assoc, inv_mul_cancel₀ hp.ne', mul_one] at hmul
  have hp8 : (8 : ℝ) ^ β ≤ 8 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8) hβ1
  calc
    ((R.filter (fun a => dist a x ≤ ρ)).card : ℝ) ≤ 18 * (m : ℝ) * (C * (8 * ρ) ^ β) := hmul
    _ ≤ 18 * (K * (R.card : ℝ)) * (C * ((8 : ℝ) ^ β * ρ ^ β)) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) hρ.le]
      gcongr
    _ ≤ 18 * (K * (R.card : ℝ)) * (C * (8 * ρ ^ β)) := by gcongr
    _ = _ := by ring

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.exists_monomial_bound, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/PowerBudget.lean:28-36, lib da2150fe199f.
namespace Submission.Obl.br3_bourgain_subset_projection.Counting
attribute [local instance] Classical.propDecidable

theorem exists_monomial_bound (C : ℝ) {a b : ℝ} (hab : b < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → C * δ ^ a ≤ δ ^ b := by
  obtain ⟨δ₀, hδ₀, hδ₀1, hbound⟩ := exists_power_bound C (sub_pos.mpr hab)
  refine ⟨δ₀, hδ₀, hδ₀1, ?_⟩
  intro δ hδ hδsmall
  calc C * δ ^ a ≤ δ ^ (-(a - b)) * δ ^ a :=
      mul_le_mul_of_nonneg_right (hbound δ hδ hδsmall) (Real.rpow_nonneg hδ.le _)
    _ = δ ^ b := by rw [← Real.rpow_add hδ]; congr 1; ring

end Submission.Obl.br3_bourgain_subset_projection.Counting

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.Covers.div_product_sum, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealNormalization.lean:39-63, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

/-- A cover of the sum of two products rescales exactly under division. -/
theorem Covers.div_product_sum {δ t : ℝ} {A : Finset ℝ} (ht : 0 < t)
    {m : ℕ} {cc : Fin m → ℝ} (hcov : Covers δ (↑(A * A + A * A) : Set ℝ) cc) :
    Covers (δ / t ^ 2)
      (↑((A.image (fun a => a / t)) * (A.image (fun a => a / t)) +
        (A.image (fun a => a / t)) * (A.image (fun a => a / t))) : Set ℝ)
      (fun j => cc j / t ^ 2) := by
  classical
  intro x hx
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
  obtain ⟨a', ha', b', hb', rfl⟩ := Finset.mem_mul.mp hu
  obtain ⟨c', hc', d', hd', rfl⟩ := Finset.mem_mul.mp hv
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hd'
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov (Finset.add_mem_add
    (Finset.mul_mem_mul ha hb) (Finset.mul_mem_mul hc hd)))
  refine Set.mem_iUnion.mpr ⟨j, ?_⟩
  change dist (a / t * (b / t) + c / t * (d / t)) (cc j / t ^ 2) ≤ δ / t ^ 2
  have hid : a / t * (b / t) + c / t * (d / t) - cc j / t ^ 2 =
      (a * b + c * d - cc j) / t ^ 2 := by field_simp
  rw [Real.dist_eq, hid, abs_div, abs_of_pos (by positivity : 0 < t ^ 2)]
  exact div_le_div_of_nonneg_right (show |a * b + c * d - cc j| ≤ δ by
    simpa only [Metric.mem_closedBall, Real.dist_eq] using hj) (sq_nonneg t)

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealFiniteFrostman.div_image, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealNormalization.lean:12-37, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

/-- Division by a number at most one preserves normalized Frostman bounds
at scales whose inverse images are above the original cutoff. -/
theorem RealFiniteFrostman.div_image {δ ρ C σ t : ℝ} {A : Finset ℝ}
    (hA : RealFiniteFrostman δ C σ A) (hδ : 0 < δ) (ht : 0 < t) (ht1 : t ≤ 1)
    (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hscale : δ ≤ t * ρ) :
    RealFiniteFrostman ρ C σ (A.image (fun a => a / t)) := by
  classical
  intro x r hr
  have htr : δ ≤ t * r := hscale.trans (mul_le_mul_of_nonneg_left hr ht.le)
  have hrpos : 0 < r := by nlinarith
  have hinj : Function.Injective (fun a : ℝ => a / t) := by
    intro a b hab
    exact (div_left_inj' ht.ne').mp hab
  have hcap (a : ℝ) : dist (a / t) x ≤ r ↔ dist a (t * x) ≤ t * r := by
    have hid : dist (a / t) x = dist a (t * x) / t := by
      rw [Real.dist_eq, Real.dist_eq,
        show a / t - x = (a - t * x) / t by field_simp, abs_div, abs_of_pos ht]
    rw [hid, div_le_iff₀ ht]
    constructor <;> intro hh <;> nlinarith
  rw [Finset.filter_image]
  simp_rw [hcap]
  rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj]
  have hc := hA (t * x) (t * r) htr
  exact hc.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by nlinarith : t * r ≤ r) hσ) hC)
    (Nat.cast_nonneg _))

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.product_normalized_mesh_upper, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ProductNormalizationNumerics.lean:10-20, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

theorem product_normalized_mesh_upper {δ κ t : ℝ} (hδ : 0 < δ) (ht : 0 < t)
    (hsize : δ ^ (100 * κ) ≤ t) :
    δ / t ^ 2 ≤ δ ^ (1 - 200 * κ) := by
  have hq := Real.rpow_pos_of_pos hδ (100 * κ)
  calc
    δ / t ^ 2 ≤ δ / (δ ^ (100 * κ)) ^ 2 := by gcongr
    _ = δ ^ (1 - 200 * κ) := by
      rw [pow_two, ← Real.rpow_add hδ, Real.rpow_sub hδ, Real.rpow_one]
      congr 2
      congr 1
      ring

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.real_covering_subset_card, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/PinnedCoarseSubset.lean:14-34, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

theorem real_covering_subset_card (A B : Finset ℝ) {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 ≤ ρ)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b)
    (hcov : ∀ a ∈ A, ∃ b ∈ B, dist a b ≤ ρ) :
    (A.card : ℝ) ≤ (2 * ρ / δ + 2) * (B.card : ℝ) := by
  classical
  let F (b : ℝ) := A.filter (fun a => dist a b ≤ ρ)
  have hsub : A ⊆ B.biUnion F := by
    intro a ha
    obtain ⟨b, hb, hab⟩ := hcov a ha
    exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_filter.mpr ⟨ha, hab⟩⟩
  have hcount (b : ℝ) : ((F b).card : ℝ) ≤ 2 * ρ / δ + 2 := by
    have hh := real_separated_ball_card hδ hρ (F b)
      (fun a ha c hc hne => hsep a (Finset.mem_filter.mp ha).1 c (Finset.mem_filter.mp hc).1 hne)
      (fun a ha => (Finset.mem_filter.mp ha).2)
    have hh' := (le_div_iff₀ hδ).mpr hh
    convert hh' using 1 <;> field_simp
  calc
    (A.card : ℝ) ≤ ((B.biUnion F).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ b ∈ B, ((F b).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ b ∈ B, (2 * ρ / δ + 2) := Finset.sum_le_sum (fun b hb => hcount b)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.real_pinned_coarse_subset, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/PinnedCoarseSubset.lean:36-71, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

/-- A prescribed point can be retained when passing to a coarser net. -/
theorem real_pinned_coarse_subset (A : Finset ℝ) {δ ρ p : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (hp : p ∈ A) (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b) :
    ∃ B : Finset ℝ, B ⊆ A ∧ p ∈ B ∧
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → ρ ≤ dist a b) ∧
      (A.card : ℝ) ≤ (2 * ρ / δ + 2) * (B.card : ℝ) := by
  classical
  let U := A.filter (fun a => ρ ≤ dist a p)
  obtain ⟨n, cc, hcU, hccsep, hcov⟩ := exists_separated_cover U.finite_toSet.totallyBounded hρ
  let B := insert p (Finset.univ.image cc)
  have hBA : B ⊆ A := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hp
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
      exact (Finset.mem_filter.mp (hcU i)).1
  have hBp : p ∈ B := Finset.mem_insert_self _ _
  have hBsep : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → ρ ≤ dist a b := by
    intro a ha b hb hne
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (hne rfl).elim
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
        simpa only [dist_comm] using (Finset.mem_filter.mp (hcU i)).2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (Finset.mem_filter.mp (hcU i)).2
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
        exact (hccsep i j (fun hij => hne (hij ▸ rfl))).le
  have hcover : ∀ a ∈ A, ∃ b ∈ B, dist a b ≤ ρ := by
    intro a ha
    by_cases hfar : ρ ≤ dist a p
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (Finset.mem_filter.mpr ⟨ha, hfar⟩))
      exact ⟨cc i, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩), hi⟩
    · exact ⟨p, hBp, (lt_of_not_ge hfar).le⟩
  exact ⟨B, hBA, hBp, hBsep, real_covering_subset_card A B hδ hρ.le hsep hcover⟩

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.relative_normalized_bounds, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RelativeNormalizationNumerics.lean:11-35, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

theorem relative_normalized_bounds {δ ρ κ g α : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hρ : 0 < ρ) (hupper : ρ ≤ δ ^ (1 - 200 * κ))
    (hκ : 0 < κ) (hg : 0 < g) (hg1 : g ≤ 1) (hκg : κ ≤ g / 10000)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    δ ^ (-(102 * κ)) ≤ ρ ^ (-g) ∧
    δ ^ (-α - κ) ≤ ρ ^ (-α - g) ∧
    δ ^ (-κ) ≤ ρ ^ (-g) * δ ^ (101 * κ) := by
  have hkg := mul_le_mul_of_nonneg_left hg1 hκ.le
  have hka := mul_le_mul_of_nonneg_left hα1 hκ.le
  have hfirst : δ ^ (-(102 * κ)) ≤ ρ ^ (-g) := by
    calc
      _ ≤ δ ^ ((1 - 200 * κ) * (-g)) :=
        Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by nlinarith)
      _ = (δ ^ (1 - 200 * κ)) ^ (-g) := Real.rpow_mul hδ.le _ _
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hρ hupper (by linarith)
  refine ⟨hfirst, ?_, ?_⟩
  · calc
      _ ≤ δ ^ ((1 - 200 * κ) * (-α - g)) :=
        Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by nlinarith)
      _ = (δ ^ (1 - 200 * κ)) ^ (-α - g) := Real.rpow_mul hδ.le _ _
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hρ hupper (by linarith)
  · calc
      δ ^ (-κ) = δ ^ (-(102 * κ)) * δ ^ (101 * κ) := by
        rw [← Real.rpow_add hδ]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hfirst (Real.rpow_nonneg hδ.le _)

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.grid_power_lower, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ProductSumNumerics.lean:22-31, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

theorem grid_power_lower {δ η σ C G : ℝ} (hδ : 0 < δ) (hG : 0 ≤ G)
    (hC : C ≤ δ ^ (-η)) (hcount : 1 ≤ G * C * δ ^ σ) :
    δ ^ (η - σ) ≤ G := by
  have hh : 1 ≤ G * δ ^ (σ - η) := by
    calc 1 ≤ G * C * δ ^ σ := hcount
      _ ≤ G * δ ^ (-η) * δ ^ σ := by gcongr
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hδ]; congr 2; ring
  have hm := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hδ.le (η - σ))
  have hid : δ ^ (σ - η) * δ ^ (η - σ) = 1 := by rw [← Real.rpow_add hδ]; simp
  simpa only [one_mul, mul_assoc, hid, mul_one] using hm

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealFiniteFrostman.card_power_lower, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RectangularNumerics.lean:10-21, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

/-- A nonempty normalized Frostman set has the expected cardinality lower bound. -/
theorem RealFiniteFrostman.card_power_lower {δ κ C σ : ℝ} {B : Finset ℝ}
    (hBF : RealFiniteFrostman δ C σ B) (hδ : 0 < δ) (hB : B.Nonempty)
    (hC : C ≤ δ ^ (-κ)) : δ ^ (κ - σ) ≤ (B.card : ℝ) := by
  classical
  obtain ⟨b, hb⟩ := hB
  have hpoint : b ∈ B.filter (fun x => dist x b ≤ δ) := Finset.mem_filter.mpr ⟨hb, by simpa using hδ.le⟩
  have hc : (1 : ℝ) ≤ (B.filter (fun x => dist x b ≤ δ)).card := by
    exact_mod_cast Finset.one_le_card.mpr ⟨b, hpoint⟩
  have hh := hc.trans (hBF b δ le_rfl)
  apply grid_power_lower hδ (Nat.cast_nonneg _) hC
  nlinarith

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealFiniteFrostman.grid_card_lower, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GridFrostmanLower.lean:12-33, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

/-- The number of occupied grid cells has the usual Frostman lower bound. -/
theorem RealFiniteFrostman.grid_card_lower {δ C σ : ℝ} {A : Finset ℝ}
    (hAF : RealFiniteFrostman δ C σ A) (hδ : 0 < δ) (hA : A.Nonempty) :
    1 ≤ ((A.image (realGridIndex δ)).card : ℝ) * C * δ ^ σ := by
  classical
  let G := A.image (realGridIndex δ)
  let e := Fintype.equivFin G
  let cc (i : Fin (Fintype.card G)) := δ * ((e.symm i).1 : ℝ)
  have hcov : Covers δ (↑A : Set ℝ) cc := by
    intro a ha
    have hag : realGridIndex δ a ∈ G := Finset.mem_image.mpr ⟨a, ha, rfl⟩
    refine Set.mem_iUnion.mpr ⟨e ⟨realGridIndex δ a, hag⟩, ?_⟩
    change dist a (δ * ((e.symm (e ⟨realGridIndex δ a, hag⟩)).1 : ℝ)) ≤ δ
    rw [Equiv.symm_apply_apply, Real.dist_eq, abs_of_nonneg (realGridIndex_error hδ a).1]
    exact (realGridIndex_error hδ a).2.le
  have hcount := Submission.Obl.br3_bourgain_subset_projection.Dichotomy.card_le_cover_mul_fiber_bound A id
    (show Covers δ (id '' (↑A : Set ℝ)) cc by simpa only [Set.image_id] using hcov)
    (fun i => hAF (cc i) δ le_rfl)
  rw [Fintype.card_coe] at hcount
  have hAp : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  apply (mul_le_mul_iff_left₀ hAp).mp
  convert hcount using 1 <;> ring

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.fourProductDifference, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/HalfRatioProjection.lean:12-13, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

noncomputable def fourProductDifference (A : Finset ℝ) : Finset ℝ :=
  ((A * A - A * A) + (A * A - A * A)) + ((A * A - A * A) + (A * A - A * A))

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.Covers.of_real_sum_left, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RingCoverDichotomy.lean:13-20, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

theorem Covers.of_real_sum_left {δ a : ℝ} {A B : Finset ℝ} (ha : a ∈ A)
    {m : ℕ} {cc : Fin m → ℝ} (h : Covers δ (↑(A + B) : Set ℝ) cc) :
    Covers δ (↑B : Set ℝ) (fun j => cc j - a) := by
  intro b hb
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (h (Finset.add_mem_add ha hb))
  refine Set.mem_iUnion.mpr ⟨j, ?_⟩
  simpa only [Metric.mem_closedBall, Real.dist_eq,
    show b - (cc j - a) = a + b - cc j by ring] using hj

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.LargeDenominatorRatios, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/DenseRatioProducts.lean:12-13, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

def LargeDenominatorRatios (q : ℝ) (A : Finset ℝ) : Set ℝ :=
  {t | ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, q ≤ |c - d| ∧ t = (a - b) / (c - d)}

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.Covers.ratio_projection, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/DenseRatioProducts.lean:15-46, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

theorem Covers.ratio_projection {δ q : ℝ} (hδ : 0 ≤ δ) (hq : 0 < q)
    {A : Finset ℝ} {t : ℝ} (ht : t ∈ LargeDenominatorRatios q A)
    {m : ℕ} {cc : Fin m → ℝ}
    (hcov : Covers δ (↑((A * A - A * A) + (A * A - A * A)) : Set ℝ) cc) :
    ∃ centers : Fin m → ℝ,
      Covers (δ / q) ((fun p : ℝ × ℝ => p.1 + t * p.2) ''
        (↑(A ×ˢ A) : Set (ℝ × ℝ))) centers := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hden, rfl⟩ := ht
  have hdenp : 0 < |c - d| := hq.trans_le hden
  have hne : c - d ≠ 0 := abs_pos.mp hdenp
  refine ⟨fun j => cc j / (c - d), ?_⟩
  rintro z ⟨p, hp, rfl⟩
  have hp' := Finset.mem_product.mp hp
  have hmem : (c - d) * (p.1 + (a - b) / (c - d) * p.2) ∈
      (A * A - A * A) + (A * A - A * A) := by
    have hid : (c - d) * (p.1 + (a - b) / (c - d) * p.2) =
        (c * p.1 - d * p.1) + (a * p.2 - b * p.2) := by field_simp
    rw [hid]
    exact Finset.add_mem_add
      (Finset.sub_mem_sub (Finset.mul_mem_mul hc hp'.1) (Finset.mul_mem_mul hd hp'.1))
      (Finset.sub_mem_sub (Finset.mul_mem_mul ha hp'.2) (Finset.mul_mem_mul hb hp'.2))
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov hmem)
  refine Set.mem_iUnion.mpr ⟨j, ?_⟩
  change dist (p.1 + (a - b) / (c - d) * p.2) (cc j / (c - d)) ≤ δ / q
  have hid : p.1 + (a - b) / (c - d) * p.2 - cc j / (c - d) =
      ((c - d) * (p.1 + (a - b) / (c - d) * p.2) - cc j) / (c - d) := by
    field_simp
  rw [Real.dist_eq, hid, abs_div]
  exact (div_le_div_of_nonneg_right (show |(c - d) *
    (p.1 + (a - b) / (c - d) * p.2) - cc j| ≤ δ by
      simpa only [Metric.mem_closedBall, Real.dist_eq] using hj) hdenp.le).trans
        (div_le_div_of_nonneg_left hδ hq hden)

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.LargeDenominatorRatios.finite, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RatioDichotomy.lean:11-20, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

theorem LargeDenominatorRatios.finite (q : ℝ) (A : Finset ℝ) :
    (LargeDenominatorRatios q A).Finite := by
  classical
  let P := ((A ×ˢ A) ×ˢ (A ×ˢ A)).image
    (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1.1 - p.1.2) / (p.2.1 - p.2.2))
  apply P.finite_toSet.subset
  rintro t ⟨a, ha, b, hb, c, hc, d, hd, hcd, rfl⟩
  exact Finset.mem_image.mpr ⟨((a, b), (c, d)),
    Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩,
      Finset.mem_product.mpr ⟨hc, hd⟩⟩, rfl⟩

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.LargeDenominatorRatios.zero_one, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RatioDichotomy.lean:22-28, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

theorem LargeDenominatorRatios.zero_one {q : ℝ} (hq : 0 < q) {A : Finset ℝ}
    (hpair : ∃ c ∈ A, ∃ d ∈ A, q ≤ |c - d|) :
    (0 : ℝ) ∈ LargeDenominatorRatios q A ∧ (1 : ℝ) ∈ LargeDenominatorRatios q A := by
  obtain ⟨c, hc, d, hd, hcd⟩ := hpair
  have hne : c - d ≠ 0 := abs_pos.mp (hq.trans_le hcd)
  exact ⟨⟨c, hc, c, hc, c, hc, d, hd, hcd, by simp⟩,
    ⟨c, hc, d, hd, c, hc, d, hd, hcd, by simp [hne]⟩⟩

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.half_invariant_dense, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/HalfEscape.lean:10-41, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

/-- Approximate invariance under the two contractions generating the unit
interval forces density in that interval. -/
theorem half_invariant_dense {T : Set ℝ} (hTc : IsCompact T) (hT : T.Nonempty)
    {h : ℝ}
    (hinv : ∀ r ∈ T, ∀ b : ℝ, b = 0 ∨ b = 1 →
      ∃ s ∈ T, dist ((r + b) / 2) s ≤ h) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ s ∈ T, dist x s ≤ 2 * h := by
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
    (Metric.continuous_infDist_pt T).continuousOn
  have hmax' := isMaxOn_iff.mp hmax
  obtain ⟨b, y, hb, hy, hxy⟩ : ∃ b y : ℝ, (b = 0 ∨ b = 1) ∧
      y ∈ Set.Icc (0 : ℝ) 1 ∧ x₀ = (y + b) / 2 := by
    by_cases hx : x₀ ≤ 1 / 2
    · exact ⟨0, 2 * x₀, Or.inl rfl, ⟨by linarith [hx₀.1], by linarith⟩, by ring⟩
    · exact ⟨1, 2 * x₀ - 1, Or.inr rfl, ⟨by linarith, by linarith [hx₀.2]⟩, by ring⟩
  obtain ⟨r, hr, hyr⟩ := hTc.exists_infDist_eq_dist hT y
  obtain ⟨s, hs, hzs⟩ := hinv r hr b hb
  have hdist : dist x₀ ((r + b) / 2) = dist y r / 2 := by
    rw [hxy, Real.dist_eq, Real.dist_eq, ← sub_div, abs_div]
    norm_num
  have hbound : Metric.infDist x₀ T ≤ Metric.infDist x₀ T / 2 + h := by
    calc Metric.infDist x₀ T ≤ dist x₀ s := Metric.infDist_le_dist_of_mem hs
      _ ≤ dist x₀ ((r + b) / 2) + dist ((r + b) / 2) s := dist_triangle _ _ _
      _ ≤ dist y r / 2 + h := by rw [hdist]; linarith
      _ = Metric.infDist y T / 2 + h := by rw [hyr]
      _ ≤ Metric.infDist x₀ T / 2 + h := by linarith [hmax' y hy]
  intro x hx
  obtain ⟨s, hs, hxs⟩ := hTc.exists_infDist_eq_dist hT x
  refine ⟨s, hs, ?_⟩
  rw [← hxs]
  linarith [hmax' x hx]

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.exists_half_escape, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/HalfEscape.lean:43-55, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

theorem exists_half_escape {T : Set ℝ} (hTc : IsCompact T) (hT : T.Nonempty)
    {h : ℝ} (hgap : ∃ x ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ T, 2 * h < dist x s) :
    ∃ r ∈ T, ∃ b : ℝ, (b = 0 ∨ b = 1) ∧ ∀ s ∈ T, h < dist ((r + b) / 2) s := by
  classical
  by_contra hn
  push Not at hn
  have hinv : ∀ r ∈ T, ∀ b : ℝ, b = 0 ∨ b = 1 →
      ∃ s ∈ T, dist ((r + b) / 2) s ≤ h := by
    intro r hr b hb
    exact hn r hr b hb
  obtain ⟨x, hx, hfar⟩ := hgap
  obtain ⟨s, hs, hxs⟩ := half_invariant_dense hTc hT hinv x hx
  exact (not_lt_of_ge hxs) (hfar s hs)

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.bounded_large_ratio_dichotomy, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/BoundedRatioDichotomy.lean:10-50, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

/-- The escaping ratio may be chosen in the unit interval. This controls
the diameter of the numerator projection in the product sumset. -/
theorem bounded_large_ratio_dichotomy {q h : ℝ} (hq : 0 < q) (A : Finset ℝ)
    (hpair : ∃ c ∈ A, ∃ d ∈ A, q ≤ |c - d|) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ LargeDenominatorRatios q A,
      t ∈ Set.Icc (0 : ℝ) 1 ∧ dist t x ≤ 2 * h) ∨
    ∃ r ∈ LargeDenominatorRatios q A, r ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ b : ℝ, (b = 0 ∨ b = 1) ∧
        ∀ s ∈ LargeDenominatorRatios q A, h < dist ((r + b) / 2) s := by
  classical
  let T := LargeDenominatorRatios q A ∩ Set.Icc (0 : ℝ) 1
  have h01 := LargeDenominatorRatios.zero_one hq hpair
  have hT0 : (0 : ℝ) ∈ T := ⟨h01.1, by constructor <;> norm_num⟩
  have hT1 : (1 : ℝ) ∈ T := ⟨h01.2, by constructor <;> norm_num⟩
  by_cases hdense : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ T, dist t x ≤ 2 * h
  · exact Or.inl (fun x hx => by
      obtain ⟨t, ht, htx⟩ := hdense x hx
      exact ⟨t, ht.1, ht.2, htx⟩)
  · right
    push Not at hdense
    obtain ⟨x, hx, hfar⟩ := hdense
    obtain ⟨r, hr, b, hb, hescape⟩ := exists_half_escape
      ((LargeDenominatorRatios.finite q A).inter_of_left _).isCompact ⟨0, hT0⟩
      ⟨x, hx, fun s hs => by simpa only [dist_comm] using hfar s hs⟩
    refine ⟨r, hr.1, hr.2, b, hb, ?_⟩
    have hy : (r + b) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
      rcases hb with rfl | rfl <;> constructor <;> linarith [hr.2.1, hr.2.2]
    intro s hs
    by_cases hs0 : 0 ≤ s
    · by_cases hs1 : s ≤ 1
      · exact hescape s ⟨hs, hs0, hs1⟩
      · have hdist : dist ((r + b) / 2) 1 ≤ dist ((r + b) / 2) s := by
          rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith [hy.2]),
            abs_of_nonpos (by linarith [hy.2])]
          linarith
        exact (hescape 1 hT1).trans_le hdist
    · have hdist : dist ((r + b) / 2) 0 ≤ dist ((r + b) / 2) s := by
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith [hy.1]),
          abs_of_nonneg (by linarith [hy.1])]
        linarith
      exact (hescape 0 hT0).trans_le hdist

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.IndexedRealFrostman, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/SlopeDirections.lean:62-65, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

def IndexedRealFrostman {I : Type*} [Fintype I] (δ C : ℝ) (t : I → ℝ) : Prop :=
  ∀ x r : ℝ, δ ≤ r →
    ((Finset.univ.filter (fun i => dist (t i) x ≤ r)).card : ℝ) ≤
      C * r * (Fintype.card I : ℝ)

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.perturbed_grid_frostman, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/DenseSlopes.lean:10-53, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

theorem perturbed_grid_frostman {δ : ℝ} {N : ℕ} (hδ : 0 < δ) (hN : 0 < N)
    (hδN : 1 ≤ δ * (N : ℝ)) (t : Fin N → ℝ)
    (hclose : ∀ i, dist (t i) ((i : ℕ) / (N : ℝ)) ≤ δ) :
    IndexedRealFrostman δ 5 t := by
  classical
  intro x r hr
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let S := Finset.univ.filter (fun i => dist (t i) x ≤ r)
  by_cases hS : S.Nonempty
  · let a := S.min' hS
    let b := S.max' hS
    have ha : a ∈ S := S.min'_mem hS
    have hb : b ∈ S := S.max'_mem hS
    have hab : a ≤ b := S.min'_le_max' hS
    have hsub : S ⊆ Finset.Icc a b := by
      intro i hi
      exact Finset.mem_Icc.mpr ⟨S.min'_le i hi, S.le_max' i hi⟩
    have hcard : (S.card : ℝ) ≤ (b : ℕ) + 1 - (a : ℕ) := by
      have hh := Finset.card_le_card hsub
      rw [Fin.card_Icc] at hh
      have hle : (a : ℕ) ≤ (b : ℕ) + 1 := by exact Nat.le_succ_of_le hab
      exact_mod_cast hh
    have hga : dist ((a : ℕ) / (N : ℝ)) x ≤ δ + r := by
      calc dist ((a : ℕ) / (N : ℝ)) x ≤ dist ((a : ℕ) / (N : ℝ)) (t a) + dist (t a) x :=
          dist_triangle _ _ _
        _ ≤ δ + r := add_le_add (by simpa only [dist_comm] using hclose a) (Finset.mem_filter.mp ha).2
    have hgb : dist ((b : ℕ) / (N : ℝ)) x ≤ δ + r := by
      calc dist ((b : ℕ) / (N : ℝ)) x ≤ dist ((b : ℕ) / (N : ℝ)) (t b) + dist (t b) x :=
          dist_triangle _ _ _
        _ ≤ δ + r := add_le_add (by simpa only [dist_comm] using hclose b) (Finset.mem_filter.mp hb).2
    have hgap : ((b : ℕ) : ℝ) - (a : ℕ) ≤ (2 * (δ + r)) * (N : ℝ) := by
      have ha' := abs_le.mp (show |(a : ℕ) / (N : ℝ) - x| ≤ δ + r by simpa only [Real.dist_eq] using hga)
      have hb' := abs_le.mp (show |(b : ℕ) / (N : ℝ) - x| ≤ δ + r by simpa only [Real.dist_eq] using hgb)
      have hh : (b : ℕ) / (N : ℝ) - (a : ℕ) / (N : ℝ) ≤ 2 * (δ + r) := by linarith
      rw [← sub_div, div_le_iff₀ hNr] at hh
      exact hh
    have hdr := mul_le_mul_of_nonneg_right hr hNr.le
    change (S.card : ℝ) ≤ 5 * r * (Fintype.card (Fin N) : ℝ)
    rw [Fintype.card_fin]
    nlinarith
  · change (S.card : ℝ) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero]
    have hrp : 0 < r := hδ.trans_le hr
    positivity

end Submission.Obl.br3_bourgain_subset_projection.SP

