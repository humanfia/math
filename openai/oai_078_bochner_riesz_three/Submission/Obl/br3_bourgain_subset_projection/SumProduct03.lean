import Submission.Obl.br3_bourgain_subset_projection.SumProduct02

noncomputable section

set_option linter.unusedVariables false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.product_filter_card_eq_sum, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/NearFarCounting.lean:22-28, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

/-- Counting a relation on a product is equivalent to summing its fiber sizes. -/
theorem product_filter_card_eq_sum {I J : Type*} [Fintype I] [Fintype J] (R : I → J → Prop) :
    ((Finset.univ.filter (fun p : I × J => R p.1 p.2)).card : ℝ) =
      ∑ i, ((Finset.univ.filter (R i)).card : ℝ) := by
  classical
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Fintype.sum_prod_type]

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.finset_subtype_filter_card, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RatioGapFrostman.lean:13-16, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

theorem finset_subtype_filter_card {X : Type*} (A : Finset X) (P : X → Prop) :
    (Finset.univ.filter (fun x : A => P x)).card = (A.filter P).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_coe_sort A (fun x => if P x then (1 : ℕ) else 0)

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.real_separated_affine_window, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealSeparatedCounts.lean:46-65, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

/-- A narrow affine window contains few separated scalars when its slope
is bounded away from zero. -/
theorem real_separated_affine_window {δ q a b : ℝ} (hδ : 0 < δ) (hq : 0 < q) (hq1 : q ≤ 1)
    (ha : q ≤ |a|) (S : Finset ℝ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y)
    (hwindow : ∀ x ∈ S, |a * x + b| ≤ 2 * δ) :
    q * (S.card : ℝ) ≤ 6 := by
  have hap : 0 < |a| := hq.trans_le ha
  have hane : a ≠ 0 := abs_pos.mp hap
  have hball (x : ℝ) (hx : x ∈ S) : dist x (-b / a) ≤ 2 * δ / q := by
    rw [Real.dist_eq, show x - -b / a = (a * x + b) / a by field_simp; ring, abs_div]
    exact (div_le_div_of_nonneg_right (hwindow x hx) (abs_nonneg a)).trans
      (div_le_div_of_nonneg_left (by positivity) hq ha)
  have hh := real_separated_ball_card hδ (by positivity) S hsep hball
  have hm := mul_le_mul_of_nonneg_right hh hq.le
  have hid : (2 * (2 * δ / q) + 2 * δ) * q = (4 + 2 * q) * δ := by field_simp; ring
  rw [hid] at hm
  have hfinal : (q * (S.card : ℝ)) * δ ≤ 6 * δ := by
    nlinarith [mul_le_mul_of_nonneg_left hq1 hδ.le]
  exact (mul_le_mul_iff_left₀ hδ).mp hfinal

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.real_separated_two_radius_card, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealSeparatedCounts.lean:40-44, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

theorem real_separated_two_radius_card {δ c : ℝ} (hδ : 0 < δ) (S : Finset ℝ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y)
    (hball : ∀ x ∈ S, dist x c ≤ 2 * δ) : (S.card : ℝ) ≤ 6 := by
  have hh := real_separated_ball_card hδ (by positivity) S hsep hball
  nlinarith

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.triple_filter_card_reordered, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ThreeSumWindow.lean:14-21, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

/-- Reorder a finite three-variable count to expose its last-variable fibers. -/
theorem triple_filter_card_reordered {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (R : I → J → K → Prop) :
    ((Finset.univ.filter (fun p : I × J × K => R p.1 p.2.1 p.2.2)).card : ℝ) =
      ∑ i : I, ∑ k : K, ((Finset.univ.filter (fun j => R i j k)).card : ℝ) := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.three_sum_window_card, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ThreeSumWindow.lean:23-129, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

/-- Three approximate sums determine an output point and both intermediate
coordinates with bounded multiplicity. -/
theorem three_sum_window_card (V A B : Finset ℝ) (a b : V → ℝ)
    {δ c t z₁ z₂ z₃ : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hct : c ≤ t) (ht1 : t ≤ 1)
    (hVsep : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → δ ≤ dist x y)
    (hAsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ dist x y)
    (hBsep : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → δ ≤ dist x y)
    (hrep : ∀ v : V, a v + t * b v = (v : ℝ)) :
    c * ((Finset.univ.filter (fun p : V × A × B =>
      dist (a p.1 + t * (p.2.2 : ℝ)) z₁ ≤ δ ∧
      dist ((p.2.1 : ℝ) + t * (p.2.2 : ℝ)) z₂ ≤ δ ∧
      dist ((p.2.1 : ℝ) + t * b p.1) z₃ ≤ δ)).card : ℝ) ≤ 288 := by
  classical
  have ht : 0 < t := hc.trans_le hct
  have hc1 : c ≤ 1 := hct.trans ht1
  let W (v : V) (x : A) (y : B) : Prop :=
    dist (a v + t * (y : ℝ)) z₁ ≤ δ ∧
      dist ((x : ℝ) + t * (y : ℝ)) z₂ ≤ δ ∧ dist ((x : ℝ) + t * b v) z₃ ≤ δ
  have himp (v : V) (x : A) (y : B) (hw : W v x y) : dist (v : ℝ) (z₁ - z₂ + z₃) ≤ 3 * δ := by
    have h₁ := abs_le.mp (show |a v + t * (y : ℝ) - z₁| ≤ δ by simpa only [Real.dist_eq] using hw.1)
    have h₂ := abs_le.mp (show |(x : ℝ) + t * (y : ℝ) - z₂| ≤ δ by simpa only [Real.dist_eq] using hw.2.1)
    have h₃ := abs_le.mp (show |(x : ℝ) + t * b v - z₃| ≤ δ by simpa only [Real.dist_eq] using hw.2.2)
    rw [← hrep v, Real.dist_eq, abs_le]
    constructor <;> nlinarith
  have hAwindow (y : B) :
      ((Finset.univ.filter (fun x : A => dist ((x : ℝ) + t * (y : ℝ)) z₂ ≤ δ)).card : ℝ) ≤ 6 := by
    rw [finset_subtype_filter_card A (fun x : ℝ => dist (x + t * (y : ℝ)) z₂ ≤ δ)]
    apply real_separated_two_radius_card hδ _
      (fun x hx x' hx' hne => hAsep x (Finset.mem_filter.mp hx).1 x' (Finset.mem_filter.mp hx').1 hne)
    intro x hx
    have hh := (Finset.mem_filter.mp hx).2
    have hid : dist x (z₂ - t * (y : ℝ)) = dist (x + t * (y : ℝ)) z₂ := by
      rw [Real.dist_eq, Real.dist_eq]
      congr 1
      ring
    rw [hid]
    linarith
  have hBwindow (v : V) :
      ((Finset.univ.filter (fun y : B => dist (a v + t * (y : ℝ)) z₁ ≤ δ)).card : ℝ) ≤ 6 / c := by
    rw [finset_subtype_filter_card B (fun y : ℝ => dist (a v + t * y) z₁ ≤ δ)]
    apply (le_div_iff₀ hc).mpr
    have hh := real_separated_affine_window hδ hc hc1
      (a := t) (b := a v - z₁) (by simpa only [abs_of_pos ht] using hct)
      (B.filter (fun y => dist (a v + t * y) z₁ ≤ δ))
      (fun y hy y' hy' hne => hBsep y (Finset.mem_filter.mp hy).1 y' (Finset.mem_filter.mp hy').1 hne)
      (by
        intro y hy
        have hwin := (Finset.mem_filter.mp hy).2
        have hid : |t * y + (a v - z₁)| = dist (a v + t * y) z₁ := by
          rw [Real.dist_eq]
          congr 1
          ring
        rw [hid]
        linarith)
    simpa only [mul_comm] using hh
  have hlocal (v : V) (y : B) : ((Finset.univ.filter (fun x : A => W v x y)).card : ℝ) ≤
      if dist (a v + t * (y : ℝ)) z₁ ≤ δ then 6 else 0 := by
    by_cases hy : dist (a v + t * (y : ℝ)) z₁ ≤ δ
    · rw [if_pos hy]
      have hsub : Finset.univ.filter (fun x : A => W v x y) ⊆
          Finset.univ.filter (fun x : A => dist ((x : ℝ) + t * (y : ℝ)) z₂ ≤ δ) := by
        intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.2.1⟩
      exact (show ((Finset.univ.filter (fun x : A => W v x y)).card : ℝ) ≤
        ((Finset.univ.filter (fun x : A => dist ((x : ℝ) + t * (y : ℝ)) z₂ ≤ δ)).card : ℝ) by
          exact_mod_cast Finset.card_le_card hsub).trans (hAwindow y)
    · simp only [W, hy, false_and, Finset.filter_false, Finset.card_empty, Nat.cast_zero, ite_false, le_refl]
  have hrow (v : V) : (∑ y : B, ((Finset.univ.filter (fun x : A => W v x y)).card : ℝ)) ≤
      if dist (v : ℝ) (z₁ - z₂ + z₃) ≤ 3 * δ then 36 / c else 0 := by
    by_cases hv : dist (v : ℝ) (z₁ - z₂ + z₃) ≤ 3 * δ
    · rw [if_pos hv]
      calc
        _ ≤ ∑ y : B, if dist (a v + t * (y : ℝ)) z₁ ≤ δ then (6 : ℝ) else 0 :=
          Finset.sum_le_sum (fun y _ => hlocal v y)
        _ = ((Finset.univ.filter (fun y : B => dist (a v + t * (y : ℝ)) z₁ ≤ δ)).card : ℝ) * 6 := by
          rw [← Finset.sum_filter]
          simp
        _ ≤ (6 / c) * 6 := mul_le_mul_of_nonneg_right (hBwindow v) (by norm_num)
        _ = _ := by ring
    · rw [if_neg hv]
      have hempty (y : B) : Finset.univ.filter (fun x : A => W v x y) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro x hx
        exact hv (himp v x y (Finset.mem_filter.mp hx).2)
      simp only [hempty, Finset.card_empty, Nat.cast_zero, Finset.sum_const_zero, le_refl]
  have hVwindow :
      ((Finset.univ.filter (fun v : V => dist (v : ℝ) (z₁ - z₂ + z₃) ≤ 3 * δ)).card : ℝ) ≤ 8 := by
    rw [finset_subtype_filter_card V (fun v : ℝ => dist v (z₁ - z₂ + z₃) ≤ 3 * δ)]
    have hh := real_separated_ball_card hδ (by positivity : 0 ≤ 3 * δ)
      (V.filter (fun v => dist v (z₁ - z₂ + z₃) ≤ 3 * δ))
      (fun x hx y hy hne => hVsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne)
      (fun v hv => (Finset.mem_filter.mp hv).2)
    nlinarith
  have htotal : ((Finset.univ.filter (fun p : V × A × B => W p.1 p.2.1 p.2.2)).card : ℝ) ≤ 288 / c := by
    calc
      _ = ∑ v : V, ∑ y : B, ((Finset.univ.filter (fun x : A => W v x y)).card : ℝ) := by
        simpa only [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum,
          Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using triple_filter_card_reordered W
      _ ≤ ∑ v : V, if dist (v : ℝ) (z₁ - z₂ + z₃) ≤ 3 * δ then (36 / c) else 0 :=
        Finset.sum_le_sum (fun v _ => hrow v)
      _ = ((Finset.univ.filter (fun v : V => dist (v : ℝ) (z₁ - z₂ + z₃) ≤ 3 * δ)).card : ℝ) * (36 / c) := by
        rw [← Finset.sum_filter]
        simp
      _ ≤ 8 * (36 / c) := mul_le_mul_of_nonneg_right hVwindow (by positivity)
      _ = _ := by ring
  have hh := (le_div_iff₀ hc).mp htotal
  simpa only [mul_comm, W] using hh

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.projection_cover_of_many_paths, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ProjectionFromPaths.lean:17-110, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

/-- Many paths between every retained pair transfer a small restricted
projection cover to a small full Cartesian projection cover. -/
theorem projection_cover_of_many_paths (A B : Finset ℝ) (R : A → B → Prop)
    (X : Finset A) (Y : Finset B) {δ c t p₀ : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (hct : c ≤ t) (ht1 : t ≤ 1)
    (hAsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ dist x y)
    (hBsep : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → δ ≤ dist x y)
    (hpaths : ∀ x ∈ X, ∀ b ∈ Y, p₀ * (A.card : ℝ) * (B.card : ℝ) ≤
      ((graphThreePaths R x b).card : ℝ))
    {m : ℕ} (cc : Fin m → ℝ)
    (hcover : Covers δ ((fun q : A × B => (q.1 : ℝ) + t * (q.2 : ℝ)) ''
      (↑(Finset.univ.filter (fun q : A × B => R q.1 q.2)) : Set (A × B))) cc) :
    ∃ (n : ℕ) (centers : Fin n → ℝ), Covers δ
      (↑((X ×ˢ Y).image (fun q : A × B => (q.1 : ℝ) + t * (q.2 : ℝ))) : Set ℝ) centers ∧
      c * p₀ * (A.card : ℝ) * (B.card : ℝ) * (n : ℝ) ≤ 288 * (m : ℝ) ^ 3 := by
  classical
  let S := (X ×ˢ Y).image (fun q : A × B => (q.1 : ℝ) + t * (q.2 : ℝ))
  obtain ⟨n, centers, hcS, hcsep, hScov⟩ := exists_separated_cover S.finite_toSet.totallyBounded hδ
  let V := Finset.univ.image centers
  have hVS : V ⊆ S := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact hcS i
  have hVsep : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → δ ≤ dist x y := by
    intro x hx y hy hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact (hcsep i j (fun hij => hne (hij ▸ rfl))).le
  have hcinj : Function.Injective centers := by
    intro i j hij
    by_contra hne
    have hh := hcsep i j hne
    rw [hij, dist_self] at hh
    linarith
  have hVc : V.card = n := by
    rw [Finset.card_image_iff.mpr (fun i _ j _ hij => hcinj hij)]
    simp
  have hchoice (v : V) : ∃ x ∈ X, ∃ b ∈ Y, (x : ℝ) + t * (b : ℝ) = (v : ℝ) := by
    obtain ⟨q, hq, hval⟩ := Finset.mem_image.mp (hVS v.2)
    exact ⟨q.1, (Finset.mem_product.mp hq).1, q.2, (Finset.mem_product.mp hq).2, hval⟩
  choose a ha b hb hrep using hchoice
  let P := Finset.univ.filter (fun q : V × A × B =>
    R (a q.1) q.2.2 ∧ R q.2.1 q.2.2 ∧ R q.2.1 (b q.1))
  have hPcard : (n : ℝ) * (p₀ * (A.card : ℝ) * (B.card : ℝ)) ≤ (P.card : ℝ) := by
    have hident : (P.card : ℝ) = ∑ v : V, ((graphThreePaths R (a v) (b v)).card : ℝ) := by
      simpa only [P, graphThreePaths, Finset.card_eq_sum_ones, Finset.sum_filter,
        Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using
        product_filter_card_eq_sum (fun (v : V) (q : A × B) => R (a v) q.2 ∧ R q.1 q.2 ∧ R q.1 (b v))
    rw [hident]
    calc
      (n : ℝ) * (p₀ * (A.card : ℝ) * (B.card : ℝ)) =
          ∑ _v : V, p₀ * (A.card : ℝ) * (B.card : ℝ) := by simp [hVc]
      _ ≤ _ := Finset.sum_le_sum (fun v _ => hpaths (a v) (ha v) (b v) (hb v))
  let f (q : V × A × B) : ℝ × ℝ × ℝ :=
    ((a q.1 : ℝ) + t * (q.2.2 : ℝ), (q.2.1 : ℝ) + t * (q.2.2 : ℝ),
      (q.2.1 : ℝ) + t * (b q.1 : ℝ))
  let cc₃ (j : Fin (m * (m * m))) : ℝ × ℝ × ℝ :=
    (cc (finProdFinEquiv.symm j).1,
      cc (finProdFinEquiv.symm (finProdFinEquiv.symm j).2).1,
      cc (finProdFinEquiv.symm (finProdFinEquiv.symm j).2).2)
  have hcov : Covers δ (f '' (↑P : Set (V × A × B))) cc₃ := by
    apply (hcover.prod (hcover.prod hcover)).mono_set
    rintro z ⟨q, hq, rfl⟩
    have hr := (Finset.mem_filter.mp hq).2
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨(a q.1, q.2.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.1⟩, rfl⟩
    · exact ⟨(q.2.1, q.2.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2.1⟩, rfl⟩
    · exact ⟨(q.2.1, b q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2.2⟩, rfl⟩
  have hbound (j : Fin (m * (m * m))) :
      ((P.filter (fun q => dist (f q) (cc₃ j) ≤ δ)).card : ℝ) ≤ 288 / c := by
    let W := Finset.univ.filter (fun q : V × A × B =>
      dist ((a q.1 : ℝ) + t * (q.2.2 : ℝ)) (cc₃ j).1 ≤ δ ∧
      dist ((q.2.1 : ℝ) + t * (q.2.2 : ℝ)) (cc₃ j).2.1 ≤ δ ∧
      dist ((q.2.1 : ℝ) + t * (b q.1 : ℝ)) (cc₃ j).2.2 ≤ δ)
    have hsub : P.filter (fun q => dist (f q) (cc₃ j) ≤ δ) ⊆ W := by
      intro q hq
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa only [f, Prod.dist_eq, max_le_iff] using (Finset.mem_filter.mp hq).2
    have hw := three_sum_window_card V A B (fun v => (a v : ℝ)) (fun v => (b v : ℝ))
      hδ hc hct ht1 hVsep hAsep hBsep hrep
      (z₁ := (cc₃ j).1) (z₂ := (cc₃ j).2.1) (z₃ := (cc₃ j).2.2)
    have hw' : (W.card : ℝ) ≤ 288 / c := (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hw)
    exact (show ((P.filter (fun q => dist (f q) (cc₃ j) ≤ δ)).card : ℝ) ≤ (W.card : ℝ) by
      exact_mod_cast Finset.card_le_card hsub).trans hw'
  have hcount := Submission.Obl.br3_bourgain_subset_projection.Dichotomy.card_le_cover_mul_fiber_bound P f hcov hbound
  have hscaled := mul_le_mul_of_nonneg_left hcount hc.le
  have hid : c * (((m * (m * m) : ℕ) : ℝ) * (288 / c)) = 288 * (m : ℝ) ^ 3 := by
    push_cast
    field_simp <;> ring
  rw [hid] at hscaled
  refine ⟨n, centers, hScov, ?_⟩
  have hh := (mul_le_mul_of_nonneg_left hPcard hc.le).trans hscaled
  convert hh using 1 <;> ring

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.graph_real_projection_transfer, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GraphRealTransfer.lean:16-67, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

/-- Real vertex sets obtained by graph rectification work simultaneously
for every affine projection with slope bounded away from zero. -/
theorem graph_real_projection_transfer (A B : Finset ℝ) (R : A → B → Prop)
    {δ d : ℝ} (hδ : 0 < δ) (hd : 0 < d) (hd1 : d ≤ 1)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hAsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ dist x y)
    (hBsep : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → δ ≤ dist x y)
    (hdensity : d * (A.card : ℝ) * (B.card : ℝ) ≤
      ((Finset.univ.filter (fun p : A × B => R p.1 p.2)).card : ℝ)) :
    ∃ X Y : Finset ℝ, X ⊆ A ∧ Y ⊆ B ∧ X.Nonempty ∧ Y.Nonempty ∧
      (d / 4) * (A.card : ℝ) ≤ (X.card : ℝ) ∧
      (d ^ 2 / 16) * (B.card : ℝ) ≤ (Y.card : ℝ) ∧
      ∀ c t : ℝ, 0 < c → c ≤ t → t ≤ 1 →
        ∀ (m : ℕ) (cc : Fin m → ℝ),
          Covers δ ((fun q : A × B => (q.1 : ℝ) + t * (q.2 : ℝ)) ''
            (↑(Finset.univ.filter (fun q : A × B => R q.1 q.2)) : Set (A × B))) cc →
          ∃ (n : ℕ) (centers : Fin n → ℝ),
            Covers δ ((fun p : ℝ × ℝ => p.1 + t * p.2) '' (↑(X ×ˢ Y) : Set (ℝ × ℝ))) centers ∧
            c * (d ^ 7 / 524288) * (A.card : ℝ) * (B.card : ℝ) * (n : ℝ) ≤
              288 * (m : ℝ) ^ 3 := by
  classical
  letI : Nonempty A := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  letI : Nonempty B := ⟨⟨hB.choose, hB.choose_spec⟩⟩
  have hdens : d * (Fintype.card A : ℝ) * (Fintype.card B : ℝ) ≤
      ((Finset.univ.filter (fun p : A × B => R p.1 p.2)).card : ℝ) := by
    simpa only [Fintype.card_coe] using hdensity
  obtain ⟨X₀, Y₀, hX₀, hY₀, hXsize, hYsize, hpaths⟩ := graph_rectification R hd hd1 hdens
  let X := X₀.image (fun x : A => (x : ℝ))
  let Y := Y₀.image (fun y : B => (y : ℝ))
  have hXcard : X.card = X₀.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hYcard : Y.card = Y₀.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hXA : X ⊆ A := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
    exact x₀.2
  have hYB : Y ⊆ B := by
    intro y hy
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
    exact y₀.2
  simp only [Fintype.card_coe] at hXsize hYsize hpaths
  refine ⟨X, Y, hXA, hYB, hX₀.image _, hY₀.image _, ?_, ?_, ?_⟩
  · rwa [hXcard]
  · rwa [hYcard]
  · intro c t hc hct ht m cc hcov
    obtain ⟨n, centers, hn, hcount⟩ := projection_cover_of_many_paths A B R X₀ Y₀
      hδ hc hct ht hAsep hBsep hpaths cc hcov
    refine ⟨n, centers, hn.mono_set ?_, hcount⟩
    rintro z ⟨p, hp, rfl⟩
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    obtain ⟨x, hx₀, hx⟩ := Finset.mem_image.mp hx
    obtain ⟨y, hy₀, hy⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx₀, hy₀⟩, by simp [hx, hy]⟩

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.robust_projection_power_budget, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RobustProjectionNumerics.lean:36-49, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

/-- The numerical cost in the robust Cartesian reduction. -/
theorem robust_projection_power_budget {δ κ : ℝ} (hδ : 0 < δ)
    (hconst : 603979776 ≤ δ ^ (-κ)) :
    603979776 * (δ ^ (-κ)) ^ 3 * δ ^ (-2 * κ) /
        (δ ^ (100 * κ) * (δ ^ κ) ^ 8) ≤ δ ^ (-114 * κ) := by
  calc
    _ ≤ δ ^ (-κ) * (δ ^ (-κ)) ^ 3 * δ ^ (-2 * κ) /
        (δ ^ (100 * κ) * (δ ^ κ) ^ 8) := by gcongr
    _ = _ := by
      rw [← Real.rpow_mul_natCast hδ.le, ← Real.rpow_mul_natCast hδ.le,
        ← Real.rpow_add hδ, ← Real.rpow_add hδ, ← Real.rpow_add hδ, ← Real.rpow_sub hδ]
      congr 1
      norm_num
      ring

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.small_projection_rectangle_of_ratio, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/SmallProjectionRectangle.lean:16-57, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit 7d51ba0; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

/-- A small projection of a dense relation yields a large rectangle with
small full projection, with explicit power losses. -/
theorem small_projection_rectangle_of_ratio (A B : Finset ℝ) (R : A → B → Prop)
    {δ κ t : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hκ : 0 < κ)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hAsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ dist x y)
    (hBsep : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → δ ≤ dist x y)
    (hratio : (A.card : ℝ) ≤ δ ^ (-2 * κ) * (B.card : ℝ))
    (hR : δ ^ κ * (A.card : ℝ) * (B.card : ℝ) ≤
      ((Finset.univ.filter (fun p : A × B => R p.1 p.2)).card : ℝ))
    (ht : δ ^ (100 * κ) ≤ t) (ht1 : t ≤ 1)
    (hconst : 603979776 ≤ δ ^ (-κ))
    {m : ℕ} (cc : Fin m → ℝ)
    (hcover : Covers δ ((fun q : A × B => (q.1 : ℝ) + t * (q.2 : ℝ)) ''
      (↑(Finset.univ.filter (fun q : A × B => R q.1 q.2)) : Set (A × B))) cc)
    (hm : (m : ℝ) ≤ δ ^ (-κ) * (A.card : ℝ)) :
    ∃ X Y : Finset ℝ, X ⊆ A ∧ Y ⊆ B ∧ X.Nonempty ∧ Y.Nonempty ∧
      ((δ ^ κ) ^ 2 / 16) * (A.card : ℝ) ≤ (X.card : ℝ) ∧
      ((δ ^ κ) ^ 2 / 16) * (B.card : ℝ) ≤ (Y.card : ℝ) ∧
      RealCoverBound δ (X + realScalarImage t Y) (δ ^ (-114 * κ) * (A.card : ℝ)) := by
  have hd : 0 < δ ^ κ := Real.rpow_pos_of_pos hδ _
  have hd1 : δ ^ κ ≤ 1 := Real.rpow_le_one hδ.le hδ1 hκ.le
  obtain ⟨X, Y, hXA, hYB, hX, hY, hXsize, hYsize, htransfer⟩ :=
    graph_real_projection_transfer A B R hδ hd hd1 hA hB hAsep hBsep hR
  have hXsize' : ((δ ^ κ) ^ 2 / 16) * (A.card : ℝ) ≤ (X.card : ℝ) := by
    apply le_trans _ hXsize
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    nlinarith [mul_self_le_mul_self hd.le hd1]
  have hc : 0 < δ ^ (100 * κ) := Real.rpow_pos_of_pos hδ _
  obtain ⟨n, centers, hcov, hcount⟩ := htransfer (δ ^ (100 * κ)) t hc ht ht1 m cc hcover
  have hAp : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  have hBp : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr hB
  have hupper := graph_projection_bound hc hd hAp hBp (Nat.cast_nonneg X.card)
    (Real.rpow_pos_of_pos hδ (-κ)).le (Real.rpow_pos_of_pos hδ (-2 * κ)).le
    (Nat.cast_nonneg m) hXsize hratio hm hcount
  have hupper' : (n : ℝ) ≤ δ ^ (-114 * κ) * (X.card : ℝ) :=
    hupper.trans (mul_le_mul_of_nonneg_right (robust_projection_power_budget hδ hconst)
      (Nat.cast_nonneg _))
  refine ⟨X, Y, hXA, hYB, hX, hY, hXsize', hYsize, n, centers, ?_, ?_⟩
  · rwa [rectangular_projection_image] at hcov
  · exact hupper'.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Finset.card_le_card hXA) (Real.rpow_nonneg hδ.le _))

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.uniform_frostman_power_budget, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/UniformProjectionNumerics.lean:75-81, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting

theorem uniform_frostman_power_budget {δ κ C g : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hCb : C ≤ δ ^ (-κ)) (hg : δ ^ (9 * κ) ≤ g) (hconst : 2 ≤ δ ^ (-κ)) :
    2 * C / g ≤ δ ^ (-11 * κ) := by
  have hgp : 0 < g := (Real.rpow_pos_of_pos hδ _).trans_le hg
  calc
    2 * C / g ≤ δ ^ (-κ) * δ ^ (-κ) / δ ^ (9 * κ) := by gcongr
    _ = _ := by rw [← Real.rpow_add hδ, ← Real.rpow_sub hδ]; congr 1; ring

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.uniform_overlap_power_budget, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/UniformProjectionNumerics.lean:56-73, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting

theorem uniform_overlap_power_budget {δ κ t N U V : ℝ} (hδ : 0 < δ) (hN : 0 < N)
    (ht : δ ^ (100 * κ) ≤ t) (hU : δ ^ (9 * κ) * N ≤ U)
    (hV : δ ^ (11 * κ) * N ≤ V) (hconst : 5184 ≤ δ ^ (-κ)) :
    5184 * (δ ^ (-334 * κ) * N) * (δ ^ (-334 * κ) * N) * (δ ^ (-114 * κ) * N) /
        (t * U * V) ≤ δ ^ (-903 * κ) * N := by
  have htp : 0 < t := (Real.rpow_pos_of_pos hδ _).trans_le ht
  have hUp : 0 < U := (mul_pos (Real.rpow_pos_of_pos hδ _) hN).trans_le hU
  have hVp : 0 < V := (mul_pos (Real.rpow_pos_of_pos hδ _) hN).trans_le hV
  calc
    _ ≤ δ ^ (-κ) * (δ ^ (-334 * κ) * N) * (δ ^ (-334 * κ) * N) * (δ ^ (-114 * κ) * N) /
        (δ ^ (100 * κ) * (δ ^ (9 * κ) * N) * (δ ^ (11 * κ) * N)) := by gcongr
    _ = (δ ^ (-κ) * δ ^ (-334 * κ) * δ ^ (-334 * κ) * δ ^ (-114 * κ) /
        (δ ^ (100 * κ) * δ ^ (9 * κ) * δ ^ (11 * κ))) * N := by field_simp <;> ring
    _ = _ := by
      rw [← Real.rpow_add hδ, ← Real.rpow_add hδ, ← Real.rpow_add hδ,
        ← Real.rpow_add hδ, ← Real.rpow_add hδ, ← Real.rpow_sub hδ]
      congr 2
      ring

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.uniform_rectangle_size_budget, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/UniformProjectionNumerics.lean:12-36, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting

/-- Sizes of the retained rectangles and their popular intersections. -/
theorem uniform_rectangle_size_budget {δ κ : ℝ} (hδ : 0 < δ)
    (hconst : 131072 ≤ δ ^ (-κ)) :
    δ ^ (3 * κ) ≤ (δ ^ κ) ^ 2 / 16 ∧
      δ ^ (9 * κ) ≤ (((δ ^ κ) ^ 2 / 16) ^ 4 / 2) := by
  have h16 : (16 : ℝ) ≤ δ ^ (-κ) := (by norm_num : (16 : ℝ) ≤ 131072).trans hconst
  constructor
  · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).mpr
    calc
      δ ^ (3 * κ) * 16 ≤ δ ^ (3 * κ) * δ ^ (-κ) := by gcongr
      _ = (δ ^ κ) ^ 2 := by
        rw [← Real.rpow_add hδ, ← Real.rpow_mul_natCast hδ.le]
        congr 1
        norm_num
        ring
  · have hid : ((δ ^ κ) ^ 2 / 16) ^ 4 / 2 = (δ ^ κ) ^ 8 / 131072 := by ring
    rw [hid]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 131072)).mpr
    calc
      δ ^ (9 * κ) * 131072 ≤ δ ^ (9 * κ) * δ ^ (-κ) := by gcongr
      _ = (δ ^ κ) ^ 8 := by
        rw [← Real.rpow_add hδ, ← Real.rpow_mul_natCast hδ.le]
        congr 1
        norm_num
        ring

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.uniform_self_sum_power_budget, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/UniformProjectionNumerics.lean:38-54, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting

theorem uniform_self_sum_power_budget {δ κ t N V : ℝ} (hδ : 0 < δ) (hN : 0 < N)
    (ht : δ ^ (100 * κ) ≤ t) (hV : δ ^ (5 * κ) * N ≤ V)
    (hconst : 144 ≤ δ ^ (-κ)) :
    144 * (δ ^ (-114 * κ) * N) ^ 2 / (t * V) ≤ δ ^ (-334 * κ) * N := by
  have htp : 0 < t := (Real.rpow_pos_of_pos hδ _).trans_le ht
  have hVp : 0 < V := (mul_pos (Real.rpow_pos_of_pos hδ _) hN).trans_le hV
  calc
    _ ≤ δ ^ (-κ) * (δ ^ (-114 * κ) * N) ^ 2 /
        (δ ^ (100 * κ) * (δ ^ (5 * κ) * N)) := by gcongr
    _ = (δ ^ (-κ) * (δ ^ (-114 * κ)) ^ 2 /
        (δ ^ (100 * κ) * δ ^ (5 * κ))) * N := by field_simp <;> ring
    _ = _ := by
      rw [← Real.rpow_mul_natCast hδ.le, ← Real.rpow_add hδ, ← Real.rpow_add hδ,
        ← Real.rpow_sub hδ]
      congr 2
      norm_num
      ring

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealFiniteFrostman.div_image_same_scale, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RectangularScalarTransfer.lean:26-54, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

/-- Expanding the real line by division by a positive number at most one
preserves the original Frostman cutoff as well. -/
theorem RealFiniteFrostman.div_image_same_scale {δ C σ t : ℝ} {A : Finset ℝ}
    (hA : RealFiniteFrostman δ C σ A) (hδ : 0 < δ) (ht : 0 < t) (ht1 : t ≤ 1) :
    RealFiniteFrostman δ C σ (A.image (fun a => a / t)) := by
  classical
  intro x r hr
  have hrp : 0 < r := hδ.trans_le hr
  have hinj : Function.Injective (fun a : ℝ => a / t) := by
    intro a b hab
    exact (div_left_inj' ht.ne').mp hab
  rw [Finset.filter_image, Finset.card_image_of_injective _ hinj,
    Finset.card_image_of_injective _ hinj]
  have hsub : A.filter (fun a => dist (a / t) x ≤ r) ⊆
      A.filter (fun a => dist a (t * x) ≤ r) := by
    intro a ha
    have hh := (Finset.mem_filter.mp ha).2
    have hid : dist a (t * x) = t * dist (a / t) x := by
      rw [Real.dist_eq, Real.dist_eq]
      calc
        |a - t * x| = |t * (a / t - x)| := by congr 1; field_simp
        _ = _ := by rw [abs_mul, abs_of_pos ht]
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, ?_⟩
    rw [hid]
    have hm := mul_le_mul_of_nonneg_left hh ht.le
    nlinarith
  exact (show ((A.filter (fun a => dist (a / t) x ≤ r)).card : ℝ) ≤
    ((A.filter (fun a => dist a (t * x) ≤ r)).card : ℝ) by
      exact_mod_cast Finset.card_le_card hsub).trans (hA (t * x) r hr)

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealFiniteFrostman.exists_separated_pair, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealFrostmanPair.lean:10-25, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

theorem RealFiniteFrostman.exists_separated_pair {δ C σ q : ℝ} {A : Finset ℝ}
    (hA : RealFiniteFrostman δ C σ A) (hAne : A.Nonempty) (hδq : δ ≤ q)
    (hsmall : C * q ^ σ < 1) :
    ∃ c ∈ A, ∃ d ∈ A, q ≤ |c - d| := by
  classical
  obtain ⟨c, hc⟩ := hAne
  by_contra h
  push Not at h
  have hfilter : A.filter (fun d => dist d c ≤ q) = A := by
    apply Finset.filter_eq_self.mpr
    intro d hd
    simpa only [Real.dist_eq, abs_sub_comm] using (h c hc d hd).le
  have hh := hA c q hδq
  rw [hfilter] at hh
  have hcard : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr ⟨c, hc⟩
  nlinarith

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealFiniteFrostman.lower_exponent, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealFrostmanExponent.lean:11-26, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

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

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.SmallScalarProjection, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarAlgebra.lean:15-16, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

def SmallScalarProjection (δ : ℝ) (A : Finset ℝ) (K t : ℝ) : Prop :=
  RealCoverBound δ (A + realScalarImage t A) (K * (A.card : ℝ))

end Submission.Obl.br3_bourgain_subset_projection.SP

