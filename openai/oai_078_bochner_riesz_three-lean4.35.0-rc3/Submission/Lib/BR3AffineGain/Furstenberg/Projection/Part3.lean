-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Projection/Part3.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Projection.Part2

/-! Robust graph projection from the scalar expansion library.
All reused declarations retain the attribution supplied by LOT global search. -/

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.three_sum_window_card, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ThreeSumWindow.lean:23-129, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealCoverBound RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open scoped BigOperators
open scoped Classical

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

end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.projection_cover_of_many_paths, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ProjectionFromPaths.lean:17-110, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealCoverBound RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open scoped BigOperators
open scoped Classical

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
  have hcount := Submission.Lib.BR3ScalarExpansion.wz_separated_projection_dichotomy.card_le_cover_mul_fiber_bound P f hcov hbound
  have hscaled := mul_le_mul_of_nonneg_left hcount hc.le
  have hid : c * (((m * (m * m) : ℕ) : ℝ) * (288 / c)) = 288 * (m : ℝ) ^ 3 := by
    push_cast
    field_simp <;> ring
  rw [hid] at hscaled
  refine ⟨n, centers, hScov, ?_⟩
  have hh := (mul_le_mul_of_nonneg_left hPcard hc.le).trans hscaled
  convert hh using 1 <;> ring

end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.graph_real_projection_transfer, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GraphRealTransfer.lean:16-67, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealCoverBound RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open scoped BigOperators
open scoped Classical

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

end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.robust_projection_power_budget, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RobustProjectionNumerics.lean:36-49, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealCoverBound RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open scoped Classical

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

end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.small_projection_rectangle_of_ratio, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/SmallProjectionRectangle.lean:16-57, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit 7d51ba0; owned namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealCoverBound RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open scoped Pointwise
open scoped Classical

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

end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.uniform_frostman_power_budget, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/UniformProjectionNumerics.lean:75-81, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealCoverBound RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open scoped Classical

theorem uniform_frostman_power_budget {δ κ C g : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hCb : C ≤ δ ^ (-κ)) (hg : δ ^ (9 * κ) ≤ g) (hconst : 2 ≤ δ ^ (-κ)) :
    2 * C / g ≤ δ ^ (-11 * κ) := by
  have hgp : 0 < g := (Real.rpow_pos_of_pos hδ _).trans_le hg
  calc
    2 * C / g ≤ δ ^ (-κ) * δ ^ (-κ) / δ ^ (9 * κ) := by gcongr
    _ = _ := by rw [← Real.rpow_add hδ, ← Real.rpow_sub hδ]; congr 1; ring

end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.uniform_overlap_power_budget, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/UniformProjectionNumerics.lean:56-73, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealCoverBound RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open scoped Classical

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

end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.uniform_rectangle_size_budget, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/UniformProjectionNumerics.lean:12-36, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealCoverBound RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open scoped Classical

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

end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.uniform_self_sum_power_budget, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/UniformProjectionNumerics.lean:38-54, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealCoverBound RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open scoped Classical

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

end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealFiniteFrostman.div_image_same_scale, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RectangularScalarTransfer.lean:26-54, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealCoverBound RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open scoped Pointwise
open scoped Classical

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

end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.rectangular_scalar_power_budget, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RectangularNumerics.lean:30-44, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealCoverBound RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open scoped Classical

theorem rectangular_scalar_power_budget {δ κ a N M : ℝ} (hδ : 0 < δ)
    (ha : δ ^ (100 * κ) ≤ a) (hN : 0 ≤ N) (hM : 0 ≤ M)
    (hNM : N ≤ δ ^ (-2 * κ) * M) (hconst : 108 ≤ δ ^ (-κ)) :
    (108 * (δ ^ (-κ)) ^ 2 / a) * N ≤ δ ^ (-105 * κ) * M := by
  have hap : 0 < a := (Real.rpow_pos_of_pos hδ _).trans_le ha
  calc
    (108 * (δ ^ (-κ)) ^ 2 / a) * N ≤
        (δ ^ (-κ) * (δ ^ (-κ)) ^ 2 / δ ^ (100 * κ)) * (δ ^ (-2 * κ) * M) := by gcongr
    _ = δ ^ (-105 * κ) * M := by
      rw [← Real.rpow_mul_natCast hδ.le, ← Real.rpow_add hδ, ← Real.rpow_sub hδ,
        ← mul_assoc, ← Real.rpow_add hδ]
      congr 1
      congr 1
      norm_num
      ring

end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.rectangular_scalar_transfer, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RectangularScalarTransfer.lean:56-88, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealCoverBound RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open scoped Pointwise
open scoped Classical

/-- Two small rectangular projections yield a small square projection
at the ratio of their scalars. -/
theorem rectangular_scalar_transfer (A B : Finset ℝ) {δ a t K : ℝ}
    (hδ : 0 < δ) (ha : 0 < a) (ha1 : a ≤ 1) (hK : 0 ≤ K) (hA : A.Nonempty)
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ dist x y)
    (hfirst : RealCoverBound δ (A + realScalarImage a B) (K * (A.card : ℝ)))
    (hsecond : RealCoverBound δ (A + realScalarImage t B) (K * (A.card : ℝ))) :
    RealCoverBound δ (B + realScalarImage (t / a) B) ((108 * K ^ 2 / a) * (A.card : ℝ)) := by
  classical
  obtain ⟨m, ca, hca, hm⟩ := hfirst
  obtain ⟨n, ct, hct, hn⟩ := hsecond
  have hca' : Covers δ (↑(realScalarImage a B + A) : Set ℝ) ca := by
    simpa only [add_comm] using hca
  obtain ⟨k, cc, hc, hk⟩ := real_ruzsa_sum hδ (realScalarImage a B) A (realScalarImage t B)
    ca ct hca' hct
  have hAc : (A.image (realGridIndex δ)).card = A.card :=
    Finset.card_image_iff.mpr (realGridIndex_injective hδ hsep)
  rw [hAc] at hk
  have hAp : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  have hprod : (m : ℝ) * (n : ℝ) ≤ (K * (A.card : ℝ)) * (K * (A.card : ℝ)) :=
    mul_le_mul hm hn (Nat.cast_nonneg _) (by positivity)
  have hk' : (k : ℝ) ≤ 36 * K ^ 2 * (A.card : ℝ) := by
    apply (mul_le_mul_iff_left₀ hAp).mp
    nlinarith
  have hcover : RealCoverBound δ (realScalarImage a B + realScalarImage t B)
      (36 * K ^ 2 * (A.card : ℝ)) := ⟨k, cc, hc, hk'⟩
  have haInv : 1 ≤ 1 / a := (le_div_iff₀ ha).mpr (by simpa using ha1)
  have hh := hcover.scale hδ haInv (show |1 / a| ≤ 1 / a by rw [abs_of_pos (by positivity)])
  change RealCoverBound δ (realScalarImage (1 / a) (realScalarImage a B + realScalarImage t B)) _ at hh
  rw [realScalarImage_add, realScalarImage_mul, realScalarImage_mul,
    show 1 / a * a = 1 by field_simp, realScalarImage_one,
    show 1 / a * t = t / a by ring] at hh
  convert hh using 1 <;> ring

end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.weak_scalar_cutoff_budget, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/WeakScalarCutoff.lean:11-31, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealCoverBound RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open scoped Classical

/-- An arbitrarily small positive Frostman exponent still permits a power
cutoff when the input error is chosen sufficiently small. -/
theorem weak_scalar_cutoff_budget {δ κ η τ C : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 10000) (hbudget : 2 * η ≤ 100 * κ * τ)
    (hC : C ≤ δ ^ (-η)) (hconst : 2 ≤ δ ^ (-η)) :
    δ ≤ δ ^ (100 * κ) ∧ δ ^ (100 * κ) ≤ 1 ∧
      C * (δ ^ (100 * κ)) ^ τ ≤ 1 / 2 := by
  refine ⟨?_, Real.rpow_le_one hδ.le hδ1 (by positivity), ?_⟩
  · simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith : 100 * κ ≤ 1)
  · have hh := mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hδ.le η)
    have hid : δ ^ (-η) * δ ^ η = 1 := by rw [← Real.rpow_add hδ]; simp
    rw [hid] at hh
    calc
      C * (δ ^ (100 * κ)) ^ τ ≤ δ ^ (-η) * (δ ^ (100 * κ)) ^ τ := by gcongr
      _ = δ ^ (100 * κ * τ - η) := by
        rw [← Real.rpow_mul hδ.le, ← Real.rpow_add hδ]
        congr 1
        ring
      _ ≤ δ ^ η := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
      _ ≤ 1 / 2 := by linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.weak_coordinate_rectangular_expansion, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/WeakRectangularScalar.lean:16-113, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit 7d51ba0; owned namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealCoverBound RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open scoped Pointwise
open scoped Classical

/-- Rectangular expansion with independent positive coordinate dimension and
cardinality dimension, and arbitrary positively nonconcentrated slopes. -/
theorem weak_coordinate_rectangular_expansion (ε bA β : ℝ) (hε : 0 < ε) (hbA : 0 < bA) (hβ : 0 < β) :
    ∃ η δ₀ : ℝ, 0 < η ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ σ τ α C : ℝ, 0 < δ → δ ≤ δ₀ → bA ≤ σ → β ≤ τ → 0 ≤ α → α ≤ 1 - ε →
        1 ≤ C → C ≤ δ ^ (-η) →
        ∀ A B S : Finset ℝ, A.Nonempty → B.Nonempty → S.Nonempty →
          (∀ s ∈ S, s ∈ Set.Icc (0 : ℝ) 1) →
          RealFiniteFrostman δ C σ A → RealFiniteFrostman δ C σ B → RealFiniteFrostman δ C τ S →
          (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → δ ≤ dist a a') →
          (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → δ ≤ dist b b') →
          (A.card : ℝ) ≤ δ ^ (-α - η) → (B.card : ℝ) ≤ δ ^ (-α - η) →
          δ ^ (η - α) ≤ (A.card : ℝ) → δ ^ (η - α) ≤ (B.card : ℝ) →
          ∃ t ∈ S, CoverLower δ
            ((fun p : ℝ × ℝ => p.1 + t * p.2) '' (↑(A ×ˢ B) : Set (ℝ × ℝ)))
            (δ ^ (-η) * (A.card : ℝ)) := by
  classical
  obtain ⟨θ, rP, hθ, hrP, hrP1, hproject⟩ := arbitrary_scalar_expansion ε bA β hε hbA hβ
  let κ := min (θ / 1000) (1 / 10000)
  have hκ : 0 < κ := lt_min (by positivity) (by norm_num)
  have hκθ : 1000 * κ ≤ θ := by have := min_le_left (θ / 1000) (1 / 10000); dsimp [κ]; linarith
  have hκ1 : κ ≤ 1 / 10000 := min_le_right _ _
  let b := min β 1
  let η := κ * b / 100
  have hb : 0 < b := lt_min hβ (by norm_num)
  have hb1 : b ≤ 1 := min_le_right _ _
  have hbβ : b ≤ β := min_le_left _ _
  have hη : 0 < η := by dsimp [η]; positivity
  have hηκ : η ≤ κ := by dsimp [η]; nlinarith
  obtain ⟨dC, hdC, hdC1, hconstants⟩ := exists_power_bound 52488 hη
  refine ⟨η, min rP (min dC (1 / 2)), hη, lt_min hrP (lt_min hdC (by norm_num)),
    (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num)), ?_⟩
  intro δ σ τ α C hδ hδs hσ hτ hα hαmax hC hCbη A B S hAne hBne hSne hS hAF hBF hSF hAsep hBsep hAcη hBcη hAlo hBlo
  have hδP : δ ≤ rP := hδs.trans (min_le_left _ _)
  have hδC : δ ≤ dC := hδs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδhalf : δ ≤ 1 / 2 := hδs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ1 : δ ≤ 1 := by linarith
  have hδlt : δ < 1 := by linarith
  have hconstη : 52488 ≤ δ ^ (-η) := hconstants δ hδ hδC
  have herror : δ ^ (-η) ≤ δ ^ (-κ) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hconst : 52488 ≤ δ ^ (-κ) := hconstη.trans herror
  have hCb : C ≤ δ ^ (-κ) := hCbη.trans herror
  have hAc : (A.card : ℝ) ≤ δ ^ (-α - κ) := hAcη.trans
    (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
  have hBc : (B.card : ℝ) ≤ δ ^ (-α - κ) := hBcη.trans
    (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
  have hcut := weak_scalar_cutoff_budget hδ hδ1 hκ hκ1
    (show 2 * η ≤ 100 * κ * τ by
      have hh := mul_le_mul_of_nonneg_left (hbβ.trans hτ) hκ.le
      dsimp [η]; nlinarith)
    hCbη ((by norm_num : (2 : ℝ) ≤ 52488).trans hconstη)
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
  have hTF : RealFiniteFrostman δ C τ T := hSF.div_image_same_scale hδ ha ha1
  have hCθ : C ≤ δ ^ (-θ) := hCb.trans
    (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
  have hBcθ : (B.card : ℝ) ≤ δ ^ (-α - θ) := hBc.trans
    (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
  obtain ⟨v, hv, hvcount⟩ := hproject δ σ τ α C hδ hδP hσ hτ hα hαmax hC hCθ
    B T hBne hTne hTunit hBF hTF hBsep hBcθ
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
  by_contra hgood
  have hsmall (s : ℝ) (hs : s ∈ S) :
      RealCoverBound δ (A + realScalarImage s B) (δ ^ (-κ) * (A.card : ℝ)) := by
    have hnot : ¬ CoverLower δ
        ((fun p : ℝ × ℝ => p.1 + s * p.2) '' (↑(A ×ˢ B) : Set (ℝ × ℝ)))
        (δ ^ (-η) * (A.card : ℝ)) := fun h => hgood ⟨s, hs, h⟩
    unfold CoverLower Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.CoverLower at hnot
    push_neg at hnot
    obtain ⟨m, cc, hc, hm⟩ := hnot
    exact ⟨m, cc, by rwa [rectangular_projection_image] at hc,
      hm.le.trans (mul_le_mul_of_nonneg_right herror (Nat.cast_nonneg _))⟩
  obtain ⟨m, cc, hc, hm⟩ := rectangular_scalar_transfer A B hδ ha ha1 (by positivity)
    hAne hAsep (hsmall a haS) (hsmall t ht)
  have hratio : (A.card : ℝ) ≤ δ ^ (-2 * κ) * (B.card : ℝ) :=
    rectangular_card_ratio hδ hAc
      ((Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (show η - α ≤ κ - α by linarith)).trans hBlo)
  have hupper : (m : ℝ) ≤ δ ^ (-105 * κ) * (B.card : ℝ) := hm.trans
    (rectangular_scalar_power_budget hδ halow (Nat.cast_nonneg _) (Nat.cast_nonneg _) hratio
      ((by norm_num : (108 : ℝ) ≤ 52488).trans hconst))
  rw [rectangular_projection_image] at hvcount
  have hlower := hvcount m cc hc
  have hBp : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr hBne
  have hstrict : δ ^ (-105 * κ) * (B.card : ℝ) < δ ^ (-θ) * (B.card : ℝ) :=
    mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_exponent_gt hδ hδlt (by linarith)) hBp
  exact (not_le_of_gt hstrict) (hlower.trans hupper)

end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.uniform_weak_coordinate_expansion, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/UniformWeakCoordinates.lean:20-243, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit 7d51ba0; owned namespace renamed.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealCoverBound RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open scoped Pointwise
open scoped Classical

set_option maxHeartbeats 600000 in
/-- Dense-relation expansion with independent positive coordinate dimension
and cardinality dimension. Slopes have any fixed positive dimension, with no
cardinality or separation condition. -/
theorem uniform_weak_coordinate_expansion (ε bA β : ℝ) (hε : 0 < ε) (hbA : 0 < bA) (hβ : 0 < β) :
    ∃ η δ₀ : ℝ, 0 < η ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ σ τ α C : ℝ, 0 < δ → δ ≤ δ₀ → bA ≤ σ → β ≤ τ → 0 ≤ α → α ≤ 1 - ε →
        1 ≤ C → C ≤ δ ^ (-η) →
        ∀ A B S : Finset ℝ, A.Nonempty → B.Nonempty → S.Nonempty →
          (∀ s ∈ S, s ∈ Set.Icc (0 : ℝ) 1) →
          RealFiniteFrostman δ C σ A → RealFiniteFrostman δ C σ B → RealFiniteFrostman δ C τ S →
          (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → δ ≤ dist a a') →
          (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → δ ≤ dist b b') →
          (A.card : ℝ) ≤ δ ^ (-α - η) → (B.card : ℝ) ≤ δ ^ (-α - η) →
          δ ^ (η - α) ≤ (A.card : ℝ) → δ ^ (η - α) ≤ (B.card : ℝ) →
          ∃ t ∈ S, ∀ R : A → B → Prop,
            δ ^ η * (A.card : ℝ) * (B.card : ℝ) ≤
              ((Finset.univ.filter (fun p : A × B => R p.1 p.2)).card : ℝ) →
            CoverLower δ
              ((fun q : A × B => (q.1 : ℝ) + t * (q.2 : ℝ)) ''
                (↑(Finset.univ.filter (fun q : A × B => R q.1 q.2)) : Set (A × B)))
              (δ ^ (-η) * (A.card : ℝ)) := by
  classical
  obtain ⟨θ, rP, hθ, hrP, hrP1, hproject⟩ := weak_coordinate_rectangular_expansion ε bA β hε hbA hβ
  let κ := min (θ / 10000) (1 / 10000)
  have hκ : 0 < κ := lt_min (by positivity) (by norm_num)
  have hκθ : 10000 * κ ≤ θ := by have := min_le_left (θ / 10000) (1 / 10000); dsimp [κ]; linarith
  have hκ1 : κ ≤ 1 / 10000 := min_le_right _ _
  let b := min β 1
  let η := κ * b / 100
  have hb : 0 < b := lt_min hβ (by norm_num)
  have hb1 : b ≤ 1 := min_le_right _ _
  have hbβ : b ≤ β := min_le_left _ _
  have hη : 0 < η := by dsimp [η]; positivity
  have hηκ : η ≤ κ := by dsimp [η]; nlinarith
  obtain ⟨dC, hdC, hdC1, hconstants⟩ := exists_power_bound 603979776 hη
  refine ⟨η, min rP (min dC (1 / 2)), hη, lt_min hrP (lt_min hdC (by norm_num)),
    (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num)), ?_⟩
  intro δ σ τ α C hδ hδs hσ hτ hα hαmax hC hCbη A B S hA hB hS hSunit hAF hBF hSF hAsep hBsep hAcη hBcη hAlo hBlo
  have hδP : δ ≤ rP := hδs.trans (min_le_left _ _)
  have hδC : δ ≤ dC := hδs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδhalf : δ ≤ 1 / 2 := hδs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ1 : δ ≤ 1 := by linarith
  have hδlt : δ < 1 := by linarith
  have hconstη : 603979776 ≤ δ ^ (-η) := hconstants δ hδ hδC
  have herror : δ ^ (-η) ≤ δ ^ (-κ) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hconst : 603979776 ≤ δ ^ (-κ) := hconstη.trans herror
  have hCb : C ≤ δ ^ (-κ) := hCbη.trans herror
  have hAc : (A.card : ℝ) ≤ δ ^ (-α - κ) := hAcη.trans
    (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
  have hBc : (B.card : ℝ) ≤ δ ^ (-α - κ) := hBcη.trans
    (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
  have hcut := weak_scalar_cutoff_budget hδ hδ1 hκ hκ1
    (show 2 * η ≤ 100 * κ * τ by
      have hh := mul_le_mul_of_nonneg_left (hbβ.trans hτ) hκ.le
      dsimp [η]; nlinarith)
    hCbη ((by norm_num : (2 : ℝ) ≤ 603979776).trans hconstη)
  obtain ⟨T, hTS, hT, hTlow, hST, hTF⟩ := hSF.trim_zero hδ (by linarith) hcut.1 hS
    (fun s hs => (hSunit s hs).1) hcut.2.2
  letI : Nonempty T := ⟨⟨hT.choose, hT.choose_spec⟩⟩
  by_contra hgood
  have hbad (t : T) : ∃ R : A → B → Prop,
      δ ^ κ * (A.card : ℝ) * (B.card : ℝ) ≤
        ((Finset.univ.filter (fun p : A × B => R p.1 p.2)).card : ℝ) ∧
      ∃ (m : ℕ) (cc : Fin m → ℝ),
        Covers δ ((fun q : A × B => (q.1 : ℝ) + (t : ℝ) * (q.2 : ℝ)) ''
          (↑(Finset.univ.filter (fun q : A × B => R q.1 q.2)) : Set (A × B))) cc ∧
        (m : ℝ) < δ ^ (-κ) * (A.card : ℝ) := by
    have hn : ¬ ∀ R : A → B → Prop,
        δ ^ η * (A.card : ℝ) * (B.card : ℝ) ≤
          ((Finset.univ.filter (fun p : A × B => R p.1 p.2)).card : ℝ) →
        CoverLower δ ((fun q : A × B => (q.1 : ℝ) + (t : ℝ) * (q.2 : ℝ)) ''
          (↑(Finset.univ.filter (fun q : A × B => R q.1 q.2)) : Set (A × B)))
          (δ ^ (-η) * (A.card : ℝ)) := fun h => hgood ⟨t, hTS t.2, h⟩
    push_neg at hn
    obtain ⟨R, hR, hn⟩ := hn
    unfold CoverLower Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.CoverLower at hn
    push_neg at hn
    obtain ⟨m, cc, hcov, hm⟩ := hn
    refine ⟨R, ?_, m, cc, hcov, hm.trans_le ?_⟩
    · exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hηκ)
          (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans hR
    · exact mul_le_mul_of_nonneg_right herror (Nat.cast_nonneg _)
  choose R hR m cc hcover hm using hbad
  have hratio : (A.card : ℝ) ≤ δ ^ (-2 * κ) * (B.card : ℝ) :=
    rectangular_card_ratio hδ hAc
      ((Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (show η - α ≤ κ - α by linarith)).trans hBlo)
  have hrect (t : T) := small_projection_rectangle_of_ratio A B (R t) hδ hδ1 hκ hA hB
    hAsep hBsep hratio (hR t) (hTlow t t.2) (hSunit t (hTS t.2)).2 hconst (cc t) (hcover t) (hm t).le
  choose X Y hXA hYB hX hY hXsize hYsize hproj using hrect
  let e := (δ ^ κ) ^ 2 / 16
  let g := e ^ 4 / 2
  have hd : 0 < δ ^ κ := Real.rpow_pos_of_pos hδ _
  have hd1 : δ ^ κ ≤ 1 := Real.rpow_le_one hδ.le hδ1 hκ.le
  have he : 0 < e := by dsimp [e]; positivity
  have he1 : e ≤ 1 := by dsimp [e]; nlinarith [mul_self_le_mul_self hd.le hd1]
  have hg : 0 < g := by dsimp [g]; positivity
  have hge : g ≤ e := by
    have he3 : e ^ 3 ≤ 1 := pow_le_one₀ he.le he1
    have hh := mul_le_mul_of_nonneg_left he3 he.le
    dsimp [g]
    nlinarith
  have hg1 : g ≤ 1 := hge.trans he1
  have hsz := uniform_rectangle_size_budget hδ
    ((by norm_num : (131072 : ℝ) ≤ 603979776).trans hconst)
  have heb : δ ^ (3 * κ) ≤ e := hsz.1
  have hgb : δ ^ (9 * κ) ≤ g := hsz.2
  obtain ⟨a, U, hU, hUsize, hoverlap⟩ := popular_rectangles A B X Y he hA hB hXA hYB hXsize hYsize
  simp only [Fintype.card_coe] at hUsize
  let S' := U.image (fun t : T => (t : ℝ))
  have hS'card : S'.card = U.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hS'T : S' ⊆ T := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    exact u.2
  have hS' : S'.Nonempty := hU.image _
  have hS'size : g * (T.card : ℝ) ≤ (S'.card : ℝ) := by rw [hS'card]; exact hUsize
  let D := 2 * C / g
  have hD : 1 ≤ D := (le_div_iff₀ hg).mpr (by nlinarith)
  have hCD : C / e ≤ D := by
    calc
      C / e ≤ C / g := div_le_div_of_nonneg_left (by linarith) hg hge
      _ ≤ 2 * C / g := by gcongr; linarith
  have hDb : D ≤ δ ^ (-11 * κ) := uniform_frostman_power_budget hδ (by linarith) hCb hgb
    ((by norm_num : (2 : ℝ) ≤ 603979776).trans hconst)
  have hDθ : D ≤ δ ^ (-θ) := hDb.trans
    (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
  have hXF : RealFiniteFrostman δ D σ (X a) :=
    (hAF.subset hδ (by linarith) he (hXA a) (hXsize a)).weaken hδ hCD
  have hYF : RealFiniteFrostman δ D σ (Y a) :=
    (hBF.subset hδ (by linarith) he (hYB a) (hYsize a)).weaken hδ hCD
  have hS'F : RealFiniteFrostman δ D τ S' := hTF.subset hδ (by linarith) hg hS'T hS'size
  have hAp : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  have hBp : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr hB
  have hBcard : δ ^ (2 * κ) * (A.card : ℝ) ≤ (B.card : ℝ) := by
    calc
      _ ≤ δ ^ (2 * κ) * (δ ^ (-2 * κ) * (B.card : ℝ)) := by gcongr
      _ = _ := by rw [← mul_assoc, ← Real.rpow_add hδ]; simp
  have hXa3 : δ ^ (3 * κ) * (A.card : ℝ) ≤ ((X a).card : ℝ) :=
    (mul_le_mul_of_nonneg_right heb hAp.le).trans (hXsize a)
  have hXa5 : δ ^ (5 * κ) * (A.card : ℝ) ≤ ((X a).card : ℝ) :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)) hAp.le).trans hXa3
  have hYa5 : δ ^ (5 * κ) * (A.card : ℝ) ≤ ((Y a).card : ℝ) := by
    calc
      _ = δ ^ (3 * κ) * (δ ^ (2 * κ) * (A.card : ℝ)) := by rw [← mul_assoc, ← Real.rpow_add hδ]; congr 2; ring
      _ ≤ e * (B.card : ℝ) := mul_le_mul heb hBcard (by positivity) he.le
      _ ≤ _ := hYsize a
  have hta : 0 < (a : ℝ) := (Real.rpow_pos_of_pos hδ _).trans_le (hTlow a a.2)
  have hta1 : (a : ℝ) ≤ 1 := (hSunit a (hTS a.2)).2
  obtain ⟨hAA, hBB⟩ := rectangular_projection_self_sums (X a) (Y a) hδ hta hta1 (hX a) (hY a)
    (fun x hx y hy hne => hAsep x (hXA a hx) y (hXA a hy) hne)
    (fun x hx y hy hne => hBsep x (hYB a hx) y (hYB a hy) hne) (hproj a)
  have h144 : (144 : ℝ) ≤ δ ^ (-κ) := (by norm_num : (144 : ℝ) ≤ 603979776).trans hconst
  have hAA' : RealCoverBound δ (X a + X a) (δ ^ (-334 * κ) * (A.card : ℝ)) :=
    hAA.mono (fun _ h => h) (uniform_self_sum_power_budget hδ hAp (hTlow a a.2) hYa5 h144)
  have hBB' : RealCoverBound δ (Y a + Y a) (δ ^ (-334 * κ) * (A.card : ℝ)) :=
    hBB.mono (fun _ h => h) ((show 108 * (δ ^ (-114 * κ) * (A.card : ℝ)) ^ 2 /
      ((a : ℝ) * ((X a).card : ℝ)) ≤ 144 * (δ ^ (-114 * κ) * (A.card : ℝ)) ^ 2 /
      ((a : ℝ) * ((X a).card : ℝ)) by gcongr; norm_num).trans
      (uniform_self_sum_power_budget hδ hAp (hTlow a a.2) hXa5 h144))
  have hsmall (t : ℝ) (ht : t ∈ S') : RealCoverBound δ (X a + realScalarImage t (Y a))
      (δ ^ (-906 * κ) * ((X a).card : ℝ)) := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hXu, hYu⟩ := hoverlap u hu
    have hXu' : δ ^ (9 * κ) * (A.card : ℝ) ≤ ((X a ∩ X u).card : ℝ) :=
      (mul_le_mul_of_nonneg_right hgb hAp.le).trans hXu
    have hYu' : δ ^ (11 * κ) * (A.card : ℝ) ≤ ((Y a ∩ Y u).card : ℝ) := by
      calc
        _ = δ ^ (9 * κ) * (δ ^ (2 * κ) * (A.card : ℝ)) := by rw [← mul_assoc, ← Real.rpow_add hδ]; congr 2; ring
        _ ≤ g * (B.card : ℝ) := mul_le_mul hgb hBcard (by positivity) hg.le
        _ ≤ _ := hYu
    have hUne : (X a ∩ X u).Nonempty := by
      apply Finset.card_pos.mp
      have hh : (0 : ℝ) < (X a ∩ X u).card := (mul_pos (Real.rpow_pos_of_pos hδ _) hAp).trans_le hXu'
      exact_mod_cast hh
    have hVne : (Y a ∩ Y u).Nonempty := by
      apply Finset.card_pos.mp
      have hh : (0 : ℝ) < (Y a ∩ Y u).card := (mul_pos (Real.rpow_pos_of_pos hδ _) hAp).trans_le hYu'
      exact_mod_cast hh
    have htu : 0 < (u : ℝ) := (Real.rpow_pos_of_pos hδ _).trans_le (hTlow u u.2)
    have hh := overlapping_rectangle_projection (X a) (Y a) (X u) (Y u) hδ htu
      (hSunit u (hTS u.2)).2 hUne hVne
      (fun x hx y hy hne => hAsep x (hXA a hx) y (hXA a hy) hne)
      (fun x hx y hy hne => hBsep x (hYB a hx) y (hYB a hy) hne) hAA' hBB' (hproj u)
    apply hh.mono (fun _ h => h)
    apply (uniform_overlap_power_budget hδ hAp (hTlow u u.2) hXu' hYu'
      ((by norm_num : (5184 : ℝ) ≤ 603979776).trans hconst)).trans
    calc
      δ ^ (-903 * κ) * (A.card : ℝ) = δ ^ (-906 * κ) * (δ ^ (3 * κ) * (A.card : ℝ)) := by
        rw [← mul_assoc, ← Real.rpow_add hδ]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hXa3 (Real.rpow_nonneg hδ.le _)
  have hXc : ((X a).card : ℝ) ≤ δ ^ (-α - θ) :=
    (show ((X a).card : ℝ) ≤ (A.card : ℝ) by exact_mod_cast Finset.card_le_card (hXA a)).trans
      (hAc.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)))
  have hYc : ((Y a).card : ℝ) ≤ δ ^ (-α - θ) :=
    (show ((Y a).card : ℝ) ≤ (B.card : ℝ) by exact_mod_cast Finset.card_le_card (hYB a)).trans
      (hBc.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)))
  have hXlo : δ ^ (θ - α) ≤ ((X a).card : ℝ) := by
    calc
      _ ≤ δ ^ (3 * κ + η - α) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
      _ = δ ^ (3 * κ) * δ ^ (η - α) := by rw [← Real.rpow_add hδ]; congr 1; ring
      _ ≤ δ ^ (3 * κ) * (A.card : ℝ) := mul_le_mul_of_nonneg_left hAlo (by positivity)
      _ ≤ _ := hXa3
  have hYlo : δ ^ (θ - α) ≤ ((Y a).card : ℝ) := by
    calc
      _ ≤ δ ^ (3 * κ + η - α) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
      _ = δ ^ (3 * κ) * δ ^ (η - α) := by rw [← Real.rpow_add hδ]; congr 1; ring
      _ ≤ δ ^ (3 * κ) * (B.card : ℝ) := mul_le_mul_of_nonneg_left hBlo (by positivity)
      _ ≤ e * (B.card : ℝ) := mul_le_mul_of_nonneg_right heb (by positivity)
      _ ≤ _ := hYsize a
  obtain ⟨t, ht, htlarge⟩ := hproject δ σ τ α D hδ hδP hσ hτ hα hαmax hD hDθ (X a) (Y a) S' (hX a) (hY a) hS'
    (fun s hs => hSunit s (hTS (hS'T hs))) hXF hYF hS'F
    (fun x hx y hy hne => hAsep x (hXA a hx) y (hXA a hy) hne)
    (fun x hx y hy hne => hBsep x (hYB a hx) y (hYB a hy) hne)
    hXc hYc hXlo hYlo
  obtain ⟨n, centers, hcov, hn⟩ := hsmall t ht
  rw [rectangular_projection_image] at htlarge
  have hlower := htlarge n centers hcov
  have hXp : (0 : ℝ) < (X a).card := by exact_mod_cast Finset.card_pos.mpr (hX a)
  have hstrict : δ ^ (-906 * κ) * ((X a).card : ℝ) < δ ^ (-θ) * ((X a).card : ℝ) :=
    mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_exponent_gt hδ hδlt (by linarith)) hXp
  exact (not_le_of_gt hstrict) (hlower.trans hn)

end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.graph_square_expansion, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/GraphSquareExpansion.lean:16-193, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealCoverBound RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
open scoped Classical

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- A nearly full graph in two small separated coordinate sets expands in
some positively nonconcentrated direction, assuming only a square-count
Frostman exponent greater than one for the graph itself. The dense subset
whose projection expands may depend on the direction. -/
theorem graph_square_expansion (ε b β : ℝ) (hε : 0 < ε) (hb : 0 < b) (hβ : 0 < β) :
    ∃ η δ₀ : ℝ, 0 < η ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ α γ τ C : ℝ, 0 < δ → δ ≤ δ₀ → 0 ≤ α → α ≤ 1 - ε →
        1 + b ≤ γ → β ≤ τ → 1 ≤ C → C ≤ δ ^ (-η) →
        ∀ (G : Finset (ℝ × ℝ)) (S : Finset ℝ), G.Nonempty → S.Nonempty →
          (∀ p ∈ G, |p.1| ≤ 4 ∧ |p.2| ≤ 4) →
          RectangleFrostman δ C γ G → RealFiniteFrostman δ C τ S →
          (∀ t ∈ S, t ∈ Set.Icc (0 : ℝ) 1) →
          (∀ a ∈ G.image Prod.fst, ∀ a' ∈ G.image Prod.fst, a ≠ a' → δ ≤ dist a a') →
          (∀ a ∈ G.image Prod.snd, ∀ a' ∈ G.image Prod.snd, a ≠ a' → δ ≤ dist a a') →
          ((G.image Prod.fst).card : ℝ) ≤ δ ^ (-α - η) →
          ((G.image Prod.snd).card : ℝ) ≤ δ ^ (-α - η) →
          δ ^ (η - 2 * α) ≤ (G.card : ℝ) →
          ∃ t ∈ S, ∀ H : Finset (ℝ × ℝ), H ⊆ G →
            δ ^ η * (G.card : ℝ) ≤ (H.card : ℝ) →
            CoverLower δ ((fun p : ℝ × ℝ => p.1 + t * p.2) '' (↑H : Set (ℝ × ℝ)))
              (δ ^ (-α - η)) := by
  classical
  obtain ⟨θ, rP, hθ, hrP, hrP1, hproject⟩ := uniform_weak_coordinate_expansion ε b β hε hb hβ
  let η := θ / 100
  have hη : 0 < η := by dsimp [η]; positivity
  have hηθ : 100 * η ≤ θ := by dsimp [η]; linarith
  obtain ⟨rC, hrC, hrC1, hconstant⟩ := exists_power_bound 80 hη
  refine ⟨η, min rP rC, hη, lt_min hrP hrC, (min_le_left _ _).trans hrP1, ?_⟩
  intro δ α γ τ C hδ hδs hα hαmax hγ hτ hC hCb G S hGne hSne hbound hGF hSF hSunit hAsep hBsep hAc hBc hGc
  have hδP : δ ≤ rP := hδs.trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := hδP.trans hrP1
  have h80 : 80 ≤ δ ^ (-η) := hconstant δ hδ (hδs.trans (min_le_right _ _))
  have hsmall : δ ^ η ≤ 1 / 2 := by
    have hh := mul_le_mul_of_nonneg_right h80 (Real.rpow_nonneg hδ.le η)
    rw [← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero] at hh
    nlinarith [Real.rpow_pos_of_pos hδ η]
  let A := G.image Prod.fst
  let B := G.image Prod.snd
  have hAp : (0 : ℝ) < A.card := by exact_mod_cast (hGne.image Prod.fst).card_pos
  have hBp : (0 : ℝ) < B.card := by exact_mod_cast (hGne.image Prod.snd).card_pos
  have hGp : (0 : ℝ) < G.card := by exact_mod_cast hGne.card_pos
  have hGprod : (G.card : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) := by
    have hh : G ⊆ A ×ˢ B := fun p hp => Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
    have hc := Finset.card_le_card hh
    rw [Finset.card_product] at hc
    exact_mod_cast hc
  have lower {u v : ℝ} (hu : 0 ≤ u) (hprod : (G.card : ℝ) ≤ u * v)
      (hv : v ≤ δ ^ (-α - η)) : δ ^ (2 * η - α) ≤ u := by
    have hh := hGc.trans (hprod.trans (mul_le_mul_of_nonneg_left hv hu))
    calc
      δ ^ (2 * η - α) = δ ^ (η - 2 * α) * δ ^ (α + η) := by
        rw [← Real.rpow_add hδ]; congr 1; ring
      _ ≤ (u * δ ^ (-α - η)) * δ ^ (α + η) :=
        mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hδ.le _)
      _ = u := by
        rw [mul_assoc, ← Real.rpow_add hδ, show -α - η + (α + η) = 0 by ring,
          Real.rpow_zero, mul_one]
  have hAlow : δ ^ (2 * η - α) ≤ (A.card : ℝ) := lower hAp.le hGprod hBc
  have hBlow : δ ^ (2 * η - α) ≤ (B.card : ℝ) := lower hBp.le (by nlinarith [hGprod]) hAc
  let d := δ ^ (3 * η)
  let e := δ ^ (2 * η) / 4
  have hd : 0 < d := Real.rpow_pos_of_pos hδ _
  have hd1 : d ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by positivity)
  have he : 0 < e := by dsimp [e]; positivity
  have he1 : e ≤ 1 / 4 := by
    have hh := Real.rpow_le_one hδ.le hδ1 (show 0 ≤ 2 * η by positivity)
    dsimp [e]; linarith
  have hdense : d * (A.card : ℝ) * (B.card : ℝ) ≤ (G.card : ℝ) := by
    calc
      _ ≤ d * δ ^ (-α - η) * δ ^ (-α - η) := by gcongr
      _ = δ ^ (η - 2 * α) := by dsimp [d]; rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]; congr 1; ring
      _ ≤ _ := hGc
  obtain ⟨Q, hQG, hQne, hQsize, hQAF, hQBF, hQAlo, hQBlo⟩ :=
    dense_rectangle_frostman_refinement G hδ hC (by linarith) hd hd1 he he1 hGne hGF hbound hdense
  let A' := Q.image Prod.fst
  let B' := Q.image Prod.snd
  let D := 10 * C / (e * d)
  have hed : 0 < e * d := mul_pos he hd
  have hed1 : e * d ≤ 1 := by nlinarith
  have hCD : C ≤ D := by
    dsimp [D]
    apply (le_div_iff₀ hed).mpr
    nlinarith [mul_le_mul_of_nonneg_left hed1 (show 0 ≤ C by linarith)]
  have hD : 1 ≤ D := hC.trans hCD
  have hDb : D ≤ δ ^ (-7 * η) := by
    have heq : D = 40 * C / δ ^ (5 * η) := by
      have hh : e * d = δ ^ (5 * η) / 4 := by
        dsimp [e, d]
        rw [div_mul_eq_mul_div, ← Real.rpow_add hδ]
        congr 1
        congr 1
        ring
      dsimp [D]
      rw [hh]
      field_simp
      ring
    rw [heq]
    calc
      40 * C / δ ^ (5 * η) ≤ δ ^ (-η) * δ ^ (-η) / δ ^ (5 * η) := by gcongr; linarith
      _ = δ ^ (-7 * η) := by rw [← Real.rpow_add hδ, ← Real.rpow_sub hδ]; congr 1; ring
  have hDθ : D ≤ δ ^ (-θ) := hDb.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
  have hA'sub : A' ⊆ A := Finset.image_subset_image hQG
  have hB'sub : B' ⊆ B := Finset.image_subset_image hQG
  have hA'c : (A'.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Finset.card_le_card hA'sub
  have hB'c : (B'.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast Finset.card_le_card hB'sub
  have hlower {u v : ℝ} (hu : δ ^ (2 * η - α) ≤ u)
      (hv : (d / 2) * u ≤ v) : δ ^ (6 * η - α) ≤ v := by
    calc
      _ = δ ^ η * δ ^ (5 * η - α) := by rw [← Real.rpow_add hδ]; congr 1; ring
      _ ≤ (1 / 2) * δ ^ (5 * η - α) := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = (d / 2) * δ ^ (2 * η - α) := by
        rw [show 5 * η - α = 3 * η + (2 * η - α) by ring, Real.rpow_add hδ]
        dsimp [d]
        ring
      _ ≤ (d / 2) * u := mul_le_mul_of_nonneg_left hu (by positivity)
      _ ≤ v := hv
  have hA'lo : δ ^ (6 * η - α) ≤ (A'.card : ℝ) := hlower hAlow hQAlo
  have hB'lo : δ ^ (6 * η - α) ≤ (B'.card : ℝ) := hlower hBlow hQBlo
  obtain ⟨t, ht, htexpand⟩ := hproject δ (γ - 1) τ α D hδ hδP (by linarith) hτ hα hαmax hD hDθ
    A' B' S (hQne.image Prod.fst) (hQne.image Prod.snd) hSne hSunit hQAF hQBF (hSF.weaken hδ hCD)
    (fun a ha a' ha' hne => hAsep a (hA'sub ha) a' (hA'sub ha') hne)
    (fun a ha a' ha' hne => hBsep a (hB'sub ha) a' (hB'sub ha') hne)
    ((hA'c.trans hAc).trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)))
    ((hB'c.trans hBc).trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)))
    ((Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith : 6 * η - α ≤ θ - α)).trans hA'lo)
    ((Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith : 6 * η - α ≤ θ - α)).trans hB'lo)
  refine ⟨t, ht, ?_⟩
  intro H hHG hHsize
  let L := H ∩ Q
  have hLQ : L ⊆ Q := Finset.inter_subset_right
  have hLH : L ⊆ H := Finset.inter_subset_left
  have hLprod : L ⊆ A' ×ˢ B' := fun p hp => Finset.mem_product.mpr
    ⟨Finset.mem_image.mpr ⟨p, hLQ hp, rfl⟩, Finset.mem_image.mpr ⟨p, hLQ hp, rfl⟩⟩
  have hLsize : (δ ^ η / 2) * (G.card : ℝ) ≤ (L.card : ℝ) := by
    have huc : ((H ∪ Q).card : ℝ) ≤ (G.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.union_subset hHG hQG)
    have hid : ((H ∪ Q).card : ℝ) + (L.card : ℝ) = (H.card : ℝ) + (Q.card : ℝ) := by
      exact_mod_cast Finset.card_union_add_card_inter H Q
    have he2 : 2 * e ≤ δ ^ η / 2 := by
      have hh := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (show η ≤ 2 * η by linarith)
      dsimp [e]; linarith
    nlinarith [mul_le_mul_of_nonneg_right he2 hGp.le]
  have hLbig : δ ^ (5 * η) * (A.card : ℝ) * (B.card : ℝ) ≤ (L.card : ℝ) := by
    calc
      _ = δ ^ η * (δ ^ (4 * η) * (A.card : ℝ) * (B.card : ℝ)) := by rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hδ]; congr 3; ring
      _ ≤ (1 / 2) * (δ ^ (4 * η) * (A.card : ℝ) * (B.card : ℝ)) :=
        mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = (δ ^ η / 2) * (d * (A.card : ℝ) * (B.card : ℝ)) := by
        rw [show 4 * η = η + 3 * η by ring, Real.rpow_add hδ]
        dsimp [d]
        ring
      _ ≤ (δ ^ η / 2) * (G.card : ℝ) := mul_le_mul_of_nonneg_left hdense (by positivity)
      _ ≤ _ := hLsize
  have hrel : δ ^ θ * (A'.card : ℝ) * (B'.card : ℝ) ≤
      ((Finset.univ.filter (fun p : A' × B' => ((p.1 : ℝ), (p.2 : ℝ)) ∈ L)).card : ℝ) := by
    rw [rectangle_relation_card A' B' L hLprod]
    calc
      _ ≤ δ ^ (5 * η) * (A.card : ℝ) * (B.card : ℝ) := by
        have hp : δ ^ θ ≤ δ ^ (5 * η) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
        exact mul_le_mul (mul_le_mul hp hA'c (Nat.cast_nonneg _)
          (Real.rpow_nonneg hδ.le _)) hB'c (Nat.cast_nonneg _)
          (mul_nonneg (Real.rpow_nonneg hδ.le _) (Nat.cast_nonneg _))
      _ ≤ _ := hLbig
  have hlarge := htexpand (fun a b => ((a : ℝ), (b : ℝ)) ∈ L) (by convert hrel using 1 <;> congr)
  have heq : (fun q : A' × B' => (q.1 : ℝ) + t * (q.2 : ℝ)) ''
      (↑(Finset.univ.filter (fun q : A' × B' => ((q.1 : ℝ), (q.2 : ℝ)) ∈ L)) : Set (A' × B')) =
      (fun p : ℝ × ℝ => p.1 + t * p.2) '' (↑L : Set (ℝ × ℝ)) :=
    rectangle_relation_projection A' B' L hLprod t
  have hlarge' : CoverLower δ ((fun p : ℝ × ℝ => p.1 + t * p.2) '' (↑L : Set (ℝ × ℝ)))
      (δ ^ (-θ) * (A'.card : ℝ)) := by
    rw [← heq]
    convert hlarge using 1 <;> congr
  apply (hlarge'.mono_set (Set.image_mono (show (↑L : Set (ℝ × ℝ)) ⊆ ↑H from hLH))).weaken
  calc
    δ ^ (-α - η) ≤ δ ^ (6 * η - α - θ) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
    _ = δ ^ (-θ) * δ ^ (6 * η - α) := by rw [← Real.rpow_add hδ]; congr 1; ring
    _ ≤ δ ^ (-θ) * (A'.card : ℝ) := mul_le_mul_of_nonneg_left hA'lo (by positivity)

end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP
