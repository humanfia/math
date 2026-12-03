import Mathlib
import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.Adapted.SpreadBush.Zoom
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part12
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part0
-- Adapted from LOT tree oai_078_bochner_riesz_three, obligation o168 (br3_rw_saturated_spatial_collision), branch x0620, file Submission/Obl/br3_rw_saturated_spatial_collision/Adapted/SpreadBush/Select.lean (commit c4314ea; own code of sessions x0618/x0620 on o168, first written by x0620; files under Adapted/ say where their own code came from). Only the namespace and module paths were changed (to Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain).
-- Adapted from LOT tree oai_078_bochner_riesz_three, obligation o141 (br3_rw_ahlfors_two_scale_gain), branch x0514, file Submission/Lib/BR3SpreadBush/Select.lean (commit 2e096d0, x0514's pending lib contribution Submission.Lib.BR3SpreadBush; own code of session x0514, first written under Submission/Obl/br3_rw_ahlfors_two_scale_gain/). Only the namespace was changed; to be replaced by an import once it is in lib.


/-!
# Selection layer for the canonical zoom count

Adapted from: here:o141 (own code of session x0514, first written on o141 branch x0514
under `Submission/Obl/br3_rw_ahlfors_two_scale_gain/`).

From a point cell `Q` and a set `B` of line cells used by many of
its points, select the data required by `canonical_zoom_count`:

* `cells_per_slope_le_three`: the fibre of a point meets at most three line cells
  with a given slope index (`2ρ ≤ Δ`);
* `select_spread_cells`: one cell per slope index, slope indices in one residue
  class modulo three, keeping a ninth of the cells;
* `selected_cells_nc`: such a family is `s`-nonconcentrated in slope, with the
  constant `A 9^s ρ^(-η)` relative to `Δ^(-s)` (disjoint `3 × 3` blocks, each
  carrying a `Δ`-ball of the fibre);
* `exists_thin_subset`: a `ρ`-separated planar set has a `3ρ`-separated subset
  with at least `1/2026` of its points.
-/

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.Adapted.SpreadBush

open Finset
open Submission.Lib.BR3Incidence (Plane residual)

/-- A finite set of integers with pairwise differences at most two has at most
three elements. -/
theorem int_card_le_three_of_diam (Y : Finset ℤ) (h : ∀ a ∈ Y, ∀ b ∈ Y, |a - b| ≤ 2) :
    Y.card ≤ 3 := by
  rcases Y.eq_empty_or_nonempty with hY | hY
  · simp [hY]
  · set a := Y.min' hY
    have hsub : Y ⊆ Finset.Icc a (a + 2) := by
      intro b hb
      have hab := h a (Y.min'_mem hY) b hb
      have hle := Y.min'_le b hb
      rw [abs_le] at hab
      exact Finset.mem_Icc.mpr ⟨hle, by omega⟩
    have := card_le_card hsub
    simp only [Int.card_Icc] at this
    omega

/-- The fibre of a point meets at most three line cells with a given slope index. -/
theorem cells_per_slope_le_three {ρ Δ : ℝ} (hΔ : 0 < Δ) (h2ρ : 2 * ρ ≤ Δ)
    {x : Plane} (hx0 : |x 0| ≤ 1) {T : Finset Plane}
    (hinc : ∀ l ∈ T, |residual x l| ≤ ρ) (i : ℤ) :
    ((T.image (lcell Δ)).filter (fun τ => τ.1 = i)).card ≤ 3 := by
  classical
  have hinj : Set.InjOn Prod.snd (((T.image (lcell Δ)).filter (fun τ => τ.1 = i)) : Set (ℤ × ℤ)) := by
    intro τ hτ τ' hτ' h
    have h1 := (mem_filter.mp hτ).2
    have h1' := (mem_filter.mp hτ').2
    exact Prod.ext (h1.trans h1'.symm) h
  rw [← card_image_of_injOn hinj]
  apply int_card_le_three_of_diam
  intro a ha b hb
  obtain ⟨τ, hτ, rfl⟩ := mem_image.mp ha
  obtain ⟨τ', hτ', rfl⟩ := mem_image.mp hb
  obtain ⟨hτimg, hτi⟩ := mem_filter.mp hτ
  obtain ⟨hτ'img, hτ'i⟩ := mem_filter.mp hτ'
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hτimg
  obtain ⟨l', hl', rfl⟩ := mem_image.mp hτ'img
  -- same slope index: slopes within Δ
  have hs : ⌊l 0 / Δ⌋ = ⌊l' 0 / Δ⌋ := by
    have := hτi; have := hτ'i; simp only [lcell] at *; omega
  have hsl := Int.abs_sub_lt_one_of_floor_eq_floor hs
  rw [← sub_div, abs_div, abs_of_pos hΔ, div_lt_one hΔ] at hsl
  have hint := Submission.Lib.BR3Incidence.incident_intercept_bound hx0 (hinc l hl) (hinc l' hl')
  have hclose : |l 1 - l' 1| ≤ 2 * Δ := by linarith
  -- floors of intercepts differ by at most two
  simp only [lcell]
  have ha := Int.floor_le (l 1 / Δ)
  have ha' := Int.lt_floor_add_one (l 1 / Δ)
  have hb := Int.floor_le (l' 1 / Δ)
  have hb' := Int.lt_floor_add_one (l' 1 / Δ)
  have hq : |l 1 / Δ - l' 1 / Δ| ≤ 2 := by
    rw [← sub_div, abs_div, abs_of_pos hΔ, div_le_iff₀ hΔ]; linarith
  rw [abs_le] at hq
  have hlt : ((⌊l 1 / Δ⌋ - ⌊l' 1 / Δ⌋ : ℤ) : ℝ) < 3 := by push_cast; linarith
  have hgt : (-3 : ℝ) < ((⌊l 1 / Δ⌋ - ⌊l' 1 / Δ⌋ : ℤ) : ℝ) := by push_cast; linarith
  have hlt' : ⌊l 1 / Δ⌋ - ⌊l' 1 / Δ⌋ < 3 := by exact_mod_cast hlt
  have hgt' : -3 < ⌊l 1 / Δ⌋ - ⌊l' 1 / Δ⌋ := by exact_mod_cast hgt
  rw [abs_le]; constructor <;> omega

/-- One cell per slope index, slope indices in one residue class modulo three. -/
theorem select_spread_cells (C : Finset (ℤ × ℤ))
    (hthree : ∀ i : ℤ, (C.filter (fun τ => τ.1 = i)).card ≤ 3) :
    ∃ S ⊆ C, C.card ≤ 9 * S.card ∧
      ∀ τ ∈ S, ∀ τ' ∈ S, τ ≠ τ' → 3 ≤ |τ.1 - τ'.1| := by
  classical
  set I := C.image Prod.fst
  -- `#C ≤ 3 #I`
  have hCI : C.card ≤ 3 * I.card := by
    have hcover : C = I.biUnion (fun i => C.filter (fun τ => τ.1 = i)) := by
      ext τ
      constructor
      · intro hτ
        exact mem_biUnion.mpr ⟨τ.1, mem_image.mpr ⟨τ, hτ, rfl⟩, mem_filter.mpr ⟨hτ, rfl⟩⟩
      · intro hτ
        obtain ⟨i, _, hτ⟩ := mem_biUnion.mp hτ
        exact (mem_filter.mp hτ).1
    calc C.card = (I.biUnion (fun i => C.filter (fun τ => τ.1 = i))).card := by rw [← hcover]
      _ ≤ ∑ i ∈ I, (C.filter (fun τ => τ.1 = i)).card := card_biUnion_le
      _ ≤ ∑ _i ∈ I, 3 := sum_le_sum (fun i _ => hthree i)
      _ = 3 * I.card := by rw [sum_const, smul_eq_mul, mul_comm]
  -- a large residue class of slope indices
  have hsplit : (I.filter (fun i => i % 3 = 0)).card + (I.filter (fun i => i % 3 = 1)).card +
      (I.filter (fun i => i % 3 = 2)).card = I.card := by
    have e1 := card_filter_add_card_filter_not (s := I) (fun i => i % 3 = 0)
    have e2 := card_filter_add_card_filter_not (s := I.filter (fun i => ¬ i % 3 = 0))
      (fun i => i % 3 = 1)
    have f1 : (I.filter (fun i => ¬ i % 3 = 0)).filter (fun i => i % 3 = 1) =
        I.filter (fun i => i % 3 = 1) := by
      rw [filter_filter]; apply filter_congr; intro i _; omega
    have f2 : (I.filter (fun i => ¬ i % 3 = 0)).filter (fun i => ¬ i % 3 = 1) =
        I.filter (fun i => i % 3 = 2) := by
      rw [filter_filter]; apply filter_congr; intro i _
      have h0 := Int.emod_nonneg i (by norm_num : (3 : ℤ) ≠ 0)
      have h1 := Int.emod_lt_of_pos i (by norm_num : (0 : ℤ) < 3)
      omega
    rw [f1, f2] at e2
    omega
  have hres : ∃ r : ℤ, I.card ≤ 3 * (I.filter (fun i => i % 3 = r)).card := by
    by_cases h0 : I.card ≤ 3 * (I.filter (fun i => i % 3 = 0)).card
    · exact ⟨0, h0⟩
    by_cases h1 : I.card ≤ 3 * (I.filter (fun i => i % 3 = 1)).card
    · exact ⟨1, h1⟩
    exact ⟨2, by omega⟩
  obtain ⟨r, hr⟩ := hres
  set J := I.filter (fun i => i % 3 = r)
  have hpick : ∀ i ∈ J, ∃ τ ∈ C, τ.1 = i := by
    intro i hi
    obtain ⟨τ, hτ, hτi⟩ := mem_image.mp (mem_filter.mp hi).1
    exact ⟨τ, hτ, hτi⟩
  choose! pick hpickC hpick1 using hpick
  refine ⟨J.image pick, ?_, ?_, ?_⟩
  · intro τ hτ
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hτ
    exact hpickC i hi
  · have hinj : Set.InjOn pick (J : Set ℤ) := by
      intro i hi j hj h
      rw [← hpick1 i hi, ← hpick1 j hj, h]
    rw [card_image_of_injOn hinj]
    omega
  · intro τ hτ τ' hτ' hne
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hτ
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hτ'
    rw [hpick1 i hi, hpick1 j hj]
    have hij : i ≠ j := fun h => hne (by rw [h])
    have hri := (mem_filter.mp hi).2
    have hrj := (mem_filter.mp hj).2
    have hdiv : (3 : ℤ) ∣ i - j := by
      rw [Int.dvd_iff_emod_eq_zero]; omega
    obtain ⟨k, hk⟩ := hdiv
    have hk0 : k ≠ 0 := by
      intro hk0; apply hij; rw [hk0, mul_zero] at hk; omega
    rw [hk, abs_mul]
    have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
    norm_num
    linarith

open Classical in
/-- A family of met line cells with slope indices at least three apart is
nonconcentrated in slope: disjoint `3 × 3` blocks each carry a `Δ`-ball of the fibre. -/
theorem selected_cells_nc {ρ η s Δ A : ℝ} (hΔ : 0 < Δ) (hρΔ : ρ ≤ Δ)
    (hΔ1 : Δ ≤ 1) (hs : 0 ≤ s)
    {x : Plane} (hx0 : |x 0| ≤ 1) {T : Finset Plane} {m : ℕ}
    (hinc : ∀ l ∈ T, |residual x l| ≤ ρ)
    (hcard : T.card = m)
    (hup : ∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      ((T.filter (fun l => dist l z ≤ r)).card : ℝ) ≤ A * r ^ s * m)
    (hlow : ∀ l ∈ T, ∀ r : ℝ, ρ ≤ r → r ≤ 1 →
      ρ ^ η * r ^ s * m ≤ ((T.filter (fun v => dist v l ≤ r)).card : ℝ))
    (S : Finset (ℤ × ℤ)) (hSmet : S ⊆ T.image (lcell Δ))
    (hSsep : ∀ τ ∈ S, ∀ τ' ∈ S, τ ≠ τ' → 3 ≤ |τ.1 - τ'.1|)
    (z r : ℝ) (hr : Δ ≤ r) :
    ρ ^ η * Δ ^ s * m * ((S.filter (fun τ => |(τ.1 : ℝ) * Δ / 2 - z| ≤ r)).card : ℝ) ≤
      max A 1 * (9 * r) ^ s * m := by
  set W := S.filter (fun τ => |(τ.1 : ℝ) * Δ / 2 - z| ≤ r)
  set blk : ℤ × ℤ → Finset Plane := fun τ => T.filter (Near Δ τ)
  have hdisj : (W : Set (ℤ × ℤ)).PairwiseDisjoint blk := by
    intro τ hτ τ' hτ' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro l hl hl'
    have h1 := (mem_filter.mp hl).2.1
    have h2 := (mem_filter.mp hl').2.1
    have h3 := hSsep τ (mem_filter.mp hτ).1 τ' (mem_filter.mp hτ').1 hne
    rw [abs_le] at h1 h2
    rw [le_abs] at h3
    omega
  set c : Plane := !₂[2 * z, x 1 - 2 * z * x 0]
  have hsub : W.biUnion blk ⊆ T.filter (fun l => dist l c ≤ 9 * r) := by
    intro l hl
    obtain ⟨τ, hτ, hlτ⟩ := mem_biUnion.mp hl
    obtain ⟨hlT, hnear⟩ := mem_filter.mp hlτ
    refine mem_filter.mpr ⟨hlT, ?_⟩
    have hsl := near_slope_bound hΔ hnear
    have hw := (mem_filter.mp hτ).2
    have hres := hinc l hlT
    unfold Submission.Lib.BR3Incidence.residual at hres
    have hl0 : |l 0 - 2 * z| ≤ 4 * r := by
      rw [abs_le] at hsl hw ⊢
      constructor <;> linarith
    have hl1 : |l 1 - (x 1 - 2 * z * x 0)| ≤ 5 * r := by
      have hsplit : l 1 - (x 1 - 2 * z * x 0) =
          -(x 1 - l 0 * x 0 - l 1) - (l 0 - 2 * z) * x 0 := by ring
      rw [hsplit]
      have hprod : |(l 0 - 2 * z) * x 0| ≤ 4 * r := by
        rw [abs_mul]
        calc |l 0 - 2 * z| * |x 0| ≤ 4 * r * 1 :=
              mul_le_mul hl0 hx0 (abs_nonneg _) (by linarith)
          _ = 4 * r := by ring
      calc |-(x 1 - l 0 * x 0 - l 1) - (l 0 - 2 * z) * x 0|
          ≤ |-(x 1 - l 0 * x 0 - l 1)| + |(l 0 - 2 * z) * x 0| := abs_sub _ _
        _ ≤ ρ + 4 * r := by rw [abs_neg]; linarith
        _ ≤ 5 * r := by linarith
    have hd := Submission.Lib.BR3Incidence.plane_dist_le l c
    have hc0 : c 0 = 2 * z := by simp [c]
    have hc1 : c 1 = x 1 - 2 * z * x 0 := by simp [c]
    rw [hc0, hc1] at hd
    linarith
  have hblk : ∀ τ ∈ W, ρ ^ η * Δ ^ s * m ≤ ((blk τ).card : ℝ) := by
    intro τ hτ
    obtain ⟨l0, hl0, hl0τ⟩ := mem_image.mp (hSmet (mem_filter.mp hτ).1)
    exact users_fibre_lower hΔ hρΔ hΔ1 hlow hl0 hl0τ
  have hsum : ρ ^ η * Δ ^ s * m * (W.card : ℝ) ≤ ((W.biUnion blk).card : ℝ) := by
    rw [card_biUnion hdisj]
    push_cast
    have hconst : ∑ _τ ∈ W, ρ ^ η * Δ ^ s * (m : ℝ) = ρ ^ η * Δ ^ s * m * W.card := by
      rw [sum_const, nsmul_eq_mul]; ring
    rw [← hconst]
    exact sum_le_sum hblk
  have hball : ((T.filter (fun l => dist l c ≤ 9 * r)).card : ℝ) ≤ max A 1 * (9 * r) ^ s * m := by
    by_cases h9 : 9 * r ≤ 1
    · calc _ ≤ A * (9 * r) ^ s * m := hup c (9 * r) (by linarith) h9
        _ ≤ max A 1 * (9 * r) ^ s * m := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_nonneg (by linarith) _)
    · push Not at h9
      calc ((T.filter (fun l => dist l c ≤ 9 * r)).card : ℝ) ≤ (T.card : ℝ) := by
            exact_mod_cast card_filter_le _ _
        _ = 1 * 1 * m := by rw [hcard]; ring
        _ ≤ max A 1 * (9 * r) ^ s * m := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul (le_max_right _ _) (Real.one_le_rpow h9.le hs) zero_le_one
            (le_trans zero_le_one (le_max_right _ _))
  calc _ ≤ ((W.biUnion blk).card : ℝ) := hsum
    _ ≤ ((T.filter (fun l => dist l c ≤ 9 * r)).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ _ := hball

/-- A `ρ`-separated planar set has a `3ρ`-separated subset with at least `1/2026` of its
points. -/
theorem exists_thin_subset {ρ : ℝ} (hρ : 0 < ρ) (X : Finset Plane) (hX : X.Nonempty)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ρ ≤ dist x y) :
    ∃ Y ⊆ X, Y.Nonempty ∧ X.card ≤ 2026 * Y.card ∧
      ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → 3 * ρ ≤ dist x y := by
  classical
  have hlocal : ∀ x ∈ X, (X.filter (fun y => id y ∈ Metric.ball (id x) (3 * ρ))).card ≤ 2025 := by
    intro x _
    have h := Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP.separated_card_le_ball
      hρ (by linarith : ρ ≤ 3 * ρ) (X.filter (fun y => id y ∈ Metric.ball (id x) (3 * ρ))) x
      (fun y hy => (Metric.mem_ball.mp (mem_filter.mp hy).2).le)
      (fun y hy z hz hne => hsep y (mem_filter.mp hy).1 z (mem_filter.mp hz).1 hne)
    have h9 : (3 * ρ / ρ) ^ 2 = 9 := by field_simp; norm_num
    rw [h9] at h
    have : ((X.filter (fun y => id y ∈ Metric.ball (id x) (3 * ρ))).card : ℝ) ≤ 2025 := by
      linarith
    exact_mod_cast this
  obtain ⟨Y, hYX, hYw, hYsep⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine.separated_weighted_subset
      X id (fun _ => (1 : ℝ)) hlocal
  simp only [sum_const, nsmul_eq_mul, mul_one] at hYw
  have hcard : X.card ≤ 2026 * Y.card := by
    have : (X.card : ℝ) ≤ 2026 * Y.card := by push_cast at hYw; linarith
    exact_mod_cast this
  refine ⟨Y, hYX, ?_, hcard, fun x hx y hy hne => hYsep x hx y hy hne⟩
  have hX0 := card_pos.mpr hX
  exact card_pos.mp (by omega)

theorem dist_zpt_ge {Δ : ℝ} (hΔ : 0 < Δ) (Q : ℤ × ℤ) (x y : Plane) :
    dist x y ≤ 3 * Δ * dist (zpt Δ Q x) (zpt Δ Q y) := by
  have hx := Submission.Lib.BR3Incidence.plane_dist_sq x y
  have hz := Submission.Lib.BR3Incidence.plane_dist_sq (zpt Δ Q x) (zpt Δ Q y)
  have e0 : zpt Δ Q x 0 - zpt Δ Q y 0 = 2 * (x 0 - y 0) / (3 * Δ) := by
    simp [zpt]; field_simp; ring
  have e1 : zpt Δ Q x 1 - zpt Δ Q y 1 = (x 1 - y 1) / (3 * Δ) := by
    simp [zpt]; field_simp; ring
  rw [e0, e1] at hz
  have hscale : (3 * Δ) ^ 2 * ((2 * (x 0 - y 0) / (3 * Δ)) ^ 2 + ((x 1 - y 1) / (3 * Δ)) ^ 2) =
      4 * (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    field_simp; ring
  have key : dist x y ^ 2 ≤ (3 * Δ * dist (zpt Δ Q x) (zpt Δ Q y)) ^ 2 := by
    rw [mul_pow, hz, hscale, hx]
    nlinarith [sq_nonneg (x 0 - y 0)]
  have hb : 0 ≤ 3 * Δ * dist (zpt Δ Q x) (zpt Δ Q y) := by positivity
  exact le_of_pow_le_pow_left₀ two_ne_zero hb key

end Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.Adapted.SpreadBush

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.Adapted.SpreadBush

open Finset
open Submission.Lib.BR3Incidence (Plane residual)

theorem dist_zinv_le {Δ : ℝ} (hΔ : 0 < Δ) (Q : ℤ × ℤ) (a c : Plane) :
    dist (zinv Δ Q a) (zinv Δ Q c) ≤ 3 * Δ * dist a c := by
  have hx := Submission.Lib.BR3Incidence.plane_dist_sq (zinv Δ Q a) (zinv Δ Q c)
  have hz := Submission.Lib.BR3Incidence.plane_dist_sq a c
  have e0 : zinv Δ Q a 0 - zinv Δ Q c 0 = 3 * Δ / 2 * (a 0 - c 0) := by
    simp [zinv]; ring
  have e1 : zinv Δ Q a 1 - zinv Δ Q c 1 = 3 * Δ * (a 1 - c 1) := by
    simp [zinv]; ring
  rw [e0, e1] at hx
  have key : dist (zinv Δ Q a) (zinv Δ Q c) ^ 2 ≤ (3 * Δ * dist a c) ^ 2 := by
    rw [hx, show (3 * Δ * dist a c) ^ 2 = (3 * Δ) ^ 2 * dist a c ^ 2 by ring, hz]
    nlinarith [sq_nonneg (a 0 - c 0), sq_nonneg Δ]
  have hb : 0 ≤ 3 * Δ * dist a c := by positivity
  exact le_of_pow_le_pow_left₀ two_ne_zero hb key

open Classical in
/-- **Zoom bound for a family of directions.** If the points of `X0` (inside the cell
`Q`) each meet at least `n0` line cells of `B`, an incidence bound at scale `Δ` gives
`ca Δ^(-b+α) mz ≤ ∑_{τ ∈ B} hcount Q τ` for `mz = n0 / 9`, provided the explicit
constants fit the incidence tolerance. -/
theorem zoom_half_bound {s d b α ηa ρa ca : ℝ}
    (hB : ∀ ρ' : ℝ, 0 < ρ' → ρ' < ρa → ∀ (P' : Finset Plane) (m' : ℕ)
      (T' : Plane → Finset Plane),
      ZCfg ρ' ηa s d P' m' T' → ca * ρ' ^ (-b + α) * m' ≤ ((P'.biUnion T').card : ℝ))
    {ρ η Δ A : ℝ} (hρ : 0 < ρ) (hΔ : 0 < Δ) (hΔρ : Δ * Δ = ρ) (hΔa : Δ < ρa)
    (hΔsmall : Δ ≤ 1 / 8) (hs : 0 ≤ s)
    (P : Finset Plane) (T : Plane → Finset Plane) (m : ℕ)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hPsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y)
    (hPnc : ∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ A * r ^ d * P.card)
    (hTcard : ∀ x ∈ P, (T x).card = m)
    (hTbox : ∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1)
    (hTinc : ∀ x ∈ P, ∀ l ∈ T x, |residual x l| ≤ ρ)
    (hTup : ∀ x ∈ P, ∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ A * r ^ s * m)
    (hTlow : ∀ x ∈ P, ∀ l ∈ T x, ∀ r : ℝ, ρ ≤ r → r ≤ 1 →
      ρ ^ η * r ^ s * m ≤ (((T x).filter (fun v => dist v l ≤ r)).card : ℝ))
    (hm : 0 < m)
    (Q : ℤ × ℤ) (B : Finset (ℤ × ℤ))
    (X0 : Finset Plane) (hX0 : X0.Nonempty) (hX0P : X0 ⊆ P)
    (hX0Q : ∀ x ∈ X0, pcell Δ x = Q)
    (n0 : ℕ) (hn0 : ∀ x ∈ X0, n0 ≤ (((T x).image (lcell Δ)).filter (fun τ => τ ∈ B)).card)
    (hmz : 0 < n0 / 9) (ω0 : ℝ) (hω0 : ω0 ≤ X0.card)
    (hconstS : max A 1 * 9 ^ s * ρ ^ (-η) * Δ ^ (-s) ≤ Δ ^ (-ηa) * ((n0 / 9 : ℕ) : ℝ))
    (hconstP : A * 3 ^ d * Δ ^ d * P.card * 2026 ≤ Δ ^ (-ηa) * ω0) :
    ca * Δ ^ (-b + α) * ((n0 / 9 : ℕ) : ℝ) ≤ ∑ τ ∈ B, (hcount ρ Δ P T Q τ : ℝ) := by
  set mz := n0 / 9 with hmzdef
  have hρΔ : ρ ≤ Δ := by rw [← hΔρ]; nlinarith
  have h2ρ : 2 * ρ ≤ Δ := by rw [← hΔρ]; nlinarith
  have hΔ1 : Δ ≤ 1 := by linarith
  -- cell selection for every point of `X0`
  have hsel : ∀ x ∈ X0, ∃ S ⊆ ((T x).image (lcell Δ)).filter (fun τ => τ ∈ B),
      S.card = mz ∧ (∀ τ ∈ S, ∀ τ' ∈ S, τ ≠ τ' → 3 ≤ |τ.1 - τ'.1|) := by
    intro x hx
    have hxP := hX0P hx
    set C := ((T x).image (lcell Δ)).filter (fun τ => τ ∈ B)
    have hthree : ∀ i : ℤ, (C.filter (fun τ => τ.1 = i)).card ≤ 3 := by
      intro i
      refine le_trans (card_le_card ?_) (cells_per_slope_le_three hΔ h2ρ (hPbox x hxP).1
        (hTinc x hxP) i)
      intro τ hτ
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hτ).1).1, (mem_filter.mp hτ).2⟩
    obtain ⟨S0, hS0C, hS0card, hS0sep⟩ := select_spread_cells C hthree
    have hbig : mz ≤ S0.card := by
      have h1 : n0 ≤ C.card := hn0 x hx
      omega
    obtain ⟨S, hSS0, hScard⟩ := exists_subset_card_eq hbig
    exact ⟨S, hSS0.trans hS0C, hScard,
      fun τ hτ τ' hτ' hne => hS0sep τ (hSS0 hτ) τ' (hSS0 hτ') hne⟩
  choose! S hSsub hScard hSsep using hsel
  -- thinning of the points
  obtain ⟨X1, hX1X0, hX1ne, hX1card, hX1sep⟩ :=
    exists_thin_subset hρ X0 hX0 (fun x hx y hy hne => hPsep x (hX0P hx) y (hX0P hy) hne)
  have hX1P : X1 ⊆ P := hX1X0.trans hX0P
  apply canonical_zoom_count hB hρ hΔ hΔρ hΔa hΔsmall P T
    (fun x hx l hl => hTbox x hx l hl) Q B X1 hX1ne hX1P
    (fun x hx => hX0Q x (hX1X0 hx)) S mz hmz
  · intro x hx τ hτ
    exact (mem_filter.mp (hSsub x (hX1X0 hx) hτ)).2
  · intro x hx τ hτ
    obtain ⟨l, hl, hlτ⟩ := mem_image.mp (mem_filter.mp (hSsub x (hX1X0 hx) hτ)).1
    exact ⟨l, hl, hlτ⟩
  · intro x hx
    exact hScard x (hX1X0 hx)
  · intro x hx τ hτ τ' hτ' hne
    have := hSsep x (hX1X0 hx) τ hτ τ' hτ' hne
    linarith
  · intro x hx z r hr hr1
    have hx0 := hX1X0 hx
    have hxP := hX0P hx0
    have hnc := selected_cells_nc (η := η) (A := A) hΔ hρΔ hΔ1 hs (hPbox x hxP).1
      (hTinc x hxP) (hTcard x hxP) (hTup x hxP) (hTlow x hxP) (S x)
      (fun τ hτ => (mem_filter.mp (hSsub x hx0 hτ)).1) (hSsep x hx0) z r hr
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    have hcount : ρ ^ η * Δ ^ s * (((S x).filter
        (fun τ => |(τ.1 : ℝ) * Δ / 2 - z| ≤ r)).card : ℝ) ≤ max A 1 * (9 * r) ^ s := by
      have := hnc
      have h' : ρ ^ η * Δ ^ s * (((S x).filter
          (fun τ => |(τ.1 : ℝ) * Δ / 2 - z| ≤ r)).card : ℝ) * m ≤ max A 1 * (9 * r) ^ s * m := by
        linarith [this]
      exact le_of_mul_le_mul_right h' hmpos
    have hr0 : 0 < r := by linarith
    have h9 : (9 * r) ^ s = 9 ^ s * r ^ s := Real.mul_rpow (by norm_num) hr0.le
    have hρη : 0 < ρ ^ η := Real.rpow_pos_of_pos hρ η
    have hΔs : 0 < Δ ^ s := Real.rpow_pos_of_pos hΔ s
    rw [h9] at hcount
    have hρinv : ρ ^ (-η) * ρ ^ η = 1 := by
      rw [← Real.rpow_add hρ]; simp
    have hΔinv : Δ ^ (-s) * Δ ^ s = 1 := by
      rw [← Real.rpow_add hΔ]; simp
    calc (((S x).filter (fun τ => |(τ.1 : ℝ) * Δ / 2 - z| ≤ r)).card : ℝ)
        = (ρ ^ (-η) * Δ ^ (-s)) * (ρ ^ η * Δ ^ s * (((S x).filter
            (fun τ => |(τ.1 : ℝ) * Δ / 2 - z| ≤ r)).card : ℝ)) := by
          rw [← mul_assoc, show ρ ^ (-η) * Δ ^ (-s) * (ρ ^ η * Δ ^ s) =
            (ρ ^ (-η) * ρ ^ η) * (Δ ^ (-s) * Δ ^ s) by ring, hρinv, hΔinv]; ring
      _ ≤ (ρ ^ (-η) * Δ ^ (-s)) * (max A 1 * (9 ^ s * r ^ s)) := by
          apply mul_le_mul_of_nonneg_left hcount (by positivity)
      _ = (max A 1 * 9 ^ s * ρ ^ (-η) * Δ ^ (-s)) * r ^ s := by ring
      _ ≤ (Δ ^ (-ηa) * (mz : ℝ)) * r ^ s := by
          apply mul_le_mul_of_nonneg_right hconstS (Real.rpow_nonneg hr0.le _)
      _ = Δ ^ (-ηa) * r ^ s * mz := by ring
  · intro x hx y hy hne
    have h3 := hX1sep x hx y hy hne
    have hz := dist_zpt_ge hΔ Q x y
    have : 3 * ρ ≤ 3 * Δ * dist (zpt Δ Q x) (zpt Δ Q y) := le_trans h3 hz
    rw [← hΔρ] at this
    nlinarith
  · intro w r hr hr1
    have hr0 : 0 < r := by linarith
    -- pull back to the original ball of radius `3 Δ r`
    have hsub : ((X1.image (zpt Δ Q)).filter (fun y => dist y w ≤ r)) ⊆
        (P.filter (fun x => dist x (zinv Δ Q w) ≤ 3 * Δ * r)).image (zpt Δ Q) := by
      intro y hy
      obtain ⟨hyimg, hyd⟩ := mem_filter.mp hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hyimg
      refine mem_image.mpr ⟨x, mem_filter.mpr ⟨hX1P hx, ?_⟩, rfl⟩
      have := dist_zinv_le hΔ Q (zpt Δ Q x) w
      rw [zinv_zpt hΔ.ne'] at this
      nlinarith
    have hcard1 : (((X1.image (zpt Δ Q)).filter (fun y => dist y w ≤ r)).card : ℝ) ≤
        ((P.filter (fun x => dist x (zinv Δ Q w) ≤ 3 * Δ * r)).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_image_le
    have h3lo : ρ ≤ 3 * Δ * r := by rw [← hΔρ]; nlinarith
    have h3hi : 3 * Δ * r ≤ 1 := by nlinarith
    have hP := hPnc (zinv Δ Q w) (3 * Δ * r) h3lo h3hi
    have hpow : (3 * Δ * r) ^ d = 3 ^ d * Δ ^ d * r ^ d := by
      rw [Real.mul_rpow (by positivity) hr0.le, Real.mul_rpow (by norm_num) hΔ.le]
    rw [hpow] at hP
    have hX1r : ω0 ≤ 2026 * (X1.card : ℝ) := by
      have : (X0.card : ℝ) ≤ 2026 * X1.card := by exact_mod_cast hX1card
      linarith
    have hA0 : 0 ≤ A := by
      by_contra hneg
      push Not at hneg
      obtain ⟨x0, hx0⟩ := hX0
      have hxP := hX0P hx0
      have := hPnc x0 1 (by linarith) le_rfl
      have hpos : (1 : ℝ) ≤ ((P.filter (fun x => dist x x0 ≤ 1)).card : ℝ) := by
        exact_mod_cast card_pos.mpr ⟨x0, mem_filter.mpr ⟨hxP, by simp⟩⟩
      have hPpos : (0 : ℝ) < P.card := by exact_mod_cast card_pos.mpr ⟨x0, hxP⟩
      have : A * 1 ^ d * P.card < 0 := by
        rw [Real.one_rpow, mul_one]; exact mul_neg_of_neg_of_pos hneg hPpos
      linarith
    calc _ ≤ ((P.filter (fun x => dist x (zinv Δ Q w) ≤ 3 * Δ * r)).card : ℝ) := hcard1
      _ ≤ A * (3 ^ d * Δ ^ d * r ^ d) * P.card := hP
      _ = (A * 3 ^ d * Δ ^ d * P.card * 2026) * r ^ d / 2026 := by ring
      _ ≤ (Δ ^ (-ηa) * ω0) * r ^ d / 2026 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_right hconstP (Real.rpow_nonneg hr0.le _)
      _ ≤ (Δ ^ (-ηa) * (2026 * X1.card)) * r ^ d / 2026 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr0.le _)
          exact mul_le_mul_of_nonneg_left hX1r (Real.rpow_nonneg hΔ.le _)
      _ = Δ ^ (-ηa) * r ^ d * X1.card := by ring

end Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.Adapted.SpreadBush
