import Submission.Lib.BR3AffineGain.SamplingCore.Geometry
import Submission.Lib.BR3AffineGain.SamplingCore.Scales
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part0

/-!
# Sampling unseparated planar Frostman populations

Adapted from: here:o157

Original proofs by session x0572 in Sampling.lean (c520d2d) and
DeterministicSampling.lean (1486ada and its continuation), under
Submission/Obl/br3_rw_point_excess_supercritical_window_gain/.
The probabilistic version allows arbitrary fixed polynomial populations.
The deterministic selection removes all population bounds. Both use only
imported accepted BR3AffineGain primitives and retain original point tags.
-/

namespace Submission.Lib.BR3UnseparatedSampling

open Submission.Lib.BR3Incidence (Plane Nonconcentrated)
open Submission.Lib.BR3AffineGain.SamplingCore

/-- One-population sampling requires no separation of the original points.
The number of original points remains in the probability budget explicitly. -/
theorem sample_unseparated_population {δ η d h : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hη : 0 ≤ η) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hsmall : 64 * δ ^ (h - η) ≤ 1)
    (P : Finset Plane) (hP : P.Nonempty)
    (hNC : Nonconcentrated δ d (δ ^ (-η)) P)
    (hlarge : δ ^ (-d) < (P.card : ℝ))
    (hbudget : Real.exp (-(δ ^ (-d)) / 4) +
      (P.card : ℝ) ^ 4 * Real.exp (-(δ ^ (-h)) / 4) + Real.exp (-2 * δ ^ (-d)) < 1) :
    ∃ Q : Finset Plane, Q ⊆ P ∧ Q.Nonempty ∧ (Q.card : ℝ) ≤ 4 * δ ^ (-d) ∧
      δ ^ (-d) / 4 ≤ (Q.card : ℝ) ∧
      ∀ (z : Plane) (R : ℝ), δ ≤ R →
        ((Q.filter (fun x => dist x z ≤ R)).card : ℝ) ≤ 2 * δ ^ (-d - h) * R ^ d := by
  classical
  have hPpos : (0 : ℝ) < P.card := Nat.cast_pos.mpr hP.card_pos
  let p := δ ^ (-d) / P.card
  let H := δ ^ (-d - h) / 2
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := (div_le_one hPpos).mpr hlarge.le
  have hpM : p * P.card = δ ^ (-d) := by dsimp [p]; field_simp
  have hC : 1 ≤ δ ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have hfactor : 64 * δ ^ (-d - η) ≤ δ ^ (-d - h) := by
    calc
      _ = (64 * δ ^ (h - η)) * δ ^ (-d - h) := by
        rw [mul_assoc, ← Real.rpow_add hδ]
        congr 1
        congr 1
        ring
      _ ≤ 1 * δ ^ (-d - h) := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = _ := one_mul _
  have htwo : (2 : ℝ) ^ d ≤ 4 := by
    calc (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hd2
      _ = 4 := by norm_num
  have hend : ∀ (_i : Unit), _i ∈ ({()} : Finset Unit) →
      ∀ u ∈ P, ∀ v ∈ P, ∀ w ∈ P, ∀ t ∈ P,
      4 * p * ((rectangleTrace P (fun x => x 0) (fun x => x 1) u v w t).card : ℝ) ≤
        H * (max δ (rectangleWidth (fun x : Plane => x 0) (fun x => x 1) u v w t)) ^ d := by
    intro i hi u hu v hv w hw t ht
    let q := max δ (rectangleWidth (fun x : Plane => x 0) (fun x => x 1) u v w t)
    have hq : 0 < q := hδ.trans_le (le_max_left _ _)
    have hcount := rectangle_trace_count_le hδ hd hC hNC u v w t
    calc
      _ ≤ 4 * p * (δ ^ (-η) * (2 * q) ^ d * P.card) :=
        mul_le_mul_of_nonneg_left hcount (by positivity)
      _ = (4 * (2 : ℝ) ^ d * δ ^ (-d - η)) * q ^ d := by
        rw [Real.mul_rpow (by norm_num) hq.le]
        have hpow : δ ^ (-d - η) = δ ^ (-d) * δ ^ (-η) := by
          rw [← Real.rpow_add hδ]
          congr 1
        rw [hpow]
        dsimp [p]
        field_simp
      _ ≤ (16 * δ ^ (-d - η)) * q ^ d := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [Real.rpow_pos_of_pos hδ (-d - η)]
      _ ≤ H * q ^ d := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [H]
        nlinarith [Real.rpow_pos_of_pos hδ (-d - η)]
  have hHpow : H * δ ^ d = δ ^ (-h) / 2 := by
    dsimp [H]
    have hid : δ ^ (-d - h) * δ ^ d = δ ^ (-h) := by
      rw [← Real.rpow_add hδ]
      congr 1
      ring
    nlinarith [hid]
  have hb : ((({()} : Finset Unit).card : ℕ) : ℝ) * Real.exp (-(p * P.card) / 4) +
      ((({()} : Finset Unit).card : ℕ) : ℝ) * (P.card : ℝ) ^ 4 *
        Real.exp (-(H * δ ^ d) / 2) + Real.exp (-2 * p * P.card) < 1 := by
    simpa only [Finset.card_singleton, Nat.cast_one, one_mul, hpM, hHpow,
      show -(δ ^ (-h) / 2) / 2 = -(δ ^ (-h)) / 4 by ring,
      show -2 * p * (P.card : ℝ) = -2 * (p * P.card) by ring] using hbudget
  obtain ⟨Q, hQP, hsize, hlower, hcounts⟩ := exists_box_sample P ({()} : Finset Unit)
    (fun _ => P) (fun x => x 0) (fun x => x 1) hδ hd
    (by dsimp [H]; positivity) hp hp1 (fun _ _ => Finset.Subset.refl _)
    (fun _ _ => le_rfl) hend hb
  have hQlower : δ ^ (-d) / 4 ≤ (Q.card : ℝ) := by
    simpa only [Finset.mem_singleton, Finset.inter_eq_left.mpr hQP, hpM] using hlower () (by simp)
  refine ⟨Q, hQP, Finset.card_pos.mp (by
    exact_mod_cast (by positivity : 0 < δ ^ (-d) / 4).trans_le hQlower), ?_, hQlower, ?_⟩
  · calc (Q.card : ℝ) ≤ 4 * p * P.card := hsize
      _ = _ := by rw [mul_assoc, hpM]
  · intro z R hδR
    have hR : 0 < R := hδ.trans_le hδR
    have hq := hcounts () (by simp) (z 0) (z 1) R hδR
    rw [Finset.inter_eq_left.mpr hQP] at hq
    calc
      _ ≤ ((Q.filter (fun x => |x 0 - z 0| ≤ R ∧ |x 1 - z 1| ≤ R)).card : ℝ) :=
        metric_ball_count_le_box Q z R
      _ ≤ H * (2 * R) ^ d := hq
      _ = (H * (2 : ℝ) ^ d) * R ^ d := by
        rw [Real.mul_rpow (by norm_num) hR.le]
        ring
      _ ≤ 2 * δ ^ (-d - h) * R ^ d := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [H]
        nlinarith [Real.rpow_pos_of_pos hδ (-d - h)]

/-- The point-sampling probability budget accommodates any fixed polynomial
population, including a much finer original point mesh after rescaling. -/
theorem sampling_budget_for_polynomial_population (d h A : ℝ) (hd : 0 < d) (hh : 0 < h) :
    ∃ D : ℝ, 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < D → ∀ n : ℕ,
      (n : ℝ) ≤ δ ^ (-A) →
      Real.exp (-(δ ^ (-d)) / 4) + (n : ℝ) ^ 4 * Real.exp (-(δ ^ (-h)) / 4) +
        Real.exp (-2 * δ ^ (-d)) < 1 := by
  obtain ⟨D1, hD1, h1⟩ := exists_power_exp_small 1 0 d (1 / 4) (1 / 3)
    hd (by norm_num) (by norm_num)
  obtain ⟨D2, hD2, h2⟩ := exists_power_exp_small 1 (4 * A) h (1 / 4) (1 / 3)
    hh (by norm_num) (by norm_num)
  obtain ⟨D3, hD3, h3⟩ := exists_power_exp_small 1 0 d 2 (1 / 3)
    hd (by norm_num) (by norm_num)
  refine ⟨min D1 (min D2 D3), lt_min hD1 (lt_min hD2 hD3), ?_⟩
  intro δ hδ hδD n hn
  have he1 := h1 δ hδ (hδD.trans_le (min_le_left _ _))
  have he2 := h2 δ hδ (hδD.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have he3 := h3 δ hδ (hδD.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  simp only [neg_zero, Real.rpow_zero, one_mul] at he1 he2 he3
  have hfour : (n : ℝ) ^ 4 ≤ δ ^ (-(4 * A)) := by
    calc (n : ℝ) ^ 4 ≤ (δ ^ (-A)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn 4
      _ = _ := by
        rw [← Real.rpow_mul_natCast hδ.le]
        congr 1
        ring
  have he2' : (n : ℝ) ^ 4 * Real.exp (-(δ ^ (-h)) / 4) < 1 / 3 := by
    have heq : -(δ ^ (-h)) / 4 = -(1 / 4 : ℝ) * δ ^ (-h) := by ring
    rw [heq]
    exact (mul_le_mul_of_nonneg_right hfour (Real.exp_nonneg _)).trans_lt he2
  have heq : -(δ ^ (-d)) / 4 = -(1 / 4 : ℝ) * δ ^ (-d) := by ring
  rw [heq]
  linarith

/-- An unseparated normalized Frostman point population of any fixed
polynomial size has a sample at its own dimension. Original point tags are
retained, so their attached pencils need not be reassigned or merged. -/
theorem sample_polynomial_population {d h : ℝ} (hd : 0 < d) (hd2 : d ≤ 2)
    (hh : 0 < h) (A : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ δ η : ℝ, 0 < δ → δ < D → δ < 1 → 0 ≤ η → η ≤ h / 2 →
      ∀ P : Finset Plane, P.Nonempty → Nonconcentrated δ d (δ ^ (-η)) P →
      (P.card : ℝ) ≤ δ ^ (-A) →
      ∃ Q : Finset Plane, Q ⊆ P ∧ Q.Nonempty ∧ (Q.card : ℝ) ≤ 4 * δ ^ (-d) ∧
        δ ^ (η - d) / 8 ≤ (Q.card : ℝ) ∧
        ∀ (z : Plane) (R : ℝ), δ ≤ R →
          ((Q.filter (fun x => dist x z ≤ R)).card : ℝ) ≤ 2 * δ ^ (-d - h) * R ^ d := by
  classical
  obtain ⟨D1, hD1, hbudget⟩ := sampling_budget_for_polynomial_population d h A hd hh
  obtain ⟨D2, hD2, hsmall⟩ := exists_small_power (show 0 < h / 2 by linarith)
    (show (0 : ℝ) < 64 by norm_num)
  refine ⟨min D1 D2, lt_min hD1 hD2, ?_⟩
  intro δ η hδ hδD hδ1 hη hηh P hP hNC hPcap
  have hC : 1 ≤ δ ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1.le (by linarith)
  by_cases hlarge : δ ^ (-d) < (P.card : ℝ)
  · have hb := hbudget δ hδ (hδD.trans_le (min_le_left _ _)) P.card hPcap
    have hs : 64 * δ ^ (h - η) ≤ 1 := by
      calc 64 * δ ^ (h - η) ≤ 64 * δ ^ (h / 2) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)) (by norm_num)
        _ ≤ 1 := hsmall δ hδ (hδD.trans_le (min_le_right _ _))
    obtain ⟨Q, hQP, hQne, hQcap, hQlower, hQnc⟩ :=
      sample_unseparated_population hδ hδ1.le hη hd.le hd2 hs P hP hNC hlarge hb
    refine ⟨Q, hQP, hQne, hQcap, ?_, hQnc⟩
    have hpow : δ ^ (η - d) ≤ δ ^ (-d) :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)
    linarith [Real.rpow_pos_of_pos hδ (-d)]
  · have hPle : (P.card : ℝ) ≤ δ ^ (-d) := le_of_not_gt hlarge
    refine ⟨P, Finset.Subset.refl _, hP, ?_, ?_, ?_⟩
    · nlinarith [Real.rpow_pos_of_pos hδ (-d)]
    · have hlower := hNC.card_lower hδ hδ1.le hP
      linarith [Real.rpow_pos_of_pos hδ (η - d)]
    · intro z R hδR
      have hR : 0 < R := hδ.trans_le hδR
      have hcount := hNC.count_le hC hd.le z R hδR
      have hηh' : η ≤ h := by linarith
      calc
        _ ≤ δ ^ (-η) * R ^ d * P.card := hcount
        _ ≤ δ ^ (-η) * R ^ d * δ ^ (-d) := mul_le_mul_of_nonneg_left hPle (by positivity)
        _ = δ ^ (-d - η) * R ^ d := by
          rw [show -d - η = -η + (-d) by ring, Real.rpow_add hδ]
          ring
        _ ≤ δ ^ (-d - h) * R ^ d := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)) (by positivity)
        _ ≤ 2 * δ ^ (-d - h) * R ^ d := by
          have hn : 0 ≤ δ ^ (-d - h) * R ^ d := by positivity
          linarith

end Submission.Lib.BR3UnseparatedSampling

namespace Submission.Lib.BR3UnseparatedSampling

open scoped Classical
open Submission.Lib.BR3Incidence (Plane Nonconcentrated)
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine

/-- Integral selection for arbitrary quotas on a finite nested partition.
Each quota is at least one; a factor two pays its integer rounding. -/
theorem nested_real_quota_selection {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (P : Finset X) (p : ℕ → X → Y) (J : ℕ) (w : X → ℝ) (a : ℕ → ℝ)
    (hnest : ∀ j k, j ≤ k → ∀ x y, p k x = p k y → p j x = p j y)
    (hw : ∀ x ∈ P, 0 ≤ w x ∧ w x ≤ 1)
    (ha : ∀ k ≤ J, 1 ≤ a k)
    (hcount : ∀ k ≤ J, ∀ y,
      (∑ x ∈ P.filter (fun x => p k x = y), w x) ≤ a k / 2) :
    ∃ Q ⊆ P, (∑ x ∈ P, w x) ≤ Q.card ∧
      ∀ k ≤ J, ∀ y, ((Q.filter (fun x => p k x = y)).card : ℝ) ≤ a k := by
  classical
  let I := Fin (J + 1) × {x // x ∈ P}
  let F (i : I) := P.filter (fun x => p i.1 x = p i.1 i.2)
  have hfloor (k : ℕ) (hk : k ≤ J) : a k / 2 ≤ (⌊a k⌋₊ : ℝ) := by
    have hpos : 0 < ⌊a k⌋₊ := Nat.floor_pos.mpr (ha k hk)
    have hge : (1 : ℝ) ≤ ⌊a k⌋₊ := by exact_mod_cast hpos
    have hlt := Nat.lt_floor_add_one (a k)
    nlinarith
  obtain ⟨Q, hQP, hmass, hcap⟩ := indexed_laminar_weighted_extraction P F
    (fun i => ⌊a i.1⌋₊) w
    (fun i => Finset.filter_subset _ _)
    (fun i j => nested_partition_cells_laminar P p hnest _ _ _ _) hw
    (fun i => (hcount i.1 (by omega) _).trans (hfloor i.1 (by omega)))
  refine ⟨Q, hQP, hmass, ?_⟩
  intro k hk y
  by_cases he : (Q.filter (fun x => p k x = y)).Nonempty
  · obtain ⟨x, hx⟩ := he
    obtain ⟨hxQ, hxy⟩ := Finset.mem_filter.mp hx
    let i : I := (⟨k, by omega⟩, ⟨x, hQP hxQ⟩)
    have heq : Q ∩ F i = Q.filter (fun x => p k x = y) := by
      ext z
      simp only [F, i, hxy, Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hQP h.1, h.2⟩⟩
    have hnat := hcap i
    rw [heq] at hnat
    exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le (by linarith [ha k hk]))
  · rw [Finset.not_nonempty_iff_eq_empty.mp he]
    simp only [Finset.card_empty, Nat.cast_zero]
    linarith [ha k hk]

/-- A dyadic Frostman population has a subset with real-power quotas, with
no bound on the size or multiplicities of the original population. -/
theorem dyadic_power_quota_selection {X : Type*} [DecidableEq X]
    (P : Finset X) (q : X → Plane) (J : ℕ) {K d : ℝ}
    (hK : 0 < K) (hd : 0 ≤ d)
    (hmin : 1 ≤ K * (((2 : ℝ) ^ J)⁻¹) ^ d * P.card)
    (hcount : ∀ k ≤ J, ∀ l : Fin 2 → ℤ,
      ((P.filter (fun x => dyadicLabel k (q x) = l)).card : ℝ) ≤
        K * (((2 : ℝ) ^ k)⁻¹) ^ d * P.card) :
    ∃ Q ⊆ P,
      1 / (2 * K * (((2 : ℝ) ^ J)⁻¹) ^ d) ≤ (Q.card : ℝ) ∧
      ∀ k ≤ J, ∀ l : Fin 2 → ℤ,
        ((Q.filter (fun x => dyadicLabel k (q x) = l)).card : ℝ) ≤
          ((2 : ℝ) ^ (J - k)) ^ d := by
  classical
  let D := K * (((2 : ℝ) ^ J)⁻¹) ^ d * P.card
  let w (_ : X) := 1 / (2 * D)
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one hmin
  have hpow (k : ℕ) (hk : k ≤ J) :
      (((2 : ℝ) ^ k)⁻¹) ^ d =
        (((2 : ℝ) ^ J)⁻¹) ^ d * ((2 : ℝ) ^ (J - k)) ^ d := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [show (2 : ℝ) ^ J = 2 ^ k * 2 ^ (J - k) by
      rw [← pow_add, Nat.add_sub_of_le hk], mul_inv]
    field_simp
  obtain ⟨Q, hQP, hmass, hcap⟩ := nested_real_quota_selection P
    (fun k x => dyadicLabel k (q x)) J w (fun k => ((2 : ℝ) ^ (J - k)) ^ d)
    (fun j k hjk x y hxy => dyadicLabel_eq_of_finer_eq hjk hxy)
    (fun x hx => ⟨by dsimp [w]; positivity,
      (div_le_one (by positivity : 0 < 2 * D)).mpr (by dsimp [D]; linarith)⟩)
    (fun k hk => Real.one_le_rpow (one_le_pow₀ (by norm_num)) hd) (by
      intro k hk l
      simp only [w, Finset.sum_const, nsmul_eq_mul]
      rw [mul_one_div]
      apply (div_le_iff₀ (by positivity : 0 < 2 * D)).mpr
      have hh := hcount k hk l
      rw [hpow k hk] at hh
      dsimp [D]
      nlinarith)
  refine ⟨Q, hQP, ?_, hcap⟩
  have hPpos : (0 : ℝ) < P.card := by
    have : P.card ≠ 0 := by intro he; norm_num [he] at hmin
    exact_mod_cast Nat.pos_of_ne_zero this
  convert hmass using 1
  simp only [w, D, Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- Real-power quotas retain the same exponent at every intervening radius. -/
theorem power_quotas_open_ball {X : Type*} [DecidableEq X]
    (Q : Finset X) (q : X → Plane) {J : ℕ} {d : ℝ} (hd : 0 ≤ d)
    (hcap : ∀ k ≤ J, ∀ l : Fin 2 → ℤ,
      ((Q.filter (fun x => dyadicLabel k (q x) = l)).card : ℝ) ≤
        ((2 : ℝ) ^ (J - k)) ^ d)
    (z : Plane) {R : ℝ} (hδR : ((2 : ℝ) ^ J)⁻¹ ≤ R) (hR1 : R ≤ 1) :
    ((Q.filter (fun x => q x ∈ Metric.ball z R)).card : ℝ) ≤
      9 * (2 * R / ((2 : ℝ) ^ J)⁻¹) ^ d := by
  obtain ⟨k, hk, hRk, hkR⟩ := exists_dyadic_scale hδR hR1
  have hb := ball_count_le_of_dyadic_cells Q q (hcap k hk) z hRk
  norm_num only [Nat.reducePow] at hb
  have hratio : (2 : ℝ) ^ (J - k) = ((2 : ℝ) ^ k)⁻¹ / ((2 : ℝ) ^ J)⁻¹ := by
    rw [div_inv_eq_mul,
      show (2 : ℝ) ^ J = 2 ^ k * 2 ^ (J - k) by
        rw [← pow_add, Nat.add_sub_of_le hk]]
    field_simp
  rw [hratio] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right hkR.le (by positivity)) hd) (by norm_num))

/-- Closed ball counts at the original mesh, including collisions of all
original tags; the constant is independent of their initial population. -/
theorem power_quotas_closed_ball {X : Type*} [DecidableEq X]
    (Q : Finset X) (q : X → Plane) {J : ℕ} {δ d : ℝ}
    (hδ : 0 < δ) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hmesh : δ ≤ ((2 : ℝ) ^ J)⁻¹) (hmesh2 : ((2 : ℝ) ^ J)⁻¹ < 2 * δ)
    (hcap : ∀ k ≤ J, ∀ l : Fin 2 → ℤ,
      ((Q.filter (fun x => dyadicLabel k (q x) = l)).card : ℝ) ≤
        ((2 : ℝ) ^ (J - k)) ^ d)
    (z : Plane) {R : ℝ} (hδR : δ ≤ R) (hR : R ≤ 1 / 4) :
    ((Q.filter (fun x => dist (q x) z ≤ R)).card : ℝ) ≤ 576 * (R / δ) ^ d := by
  have hRpos : 0 < R := hδ.trans_le hδR
  let S := max (((2 : ℝ) ^ J)⁻¹) R
  have hS : 0 < S := hRpos.trans_le (le_max_right _ _)
  have hS2 : S ≤ 2 * R := max_le
    (hmesh2.le.trans (by linarith)) (by linarith)
  have hsub : Q.filter (fun x => dist (q x) z ≤ R) ⊆
      Q.filter (fun x => q x ∈ Metric.ball z (2 * S)) := by
    intro x hx
    obtain ⟨hxQ, hxR⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxQ,
      Metric.mem_ball.mpr (hxR.trans_lt (by
        have : R ≤ S := le_max_right _ _
        linarith))⟩
  have hb := power_quotas_open_ball Q q hd hcap z
    (show ((2 : ℝ) ^ J)⁻¹ ≤ 2 * S by
      have : ((2 : ℝ) ^ J)⁻¹ ≤ S := le_max_left _ _
      linarith)
    (show 2 * S ≤ 1 by linarith)
  have hratio : 2 * (2 * S) / ((2 : ℝ) ^ J)⁻¹ ≤ 8 * (R / δ) := by
    apply (div_le_iff₀ (by positivity : 0 < ((2 : ℝ) ^ J)⁻¹)).mpr
    have hratio' : R / δ * δ = R := div_mul_cancel₀ _ hδ.ne'
    have hh := mul_le_mul_of_nonneg_left hmesh (show 0 ≤ 8 * (R / δ) by positivity)
    nlinarith
  have h8 : (8 : ℝ) ^ d ≤ 64 := by
    calc (8 : ℝ) ^ d ≤ (8 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hd2
      _ = 64 := by norm_num
  calc
    _ ≤ ((Q.filter (fun x => q x ∈ Metric.ball z (2 * S))).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ 9 * (2 * (2 * S) / ((2 : ℝ) ^ J)⁻¹) ^ d := hb
    _ ≤ 9 * (8 * (R / δ)) ^ d := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hratio hd) (by norm_num)
    _ = 9 * (8 : ℝ) ^ d * (R / δ) ^ d := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
    _ ≤ 576 * (R / δ) ^ d := by
      nlinarith [Real.rpow_nonneg (show 0 ≤ R / δ by positivity) d]

/-- Deterministic finite Frostman selection at every planar exponent.
No separation or cardinal bound is imposed on the original population. -/
theorem unseparated_frostman_selection {δ d C : ℝ}
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hd : 0 ≤ d) (hd2 : d ≤ 2) (hC : 1 ≤ C)
    (P : Finset Plane) (hP : P.Nonempty) (hNC : Nonconcentrated δ d C P) :
    ∃ Q : Finset Plane, Q ⊆ P ∧ Q.Nonempty ∧
      δ ^ (-d) / (32 * C) ≤ (Q.card : ℝ) ∧
      Nonconcentrated δ d (18432 * C) Q ∧
      ∀ z : Plane, ((Q.filter (fun x => dist x z ≤ δ)).card : ℝ) ≤ 576 := by
  classical
  have hδ1 : δ ≤ 1 := by linarith
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  obtain ⟨J, hJlow, hJhigh⟩ := exists_nat_pow_near_of_lt_one hδ hδ1
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hpow (k : ℕ) : (1 / 2 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ := by simp
  have hmesh : δ ≤ ((2 : ℝ) ^ J)⁻¹ := by simpa only [hpow] using hJhigh
  have hmesh2 : ((2 : ℝ) ^ J)⁻¹ < 2 * δ := by
    rw [pow_succ, hpow] at hJlow
    linarith
  have hscale (k : ℕ) (hk : k ≤ J) : δ ≤ ((2 : ℝ) ^ k)⁻¹ := by
    apply hmesh.trans
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_right₀ (by norm_num) hk)
  have hball (z : Plane) (R : ℝ) (hδR : δ ≤ R) :
      ((P.filter (fun x => dist x z ≤ R)).card : ℝ) ≤ C * R ^ d * P.card := by
    by_cases hR : R ≤ 1
    · exact hNC z R hδR hR
    · have hR1 : 1 ≤ R ^ d := Real.one_le_rpow (by linarith) hd
      have hfac : 1 ≤ C * R ^ d := by nlinarith
      exact (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans
        (le_mul_of_one_le_left (Nat.cast_nonneg _) hfac)
  have htwo : (2 : ℝ) ^ d ≤ 4 := by
    calc (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hd2
      _ = 4 := by norm_num
  have hcell (k : ℕ) (hk : k ≤ J) (l : Fin 2 → ℤ) :
      ((P.filter (fun x => dyadicLabel k x = l)).card : ℝ) ≤
        (4 * C) * (((2 : ℝ) ^ k)⁻¹) ^ d * P.card := by
    by_cases he : (P.filter (fun x => dyadicLabel k x = l)).Nonempty
    · obtain ⟨x, hx⟩ := he
      obtain ⟨hxP, hxl⟩ := Finset.mem_filter.mp hx
      have hsub : P.filter (fun y => dyadicLabel k y = l) ⊆
          P.filter (fun y => dist y x ≤ 2 * ((2 : ℝ) ^ k)⁻¹) := by
        intro y hy
        obtain ⟨hyP, hyl⟩ := Finset.mem_filter.mp hy
        refine Finset.mem_filter.mpr ⟨hyP, ?_⟩
        exact (dist_le_of_dyadicLabel_eq (hyl.trans hxl.symm)).trans
          (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr
            ⟨by norm_num, by norm_num⟩) (by positivity))
      calc
        _ ≤ ((P.filter (fun y => dist y x ≤ 2 * ((2 : ℝ) ^ k)⁻¹)).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
        _ ≤ C * (2 * ((2 : ℝ) ^ k)⁻¹) ^ d * P.card :=
          hball _ _ (by linarith [hscale k hk])
        _ ≤ (4 * C) * (((2 : ℝ) ^ k)⁻¹) ^ d * P.card := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]
          nlinarith [mul_nonneg (mul_nonneg hCpos.le
            (Real.rpow_nonneg (show 0 ≤ ((2 : ℝ) ^ k)⁻¹ by positivity) d))
              (Nat.cast_nonneg P.card)]
    · rw [Finset.not_nonempty_iff_eq_empty.mp he]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
  have hmin : 1 ≤ (4 * C) * (((2 : ℝ) ^ J)⁻¹) ^ d * P.card := by
    obtain ⟨x, hx⟩ := hP
    have hn : 1 ≤ (P.filter (fun y => dyadicLabel J y = dyadicLabel J x)).card :=
      Finset.card_pos.mpr ⟨x, by simp [hx]⟩
    exact (show (1 : ℝ) ≤ _ by exact_mod_cast hn).trans (hcell J le_rfl _)
  obtain ⟨Q, hQP, hmass, hquota⟩ := dyadic_power_quota_selection P id J
    (show 0 < 4 * C by positivity) hd hmin hcell
  have hmass' : δ ^ (-d) / (32 * C) ≤ (Q.card : ℝ) := by
    have hmeshpow : (((2 : ℝ) ^ J)⁻¹) ^ d ≤ 4 * δ ^ d := by
      calc
        _ ≤ (2 * δ) ^ d := Real.rpow_le_rpow (by positivity) hmesh2.le hd
        _ = (2 : ℝ) ^ d * δ ^ d := Real.mul_rpow (by norm_num) hδ.le
        _ ≤ 4 * δ ^ d := mul_le_mul_of_nonneg_right htwo (by positivity)
    have hbound := (div_le_iff₀ (by positivity :
      0 < 2 * (4 * C) * (((2 : ℝ) ^ J)⁻¹) ^ d)).mp hmass
    have h1 : 1 ≤ (32 * C * δ ^ d) * Q.card := by
      have hh := mul_le_mul_of_nonneg_left hmeshpow
        (show 0 ≤ 8 * C * Q.card by positivity)
      nlinarith
    apply (div_le_iff₀ (by positivity : 0 < 32 * C)).mpr
    rw [Real.rpow_neg hδ.le]
    simpa only [one_div] using
      (div_le_iff₀ (by positivity : 0 < δ ^ d)).mpr
        (show (1 : ℝ) ≤ (Q.card * (32 * C)) * δ ^ d by nlinarith)
  have hQne : Q.Nonempty := Finset.card_pos.mp (by
    have : (0 : ℝ) < Q.card := (by positivity : 0 < δ ^ (-d) / (32 * C)).trans_le hmass'
    exact_mod_cast this)
  have hcounts (z : Plane) (R : ℝ) (hδR : δ ≤ R) (hR : R ≤ 1 / 4) :
      ((Q.filter (fun x => dist x z ≤ R)).card : ℝ) ≤ 576 * (R / δ) ^ d :=
    power_quotas_closed_ball Q id hδ hd hd2 hmesh hmesh2 hquota z hδR hR
  refine ⟨Q, hQP, hQne, hmass', ?_, ?_⟩
  · intro z R hδR hR1
    have hRpos : 0 < R := hδ.trans_le hδR
    by_cases hR4 : R ≤ 1 / 4
    · have hmass32 : δ ^ (-d) ≤ (32 * C) * Q.card := by
        simpa only [mul_comm] using
          (div_le_iff₀ (by positivity : 0 < 32 * C)).mp hmass'
      calc
        _ ≤ 576 * (R / δ) ^ d := hcounts z R hδR hR4
        _ = (576 * R ^ d) * δ ^ (-d) := by
          rw [Real.div_rpow hRpos.le hδ.le, Real.rpow_neg hδ.le]
          ring
        _ ≤ (576 * R ^ d) * ((32 * C) * Q.card) :=
          mul_le_mul_of_nonneg_left hmass32 (by positivity)
        _ = _ := by ring
    · have hfactor : 1 ≤ 16 * R ^ d := by
        have hbase : 1 ≤ 4 * R := by linarith
        have hh := Real.one_le_rpow hbase hd
        rw [Real.mul_rpow (by norm_num) hRpos.le] at hh
        have h4 : (4 : ℝ) ^ d ≤ 16 := by
          calc (4 : ℝ) ^ d ≤ (4 : ℝ) ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hd2
            _ = 16 := by norm_num
        nlinarith [Real.rpow_nonneg hRpos.le d]
      have hfactor' : 1 ≤ (18432 * C) * R ^ d := by
        nlinarith [Real.rpow_nonneg hRpos.le d]
      exact (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans
        (le_mul_of_one_le_left (Nat.cast_nonneg _) hfactor')
  · intro z
    simpa only [div_self hδ.ne', Real.one_rpow, mul_one] using hcounts z δ le_rfl hδ4

/-- Every finite planar d-Frostman population has a separated d-Frostman
subset. The constants are uniform for all 0<=d<=2 and all population sizes. -/
theorem separated_frostman_selection {δ d C : ℝ}
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hd : 0 ≤ d) (hd2 : d ≤ 2) (hC : 1 ≤ C)
    (P : Finset Plane) (hP : P.Nonempty) (hNC : Nonconcentrated δ d C P) :
    ∃ V : Finset Plane, V ⊆ P ∧ V.Nonempty ∧
      δ ^ (-d) / (18464 * C) ≤ (V.card : ℝ) ∧
      Nonconcentrated δ d (10635264 * C) V ∧
      ∀ x ∈ V, ∀ y ∈ V, x ≠ y → δ ≤ dist x y := by
  classical
  obtain ⟨Q, hQP, hQ, hmass, hQnc, hlocal⟩ :=
    unseparated_frostman_selection hδ hδ4 hd hd2 hC P hP hNC
  have hcount (x : Plane) (_hx : x ∈ Q) :
      (Q.filter (fun y => id y ∈ Metric.ball (id x) δ)).card ≤ 576 := by
    apply Nat.cast_le.mp (show
      ((Q.filter (fun y => id y ∈ Metric.ball (id x) δ)).card : ℝ) ≤ (576 : ℕ) from ?_)
    have hsub : Q.filter (fun y => id y ∈ Metric.ball (id x) δ) ⊆
        Q.filter (fun y => dist y x ≤ δ) := by
      intro y hy
      obtain ⟨hyQ, hyd⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hyQ, (Metric.mem_ball.mp hyd).le⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (by simpa only [Nat.cast_ofNat] using hlocal x)
  obtain ⟨V, hVQ, hVmass, hsep⟩ := separated_weighted_subset Q id (fun _ => 1) hcount
  have hcard : (Q.card : ℝ) ≤ 577 * V.card := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.reduceAdd, Nat.cast_ofNat]
      using hVmass
  have hV : V.Nonempty := Finset.card_pos.mp (by
    have hQpos : (0 : ℝ) < Q.card := Nat.cast_pos.mpr hQ.card_pos
    have : (0 : ℝ) < V.card := by nlinarith
    exact_mod_cast this)
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  refine ⟨V, hVQ.trans hQP, hV, ?_, ?_, hsep⟩
  · have hh := (div_le_iff₀ (by positivity : 0 < 32 * C)).mp hmass
    apply (div_le_iff₀ (by positivity : 0 < 18464 * C)).mpr
    have hh' := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 32 * C by positivity)
    nlinarith
  · intro z R hδR hR1
    calc
      _ ≤ ((Q.filter (fun x => dist x z ≤ R)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hVQ))
      _ ≤ (18432 * C) * R ^ d * Q.card := hQnc z R hδR hR1
      _ ≤ (18432 * C) * R ^ d * (577 * V.card) :=
        mul_le_mul_of_nonneg_left hcard
          (mul_nonneg (by positivity) (Real.rpow_nonneg (hδ.le.trans hδR) _))
      _ = _ := by ring

end Submission.Lib.BR3UnseparatedSampling
