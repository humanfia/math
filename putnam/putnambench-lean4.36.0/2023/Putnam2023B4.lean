import Mathlib

open Nat Topology Filter

-- Note: uses (ℕ → ℝ) instead of (Fin (n + 1) → ℝ) and (ℝ → ℝ) instead of (tall ts → ℝ)
abbrev putnam_2023_b4_solution : ℝ := 29
-- 29

private lemma putnam_2023_b4_eval_final_le {r : ℕ} (hr : r ≤ 28) :
    ((r : ℝ) * (r + 1) / 4 + (r + 1 : ℝ) * (29 - r) ^ 2 / 2) ≤ 2022.5 := by
  interval_cases r <;> norm_num

private lemma putnam_2023_b4_eval_last_le {r : ℕ} (hr : r ≤ 28) :
    ((r : ℝ) * (r + 1) / 4 +
        (r : ℝ) * ((29 - r) + (29 - r) ^ 2 / 2)) ≤ 2022.5 := by
  interval_cases r <;> norm_num

private lemma putnam_2023_b4_final_bound {T : ℝ} {r : ℕ}
    (hrT : (r : ℝ) ≤ T) (hTlt : T < 29) :
    ((r : ℝ) * (r + 1) / 4 + (r + 1 : ℝ) * (T - r) ^ 2 / 2) < 2022.5 := by
  have hrle : r ≤ 28 := by
    have hrr : (r : ℝ) < 29 := lt_of_le_of_lt hrT hTlt
    norm_num at hrr
    omega
  have hsq : (T - r) ^ 2 < (29 - r) ^ 2 := by
    have hnonneg : 0 ≤ T - r := sub_nonneg.mpr hrT
    have hlt : T - r < (29 : ℝ) - r := by linarith
    exact pow_lt_pow_left₀ hlt hnonneg (by norm_num : (2 : ℕ) ≠ 0)
  have hmain : ((r : ℝ) * (r + 1) / 4 + (r + 1 : ℝ) * (T - r) ^ 2 / 2) <
      ((r : ℝ) * (r + 1) / 4 + (r + 1 : ℝ) * (29 - r) ^ 2 / 2) := by
    nlinarith [show 0 < (r + 1 : ℝ) by positivity]
  exact hmain.trans_le (putnam_2023_b4_eval_final_le hrle)

private lemma putnam_2023_b4_last_bound {T : ℝ} {r : ℕ}
    (hrpos : 0 < r) (hrT : (r : ℝ) ≤ T) (hTlt : T < 29) :
    ((r : ℝ) * (r + 1) / 4 +
        (r : ℝ) * ((T - r) + (T - r) ^ 2 / 2)) < 2022.5 := by
  have hrle : r ≤ 28 := by
    have hrr : (r : ℝ) < 29 := lt_of_le_of_lt hrT hTlt
    norm_num at hrr
    omega
  have hnonneg : 0 ≤ T - r := sub_nonneg.mpr hrT
  have hlt : T - r < (29 : ℝ) - r := by linarith
  have hsq : (T - r) ^ 2 < (29 - r) ^ 2 :=
    pow_lt_pow_left₀ hlt hnonneg (by norm_num : (2 : ℕ) ≠ 0)
  have hmain : ((r : ℝ) * (r + 1) / 4 +
        (r : ℝ) * ((T - r) + (T - r) ^ 2 / 2)) <
      ((r : ℝ) * (r + 1) / 4 +
        (r : ℝ) * (((29 : ℝ) - r) + ((29 : ℝ) - r) ^ 2 / 2)) := by
    have hrposR : 0 < (r : ℝ) := by exact_mod_cast hrpos
    nlinarith
  exact hmain.trans_le (putnam_2023_b4_eval_last_le hrle)

private lemma putnam_2023_b4_sum_half (r : ℕ) :
    (∑ i ∈ Finset.range r, ((i + 1 : ℝ) / 2)) = (r : ℝ) * (r + 1) / 4 := by
  induction r with
  | zero => norm_num
  | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      norm_num [Nat.cast_add]
      ring

private lemma putnam_2023_b4_completed_bound {r : ℕ} {e : ℕ → ℝ}
    (he : ∀ i < r, 0 ≤ e i) :
    (∑ i ∈ Finset.range r, ((i + 1 : ℝ) / 2) * (1 + e i) ^ 2) ≤
      (r : ℝ) * (r + 1) / 4 + (r : ℝ) * (∑ i ∈ Finset.range r, e i) +
        (r : ℝ) / 2 * (∑ i ∈ Finset.range r, e i) ^ 2 := by
  have hterm : ∀ i ∈ Finset.range r,
      ((i + 1 : ℝ) / 2) * (1 + e i) ^ 2 ≤
        ((i + 1 : ℝ) / 2) + (r : ℝ) * e i + (r : ℝ) / 2 * (e i) ^ 2 := by
    intro i hi
    have hir : i < r := by simpa using hi
    have hcoef : (i + 1 : ℝ) ≤ r := by exact_mod_cast Nat.succ_le_of_lt hir
    have hei : 0 ≤ e i := he i hir
    nlinarith
  have hsum := Finset.sum_le_sum hterm
  have hsq := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.range r) (f := e) (by
    intro i hi
    exact he i (by simpa using hi))
  calc
    (∑ i ∈ Finset.range r, ((i + 1 : ℝ) / 2) * (1 + e i) ^ 2)
        ≤ ∑ i ∈ Finset.range r,
            (((i + 1 : ℝ) / 2) + (r : ℝ) * e i + (r : ℝ) / 2 * (e i) ^ 2) := hsum
    _ = (∑ i ∈ Finset.range r, ((i + 1 : ℝ) / 2)) +
          (r : ℝ) * (∑ i ∈ Finset.range r, e i) +
          (r : ℝ) / 2 * (∑ i ∈ Finset.range r, (e i) ^ 2) := by
        simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (r : ℝ) * (r + 1) / 4 + (r : ℝ) * (∑ i ∈ Finset.range r, e i) +
          (r : ℝ) / 2 * (∑ i ∈ Finset.range r, e i) ^ 2 := by
        rw [putnam_2023_b4_sum_half]
        have hrnonneg : 0 ≤ (r : ℝ) / 2 := by positivity
        nlinarith

private lemma putnam_2023_b4_extra_bound_last {r : ℕ} {A y E : ℝ}
    (hA : 0 ≤ A) (hy : 0 ≤ y) (hE : A + y = E) (hcase : E ≤ 2 * (r : ℝ)) :
    (r : ℝ) * A + (r : ℝ) / 2 * A ^ 2 + ((r : ℝ) + 1) / 2 * y ^ 2 ≤
      (r : ℝ) * (E + E ^ 2 / 2) := by
  have hyE : y ≤ E := by linarith
  have hbr : 0 ≤ (r : ℝ) * (1 + E) - ((2 * (r : ℝ) + 1) / 2) * y := by
    have hr : 0 ≤ (r : ℝ) := by positivity
    nlinarith
  have hprod : 0 ≤ y * ((r : ℝ) * (1 + E) - ((2 * (r : ℝ) + 1) / 2) * y) :=
    mul_nonneg hy hbr
  have hdiff :
      (r : ℝ) * (E + E ^ 2 / 2) -
        ((r : ℝ) * A + (r : ℝ) / 2 * A ^ 2 + ((r : ℝ) + 1) / 2 * y ^ 2) =
      y * ((r : ℝ) * (1 + E) - ((2 * (r : ℝ) + 1) / 2) * y) := by
    rw [← hE]
    ring_nf
  nlinarith

private lemma putnam_2023_b4_extra_bound_final {r : ℕ} {A y E : ℝ}
    (hA : 0 ≤ A) (hy : 0 ≤ y) (hE : A + y = E) (hcase : 2 * (r : ℝ) ≤ E) :
    (r : ℝ) * A + (r : ℝ) / 2 * A ^ 2 + ((r : ℝ) + 1) / 2 * y ^ 2 ≤
      ((r : ℝ) + 1) / 2 * E ^ 2 := by
  have hbr : 0 ≤ (E - 2 * (r : ℝ)) / 2 + ((2 * (r : ℝ) + 1) / 2) * y := by
    have hr : 0 ≤ (r : ℝ) := by positivity
    nlinarith
  have hprod : 0 ≤ A * ((E - 2 * (r : ℝ)) / 2 + ((2 * (r : ℝ) + 1) / 2) * y) :=
    mul_nonneg hA hbr
  have hdiff :
      ((r : ℝ) + 1) / 2 * E ^ 2 -
        ((r : ℝ) * A + (r : ℝ) / 2 * A ^ 2 + ((r : ℝ) + 1) / 2 * y ^ 2) =
      A * ((E - 2 * (r : ℝ)) / 2 + ((2 * (r : ℝ) + 1) / 2) * y) := by
    rw [← hE]
    ring_nf
  nlinarith

private lemma putnam_2023_b4_weighted_current_lt {T : ℝ} {r : ℕ} {e : ℕ → ℝ} {y : ℝ}
    (he : ∀ i < r, 0 ≤ e i) (hy : 0 ≤ y)
    (hE : (∑ i ∈ Finset.range r, e i) + y = T - r)
    (hrT : (r : ℝ) ≤ T) (hTlt : T < 29) :
    (∑ i ∈ Finset.range r, ((i + 1 : ℝ) / 2) * (1 + e i) ^ 2) +
        ((r + 1 : ℝ) / 2) * y ^ 2 < 2022.5 := by
  let A : ℝ := ∑ i ∈ Finset.range r, e i
  have hA : 0 ≤ A := by
    dsimp [A]
    exact Finset.sum_nonneg (fun i hi => he i (by simpa using hi))
  have hcomp := putnam_2023_b4_completed_bound (r := r) (e := e) he
  have hbase :
      (∑ i ∈ Finset.range r, ((i + 1 : ℝ) / 2) * (1 + e i) ^ 2) +
          ((r + 1 : ℝ) / 2) * y ^ 2 ≤
        (r : ℝ) * (r + 1) / 4 + (r : ℝ) * A + (r : ℝ) / 2 * A ^ 2 +
          (((r : ℝ) + 1) / 2) * y ^ 2 := by
    dsimp [A] at hcomp ⊢
    nlinarith
  have hEnonneg : 0 ≤ T - r := by linarith
  by_cases hfinal : 2 * (r : ℝ) ≤ T - r
  · have hextra := putnam_2023_b4_extra_bound_final (r := r) (A := A) (y := y)
      (E := T - r) hA hy hE hfinal
    have hle :
        (∑ i ∈ Finset.range r, ((i + 1 : ℝ) / 2) * (1 + e i) ^ 2) +
            ((r + 1 : ℝ) / 2) * y ^ 2 ≤
          (r : ℝ) * (r + 1) / 4 + (r + 1 : ℝ) * (T - r) ^ 2 / 2 := by
      nlinarith
    exact lt_of_le_of_lt hle (putnam_2023_b4_final_bound hrT hTlt)
  · have hlastcase : T - r ≤ 2 * (r : ℝ) := le_of_not_ge hfinal
    have hrpos : 0 < r := by
      by_contra hzero
      have hr0 : r = 0 := by omega
      subst r
      norm_num at hfinal
      linarith
    have hextra := putnam_2023_b4_extra_bound_last (r := r) (A := A) (y := y)
      (E := T - r) hA hy hE hlastcase
    have hle :
        (∑ i ∈ Finset.range r, ((i + 1 : ℝ) / 2) * (1 + e i) ^ 2) +
            ((r + 1 : ℝ) / 2) * y ^ 2 ≤
          (r : ℝ) * (r + 1) / 4 +
            (r : ℝ) * ((T - r) + (T - r) ^ 2 / 2) := by
      nlinarith
    exact lt_of_le_of_lt hle (putnam_2023_b4_last_bound hrpos hrT hTlt)

private def putnam_2023_b4_clip (i : ℕ) (t : ℝ) : ℝ :=
  min (max (t - (i : ℝ)) 0) 1

private noncomputable def putnam_2023_b4_witness_f (t : ℝ) : ℝ :=
  (1 : ℝ) / 2 +
    (∑ i ∈ Finset.range 9, ((i + 1 : ℝ) / 2) * putnam_2023_b4_clip i t ^ 2) +
      5 * (max (t - (9 : ℝ)) 0) ^ 2

private lemma putnam_2023_b4_clip_eq_zero {i : ℕ} {t : ℝ} (h : t ≤ i) :
    putnam_2023_b4_clip i t = 0 := by
  dsimp [putnam_2023_b4_clip]
  have hmax : max (t - (i : ℝ)) 0 = 0 := max_eq_right (sub_nonpos.mpr h)
  rw [hmax]
  norm_num

private lemma putnam_2023_b4_clip_eq_one {i : ℕ} {t : ℝ}
    (h : (i : ℝ) + 1 ≤ t) : putnam_2023_b4_clip i t = 1 := by
  dsimp [putnam_2023_b4_clip]
  have h0 : 0 ≤ t - (i : ℝ) := by linarith
  have h1 : 1 ≤ t - (i : ℝ) := by linarith
  rw [max_eq_left h0, min_eq_right h1]

private lemma putnam_2023_b4_clip_eq_mid {i : ℕ} {t : ℝ}
    (h0 : (i : ℝ) ≤ t) (h1 : t ≤ (i : ℝ) + 1) :
    putnam_2023_b4_clip i t = t - (i : ℝ) := by
  dsimp [putnam_2023_b4_clip]
  have h0' : 0 ≤ t - (i : ℝ) := by linarith
  have h1' : t - (i : ℝ) ≤ 1 := by linarith
  rw [max_eq_left h0', min_eq_left h1']

private lemma putnam_2023_b4_witness_continuous :
    Continuous putnam_2023_b4_witness_f := by
  unfold putnam_2023_b4_witness_f putnam_2023_b4_clip
  fun_prop

private lemma putnam_2023_b4_deriv_quad (a c b x : ℝ) :
    deriv (fun y : ℝ => a + c * (y - b) ^ 2) x = 2 * c * (x - b) := by
  have h : HasDerivAt (fun y : ℝ => a + c * (y - b) ^ 2) (2 * c * (x - b)) x := by
    convert (((hasDerivAt_id x).sub_const b).pow 2).const_mul c |>.const_add a using 1 <;>
      first | rfl | (simp; done) | (simp only [id]; ring) | (norm_num [id] <;> ring)
  simpa using h.deriv

private lemma putnam_2023_b4_deriv_linear (c b x : ℝ) :
    deriv (fun y : ℝ => c * (y - b)) x = c := by
  have h : HasDerivAt (fun y : ℝ => c * (y - b)) c x := by
    convert ((hasDerivAt_id x).sub_const b).const_mul c using 1 <;>
      first | rfl | (simp; done) | (simp only [id]; ring) | (norm_num [id] <;> ring)
  exact h.deriv

private lemma putnam_2023_b4_tendsto_linear_right_zero (a c : ℝ) :
    Tendsto (fun x : ℝ => c * (x - a)) (𝓝[>] a) (𝓝 0) := by
  have hxid : Tendsto (fun x : ℝ => x) (𝓝[>] a) (𝓝 a) := by
    exact tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 a) (𝓝 a))
  have hsub : Tendsto (fun x : ℝ => x - a) (𝓝[>] a) (𝓝 0) := by
    have hc : Tendsto (fun _ : ℝ => a) (𝓝[>] a) (𝓝 a) := tendsto_const_nhds
    convert hxid.sub hc using 1
    ring_nf
  simpa using tendsto_const_nhds.mul hsub

private lemma putnam_2023_b4_witness_segment_formula (k : Fin 9) :
    ∀ t ∈ Set.Ioo (k.1 : ℝ) (k.1 + 1),
      putnam_2023_b4_witness_f t =
        (1 : ℝ) / 2 + (k.1 : ℝ) * (k.1 + 1) / 4 +
          ((k.1 + 1 : ℝ) / 2) * (t - k.1) ^ 2 := by
  intro t ht
  fin_cases k
  · norm_num at ht
    have ht0 : (0 : ℝ) < t := ht.1
    have ht1 : t < 1 := ht.2
    unfold putnam_2023_b4_witness_f
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [putnam_2023_b4_clip_eq_mid (i := 0) (by norm_num; exact le_of_lt ht0)
      (by norm_num; exact le_of_lt ht1)]
    rw [putnam_2023_b4_clip_eq_zero (i := 1) (by norm_num; exact le_of_lt ht1)]
    rw [putnam_2023_b4_clip_eq_zero (i := 2) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_zero (i := 3) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_zero (i := 4) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_zero (i := 5) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_zero (i := 6) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_zero (i := 7) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_zero (i := 8) (by norm_num; linarith)]
    rw [max_eq_right (by norm_num; linarith : t - (9 : ℝ) ≤ 0)]
    ring_nf
  · norm_num at ht
    have ht0 : (1 : ℝ) < t := ht.1
    have ht1 : t < 2 := ht.2
    unfold putnam_2023_b4_witness_f
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [putnam_2023_b4_clip_eq_one (i := 0) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_mid (i := 1) (by norm_num; exact le_of_lt ht0)
      (by norm_num; exact le_of_lt ht1)]
    rw [putnam_2023_b4_clip_eq_zero (i := 2) (by norm_num; exact le_of_lt ht1)]
    rw [putnam_2023_b4_clip_eq_zero (i := 3) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_zero (i := 4) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_zero (i := 5) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_zero (i := 6) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_zero (i := 7) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_zero (i := 8) (by norm_num; linarith)]
    rw [max_eq_right (by norm_num; linarith : t - (9 : ℝ) ≤ 0)]
    ring_nf
  · norm_num at ht
    have ht0 : (2 : ℝ) < t := ht.1
    have ht1 : t < 3 := ht.2
    unfold putnam_2023_b4_witness_f
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [putnam_2023_b4_clip_eq_one (i := 0) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_one (i := 1) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_mid (i := 2) (by norm_num; exact le_of_lt ht0)
      (by norm_num; exact le_of_lt ht1)]
    rw [putnam_2023_b4_clip_eq_zero (i := 3) (by norm_num; exact le_of_lt ht1)]
    rw [putnam_2023_b4_clip_eq_zero (i := 4) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_zero (i := 5) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_zero (i := 6) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_zero (i := 7) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_zero (i := 8) (by norm_num; linarith)]
    rw [max_eq_right (by norm_num; linarith : t - (9 : ℝ) ≤ 0)]
    ring_nf
  · norm_num at ht
    have ht0 : (3 : ℝ) < t := ht.1
    have ht1 : t < 4 := ht.2
    unfold putnam_2023_b4_witness_f
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [putnam_2023_b4_clip_eq_one (i := 0) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_one (i := 1) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_one (i := 2) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_mid (i := 3) (by norm_num; exact le_of_lt ht0)
      (by norm_num; exact le_of_lt ht1)]
    rw [putnam_2023_b4_clip_eq_zero (i := 4) (by norm_num; exact le_of_lt ht1)]
    rw [putnam_2023_b4_clip_eq_zero (i := 5) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_zero (i := 6) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_zero (i := 7) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_zero (i := 8) (by norm_num; linarith)]
    rw [max_eq_right (by norm_num; linarith : t - (9 : ℝ) ≤ 0)]
    ring_nf
  · norm_num at ht
    have ht0 : (4 : ℝ) < t := ht.1
    have ht1 : t < 5 := ht.2
    unfold putnam_2023_b4_witness_f
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [putnam_2023_b4_clip_eq_one (i := 0) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_one (i := 1) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_one (i := 2) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_one (i := 3) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_mid (i := 4) (by norm_num; exact le_of_lt ht0)
      (by norm_num; exact le_of_lt ht1)]
    rw [putnam_2023_b4_clip_eq_zero (i := 5) (by norm_num; exact le_of_lt ht1)]
    rw [putnam_2023_b4_clip_eq_zero (i := 6) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_zero (i := 7) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_zero (i := 8) (by norm_num; linarith)]
    rw [max_eq_right (by norm_num; linarith : t - (9 : ℝ) ≤ 0)]
    ring_nf
  · norm_num at ht
    have ht0 : (5 : ℝ) < t := ht.1
    have ht1 : t < 6 := ht.2
    unfold putnam_2023_b4_witness_f
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [putnam_2023_b4_clip_eq_one (i := 0) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_one (i := 1) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_one (i := 2) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_one (i := 3) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_one (i := 4) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_mid (i := 5) (by norm_num; exact le_of_lt ht0)
      (by norm_num; exact le_of_lt ht1)]
    rw [putnam_2023_b4_clip_eq_zero (i := 6) (by norm_num; exact le_of_lt ht1)]
    rw [putnam_2023_b4_clip_eq_zero (i := 7) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_zero (i := 8) (by norm_num; linarith)]
    rw [max_eq_right (by norm_num; linarith : t - (9 : ℝ) ≤ 0)]
    ring_nf
  · norm_num at ht
    have ht0 : (6 : ℝ) < t := ht.1
    have ht1 : t < 7 := ht.2
    unfold putnam_2023_b4_witness_f
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [putnam_2023_b4_clip_eq_one (i := 0) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_one (i := 1) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_one (i := 2) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_one (i := 3) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_one (i := 4) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_one (i := 5) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_mid (i := 6) (by norm_num; exact le_of_lt ht0)
      (by norm_num; exact le_of_lt ht1)]
    rw [putnam_2023_b4_clip_eq_zero (i := 7) (by norm_num; exact le_of_lt ht1)]
    rw [putnam_2023_b4_clip_eq_zero (i := 8) (by norm_num; linarith)]
    rw [max_eq_right (by norm_num; linarith : t - (9 : ℝ) ≤ 0)]
    ring_nf
  · norm_num at ht
    have ht0 : (7 : ℝ) < t := ht.1
    have ht1 : t < 8 := ht.2
    unfold putnam_2023_b4_witness_f
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [putnam_2023_b4_clip_eq_one (i := 0) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_one (i := 1) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_one (i := 2) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_one (i := 3) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_one (i := 4) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_one (i := 5) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_one (i := 6) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_mid (i := 7) (by norm_num; exact le_of_lt ht0)
      (by norm_num; exact le_of_lt ht1)]
    rw [putnam_2023_b4_clip_eq_zero (i := 8) (by norm_num; exact le_of_lt ht1)]
    rw [max_eq_right (by norm_num; linarith : t - (9 : ℝ) ≤ 0)]
    ring_nf
  · norm_num at ht
    have ht0 : (8 : ℝ) < t := ht.1
    have ht1 : t < 9 := ht.2
    unfold putnam_2023_b4_witness_f
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [putnam_2023_b4_clip_eq_one (i := 0) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_one (i := 1) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_one (i := 2) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_one (i := 3) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_one (i := 4) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_one (i := 5) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_one (i := 6) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_one (i := 7) (by norm_num; linarith)]
    rw [putnam_2023_b4_clip_eq_mid (i := 8) (by norm_num; exact le_of_lt ht0)
      (by norm_num; exact le_of_lt ht1)]
    rw [max_eq_right (by norm_num; exact le_of_lt ht1 : t - (9 : ℝ) ≤ 0)]
    ring_nf

private lemma putnam_2023_b4_witness_ray_formula :
    ∀ t > (9 : ℝ), putnam_2023_b4_witness_f t = 23 + 5 * (t - 9) ^ 2 := by
  intro t ht
  unfold putnam_2023_b4_witness_f
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [putnam_2023_b4_clip_eq_one (i := 0) (by norm_num; linarith)]
  rw [putnam_2023_b4_clip_eq_one (i := 1) (by norm_num; linarith)]
  rw [putnam_2023_b4_clip_eq_one (i := 2) (by norm_num; linarith)]
  rw [putnam_2023_b4_clip_eq_one (i := 3) (by norm_num; linarith)]
  rw [putnam_2023_b4_clip_eq_one (i := 4) (by norm_num; linarith)]
  rw [putnam_2023_b4_clip_eq_one (i := 5) (by norm_num; linarith)]
  rw [putnam_2023_b4_clip_eq_one (i := 6) (by norm_num; linarith)]
  rw [putnam_2023_b4_clip_eq_one (i := 7) (by norm_num; linarith)]
  rw [putnam_2023_b4_clip_eq_one (i := 8) (by norm_num; linarith)]
  rw [max_eq_left (by norm_num; exact le_of_lt ht : 0 ≤ t - (9 : ℝ))]
  ring_nf

private lemma putnam_2023_b4_ts_mono_gap {n : ℕ} {ts : ℕ → ℝ}
    (hspace : ∀ k : Fin n, ts (k.1 + 1) ≥ ts k.1 + 1) :
    ∀ {i j : ℕ}, i ≤ j → j ≤ n → ts i + (j - i : ℕ) ≤ ts j := by
  intro i j hij hjn
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
      have hjn' : j < n := Nat.lt_of_succ_le hjn
      have hstep := hspace ⟨j, hjn'⟩
      have ih' : ts i + (j - i : ℕ) ≤ ts j := ih (Nat.le_of_succ_le hjn)
      have hcalc : ts i + ((j + 1) - i : ℕ) = ts i + (j - i : ℕ) + 1 := by
        have : (j + 1 - i : ℕ) = (j - i) + 1 := by omega
        rw [this]
        norm_num [Nat.cast_add]
        ring
      rw [hcalc]
      linarith

private lemma putnam_2023_b4_ts_le_of_le {n : ℕ} {ts : ℕ → ℝ}
    (hspace : ∀ k : Fin n, ts (k.1 + 1) ≥ ts k.1 + 1)
    {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n) : ts i ≤ ts j := by
  have h := putnam_2023_b4_ts_mono_gap hspace hij hjn
  have hn : (0 : ℝ) ≤ (j - i : ℕ) := by positivity
  linarith

private lemma putnam_2023_b4_locate_time {n : ℕ} {ts : ℕ → ℝ} {x : ℝ}
    (hx0 : ts 0 ≤ x) :
    (∃ r ≤ n, x = ts r) ∨
      (∃ k : Fin n, x ∈ Set.Ioo (ts k.1) (ts (k.1 + 1))) ∨
        x ∈ Set.Ioi (ts n) := by
  classical
  by_cases hray : ts n < x
  · exact Or.inr (Or.inr hray)
  · have hex : ∃ j : ℕ, j ≤ n ∧ x ≤ ts j := ⟨n, le_rfl, le_of_not_gt hray⟩
    let j := Nat.find hex
    have hj : j ≤ n ∧ x ≤ ts j := Nat.find_spec hex
    have hmin : ∀ m < j, ¬ (m ≤ n ∧ x ≤ ts m) := by
      intro m hm
      exact Nat.find_min hex hm
    by_cases hj0 : j = 0
    · left
      refine ⟨0, Nat.zero_le n, ?_⟩
      have : x ≤ ts 0 := by simpa [j, hj0] using hj.2
      linarith
    · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
      let kN := j - 1
      have hkltj : kN < j := Nat.sub_one_lt hj0
      have hklen : kN ≤ n := by omega
      have hxgtk : ts kN < x := by
        by_contra hnotlt
        exact (hmin kN hkltj) ⟨hklen, le_of_not_gt hnotlt⟩
      by_cases hxj : x = ts j
      · left
        exact ⟨j, hj.1, hxj⟩
      · right
        left
        have hkn : kN < n := by omega
        refine ⟨⟨kN, hkn⟩, ?_⟩
        have hsucc : kN + 1 = j := by omega
        constructor
        · exact hxgtk
        · have hxltj : x < ts j := lt_of_le_of_ne hj.2 hxj
          simpa [hsucc]

private lemma putnam_2023_b4_segment_subset_tne {n : ℕ} {ts : ℕ → ℝ}
    {tne : ℕ → (ℕ → ℝ) → Set ℝ}
    (htne : ∀ n ts, tne n ts = {t | t > ts 0 ∧ ∀ i : Fin n, t ≠ ts (i.1 + 1)})
    (hspace : ∀ k : Fin n, ts (k.1 + 1) ≥ ts k.1 + 1)
    (k : Fin n) : Set.Ioo (ts k.1) (ts (k.1 + 1)) ⊆ tne n ts := by
  intro y hy
  rw [htne]
  constructor
  · have h0k : ts 0 ≤ ts k.1 :=
      putnam_2023_b4_ts_le_of_le hspace (Nat.zero_le _) (Nat.le_of_lt k.2)
    linarith [hy.1]
  · intro i
    have himn : i.1 + 1 ≤ n := Nat.succ_le_of_lt i.2
    by_cases hm : i.1 + 1 ≤ k.1
    · have hle : ts (i.1 + 1) ≤ ts k.1 :=
        putnam_2023_b4_ts_le_of_le hspace hm (Nat.le_of_lt k.2)
      linarith [hy.1]
    · have hkm : k.1 + 1 ≤ i.1 + 1 := by omega
      have hle : ts (k.1 + 1) ≤ ts (i.1 + 1) :=
        putnam_2023_b4_ts_le_of_le hspace hkm himn
      linarith [hy.2]

private lemma putnam_2023_b4_ray_subset_tne {n : ℕ} {ts : ℕ → ℝ}
    {tne : ℕ → (ℕ → ℝ) → Set ℝ}
    (htne : ∀ n ts, tne n ts = {t | t > ts 0 ∧ ∀ i : Fin n, t ≠ ts (i.1 + 1)})
    (hspace : ∀ k : Fin n, ts (k.1 + 1) ≥ ts k.1 + 1) :
    Set.Ioi (ts n) ⊆ tne n ts := by
  intro y hy
  have hyn : ts n < y := hy
  rw [htne]
  constructor
  · have h0n : ts 0 ≤ ts n :=
      putnam_2023_b4_ts_le_of_le hspace (Nat.zero_le _) le_rfl
    linarith
  · intro i
    have himn : i.1 + 1 ≤ n := Nat.succ_le_of_lt i.2
    have hle : ts (i.1 + 1) ≤ ts n :=
      putnam_2023_b4_ts_le_of_le hspace himn le_rfl
    linarith

private lemma putnam_2023_b4_witness_space :
    ∀ k : Fin 9, ((fun j : ℕ => (j : ℝ)) (k.1 + 1)) ≥
      (fun j : ℕ => (j : ℝ)) k.1 + 1 := by
  intro k
  norm_num

private lemma putnam_2023_b4_witness_deriv_segment
    {tne : ℕ → (ℕ → ℝ) → Set ℝ}
    (htne : ∀ n ts, tne n ts = {t | t > ts 0 ∧ ∀ i : Fin n, t ≠ ts (i.1 + 1)})
    (k : Fin 9) :
    ∀ x ∈ Set.Ioo (k.1 : ℝ) (k.1 + 1),
      derivWithin putnam_2023_b4_witness_f (tne 9 fun j : ℕ => (j : ℝ)) x =
        (k.1 + 1 : ℝ) * (x - k.1) := by
  intro x hx
  let S := tne 9 fun j : ℕ => (j : ℝ)
  let p : ℝ → ℝ := fun y =>
    (1 : ℝ) / 2 + (k.1 : ℝ) * (k.1 + 1) / 4 +
      ((k.1 + 1 : ℝ) / 2) * (y - k.1) ^ 2
  have hsub : Set.Ioo (k.1 : ℝ) (k.1 + 1) ⊆ S := by
    simpa [S, Nat.cast_add] using
      (putnam_2023_b4_segment_subset_tne htne putnam_2023_b4_witness_space k)
  have hSn : S ∈ 𝓝 x := mem_of_superset (isOpen_Ioo.mem_nhds hx) hsub
  have hev : putnam_2023_b4_witness_f =ᶠ[𝓝 x] p := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact putnam_2023_b4_witness_segment_formula k y hy
  calc
    derivWithin putnam_2023_b4_witness_f S x = deriv putnam_2023_b4_witness_f x :=
      derivWithin_of_mem_nhds hSn
    _ = deriv p x := Filter.EventuallyEq.deriv_eq hev
    _ = (k.1 + 1 : ℝ) * (x - k.1) := by
      dsimp [p]
      rw [putnam_2023_b4_deriv_quad]
      ring

private lemma putnam_2023_b4_witness_deriv_ray
    {tne : ℕ → (ℕ → ℝ) → Set ℝ}
    (htne : ∀ n ts, tne n ts = {t | t > ts 0 ∧ ∀ i : Fin n, t ≠ ts (i.1 + 1)}) :
    ∀ x > (9 : ℝ),
      derivWithin putnam_2023_b4_witness_f (tne 9 fun j : ℕ => (j : ℝ)) x =
        10 * (x - 9) := by
  intro x hx
  let S := tne 9 fun j : ℕ => (j : ℝ)
  let p : ℝ → ℝ := fun y => 23 + 5 * (y - 9) ^ 2
  have hsub : Set.Ioi (9 : ℝ) ⊆ S :=
    putnam_2023_b4_ray_subset_tne htne putnam_2023_b4_witness_space
  have hSn : S ∈ 𝓝 x := mem_of_superset (Ioi_mem_nhds hx) hsub
  have hev : putnam_2023_b4_witness_f =ᶠ[𝓝 x] p := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact putnam_2023_b4_witness_ray_formula y hy
  calc
    derivWithin putnam_2023_b4_witness_f S x = deriv putnam_2023_b4_witness_f x :=
      derivWithin_of_mem_nhds hSn
    _ = deriv p x := Filter.EventuallyEq.deriv_eq hev
    _ = 10 * (x - 9) := by
      dsimp [p]
      rw [putnam_2023_b4_deriv_quad]
      ring

private lemma putnam_2023_b4_witness_second_segment
    {tne : ℕ → (ℕ → ℝ) → Set ℝ}
    (htne : ∀ n ts, tne n ts = {t | t > ts 0 ∧ ∀ i : Fin n, t ≠ ts (i.1 + 1)})
    (k : Fin 9) :
    ∀ x ∈ Set.Ioo (k.1 : ℝ) (k.1 + 1),
      iteratedDerivWithin 2 putnam_2023_b4_witness_f
          (tne 9 fun j : ℕ => (j : ℝ)) x = k.1 + 1 := by
  intro x hx
  let S := tne 9 fun j : ℕ => (j : ℝ)
  let d : ℝ → ℝ := fun y => (k.1 + 1 : ℝ) * (y - k.1)
  have hsub : Set.Ioo (k.1 : ℝ) (k.1 + 1) ⊆ S := by
    simpa [S, Nat.cast_add] using
      (putnam_2023_b4_segment_subset_tne htne putnam_2023_b4_witness_space k)
  have hSn : S ∈ 𝓝 x := mem_of_superset (isOpen_Ioo.mem_nhds hx) hsub
  have hev : derivWithin putnam_2023_b4_witness_f S =ᶠ[𝓝 x] d := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact putnam_2023_b4_witness_deriv_segment htne k y hy
  rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDerivWithin_succ,
    iteratedDerivWithin_one]
  calc
    derivWithin (derivWithin putnam_2023_b4_witness_f S) S x =
        deriv (derivWithin putnam_2023_b4_witness_f S) x :=
      derivWithin_of_mem_nhds hSn
    _ = deriv d x := Filter.EventuallyEq.deriv_eq hev
    _ = k.1 + 1 := by
      dsimp [d]
      rw [putnam_2023_b4_deriv_linear]

private lemma putnam_2023_b4_witness_second_ray
    {tne : ℕ → (ℕ → ℝ) → Set ℝ}
    (htne : ∀ n ts, tne n ts = {t | t > ts 0 ∧ ∀ i : Fin n, t ≠ ts (i.1 + 1)}) :
    ∀ x > (9 : ℝ),
      iteratedDerivWithin 2 putnam_2023_b4_witness_f
          (tne 9 fun j : ℕ => (j : ℝ)) x = 10 := by
  intro x hx
  let S := tne 9 fun j : ℕ => (j : ℝ)
  let d : ℝ → ℝ := fun y => 10 * (y - 9)
  have hsub : Set.Ioi (9 : ℝ) ⊆ S :=
    putnam_2023_b4_ray_subset_tne htne putnam_2023_b4_witness_space
  have hSn : S ∈ 𝓝 x := mem_of_superset (Ioi_mem_nhds hx) hsub
  have hev : derivWithin putnam_2023_b4_witness_f S =ᶠ[𝓝 x] d := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact putnam_2023_b4_witness_deriv_ray htne y hy
  rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDerivWithin_succ,
    iteratedDerivWithin_one]
  calc
    derivWithin (derivWithin putnam_2023_b4_witness_f S) S x =
        deriv (derivWithin putnam_2023_b4_witness_f S) x :=
      derivWithin_of_mem_nhds hSn
    _ = deriv d x := Filter.EventuallyEq.deriv_eq hev
    _ = 10 := by
      dsimp [d]
      rw [putnam_2023_b4_deriv_linear]

private lemma putnam_2023_b4_witness_component_cases
    {tne : ℕ → (ℕ → ℝ) → Set ℝ}
    (htne : ∀ n ts, tne n ts = {t | t > ts 0 ∧ ∀ i : Fin n, t ≠ ts (i.1 + 1)})
    {x : ℝ} (hx : x ∈ tne 9 (fun j : ℕ => (j : ℝ))) :
    (∃ k : Fin 9, x ∈ Set.Ioo (k.1 : ℝ) (k.1 + 1)) ∨ x ∈ Set.Ioi (9 : ℝ) := by
  rw [htne] at hx
  have hx0 : (0 : ℝ) < x := by simpa using hx.1
  have hne1 : x ≠ (1 : ℝ) := by
    have h := hx.2 ⟨0, by norm_num⟩
    norm_num at h
    exact h
  have hne2 : x ≠ (2 : ℝ) := by
    have h := hx.2 ⟨1, by norm_num⟩
    norm_num at h
    exact h
  have hne3 : x ≠ (3 : ℝ) := by
    have h := hx.2 ⟨2, by norm_num⟩
    norm_num at h
    exact h
  have hne4 : x ≠ (4 : ℝ) := by
    have h := hx.2 ⟨3, by norm_num⟩
    norm_num at h
    exact h
  have hne5 : x ≠ (5 : ℝ) := by
    have h := hx.2 ⟨4, by norm_num⟩
    norm_num at h
    exact h
  have hne6 : x ≠ (6 : ℝ) := by
    have h := hx.2 ⟨5, by norm_num⟩
    norm_num at h
    exact h
  have hne7 : x ≠ (7 : ℝ) := by
    have h := hx.2 ⟨6, by norm_num⟩
    norm_num at h
    exact h
  have hne8 : x ≠ (8 : ℝ) := by
    have h := hx.2 ⟨7, by norm_num⟩
    norm_num at h
    exact h
  have hne9 : x ≠ (9 : ℝ) := by
    have h := hx.2 ⟨8, by norm_num⟩
    norm_num at h
    exact h
  by_cases h1 : x < (1 : ℝ)
  · left
    refine ⟨⟨0, by norm_num⟩, ?_⟩
    constructor <;> norm_num <;> assumption
  have hx1 : (1 : ℝ) < x := lt_of_le_of_ne (le_of_not_gt h1) hne1.symm
  by_cases h2 : x < (2 : ℝ)
  · left
    refine ⟨⟨1, by norm_num⟩, ?_⟩
    constructor <;> norm_num <;> assumption
  have hx2 : (2 : ℝ) < x := lt_of_le_of_ne (le_of_not_gt h2) hne2.symm
  by_cases h3 : x < (3 : ℝ)
  · left
    refine ⟨⟨2, by norm_num⟩, ?_⟩
    constructor <;> norm_num <;> assumption
  have hx3 : (3 : ℝ) < x := lt_of_le_of_ne (le_of_not_gt h3) hne3.symm
  by_cases h4 : x < (4 : ℝ)
  · left
    refine ⟨⟨3, by norm_num⟩, ?_⟩
    constructor <;> norm_num <;> assumption
  have hx4 : (4 : ℝ) < x := lt_of_le_of_ne (le_of_not_gt h4) hne4.symm
  by_cases h5 : x < (5 : ℝ)
  · left
    refine ⟨⟨4, by norm_num⟩, ?_⟩
    constructor <;> norm_num <;> assumption
  have hx5 : (5 : ℝ) < x := lt_of_le_of_ne (le_of_not_gt h5) hne5.symm
  by_cases h6 : x < (6 : ℝ)
  · left
    refine ⟨⟨5, by norm_num⟩, ?_⟩
    constructor <;> norm_num <;> assumption
  have hx6 : (6 : ℝ) < x := lt_of_le_of_ne (le_of_not_gt h6) hne6.symm
  by_cases h7 : x < (7 : ℝ)
  · left
    refine ⟨⟨6, by norm_num⟩, ?_⟩
    constructor <;> norm_num <;> assumption
  have hx7 : (7 : ℝ) < x := lt_of_le_of_ne (le_of_not_gt h7) hne7.symm
  by_cases h8 : x < (8 : ℝ)
  · left
    refine ⟨⟨7, by norm_num⟩, ?_⟩
    constructor <;> norm_num <;> assumption
  have hx8 : (8 : ℝ) < x := lt_of_le_of_ne (le_of_not_gt h8) hne8.symm
  by_cases h9 : x < (9 : ℝ)
  · left
    refine ⟨⟨8, by norm_num⟩, ?_⟩
    constructor <;> norm_num <;> assumption
  right
  exact lt_of_le_of_ne (le_of_not_gt h9) hne9.symm

private lemma putnam_2023_b4_witness_contDiffOn
    {tne : ℕ → (ℕ → ℝ) → Set ℝ}
    (htne : ∀ n ts, tne n ts = {t | t > ts 0 ∧ ∀ i : Fin n, t ≠ ts (i.1 + 1)}) :
    ContDiffOn ℝ 1 putnam_2023_b4_witness_f (tne 9 fun j : ℕ => (j : ℝ)) := by
  let S := tne 9 fun j : ℕ => (j : ℝ)
  refine contDiffOn_of_locally_contDiffOn ?_
  intro x hx
  rcases putnam_2023_b4_witness_component_cases htne hx with ⟨k, hkx⟩ | hxray
  · let U := Set.Ioo (k.1 : ℝ) (k.1 + 1)
    let p : ℝ → ℝ := fun y =>
      (1 : ℝ) / 2 + (k.1 : ℝ) * (k.1 + 1) / 4 +
        ((k.1 + 1 : ℝ) / 2) * (y - k.1) ^ 2
    refine ⟨U, isOpen_Ioo, hkx, ?_⟩
    have hp : ContDiffOn ℝ 1 p (S ∩ U) := by
      dsimp [p]
      fun_prop
    exact hp.congr (fun y hy => putnam_2023_b4_witness_segment_formula k y hy.2)
  · let U := Set.Ioi (9 : ℝ)
    let p : ℝ → ℝ := fun y => 23 + 5 * (y - 9) ^ 2
    refine ⟨U, isOpen_Ioi, hxray, ?_⟩
    have hp : ContDiffOn ℝ 1 p (S ∩ U) := by
      dsimp [p]
      fun_prop
    exact hp.congr (fun y hy => putnam_2023_b4_witness_ray_formula y hy.2)

private lemma putnam_2023_b4_witness_deriv_differentiableOn
    {tne : ℕ → (ℕ → ℝ) → Set ℝ}
    (htne : ∀ n ts, tne n ts = {t | t > ts 0 ∧ ∀ i : Fin n, t ≠ ts (i.1 + 1)}) :
    DifferentiableOn ℝ
      (derivWithin putnam_2023_b4_witness_f (tne 9 fun j : ℕ => (j : ℝ)))
      (tne 9 fun j : ℕ => (j : ℝ)) := by
  let S := tne 9 fun j : ℕ => (j : ℝ)
  refine differentiableOn_of_locally_differentiableOn ?_
  intro x hx
  rcases putnam_2023_b4_witness_component_cases htne hx with ⟨k, hkx⟩ | hxray
  · let U := Set.Ioo (k.1 : ℝ) (k.1 + 1)
    let d : ℝ → ℝ := fun y => (k.1 + 1 : ℝ) * (y - k.1)
    refine ⟨U, isOpen_Ioo, hkx, ?_⟩
    have hd : DifferentiableOn ℝ d (S ∩ U) := by
      dsimp [d]
      fun_prop
    exact hd.congr (fun y hy => putnam_2023_b4_witness_deriv_segment htne k y hy.2)
  · let U := Set.Ioi (9 : ℝ)
    let d : ℝ → ℝ := fun y => 10 * (y - 9)
    refine ⟨U, isOpen_Ioi, hxray, ?_⟩
    have hd : DifferentiableOn ℝ d (S ∩ U) := by
      dsimp [d]
      fun_prop
    exact hd.congr (fun y hy => putnam_2023_b4_witness_deriv_ray htne y hy.2)

private lemma putnam_2023_b4_witness_deriv_tendsto
    {tne : ℕ → (ℕ → ℝ) → Set ℝ}
    (htne : ∀ n ts, tne n ts = {t | t > ts 0 ∧ ∀ i : Fin n, t ≠ ts (i.1 + 1)}) :
    ∀ k : Fin 10,
      Tendsto
        (derivWithin putnam_2023_b4_witness_f (tne 9 fun j : ℕ => (j : ℝ)))
        (𝓝[>] ((fun j : ℕ => (j : ℝ)) k.1)) (𝓝 0) := by
  intro k
  let S := tne 9 fun j : ℕ => (j : ℝ)
  change Tendsto (derivWithin putnam_2023_b4_witness_f S) (𝓝[>] (k.1 : ℝ)) (𝓝 0)
  by_cases hk : k.1 < 9
  · let kk : Fin 9 := ⟨k.1, hk⟩
    have hEv :
        derivWithin putnam_2023_b4_witness_f S =ᶠ[𝓝[>] (k.1 : ℝ)]
          fun x : ℝ => (k.1 + 1 : ℝ) * (x - k.1) := by
      filter_upwards [Ioo_mem_nhdsGT (show (k.1 : ℝ) < k.1 + 1 by norm_num)] with x hx
      exact putnam_2023_b4_witness_deriv_segment htne kk x hx
    exact Filter.Tendsto.congr' hEv.symm
      (putnam_2023_b4_tendsto_linear_right_zero (k.1 : ℝ) (k.1 + 1 : ℝ))
  · have hk9 : k.1 = 9 := by omega
    have hkR : (k.1 : ℝ) = 9 := by exact_mod_cast hk9
    rw [hkR]
    have hEv :
        derivWithin putnam_2023_b4_witness_f S =ᶠ[𝓝[>] (9 : ℝ)]
          fun x : ℝ => 10 * (x - 9) := by
      filter_upwards [eventually_mem_nhdsWithin] with x hx
      exact putnam_2023_b4_witness_deriv_ray htne x hx
    exact Filter.Tendsto.congr' hEv.symm
      (putnam_2023_b4_tendsto_linear_right_zero 9 10)

private lemma putnam_2023_b4_quadratic_on_Ioo_of_deriv_eq_const
    {a b c fa : ℝ} (hab : a < b) {f d : ℝ → ℝ}
    (hfdiff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hddiff : DifferentiableOn ℝ d (Set.Ioo a b))
    (hfd : ∀ x ∈ Set.Ioo a b, deriv f x = d x)
    (hdd : ∀ x ∈ Set.Ioo a b, deriv d x = c)
    (hdlim : Tendsto d (𝓝[>] a) (𝓝 0))
    (hflim : Tendsto f (𝓝[>] a) (𝓝 fa)) :
    ∀ x ∈ Set.Ioo a b, f x = fa + c / 2 * (x - a) ^ 2 := by
  classical
  let I := Set.Ioo a b
  have hIopen : IsOpen I := isOpen_Ioo
  have hIpre : IsPreconnected I := isPreconnected_Ioo
  have hlin_diff : DifferentiableOn ℝ (fun x : ℝ => c * x) I := by fun_prop
  obtain ⟨A, hA⟩ := hIopen.exists_eq_add_of_deriv_eq hIpre hddiff hlin_diff (by
    intro x hx
    have hcx : deriv (fun x : ℝ => c * x) x = c := by
      simpa using (hasDerivAt_id x).const_mul c |>.deriv
    rw [hdd x hx, hcx])
  have hAeq : c * a + A = 0 := by
    have hEv : d =ᶠ[𝓝[>] a] fun x : ℝ => c * x + A := by
      filter_upwards [Ioo_mem_nhdsGT hab] with x hx
      exact hA hx
    have hlimlin : Tendsto (fun x : ℝ => c * x + A) (𝓝[>] a) (𝓝 (c * a + A)) := by
      have hx : Tendsto (fun x : ℝ => x) (𝓝[>] a) (𝓝 a) := by
        exact tendsto_nhdsWithin_of_tendsto_nhds
          (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 a) (𝓝 a))
      exact (tendsto_const_nhds.mul hx).add tendsto_const_nhds
    exact (tendsto_nhds_unique_of_eventuallyEq hdlim hlimlin hEv).symm
  have hd_formula : ∀ x ∈ I, d x = c * (x - a) := by
    intro x hx
    have hxA := hA hx
    calc
      d x = c * x + A := hxA
      _ = c * (x - a) := by nlinarith [hAeq]
  let q : ℝ → ℝ := fun x => c / 2 * (x - a) ^ 2
  have hqdiff : DifferentiableOn ℝ q I := by fun_prop
  have hderiv_eq : Set.EqOn (deriv f) (deriv q) I := by
    intro x hx
    rw [hfd x hx]
    have hq : deriv q x = c * (x - a) := by
      have h : HasDerivAt q (c * (x - a)) x := by
        dsimp [q]
        convert (((hasDerivAt_id x).sub_const a).pow 2).const_mul (c / 2) using 1 <;>
          first | rfl | (simp; done) | (simp only [id]; ring) | (norm_num [id] <;> ring)
      simpa using h.deriv
    rw [hq, hd_formula x hx]
  obtain ⟨B, hB⟩ := hIopen.exists_eq_add_of_deriv_eq hIpre hfdiff hqdiff hderiv_eq
  have hBeq : B = fa := by
    have hEv : f =ᶠ[𝓝[>] a] fun x : ℝ => q x + B := by
      filter_upwards [Ioo_mem_nhdsGT hab] with x hx
      exact hB hx
    have hlimq : Tendsto (fun x : ℝ => q x + B) (𝓝[>] a) (𝓝 B) := by
      have hx : Tendsto (fun x : ℝ => x - a) (𝓝[>] a) (𝓝 0) := by
        have hxid : Tendsto (fun x : ℝ => x) (𝓝[>] a) (𝓝 a) := by
          exact tendsto_nhdsWithin_of_tendsto_nhds
            (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 a) (𝓝 a))
        have hc : Tendsto (fun _ : ℝ => a) (𝓝[>] a) (𝓝 a) := tendsto_const_nhds
        convert hxid.sub hc using 1
        ring_nf
      have hsq : Tendsto (fun x : ℝ => (x - a) ^ 2) (𝓝[>] a) (𝓝 (0 ^ 2 : ℝ)) :=
        hx.pow 2
      have hmul : Tendsto (fun x : ℝ => c / 2 * (x - a) ^ 2) (𝓝[>] a)
          (𝓝 (c / 2 * 0 ^ 2)) :=
        tendsto_const_nhds.mul hsq
      have hmain : Tendsto (fun x : ℝ => c / 2 * (x - a) ^ 2 + B) (𝓝[>] a)
          (𝓝 B) := by
        convert hmul.add tendsto_const_nhds using 1
        ring_nf
      simpa [q] using hmain
    exact (tendsto_nhds_unique_of_eventuallyEq hflim hlimq hEv).symm
  intro x hx
  have hxB := hB hx
  dsimp [q] at hxB
  calc
    f x = c / 2 * (x - a) ^ 2 + B := hxB
    _ = fa + c / 2 * (x - a) ^ 2 := by rw [hBeq]; ring

private lemma putnam_2023_b4_quadratic_on_Ioi_of_deriv_eq_const
    {a c fa : ℝ} {f d : ℝ → ℝ}
    (hfdiff : DifferentiableOn ℝ f (Set.Ioi a))
    (hddiff : DifferentiableOn ℝ d (Set.Ioi a))
    (hfd : ∀ x ∈ Set.Ioi a, deriv f x = d x)
    (hdd : ∀ x ∈ Set.Ioi a, deriv d x = c)
    (hdlim : Tendsto d (𝓝[>] a) (𝓝 0))
    (hflim : Tendsto f (𝓝[>] a) (𝓝 fa)) :
    ∀ x ∈ Set.Ioi a, f x = fa + c / 2 * (x - a) ^ 2 := by
  classical
  let I := Set.Ioi a
  have hIopen : IsOpen I := isOpen_Ioi
  have hIpre : IsPreconnected I := isPreconnected_Ioi
  have hlin_diff : DifferentiableOn ℝ (fun x : ℝ => c * x) I := by fun_prop
  obtain ⟨A, hA⟩ := hIopen.exists_eq_add_of_deriv_eq hIpre hddiff hlin_diff (by
    intro x hx
    have hcx : deriv (fun x : ℝ => c * x) x = c := by
      simpa using (hasDerivAt_id x).const_mul c |>.deriv
    rw [hdd x hx, hcx])
  have hAeq : c * a + A = 0 := by
    have hEv : d =ᶠ[𝓝[>] a] fun x : ℝ => c * x + A := by
      filter_upwards [eventually_mem_nhdsWithin] with x hx
      exact hA hx
    have hlimlin : Tendsto (fun x : ℝ => c * x + A) (𝓝[>] a) (𝓝 (c * a + A)) := by
      have hx : Tendsto (fun x : ℝ => x) (𝓝[>] a) (𝓝 a) := by
        exact tendsto_nhdsWithin_of_tendsto_nhds
          (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 a) (𝓝 a))
      exact (tendsto_const_nhds.mul hx).add tendsto_const_nhds
    exact (tendsto_nhds_unique_of_eventuallyEq hdlim hlimlin hEv).symm
  have hd_formula : ∀ x ∈ I, d x = c * (x - a) := by
    intro x hx
    have hxA := hA hx
    calc
      d x = c * x + A := hxA
      _ = c * (x - a) := by nlinarith [hAeq]
  let q : ℝ → ℝ := fun x => c / 2 * (x - a) ^ 2
  have hqdiff : DifferentiableOn ℝ q I := by fun_prop
  have hderiv_eq : Set.EqOn (deriv f) (deriv q) I := by
    intro x hx
    rw [hfd x hx]
    have hq : deriv q x = c * (x - a) := by
      have h : HasDerivAt q (c * (x - a)) x := by
        dsimp [q]
        convert (((hasDerivAt_id x).sub_const a).pow 2).const_mul (c / 2) using 1 <;>
          first | rfl | (simp; done) | (simp only [id]; ring) | (norm_num [id] <;> ring)
      simpa using h.deriv
    rw [hq, hd_formula x hx]
  obtain ⟨B, hB⟩ := hIopen.exists_eq_add_of_deriv_eq hIpre hfdiff hqdiff hderiv_eq
  have hBeq : B = fa := by
    have hEv : f =ᶠ[𝓝[>] a] fun x : ℝ => q x + B := by
      filter_upwards [eventually_mem_nhdsWithin] with x hx
      exact hB hx
    have hlimq : Tendsto (fun x : ℝ => q x + B) (𝓝[>] a) (𝓝 B) := by
      have hx : Tendsto (fun x : ℝ => x - a) (𝓝[>] a) (𝓝 0) := by
        have hxid : Tendsto (fun x : ℝ => x) (𝓝[>] a) (𝓝 a) := by
          exact tendsto_nhdsWithin_of_tendsto_nhds
            (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 a) (𝓝 a))
        have hc : Tendsto (fun _ : ℝ => a) (𝓝[>] a) (𝓝 a) := tendsto_const_nhds
        convert hxid.sub hc using 1
        ring_nf
      have hsq : Tendsto (fun x : ℝ => (x - a) ^ 2) (𝓝[>] a) (𝓝 (0 ^ 2 : ℝ)) :=
        hx.pow 2
      have hmul : Tendsto (fun x : ℝ => c / 2 * (x - a) ^ 2) (𝓝[>] a)
          (𝓝 (c / 2 * 0 ^ 2)) :=
        tendsto_const_nhds.mul hsq
      have hmain : Tendsto (fun x : ℝ => c / 2 * (x - a) ^ 2 + B) (𝓝[>] a)
          (𝓝 B) := by
        convert hmul.add tendsto_const_nhds using 1
        ring_nf
      simpa [q] using hmain
    exact (tendsto_nhds_unique_of_eventuallyEq hflim hlimq hEv).symm
  intro x hx
  have hxB := hB hx
  dsimp [q] at hxB
  calc
    f x = c / 2 * (x - a) ^ 2 + B := hxB
    _ = fa + c / 2 * (x - a) ^ 2 := by rw [hBeq]; ring

private lemma putnam_2023_b4_segment_formula {n : ℕ} {ts : ℕ → ℝ} {f : ℝ → ℝ}
    {tne : ℕ → (ℕ → ℝ) → Set ℝ}
    (htne : ∀ n ts, tne n ts = {t | t > ts 0 ∧ ∀ i : Fin n, t ≠ ts (i.1 + 1)})
    (hspace : ∀ k : Fin n, ts (k.1 + 1) ≥ ts k.1 + 1)
    (hcont : ContinuousOn f (Set.Ici (ts 0)))
    (hcd1 : ContDiffOn ℝ 1 f (tne n ts))
    (hddiff : DifferentiableOn ℝ (derivWithin f (tne n ts)) (tne n ts))
    (hlim : ∀ k : Fin (n + 1), Tendsto (derivWithin f (tne n ts)) (𝓝[>] (ts k.1)) (𝓝 0))
    (hseg : ∀ k : Fin n, ∀ t ∈ Set.Ioo (ts k.1) (ts (k.1 + 1)),
      iteratedDerivWithin 2 f (tne n ts) t = k.1 + 1)
    (k : Fin n) :
    ∀ x ∈ Set.Ioo (ts k.1) (ts (k.1 + 1)),
      f x = f (ts k.1) + ((k.1 + 1 : ℝ) / 2) * (x - ts k.1) ^ 2 := by
  let S := tne n ts
  let I := Set.Ioo (ts k.1) (ts (k.1 + 1))
  have hab : ts k.1 < ts (k.1 + 1) := by
    have hs := hspace k
    linarith
  have hsub : I ⊆ S := putnam_2023_b4_segment_subset_tne htne hspace k
  have hSn {x : ℝ} (hx : x ∈ I) : S ∈ 𝓝 x :=
    mem_of_superset (isOpen_Ioo.mem_nhds hx) hsub
  refine putnam_2023_b4_quadratic_on_Ioo_of_deriv_eq_const
    (c := (k.1 + 1 : ℝ)) (fa := f (ts k.1)) (f := f) (d := derivWithin f S) hab
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact (hcd1.differentiableOn (by norm_num)).mono hsub
  · exact hddiff.mono hsub
  · intro x hx
    exact (derivWithin_of_mem_nhds (hSn hx)).symm
  · intro x hx
    have h2 := hseg k x hx
    rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDerivWithin_succ,
      iteratedDerivWithin_one] at h2
    rw [derivWithin_of_mem_nhds (hSn hx)] at h2
    exact h2
  · exact hlim ⟨k.1, Nat.lt_trans k.2 (Nat.lt_succ_self n)⟩
  · have hk0 : ts 0 ≤ ts k.1 :=
      putnam_2023_b4_ts_le_of_le hspace (Nat.zero_le _) (Nat.le_of_lt k.2)
    have hmem : ts k.1 ∈ Set.Ici (ts 0) := hk0
    have hcw := hcont.continuousWithinAt hmem
    refine (hcw.mono ?_).tendsto
    intro y hy
    have hygt : ts k.1 < y := hy
    exact le_of_lt (lt_of_le_of_lt hk0 hygt)

private lemma putnam_2023_b4_ray_formula {n : ℕ} {ts : ℕ → ℝ} {f : ℝ → ℝ}
    {tne : ℕ → (ℕ → ℝ) → Set ℝ}
    (htne : ∀ n ts, tne n ts = {t | t > ts 0 ∧ ∀ i : Fin n, t ≠ ts (i.1 + 1)})
    (hspace : ∀ k : Fin n, ts (k.1 + 1) ≥ ts k.1 + 1)
    (hcont : ContinuousOn f (Set.Ici (ts 0)))
    (hcd1 : ContDiffOn ℝ 1 f (tne n ts))
    (hddiff : DifferentiableOn ℝ (derivWithin f (tne n ts)) (tne n ts))
    (hlim : ∀ k : Fin (n + 1), Tendsto (derivWithin f (tne n ts)) (𝓝[>] (ts k.1)) (𝓝 0))
    (hray : ∀ t > ts n, iteratedDerivWithin 2 f (tne n ts) t = n + 1) :
    ∀ x ∈ Set.Ioi (ts n),
      f x = f (ts n) + ((n + 1 : ℝ) / 2) * (x - ts n) ^ 2 := by
  let S := tne n ts
  let I := Set.Ioi (ts n)
  have hsub : I ⊆ S := putnam_2023_b4_ray_subset_tne htne hspace
  have hSn {x : ℝ} (hx : x ∈ I) : S ∈ 𝓝 x :=
    mem_of_superset (Ioi_mem_nhds hx) hsub
  refine putnam_2023_b4_quadratic_on_Ioi_of_deriv_eq_const
    (c := (n + 1 : ℝ)) (fa := f (ts n)) (f := f) (d := derivWithin f S)
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact (hcd1.differentiableOn (by norm_num)).mono hsub
  · exact hddiff.mono hsub
  · intro x hx
    exact (derivWithin_of_mem_nhds (hSn hx)).symm
  · intro x hx
    have hxgt : ts n < x := hx
    have h2 := hray x hxgt
    rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDerivWithin_succ,
      iteratedDerivWithin_one] at h2
    rw [derivWithin_of_mem_nhds (hSn hx)] at h2
    exact h2
  · exact hlim ⟨n, Nat.lt_succ_self n⟩
  · have hn0 : ts 0 ≤ ts n :=
      putnam_2023_b4_ts_le_of_le hspace (Nat.zero_le _) le_rfl
    have hmem : ts n ∈ Set.Ici (ts 0) := hn0
    have hcw := hcont.continuousWithinAt hmem
    refine (hcw.mono ?_).tendsto
    intro y hy
    have hygt : ts n < y := hy
    exact le_of_lt (lt_of_le_of_lt hn0 hygt)

private lemma putnam_2023_b4_eq_endpoint_of_Ioo {a b : ℝ} (hab : a < b)
    {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ Set.Ioo a b, f x = g x)
    (hflim : Tendsto f (𝓝[<] b) (𝓝 (f b)))
    (hglim : Tendsto g (𝓝[<] b) (𝓝 (g b))) :
    f b = g b := by
  have hEv : f =ᶠ[𝓝[<] b] g := by
    filter_upwards [Ioo_mem_nhdsLT hab] with x hx
    exact hfg x hx
  exact tendsto_nhds_unique_of_eventuallyEq hflim hglim hEv

private lemma putnam_2023_b4_segment_endpoint_formula {n : ℕ} {ts : ℕ → ℝ}
    {f : ℝ → ℝ} {tne : ℕ → (ℕ → ℝ) → Set ℝ}
    (htne : ∀ n ts, tne n ts = {t | t > ts 0 ∧ ∀ i : Fin n, t ≠ ts (i.1 + 1)})
    (hspace : ∀ k : Fin n, ts (k.1 + 1) ≥ ts k.1 + 1)
    (hcont : ContinuousOn f (Set.Ici (ts 0)))
    (hcd1 : ContDiffOn ℝ 1 f (tne n ts))
    (hddiff : DifferentiableOn ℝ (derivWithin f (tne n ts)) (tne n ts))
    (hlim : ∀ k : Fin (n + 1), Tendsto (derivWithin f (tne n ts)) (𝓝[>] (ts k.1)) (𝓝 0))
    (hseg : ∀ k : Fin n, ∀ t ∈ Set.Ioo (ts k.1) (ts (k.1 + 1)),
      iteratedDerivWithin 2 f (tne n ts) t = k.1 + 1)
    (k : Fin n) :
    f (ts (k.1 + 1)) =
      f (ts k.1) + ((k.1 + 1 : ℝ) / 2) * (ts (k.1 + 1) - ts k.1) ^ 2 := by
  let a := ts k.1
  let b := ts (k.1 + 1)
  let g : ℝ → ℝ := fun x =>
    f (ts k.1) + ((k.1 + 1 : ℝ) / 2) * (x - ts k.1) ^ 2
  have hab : a < b := by
    dsimp [a, b]
    have hs := hspace k
    linarith
  have hform := putnam_2023_b4_segment_formula htne hspace hcont hcd1 hddiff hlim hseg k
  have hfg : ∀ x ∈ Set.Ioo a b, f x = g x := by
    intro x hx
    dsimp [a, b, g] at hx ⊢
    exact hform x hx
  have hb0 : ts 0 ≤ b := by
    dsimp [b]
    exact putnam_2023_b4_ts_le_of_le hspace (Nat.zero_le _) (Nat.succ_le_of_lt k.2)
  have hflim : Tendsto f (𝓝[<] b) (𝓝 (f b)) := by
    have hmem : b ∈ Set.Ici (ts 0) := hb0
    have hcw := hcont.continuousWithinAt hmem
    refine hcw.tendsto.mono_left ?_
    rw [nhdsWithin_le_iff]
    refine mem_of_superset (Ioo_mem_nhdsLT hab) ?_
    intro y hy
    have ha0 : ts 0 ≤ a := by
      dsimp [a]
      exact putnam_2023_b4_ts_le_of_le hspace (Nat.zero_le _) (Nat.le_of_lt k.2)
    exact le_trans ha0 (le_of_lt hy.1)
  have hglim : Tendsto g (𝓝[<] b) (𝓝 (g b)) := by
    have hg : Continuous g := by
      dsimp [g]
      fun_prop
    exact tendsto_nhdsWithin_of_tendsto_nhds hg.continuousAt
  have hend := putnam_2023_b4_eq_endpoint_of_Ioo hab hfg hflim hglim
  simpa [a, b, g] using hend

private lemma putnam_2023_b4_breakpoint_value {n : ℕ} {ts : ℕ → ℝ}
    {f : ℝ → ℝ} {tne : ℕ → (ℕ → ℝ) → Set ℝ}
    (htne : ∀ n ts, tne n ts = {t | t > ts 0 ∧ ∀ i : Fin n, t ≠ ts (i.1 + 1)})
    (hspace : ∀ k : Fin n, ts (k.1 + 1) ≥ ts k.1 + 1)
    (hcont : ContinuousOn f (Set.Ici (ts 0)))
    (hcd1 : ContDiffOn ℝ 1 f (tne n ts))
    (hddiff : DifferentiableOn ℝ (derivWithin f (tne n ts)) (tne n ts))
    (hlim : ∀ k : Fin (n + 1), Tendsto (derivWithin f (tne n ts)) (𝓝[>] (ts k.1)) (𝓝 0))
    (hseg : ∀ k : Fin n, ∀ t ∈ Set.Ioo (ts k.1) (ts (k.1 + 1)),
      iteratedDerivWithin 2 f (tne n ts) t = k.1 + 1) :
    ∀ m ≤ n,
      f (ts m) = f (ts 0) +
        ∑ i ∈ Finset.range m, ((i + 1 : ℝ) / 2) * (ts (i + 1) - ts i) ^ 2 := by
  intro m hm
  induction m with
  | zero =>
      simp
  | succ m ih =>
      have hmle : m ≤ n := Nat.le_of_succ_le hm
      have hmlt : m < n := Nat.lt_of_succ_le hm
      have hprev := ih hmle
      have hend := putnam_2023_b4_segment_endpoint_formula htne hspace hcont hcd1 hddiff
        hlim hseg ⟨m, hmlt⟩
      rw [hend, hprev, Finset.sum_range_succ]
      ring

private lemma putnam_2023_b4_value_formula_lt {n r : ℕ} {T x : ℝ}
    {ts : ℕ → ℝ} {f : ℝ → ℝ}
    (hspace : ∀ k : Fin n, ts (k.1 + 1) ≥ ts k.1 + 1)
    (hf0 : f (ts 0) = 0.5)
    (hrn : r ≤ n)
    (hx : x = ts 0 + T)
    (hy : 0 ≤ x - ts r)
    (hval :
      f x = f (ts 0) +
        ∑ i ∈ Finset.range r, ((i + 1 : ℝ) / 2) * (ts (i + 1) - ts i) ^ 2 +
          ((r + 1 : ℝ) / 2) * (x - ts r) ^ 2)
    (hTlt : T < 29) :
    f x < 2023 := by
  let e : ℕ → ℝ := fun i => ts (i + 1) - ts i - 1
  have he : ∀ i < r, 0 ≤ e i := by
    intro i hir
    have hin : i < n := lt_of_lt_of_le hir hrn
    have hs := hspace ⟨i, hin⟩
    dsimp [e]
    linarith
  have hsumgap :
      (∑ i ∈ Finset.range r, (ts (i + 1) - ts i)) = ts r - ts 0 := by
    simpa using (Finset.sum_range_sub (fun i => ts i) r)
  have hsum_e :
      (∑ i ∈ Finset.range r, e i) = ts r - ts 0 - r := by
    dsimp [e]
    calc
      (∑ i ∈ Finset.range r, (ts (i + 1) - ts i - 1)) =
          (∑ i ∈ Finset.range r, (ts (i + 1) - ts i)) -
            ∑ _i ∈ Finset.range r, (1 : ℝ) := by
        simp [Finset.sum_sub_distrib]
      _ = ts r - ts 0 - r := by
        rw [hsumgap]
        simp
  have hE : (∑ i ∈ Finset.range r, e i) + (x - ts r) = T - r := by
    rw [hsum_e]
    nlinarith
  have hrT : (r : ℝ) ≤ T := by
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range r, e i :=
      Finset.sum_nonneg (fun i hi => he i (by simpa using hi))
    nlinarith
  have hsum_value :
      (∑ i ∈ Finset.range r, ((i + 1 : ℝ) / 2) * (ts (i + 1) - ts i) ^ 2) =
        ∑ i ∈ Finset.range r, ((i + 1 : ℝ) / 2) * (1 + e i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [e]
    ring
  have hopt := putnam_2023_b4_weighted_current_lt (T := T) (r := r) (e := e)
    (y := x - ts r) he hy hE hrT hTlt
  rw [hsum_value] at hval
  nlinarith [hval, hf0, hopt]

/--
For a nonnegative integer $n$ and a strictly increasing sequence of real numbers $t_0,t_1,\dots,t_n$, let $f(t)$ be the corresponding real-valued function defined for $t \geq t_0$ by the following properties:
\begin{enumerate}
\item[(a)] $f(t)$ is continuous for $t \geq t_0$, and is twice differentiable for all $t>t_0$ other than $t_1,\dots,t_n$;
\item[(b)] $f(t_0)=1/2$;
\item[(c)] $\lim_{t \to t_k^+} f'(t)=0$ for $0 \leq k \leq n$;
\item[(d)] For $0 \leq k \leq n-1$, we have $f''(t)=k+1$ when $t_k< t< t_{k+1}$, and $f''(t)=n+1$ when $t>t_n$.
\end{enumerate}
Considering all choices of $n$ and $t_0,t_1,\dots,t_n$ such that $t_k \geq t_{k-1}+1$ for $1 \leq k \leq n$, what is the least possible value of $T$ for which $f(t_0+T)=2023$?
-/
theorem putnam_2023_b4
    (tne : ℕ → (ℕ → ℝ) → Set ℝ)
    (htne : ∀ n ts, tne n ts = {t | t > ts 0 ∧ ∀ i : Fin n, t ≠ ts (i.1 + 1)}) :
    IsLeast
    {(T : ℝ) | 0 ≤ T ∧ ∃ (n : ℕ) (ts : ℕ → ℝ) (f : ℝ → ℝ),
      (∀ k : Fin n, ts (k.1 + 1) ≥ ts k.1 + 1) ∧
      ContinuousOn f (Set.Ici (ts 0)) ∧
      ContDiffOn ℝ 1 f (tne n ts) ∧
      DifferentiableOn ℝ (derivWithin f (tne n ts)) (tne n ts) ∧
      f (ts 0) = 0.5 ∧
      (∀ k : Fin (n + 1),
        Tendsto (derivWithin f (tne n ts)) (𝓝[>] (ts k.1)) (𝓝 0)) ∧
      (∀ k : Fin n,
        ∀ t ∈ Set.Ioo (ts k.1) (ts (k.1 + 1)),
          iteratedDerivWithin 2 f (tne n ts) t = k.1 + 1) ∧
      (∀ t > ts n,
        iteratedDerivWithin 2 f (tne n ts) t = n + 1) ∧
      f (ts 0 + T) = 2023}
    putnam_2023_b4_solution :=
by
  rw [putnam_2023_b4_solution]
  constructor
  · refine ⟨by norm_num, ?_⟩
    refine ⟨9, (fun j : ℕ => (j : ℝ)), putnam_2023_b4_witness_f, ?_⟩
    refine ⟨putnam_2023_b4_witness_space, ?_⟩
    refine ⟨putnam_2023_b4_witness_continuous.continuousOn, ?_⟩
    refine ⟨putnam_2023_b4_witness_contDiffOn htne, ?_⟩
    refine ⟨putnam_2023_b4_witness_deriv_differentiableOn htne, ?_⟩
    refine ⟨?_, ?_⟩
    · norm_num [putnam_2023_b4_witness_f, putnam_2023_b4_clip]
    refine ⟨putnam_2023_b4_witness_deriv_tendsto htne, ?_⟩
    refine ⟨?_, ?_⟩
    · intro k t ht
      exact putnam_2023_b4_witness_second_segment htne k t
        (by simpa [Nat.cast_add] using ht)
    refine ⟨?_, ?_⟩
    · intro t ht
      have h := putnam_2023_b4_witness_second_ray htne t ht
      norm_num
      exact h
    · have h29 := putnam_2023_b4_witness_ray_formula (29 : ℝ) (by norm_num)
      norm_num at h29 ⊢
      exact h29
  · intro T hTmem
    by_contra hnot
    have hTlt : T < 29 := by linarith
    rcases hTmem with
      ⟨hTnonneg, n, ts, f, hspace, hcont, hcd1, hddiff, hf0, hlim, hseg, hray, hfinal⟩
    let x : ℝ := ts 0 + T
    have hx0 : ts 0 ≤ x := by dsimp [x]; linarith
    have hxfinal : f x = 2023 := by simpa [x] using hfinal
    rcases putnam_2023_b4_locate_time (n := n) (ts := ts) (x := x) hx0 with
      ⟨r, hrn, hxr⟩ | hrest
    · have hbv := putnam_2023_b4_breakpoint_value htne hspace hcont hcd1 hddiff
        hlim hseg r hrn
      have hy : 0 ≤ x - ts r := by rw [hxr]; simp
      have hval :
          f x = f (ts 0) +
            ∑ i ∈ Finset.range r, ((i + 1 : ℝ) / 2) * (ts (i + 1) - ts i) ^ 2 +
              ((r + 1 : ℝ) / 2) * (x - ts r) ^ 2 := by
        rw [hxr, hbv]
        ring
      have hlt := putnam_2023_b4_value_formula_lt hspace hf0 hrn (by rfl) hy hval hTlt
      nlinarith
    · rcases hrest with ⟨k, hxk⟩ | hxray
      · have hrn : k.1 ≤ n := Nat.le_of_lt k.2
        have hbv := putnam_2023_b4_breakpoint_value htne hspace hcont hcd1 hddiff
          hlim hseg k.1 hrn
        have hform := putnam_2023_b4_segment_formula htne hspace hcont hcd1 hddiff
          hlim hseg k x hxk
        have hxklt : ts k.1 < x := hxk.1
        have hy : 0 ≤ x - ts k.1 := by linarith
        have hval :
            f x = f (ts 0) +
              ∑ i ∈ Finset.range k.1, ((i + 1 : ℝ) / 2) * (ts (i + 1) - ts i) ^ 2 +
                ((k.1 + 1 : ℝ) / 2) * (x - ts k.1) ^ 2 := by
          rw [hform, hbv]
        have hlt := putnam_2023_b4_value_formula_lt hspace hf0 hrn (by rfl) hy hval hTlt
        nlinarith
      · have hbv := putnam_2023_b4_breakpoint_value htne hspace hcont hcd1 hddiff
          hlim hseg n le_rfl
        have hform := putnam_2023_b4_ray_formula htne hspace hcont hcd1 hddiff
          hlim hray x hxray
        have hxraylt : ts n < x := hxray
        have hy : 0 ≤ x - ts n := by linarith
        have hval :
            f x = f (ts 0) +
              ∑ i ∈ Finset.range n, ((i + 1 : ℝ) / 2) * (ts (i + 1) - ts i) ^ 2 +
                ((n + 1 : ℝ) / 2) * (x - ts n) ^ 2 := by
          rw [hform, hbv]
        have hlt := putnam_2023_b4_value_formula_lt hspace hf0 le_rfl (by rfl) hy hval hTlt
        nlinarith
