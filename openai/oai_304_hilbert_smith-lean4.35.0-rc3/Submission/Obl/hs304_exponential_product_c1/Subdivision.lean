import Submission.Obl.hs304_exponential_product_c1.Radial

namespace Submission.Obl.hs304_exponential_product_c1

namespace RadialData

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G]
variable {q : QuadraticChart E G} (d : RadialData q)

noncomputable def subdivisionIncrement (x h : E) (n : ℕ) : E :=
  q.mul ((n : ℝ)⁻¹ • (x + h)) (-((n : ℝ)⁻¹ • x))

noncomputable def subdivisionFactors (x h : E) (n : ℕ) : List E :=
  (List.range n).map (fun j : ℕ =>
    d.adjoint (d.exp (((j : ℝ) / n) • x)) (subdivisionIncrement (q := q) x h n))

noncomputable def subdivisionAverage (x : E) (n : ℕ) : E →L[ℝ] E :=
  (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, d.adjoint (d.exp (((j : ℝ) / n) • x))

lemma subdivisionAverage_apply (x h : E) (n : ℕ) :
    d.subdivisionAverage x n h =
      ((List.range n).map (fun j : ℕ =>
        d.adjoint (d.exp (((j : ℝ) / n) • x)) ((n : ℝ)⁻¹ • h))).sum := by
  simp only [subdivisionAverage, smul_apply,
    sum_apply, Finset.smul_sum, map_smul, list_sum_map_range]

lemma subdivisionAverage_near_id (x : E) {n : ℕ} (hn : 0 < n)
    (hA : ∀ j < n,
      ‖d.adjoint (d.exp (((j : ℝ) / n) • x)) - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) :
    ‖d.subdivisionAverage x n - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hid : (n : ℝ)⁻¹ • ∑ _j ∈ Finset.range n, (ContinuousLinearMap.id ℝ E) =
      ContinuousLinearMap.id ℝ E := by
    simp only [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ hnR.ne', one_smul]
  calc
    ‖d.subdivisionAverage x n - ContinuousLinearMap.id ℝ E‖ =
        ‖(n : ℝ)⁻¹ • ∑ j ∈ Finset.range n,
          (d.adjoint (d.exp (((j : ℝ) / n) • x)) - ContinuousLinearMap.id ℝ E)‖ := by
      rw [Finset.sum_sub_distrib, smul_sub, hid]
      rfl
    _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (1 / 2)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnR)]
      gcongr
      exact (norm_sum_le _ _).trans (by
        calc
          ∑ j ∈ Finset.range n,
              ‖d.adjoint (d.exp (((j : ℝ) / n) • x)) - ContinuousLinearMap.id ℝ E‖ ≤
              ∑ _j ∈ Finset.range n, (1 / 2 : ℝ) :=
            Finset.sum_le_sum (fun j hj => hA j (Finset.mem_range.mp hj))
          _ = (n : ℝ) * (1 / 2) := by simp)
    _ = 1 / 2 := by field_simp

lemma subdivisionIncrement_estimates {s : ℝ} (hs : 0 < s)
    (hsr : 8 * s ≤ q.radius) (hBs : q.bound * s ≤ 1 / 8)
    {x h : E} (hx : ‖x‖ < s) (hh : ‖h‖ < s) {n : ℕ} (hn : 0 < n) :
    ‖subdivisionIncrement (q := q) x h n‖ ≤ 2 * (n : ℝ)⁻¹ * ‖h‖ ∧
      ‖subdivisionIncrement (q := q) x h n - (n : ℝ)⁻¹ • h‖ ≤
        2 * q.bound * ‖x‖ * ‖h‖ * ((n : ℝ)⁻¹) ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have hi : (n : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hnR).mpr hn1
  have hi0 : 0 ≤ (n : ℝ)⁻¹ := (inv_pos.mpr hnR).le
  have hnorm (v : E) : ‖(n : ℝ)⁻¹ • v‖ = (n : ℝ)⁻¹ * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hi0]
  have hx' : ‖(n : ℝ)⁻¹ • x‖ < 2 * s := by
    rw [hnorm]
    have := mul_le_mul_of_nonneg_right hi (norm_nonneg x)
    linarith
  have hxh' : ‖(n : ℝ)⁻¹ • (x + h)‖ < 2 * s := by
    rw [hnorm]
    have := mul_le_mul_of_nonneg_right hi (norm_nonneg (x + h))
    have := norm_add_le x h
    linarith
  have he := q.right_difference_estimates (s := 2 * s) (by positivity)
    (by linarith) (by nlinarith) hx' hxh'
  have hdiff : (n : ℝ)⁻¹ • (x + h) - (n : ℝ)⁻¹ • x = (n : ℝ)⁻¹ • h := by
    rw [smul_add, add_sub_cancel_left]
  simp only [hdiff, hnorm] at he
  refine ⟨?_, ?_⟩
  · simpa only [subdivisionIncrement, mul_assoc] using he.1
  · simpa only [subdivisionIncrement] using
      he.2.trans_eq (by ring)

lemma normSum_subdivisionFactors_le (x h : E) (n : ℕ) (M : ℝ)
    (hM : ∀ j < n, ‖d.adjoint (d.exp (((j : ℝ) / n) • x))‖ ≤ M) :
    normSum (d.subdivisionFactors x h n) ≤
      (n : ℝ) * M * ‖subdivisionIncrement (q := q) x h n‖ := by
  unfold subdivisionFactors
  have hb := normSum_map_le (List.range n)
    (fun j => d.adjoint (d.exp (((j : ℝ) / n) • x))
      (subdivisionIncrement (q := q) x h n))
    (M * ‖subdivisionIncrement (q := q) x h n‖) (by
      intro j hj
      exact ((d.adjoint _).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hM j (List.mem_range.mp hj)) (norm_nonneg _)))
  simpa only [List.length_range, mul_assoc] using hb

/-- The finite product of conjugated increments is the original displacement. -/
lemma coordinateProd_subdivision (x h : E) {n : ℕ} (hn : 0 < n)
    (hx : ‖x‖ < q.radius) (hxh : ‖x + h‖ < q.radius)
    (hxn : ‖(n : ℝ)⁻¹ • x‖ < q.radius)
    (hxhn : ‖(n : ℝ)⁻¹ • (x + h)‖ < q.radius)
    (hz : ‖subdivisionIncrement (q := q) x h n‖ < q.radius)
    (hsize : 2 * normSum (d.subdivisionFactors x h n) < q.radius)
    (hsmall : q.bound * normSum (d.subdivisionFactors x h n) ≤ 1) :
    coordinateProd q.mul (d.subdivisionFactors x h n) = q.mul (x + h) (-x) := by
  let a := d.exp ((n : ℝ)⁻¹ • x)
  let z := subdivisionIncrement (q := q) x h n
  have hze := q.apply_mul hxhn (show ‖-((n : ℝ)⁻¹ • x)‖ < q.radius by
    simpa only [norm_neg] using hxn)
  change q.e z = q.e ((n : ℝ)⁻¹ • (x + h)) * q.e (-((n : ℝ)⁻¹ • x)) at hze
  rw [q.neg_apply _ hxn, d.chart _ hxhn, d.chart _ hxn, d.chart _ hz] at hze
  have hza : d.exp z * a = d.exp ((n : ℝ)⁻¹ • (x + h)) := by
    rw [hze]
    dsimp [a]
    group
  have hfactor (j : ℕ) (hj : j ∈ List.range n) :
      ‖d.adjoint (d.exp (((j : ℝ) / n) • x)) z‖ < q.radius := by
    have hm : d.adjoint (d.exp (((j : ℝ) / n) • x)) z ∈
        d.subdivisionFactors x h n := List.mem_map.mpr ⟨j, hj, rfl⟩
    have hnorm := norm_le_normSum_of_mem hm
    have hS := normSum_nonneg (d.subdivisionFactors x h n)
    linarith
  have hlist : ((d.subdivisionFactors x h n).map q.e) =
      ((List.range n).map (fun j => a ^ j * d.exp z * (a ^ j)⁻¹)) := by
    simp only [subdivisionFactors, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro j hj
    rw [d.chart _ (hfactor j hj), d.conjugate]
    rw [← d.exp_div_pow_index x j n]
  have heq : q.e (coordinateProd q.mul (d.subdivisionFactors x h n)) =
      d.exp (x + h) * (d.exp x)⁻¹ := by
    rw [q.apply_coordinateProd _ hsize hsmall, hlist,
      ← pow_mul_inv_eq_prod_conjugates a (d.exp z) n, hza]
    rw [d.exp_div_pow (x + h) hn.ne', d.exp_div_pow x hn.ne']
  apply q.e.injOn
    (q.source_ball _ ((q.coordinateProd_error _ hsize hsmall).2.trans_lt hsize))
    (q.mul_mem_source hxh (by simpa only [norm_neg] using hx))
  rw [heq, q.apply_mul hxh (by simpa only [norm_neg] using hx), q.neg_apply x hx,
    d.chart _ hxh, d.chart _ hx]

lemma subdivision_sum_error (x h : E) (n : ℕ) (M : ℝ)
    (hM : ∀ j < n, ‖d.adjoint (d.exp (((j : ℝ) / n) • x))‖ ≤ M) :
    ‖(d.subdivisionFactors x h n).sum - d.subdivisionAverage x n h‖ ≤
      (n : ℝ) * M * ‖subdivisionIncrement (q := q) x h n - (n : ℝ)⁻¹ • h‖ := by
  rw [d.subdivisionAverage_apply]
  have he := norm_sum_map_sub_le (List.range n)
    (fun j : ℕ => d.adjoint (d.exp (((j : ℝ) / n) • x))
      (subdivisionIncrement (q := q) x h n))
    (fun j : ℕ => d.adjoint (d.exp (((j : ℝ) / n) • x)) ((n : ℝ)⁻¹ • h))
    (M * ‖subdivisionIncrement (q := q) x h n - (n : ℝ)⁻¹ • h‖) (by
      intro j hj
      rw [← map_sub]
      exact ((d.adjoint _).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hM j (List.mem_range.mp hj)) (norm_nonneg _)))
  simpa only [subdivisionFactors, List.length_range, mul_assoc] using he

/-- Uniform first-variation estimate before passing to the subdivision limit. -/
lemma subdivision_uniform_estimate {s : ℝ} (hs : 0 < s)
    (hsr : 8 * s ≤ q.radius) (hBs : q.bound * s ≤ 1 / 8)
    (hA : ∀ v : E, ‖v‖ < s →
      ‖d.adjoint (d.exp v) - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2)
    {x h : E} (hx : ‖x‖ < s) (hh : ‖h‖ < s) {n : ℕ} (hn : 0 < n) :
    ‖q.mul (x + h) (-x) - d.subdivisionAverage x n h‖ ≤
        16 * q.bound * ‖h‖ ^ 2 + 4 * q.bound * ‖x‖ * ‖h‖ / (n : ℝ) ∧
      ‖d.subdivisionAverage x n - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have hi : (n : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hnR).mpr hn1
  have hi0 : 0 ≤ (n : ℝ)⁻¹ := (inv_pos.mpr hnR).le
  have hAj (j : ℕ) (hj : j < n) :
      ‖d.adjoint (d.exp (((j : ℝ) / n) • x)) - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 := by
    have hjR : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    have hj0 : (0 : ℝ) ≤ (j : ℝ) / n := by positivity
    have hj1 : (j : ℝ) / n ≤ 1 := (div_le_one hnR).mpr hjR
    apply hA
    calc
      ‖((j : ℝ) / n) • x‖ = ((j : ℝ) / n) * ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hj0]
      _ ≤ ‖x‖ := mul_le_of_le_one_left (norm_nonneg x) hj1
      _ < s := hx
  have hM (j : ℕ) (hj : j < n) : ‖d.adjoint (d.exp (((j : ℝ) / n) • x))‖ ≤ 2 := by
    have he := norm_add_le
      (d.adjoint (d.exp (((j : ℝ) / n) • x)) - ContinuousLinearMap.id ℝ E)
      (ContinuousLinearMap.id ℝ E)
    rw [sub_add_cancel] at he
    have hid : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith [hAj j hj]
  have hscale (v : E) : ‖(n : ℝ)⁻¹ • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hi0]
    exact mul_le_of_le_one_left (norm_nonneg v) hi
  have hxr : ‖x‖ < q.radius := by linarith
  have hxhr : ‖x + h‖ < q.radius := by have := norm_add_le x h; linarith
  have hxn := (hscale x).trans_lt hxr
  have hxhn := (hscale (x + h)).trans_lt hxhr
  obtain ⟨hzbound, hzerror⟩ := subdivisionIncrement_estimates (q := q) hs hsr hBs hx hh hn
  have hz : ‖subdivisionIncrement (q := q) x h n‖ < q.radius := by
    have himul := mul_le_mul_of_nonneg_right hi (norm_nonneg h)
    nlinarith
  have hS : normSum (d.subdivisionFactors x h n) ≤ 4 * ‖h‖ := by
    calc
      normSum (d.subdivisionFactors x h n) ≤
          (n : ℝ) * 2 * ‖subdivisionIncrement (q := q) x h n‖ :=
        d.normSum_subdivisionFactors_le x h n 2 hM
      _ ≤ (n : ℝ) * 2 * (2 * (n : ℝ)⁻¹ * ‖h‖) := by gcongr
      _ = 4 * ‖h‖ := by field_simp; ring
  have hsize : 2 * normSum (d.subdivisionFactors x h n) < q.radius := by linarith
  have hsmall : q.bound * normSum (d.subdivisionFactors x h n) ≤ 1 := by
    have hb := mul_le_mul_of_nonneg_left hS q.bound_nonneg
    have hb' := mul_le_mul_of_nonneg_left hh.le q.bound_nonneg
    nlinarith
  have hprod := d.coordinateProd_subdivision x h hn hxr hxhr hxn hxhn hz hsize hsmall
  have hp_error := (q.coordinateProd_error (d.subdivisionFactors x h n) hsize hsmall).1
  have hsum_error :
      ‖(d.subdivisionFactors x h n).sum - d.subdivisionAverage x n h‖ ≤
        4 * q.bound * ‖x‖ * ‖h‖ / (n : ℝ) := by
    calc
      ‖(d.subdivisionFactors x h n).sum - d.subdivisionAverage x n h‖ ≤
          (n : ℝ) * 2 * ‖subdivisionIncrement (q := q) x h n - (n : ℝ)⁻¹ • h‖ :=
        d.subdivision_sum_error x h n 2 hM
      _ ≤ (n : ℝ) * 2 * (2 * q.bound * ‖x‖ * ‖h‖ * ((n : ℝ)⁻¹) ^ 2) := by gcongr
      _ = 4 * q.bound * ‖x‖ * ‖h‖ / (n : ℝ) := by field_simp; ring
  refine ⟨?_, d.subdivisionAverage_near_id x hn hAj⟩
  rw [← hprod]
  calc
    ‖coordinateProd q.mul (d.subdivisionFactors x h n) - d.subdivisionAverage x n h‖ ≤
        ‖coordinateProd q.mul (d.subdivisionFactors x h n) -
          (d.subdivisionFactors x h n).sum‖ +
        ‖(d.subdivisionFactors x h n).sum - d.subdivisionAverage x n h‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le
        (coordinateProd q.mul (d.subdivisionFactors x h n) - (d.subdivisionFactors x h n).sum)
        ((d.subdivisionFactors x h n).sum - d.subdivisionAverage x n h)
    _ ≤ q.bound * (normSum (d.subdivisionFactors x h n)) ^ 2 +
        4 * q.bound * ‖x‖ * ‖h‖ / (n : ℝ) := add_le_add hp_error hsum_error
    _ ≤ q.bound * (4 * ‖h‖) ^ 2 + 4 * q.bound * ‖x‖ * ‖h‖ / (n : ℝ) := by
      have := normSum_nonneg (d.subdivisionFactors x h n)
      gcongr
      exact q.bound_nonneg
    _ = 16 * q.bound * ‖h‖ ^ 2 + 4 * q.bound * ‖x‖ * ‖h‖ / (n : ℝ) := by ring

end RadialData

end Submission.Obl.hs304_exponential_product_c1
