import Mathlib

open MeasureTheory
open scoped ENNReal
open scoped EuclideanGeometry

noncomputable abbrev putnam_2024_a5_solution : Set ℝ := {0}
--{0}

private noncomputable def putnam_2024_a5_endpoint (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ((WithLp.equiv _ _).symm ![9 * Real.cos (2 * Real.pi * s),
    9 * Real.sin (2 * Real.pi * s)])

private lemma putnam_2024_a5_endpoint_lineMap_coord (s t u : ℝ) :
    (WithLp.equiv _ _)
      (AffineMap.lineMap (putnam_2024_a5_endpoint s) (putnam_2024_a5_endpoint t) u :
        EuclideanSpace ℝ (Fin 2)) =
        ![(1 - u) * (9 * Real.cos (2 * Real.pi * s)) +
            u * (9 * Real.cos (2 * Real.pi * t)),
          (1 - u) * (9 * Real.sin (2 * Real.pi * s)) +
            u * (9 * Real.sin (2 * Real.pi * t))] := by
  ext i
  fin_cases i <;>
    simp [putnam_2024_a5_endpoint, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      sub_eq_add_neg, add_comm, add_assoc, add_mul]

private lemma putnam_2024_a5_endpoint_lineMap_dist_sq (s t u r : ℝ) :
    dist (AffineMap.lineMap (putnam_2024_a5_endpoint s) (putnam_2024_a5_endpoint t) u)
        (((WithLp.equiv _ _).symm ![r, 0]) : EuclideanSpace ℝ (Fin 2)) ^ 2 =
      (((1 - u) * (9 * Real.cos (2 * Real.pi * s)) +
          u * (9 * Real.cos (2 * Real.pi * t))) - r) ^ 2 +
        ((1 - u) * (9 * Real.sin (2 * Real.pi * s)) +
          u * (9 * Real.sin (2 * Real.pi * t))) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  rw [Fin.sum_univ_two]
  have hcoord := putnam_2024_a5_endpoint_lineMap_coord s t u
  have h0 := congr_fun hcoord 0
  have h1 := congr_fun hcoord 1
  simp at h0 h1
  rw [h0, h1]
  simp [Real.dist_eq, sq_abs]

private lemma putnam_2024_a5_endpoint_lineMap_normal_eq (s t u : ℝ) :
    (((1 - u) * (9 * Real.cos (2 * Real.pi * s)) +
          u * (9 * Real.cos (2 * Real.pi * t))) * Real.cos (Real.pi * (s + t)) +
        ((1 - u) * (9 * Real.sin (2 * Real.pi * s)) +
          u * (9 * Real.sin (2 * Real.pi * t))) * Real.sin (Real.pi * (s + t))) =
      9 * Real.cos (Real.pi * (s - t)) := by
  have hs :
      Real.cos (2 * Real.pi * s) * Real.cos (Real.pi * (s + t)) +
          Real.sin (2 * Real.pi * s) * Real.sin (Real.pi * (s + t)) =
        Real.cos (Real.pi * (s - t)) := by
    rw [← Real.cos_sub]
    congr 1
    ring
  have ht :
      Real.cos (2 * Real.pi * t) * Real.cos (Real.pi * (s + t)) +
          Real.sin (2 * Real.pi * t) * Real.sin (Real.pi * (s + t)) =
        Real.cos (Real.pi * (s - t)) := by
    rw [← Real.cos_sub]
    have hangle : 2 * Real.pi * t - Real.pi * (s + t) = -(Real.pi * (s - t)) := by
      ring
    rw [hangle, Real.cos_neg]
  calc
    (((1 - u) * (9 * Real.cos (2 * Real.pi * s)) +
          u * (9 * Real.cos (2 * Real.pi * t))) * Real.cos (Real.pi * (s + t)) +
        ((1 - u) * (9 * Real.sin (2 * Real.pi * s)) +
          u * (9 * Real.sin (2 * Real.pi * t))) * Real.sin (Real.pi * (s + t)))
        =
          (1 - u) * 9 *
              (Real.cos (2 * Real.pi * s) * Real.cos (Real.pi * (s + t)) +
                Real.sin (2 * Real.pi * s) * Real.sin (Real.pi * (s + t))) +
            u * 9 *
              (Real.cos (2 * Real.pi * t) * Real.cos (Real.pi * (s + t)) +
                Real.sin (2 * Real.pi * t) * Real.sin (Real.pi * (s + t))) := by
          ring
    _ = (1 - u) * 9 * Real.cos (Real.pi * (s - t)) +
          u * 9 * Real.cos (Real.pi * (s - t)) := by
          rw [hs, ht]
    _ = 9 * Real.cos (Real.pi * (s - t)) := by
          ring

private lemma putnam_2024_a5_endpoint_lineMap_tangent_eq (s t u : ℝ) :
    (((1 - u) * (9 * Real.cos (2 * Real.pi * s)) +
          u * (9 * Real.cos (2 * Real.pi * t))) * (-Real.sin (Real.pi * (s + t))) +
        ((1 - u) * (9 * Real.sin (2 * Real.pi * s)) +
          u * (9 * Real.sin (2 * Real.pi * t))) * Real.cos (Real.pi * (s + t))) =
      (1 - 2 * u) * (9 * Real.sin (Real.pi * (s - t))) := by
  have hs :
      Real.cos (2 * Real.pi * s) * (-Real.sin (Real.pi * (s + t))) +
          Real.sin (2 * Real.pi * s) * Real.cos (Real.pi * (s + t)) =
        Real.sin (Real.pi * (s - t)) := by
    calc
      Real.cos (2 * Real.pi * s) * (-Real.sin (Real.pi * (s + t))) +
          Real.sin (2 * Real.pi * s) * Real.cos (Real.pi * (s + t))
          =
        Real.sin (2 * Real.pi * s) * Real.cos (Real.pi * (s + t)) -
          Real.cos (2 * Real.pi * s) * Real.sin (Real.pi * (s + t)) := by
          ring
      _ = Real.sin (2 * Real.pi * s - Real.pi * (s + t)) := by
          rw [Real.sin_sub]
      _ = Real.sin (Real.pi * (s - t)) := by
          congr 1
          ring
  have ht :
      Real.cos (2 * Real.pi * t) * (-Real.sin (Real.pi * (s + t))) +
          Real.sin (2 * Real.pi * t) * Real.cos (Real.pi * (s + t)) =
        -Real.sin (Real.pi * (s - t)) := by
    calc
      Real.cos (2 * Real.pi * t) * (-Real.sin (Real.pi * (s + t))) +
          Real.sin (2 * Real.pi * t) * Real.cos (Real.pi * (s + t))
          =
        Real.sin (2 * Real.pi * t) * Real.cos (Real.pi * (s + t)) -
          Real.cos (2 * Real.pi * t) * Real.sin (Real.pi * (s + t)) := by
          ring
      _ = Real.sin (2 * Real.pi * t - Real.pi * (s + t)) := by
          rw [Real.sin_sub]
      _ = -Real.sin (Real.pi * (s - t)) := by
          have hangle : 2 * Real.pi * t - Real.pi * (s + t) = -(Real.pi * (s - t)) := by
            ring
          rw [hangle, Real.sin_neg]
  calc
    (((1 - u) * (9 * Real.cos (2 * Real.pi * s)) +
          u * (9 * Real.cos (2 * Real.pi * t))) * (-Real.sin (Real.pi * (s + t))) +
        ((1 - u) * (9 * Real.sin (2 * Real.pi * s)) +
          u * (9 * Real.sin (2 * Real.pi * t))) * Real.cos (Real.pi * (s + t)))
        =
          (1 - u) * 9 *
              (Real.cos (2 * Real.pi * s) * (-Real.sin (Real.pi * (s + t))) +
                Real.sin (2 * Real.pi * s) * Real.cos (Real.pi * (s + t))) +
            u * 9 *
              (Real.cos (2 * Real.pi * t) * (-Real.sin (Real.pi * (s + t))) +
                Real.sin (2 * Real.pi * t) * Real.cos (Real.pi * (s + t))) := by
          ring
    _ = (1 - u) * 9 * Real.sin (Real.pi * (s - t)) +
          u * 9 * (-Real.sin (Real.pi * (s - t))) := by
          rw [hs, ht]
    _ = (1 - 2 * u) * (9 * Real.sin (Real.pi * (s - t))) := by
          ring

private lemma putnam_2024_a5_rot_dist_sq
    (x y r c d : ℝ) (hcd : c ^ 2 + d ^ 2 = 1) :
    (x - r) ^ 2 + y ^ 2 =
      (x * c + y * d - r * c) ^ 2 + (x * (-d) + y * c + r * d) ^ 2 := by
  nlinarith

private lemma putnam_2024_a5_endpoint_lineMap_dist_sq_normal_tangent
    (s t u r : ℝ) :
    dist (AffineMap.lineMap (putnam_2024_a5_endpoint s) (putnam_2024_a5_endpoint t) u)
        (((WithLp.equiv _ _).symm ![r, 0]) : EuclideanSpace ℝ (Fin 2)) ^ 2 =
      (9 * Real.cos (Real.pi * (s - t)) - r * Real.cos (Real.pi * (s + t))) ^ 2 +
        ((1 - 2 * u) * (9 * Real.sin (Real.pi * (s - t))) +
          r * Real.sin (Real.pi * (s + t))) ^ 2 := by
  rw [putnam_2024_a5_endpoint_lineMap_dist_sq]
  set x :=
    (1 - u) * (9 * Real.cos (2 * Real.pi * s)) +
      u * (9 * Real.cos (2 * Real.pi * t))
  set y :=
    (1 - u) * (9 * Real.sin (2 * Real.pi * s)) +
      u * (9 * Real.sin (2 * Real.pi * t))
  have hrot := putnam_2024_a5_rot_dist_sq
    x y r (Real.cos (Real.pi * (s + t))) (Real.sin (Real.pi * (s + t)))
    (by
      rw [add_comm]
      exact Real.sin_sq_add_cos_sq (Real.pi * (s + t)))
  rw [hrot]
  have hn := putnam_2024_a5_endpoint_lineMap_normal_eq s t u
  have ht := putnam_2024_a5_endpoint_lineMap_tangent_eq s t u
  change
      (x * Real.cos (Real.pi * (s + t)) +
            y * Real.sin (Real.pi * (s + t)) -
          r * Real.cos (Real.pi * (s + t))) ^ 2 +
        (x * (-Real.sin (Real.pi * (s + t))) +
            y * Real.cos (Real.pi * (s + t)) +
          r * Real.sin (Real.pi * (s + t))) ^ 2 =
      (9 * Real.cos (Real.pi * (s - t)) - r * Real.cos (Real.pi * (s + t))) ^ 2 +
        ((1 - 2 * u) * (9 * Real.sin (Real.pi * (s - t))) +
          r * Real.sin (Real.pi * (s + t))) ^ 2
  rw [hn, ht]

private lemma putnam_2024_a5_exists_affine_sq_eq_iff
    {A B C : ℝ} (hB : B ≠ 0) :
    (∃ u : ℝ, A ^ 2 + ((1 - 2 * u) * B + C) ^ 2 = 1) ↔ A ^ 2 ≤ 1 := by
  constructor
  · rintro ⟨u, hu⟩
    nlinarith [sq_nonneg ((1 - 2 * u) * B + C)]
  · intro hA
    let u : ℝ := (1 - ((Real.sqrt (1 - A ^ 2) - C) / B)) / 2
    refine ⟨u, ?_⟩
    have hu :
        (1 - 2 * u) * B + C = Real.sqrt (1 - A ^ 2) := by
      dsimp [u]
      field_simp [hB]
      ring
    rw [hu, Real.sq_sqrt (sub_nonneg.mpr hA)]
    ring

private lemma putnam_2024_a5_endpoint_exists_lineMap_dist_one_iff
    {s t r : ℝ} (hsin : Real.sin (Real.pi * (s - t)) ≠ 0) :
    (∃ u : ℝ,
      dist (AffineMap.lineMap (putnam_2024_a5_endpoint s) (putnam_2024_a5_endpoint t) u)
          (((WithLp.equiv _ _).symm ![r, 0]) : EuclideanSpace ℝ (Fin 2)) = 1) ↔
      (9 * Real.cos (Real.pi * (s - t)) -
          r * Real.cos (Real.pi * (s + t))) ^ 2 ≤ 1 := by
  let A := 9 * Real.cos (Real.pi * (s - t)) -
    r * Real.cos (Real.pi * (s + t))
  let B := 9 * Real.sin (Real.pi * (s - t))
  let C := r * Real.sin (Real.pi * (s + t))
  have hB : B ≠ 0 := by
    intro hB0
    apply hsin
    have h9 : (9 : ℝ) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp hB0).elim (fun h => (h9 h).elim) id
  constructor
  · rintro ⟨u, hu⟩
    have hquad : ∃ u : ℝ, A ^ 2 + ((1 - 2 * u) * B + C) ^ 2 = 1 := by
      refine ⟨u, ?_⟩
      dsimp [A, B, C]
      rw [← putnam_2024_a5_endpoint_lineMap_dist_sq_normal_tangent, hu]
      norm_num
    simpa [A] using (putnam_2024_a5_exists_affine_sq_eq_iff hB).1 hquad
  · intro hA
    rcases (putnam_2024_a5_exists_affine_sq_eq_iff hB).2 (by simpa [A] using hA) with
      ⟨u, huquad⟩
    refine ⟨u, ?_⟩
    have hsq :
        dist (AffineMap.lineMap (putnam_2024_a5_endpoint s) (putnam_2024_a5_endpoint t) u)
          (((WithLp.equiv _ _).symm ![r, 0]) : EuclideanSpace ℝ (Fin 2)) ^ 2 = 1 := by
      rw [putnam_2024_a5_endpoint_lineMap_dist_sq_normal_tangent]
      simpa [A, B, C] using huquad
    have hsq' :
        dist (AffineMap.lineMap (putnam_2024_a5_endpoint s) (putnam_2024_a5_endpoint t) u)
          (((WithLp.equiv _ _).symm ![r, 0]) : EuclideanSpace ℝ (Fin 2)) ^ 2 =
            (1 : ℝ) ^ 2 := by
      simpa using hsq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with hdist | hdist
    · exact hdist
    · have hnonneg :
          0 ≤ dist
            (AffineMap.lineMap (putnam_2024_a5_endpoint s) (putnam_2024_a5_endpoint t) u)
            (((WithLp.equiv _ _).symm ![r, 0]) : EuclideanSpace ℝ (Fin 2)) := dist_nonneg
      linarith

private lemma putnam_2024_a5_minimizers_iInf_eq (f : ℝ → ℝ≥0∞) :
    {r | r ∈ Set.Icc (0 : ℝ) 8 ∧ f r = ⨅ x ∈ Set.Icc (0 : ℝ) 8, f x} =
      {r | r ∈ Set.Icc (0 : ℝ) 8 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 8, f r ≤ f x} := by
  ext r
  constructor
  · rintro ⟨hr, hrmin⟩
    refine ⟨hr, ?_⟩
    intro x hx
    rw [hrmin]
    exact iInf₂_le x hx
  · rintro ⟨hr, hle⟩
    refine ⟨hr, le_antisymm ?_ (iInf₂_le r hr)⟩
    exact le_iInf₂ hle

private lemma putnam_2024_a5_unique_minimizer_set (f : ℝ → ℝ≥0∞)
    (hmin : ∀ x ∈ Set.Icc (0 : ℝ) 8, f 0 ≤ f x)
    (hstrict : ∀ x ∈ Set.Icc (0 : ℝ) 8, x ≠ 0 → f 0 < f x) :
    {r | r ∈ Set.Icc (0 : ℝ) 8 ∧ f r = ⨅ x ∈ Set.Icc (0 : ℝ) 8, f x} =
      ({0} : Set ℝ) := by
  rw [putnam_2024_a5_minimizers_iInf_eq f]
  ext r
  constructor
  · rintro ⟨hr, hrmin⟩
    by_contra hnot
    exact (not_lt_of_ge (hrmin 0 (by norm_num))) (hstrict r hr hnot)
  · intro hr
    rw [Set.mem_singleton_iff] at hr
    subst r
    exact ⟨by norm_num, hmin⟩

private noncomputable def putnam_2024_a5_intervalMass (r y : ℝ) : ℝ :=
  Real.arccos ((r * y - 1) / 9) - Real.arccos ((r * y + 1) / 9)

private lemma putnam_2024_a5_intervalMass_neg_y (r y : ℝ) :
    putnam_2024_a5_intervalMass r (-y) = putnam_2024_a5_intervalMass r y := by
  unfold putnam_2024_a5_intervalMass
  have h1 : ((r * (-y) - 1) / 9 : ℝ) = -((r * y + 1) / 9) := by ring
  have h2 : ((r * (-y) + 1) / 9 : ℝ) = -((r * y - 1) / 9) := by ring
  rw [h1, h2, Real.arccos_neg, Real.arccos_neg]
  ring

private lemma putnam_2024_a5_intervalMass_zero (y : ℝ) :
    putnam_2024_a5_intervalMass 0 y =
      Real.arccos (-(1 / 9 : ℝ)) - Real.arccos (1 / 9 : ℝ) := by
  unfold putnam_2024_a5_intervalMass
  ring_nf

private noncomputable def putnam_2024_a5_intervalMassDeriv (r y : ℝ) : ℝ :=
  -(1 / Real.sqrt (1 - ((r * y - 1) / 9) ^ 2)) * (y / 9) -
    (-(1 / Real.sqrt (1 - ((r * y + 1) / 9) ^ 2)) * (y / 9))

private lemma putnam_2024_a5_intervalMass_arg_minus_pos
    {r y : ℝ} (hr0 : 0 < r) (hr8 : r < 8) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    0 < 1 - ((r * y - 1) / 9) ^ 2 := by
  have hry_le : r * y ≤ r := by
    simpa using (mul_le_mul_of_nonneg_left hy1 (le_of_lt hr0) : r * y ≤ r * 1)
  have hry_lt : r * y < 8 := lt_of_le_of_lt hry_le hr8
  have hminus_lt9 : r * y - 1 < 9 := by linarith
  have hminus_gt_neg9 : -9 < r * y - 1 := by
    have hry_pos : 0 < r * y := mul_pos hr0 hy0
    linarith
  have harg : 0 < 81 - (r * y - 1) ^ 2 := by
    have hfac : 0 < (9 - (r * y - 1)) * (9 + (r * y - 1)) :=
      mul_pos (sub_pos.mpr hminus_lt9) (by linarith)
    nlinarith
  nlinarith

private lemma putnam_2024_a5_intervalMass_arg_plus_pos
    {r y : ℝ} (hr0 : 0 < r) (hr8 : r < 8) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    0 < 1 - ((r * y + 1) / 9) ^ 2 := by
  have hry_pos : 0 < r * y := mul_pos hr0 hy0
  have hry_le : r * y ≤ r := by
    simpa using (mul_le_mul_of_nonneg_left hy1 (le_of_lt hr0) : r * y ≤ r * 1)
  have hry_lt : r * y < 8 := lt_of_le_of_lt hry_le hr8
  have hplus_lt9 : r * y + 1 < 9 := by linarith
  have harg : 0 < 81 - (r * y + 1) ^ 2 := by
    have hfac : 0 < (9 - (r * y + 1)) * (9 + (r * y + 1)) :=
      mul_pos (sub_pos.mpr hplus_lt9) (by linarith)
    nlinarith
  nlinarith

private lemma putnam_2024_a5_intervalMassDeriv_pos
    {r y : ℝ} (hr0 : 0 < r) (hr8 : r < 8) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    0 < putnam_2024_a5_intervalMassDeriv r y := by
  unfold putnam_2024_a5_intervalMassDeriv
  have hminus_pos :=
    putnam_2024_a5_intervalMass_arg_minus_pos
      (r := r) (y := y) hr0 hr8 hy0 hy1
  have hplus_pos :=
    putnam_2024_a5_intervalMass_arg_plus_pos
      (r := r) (y := y) hr0 hr8 hy0 hy1
  have hsquares :
      ((r * y - 1) / 9) ^ 2 < ((r * y + 1) / 9) ^ 2 := by
    nlinarith [mul_pos hr0 hy0]
  have hargs :
      1 - ((r * y + 1) / 9) ^ 2 < 1 - ((r * y - 1) / 9) ^ 2 := by
    linarith
  have hsqrt :
      Real.sqrt (1 - ((r * y + 1) / 9) ^ 2) <
        Real.sqrt (1 - ((r * y - 1) / 9) ^ 2) :=
    Real.sqrt_lt_sqrt (le_of_lt hplus_pos) hargs
  have hlt :
      1 / Real.sqrt (1 - ((r * y - 1) / 9) ^ 2) <
        1 / Real.sqrt (1 - ((r * y + 1) / 9) ^ 2) :=
    one_div_lt_one_div_of_lt (Real.sqrt_pos.2 hplus_pos) hsqrt
  nlinarith [div_pos hy0 (by norm_num : (0 : ℝ) < 9)]

private lemma putnam_2024_a5_intervalMass_hasDerivAt
    {r y : ℝ} (hr0 : 0 < r) (hr8 : r < 8) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    HasDerivAt (fun ρ : ℝ => putnam_2024_a5_intervalMass ρ y)
      (putnam_2024_a5_intervalMassDeriv r y) r := by
  have hry_pos : 0 < r * y := mul_pos hr0 hy0
  have hry_le : r * y ≤ r := by
    simpa using (mul_le_mul_of_nonneg_left hy1 (le_of_lt hr0) : r * y ≤ r * 1)
  have hry_lt : r * y < 8 := lt_of_le_of_lt hry_le hr8
  have hminus_gt_neg9 : -9 < r * y - 1 := by linarith
  have hminus_lt9 : r * y - 1 < 9 := by linarith
  have hplus_pos : 0 < r * y + 1 := by linarith
  have hplus_lt9 : r * y + 1 < 9 := by linarith
  have hminus_ne_neg : ((r * y - 1) / 9 : ℝ) ≠ -1 := by
    intro h
    have hmul : r * y - 1 = -9 := by
      have := congrArg (fun z : ℝ => z * 9) h
      norm_num at this
      linarith
    linarith
  have hminus_ne_one : ((r * y - 1) / 9 : ℝ) ≠ 1 := by
    intro h
    have hmul : r * y - 1 = 9 := by
      have := congrArg (fun z : ℝ => z * 9) h
      norm_num at this
      linarith
    linarith
  have hplus_ne_neg : ((r * y + 1) / 9 : ℝ) ≠ -1 := by
    intro h
    have hmul : r * y + 1 = -9 := by
      have := congrArg (fun z : ℝ => z * 9) h
      norm_num at this
      linarith
    linarith
  have hplus_ne_one : ((r * y + 1) / 9 : ℝ) ≠ 1 := by
    intro h
    have hmul : r * y + 1 = 9 := by
      have := congrArg (fun z : ℝ => z * 9) h
      norm_num at this
      linarith
    linarith
  have hinner_minus :
      HasDerivAt (fun ρ : ℝ => (ρ * y - 1) / 9) (y / 9) r := by
    simpa using ((((hasDerivAt_id r).mul_const y).sub_const 1).div_const 9)
  have hinner_plus :
      HasDerivAt (fun ρ : ℝ => (ρ * y + 1) / 9) (y / 9) r := by
    simpa using ((((hasDerivAt_id r).mul_const y).add_const 1).div_const 9)
  have hderiv_minus :
      HasDerivAt (fun ρ : ℝ => Real.arccos ((ρ * y - 1) / 9))
        (-(1 / Real.sqrt (1 - ((r * y - 1) / 9) ^ 2)) * (y / 9)) r := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_arccos hminus_ne_neg hminus_ne_one).comp r hinner_minus
  have hderiv_plus :
      HasDerivAt (fun ρ : ℝ => Real.arccos ((ρ * y + 1) / 9))
        (-(1 / Real.sqrt (1 - ((r * y + 1) / 9) ^ 2)) * (y / 9)) r := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_arccos hplus_ne_neg hplus_ne_one).comp r hinner_plus
  unfold putnam_2024_a5_intervalMass putnam_2024_a5_intervalMassDeriv
  exact hderiv_minus.sub hderiv_plus

private lemma putnam_2024_a5_intervalMass_strictMonoOn_pos_y
    {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    StrictMonoOn (fun r : ℝ => putnam_2024_a5_intervalMass r y) (Set.Icc (0 : ℝ) 8) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 8) ?_ ?_
  · unfold putnam_2024_a5_intervalMass
    fun_prop
  · intro r hr
    rw [interior_Icc] at hr
    have hderiv :=
      putnam_2024_a5_intervalMass_hasDerivAt
        (r := r) (y := y) hr.1 hr.2 hy0 hy1
    rw [hderiv.deriv]
    exact putnam_2024_a5_intervalMassDeriv_pos
      (r := r) (y := y) hr.1 hr.2 hy0 hy1

private lemma putnam_2024_a5_intervalMass_strict_gt_zero_pos_y
    {r y : ℝ} (hr0 : 0 < r) (hr8 : r ≤ 8) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    putnam_2024_a5_intervalMass 0 y < putnam_2024_a5_intervalMass r y := by
  exact (putnam_2024_a5_intervalMass_strictMonoOn_pos_y hy0 hy1)
    (by norm_num) ⟨le_of_lt hr0, hr8⟩ hr0

private lemma putnam_2024_a5_intervalMass_strict_gt_zero
    {r y : ℝ} (hr0 : 0 < r) (hr8 : r ≤ 8)
    (hy : y ∈ Set.Icc (-(1 : ℝ)) 1) (hyne : y ≠ 0) :
    putnam_2024_a5_intervalMass 0 y < putnam_2024_a5_intervalMass r y := by
  rcases lt_or_gt_of_ne hyne with hyneg | hypos
  · rw [← putnam_2024_a5_intervalMass_neg_y 0 y,
      ← putnam_2024_a5_intervalMass_neg_y r y]
    exact putnam_2024_a5_intervalMass_strict_gt_zero_pos_y
      (r := r) (y := -y) hr0 hr8 (by linarith) (by linarith [hy.1])
  · exact putnam_2024_a5_intervalMass_strict_gt_zero_pos_y
      (r := r) (y := y) hr0 hr8 hypos hy.2

private lemma putnam_2024_a5_scalar_ineq_iff_interval (r x y : ℝ) :
    (9 * x - r * y) ^ 2 ≤ 1 ↔
      (r * y - 1) / 9 ≤ x ∧ x ≤ (r * y + 1) / 9 := by
  rw [sq_le_one_iff_abs_le_one, abs_le]
  constructor
  · rintro ⟨hlo, hhi⟩
    constructor <;> linarith
  · rintro ⟨hlo, hhi⟩
    constructor <;> linarith

private lemma putnam_2024_a5_mul_mem_Icc_neg_eight_eight
    {r y : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 8) (hy : y ∈ Set.Icc (-(1 : ℝ)) 1) :
    r * y ∈ Set.Icc (-(8 : ℝ)) 8 := by
  constructor
  · have hge : -r ≤ r * y := by
      simpa using
        (mul_le_mul_of_nonneg_left hy.1 hr.1 : r * (-(1 : ℝ)) ≤ r * y)
    linarith [hge, hr.2]
  · have hle : r * y ≤ r := by
      simpa using (mul_le_mul_of_nonneg_left hy.2 hr.1 : r * y ≤ r * 1)
    linarith [hle, hr.2]

private lemma putnam_2024_a5_arccos_args_mem_Icc
    {r y : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 8) (hy : y ∈ Set.Icc (-(1 : ℝ)) 1) :
    ((r * y - 1) / 9 ∈ Set.Icc (-(1 : ℝ)) 1) ∧
      ((r * y + 1) / 9 ∈ Set.Icc (-(1 : ℝ)) 1) := by
  have hry := putnam_2024_a5_mul_mem_Icc_neg_eight_eight hr hy
  constructor
  · constructor
    · nlinarith [hry.1]
    · nlinarith [hry.2]
  · constructor
    · nlinarith [hry.1]
    · nlinarith [hry.2]

private lemma putnam_2024_a5_cos_scalar_ineq_iff_arccos_interval
    {r y θ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 8)
    (hy : y ∈ Set.Icc (-(1 : ℝ)) 1) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (9 * Real.cos (Real.pi * θ) - r * y) ^ 2 ≤ 1 ↔
      Real.arccos ((r * y + 1) / 9) / Real.pi ≤ θ ∧
        θ ≤ Real.arccos ((r * y - 1) / 9) / Real.pi := by
  have hθang : Real.pi * θ ∈ Set.Icc (0 : ℝ) Real.pi := by
    constructor
    · exact mul_nonneg Real.pi_pos.le hθ.1
    · nlinarith [Real.pi_pos, hθ.2]
  have hargs := putnam_2024_a5_arccos_args_mem_Icc hr hy
  have hminus_cos :
      Real.cos (Real.arccos ((r * y - 1) / 9)) = (r * y - 1) / 9 :=
    Real.cos_arccos hargs.1.1 hargs.1.2
  have hplus_cos :
      Real.cos (Real.arccos ((r * y + 1) / 9)) = (r * y + 1) / 9 :=
    Real.cos_arccos hargs.2.1 hargs.2.2
  have hminus_ang :
      Real.arccos ((r * y - 1) / 9) ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hplus_ang :
      Real.arccos ((r * y + 1) / 9) ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  rw [putnam_2024_a5_scalar_ineq_iff_interval]
  constructor
  · rintro ⟨hlo, hhi⟩
    constructor
    · have hcos :
          Real.cos (Real.pi * θ) ≤
            Real.cos (Real.arccos ((r * y + 1) / 9)) := by
        simpa [hplus_cos] using hhi
      have hangle := (Real.strictAntiOn_cos.le_iff_ge hθang hplus_ang).mp hcos
      exact (div_le_iff₀ Real.pi_pos).mpr (by simpa [mul_comm] using hangle)
    · have hcos :
          Real.cos (Real.arccos ((r * y - 1) / 9)) ≤
            Real.cos (Real.pi * θ) := by
        simpa [hminus_cos] using hlo
      have hangle := (Real.strictAntiOn_cos.le_iff_ge hminus_ang hθang).mp hcos
      exact (le_div_iff₀ Real.pi_pos).mpr (by simpa [mul_comm] using hangle)
  · rintro ⟨hlo, hhi⟩
    constructor
    · have hangle : Real.pi * θ ≤ Real.arccos ((r * y - 1) / 9) := by
        simpa [mul_comm] using (le_div_iff₀ Real.pi_pos).mp hhi
      have hcos := (Real.strictAntiOn_cos.le_iff_ge hminus_ang hθang).mpr hangle
      simpa [hminus_cos] using hcos
    · have hangle : Real.arccos ((r * y + 1) / 9) ≤ Real.pi * θ := by
        simpa [mul_comm] using (div_le_iff₀ Real.pi_pos).mp hlo
      have hcos := (Real.strictAntiOn_cos.le_iff_ge hθang hplus_ang).mpr hangle
      simpa [hplus_cos] using hcos

private lemma putnam_2024_a5_cos_scalar_fiber_volume
    {r y : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 8) (hy : y ∈ Set.Icc (-(1 : ℝ)) 1) :
    volume {θ : ℝ | θ ∈ Set.Icc (0 : ℝ) 1 ∧
      (9 * Real.cos (Real.pi * θ) - r * y) ^ 2 ≤ 1} =
        ENNReal.ofReal (putnam_2024_a5_intervalMass r y / Real.pi) := by
  have hset :
      {θ : ℝ | θ ∈ Set.Icc (0 : ℝ) 1 ∧
        (9 * Real.cos (Real.pi * θ) - r * y) ^ 2 ≤ 1} =
        Set.Icc (Real.arccos ((r * y + 1) / 9) / Real.pi)
          (Real.arccos ((r * y - 1) / 9) / Real.pi) := by
    ext θ
    constructor
    · rintro ⟨hθ, hineq⟩
      exact (putnam_2024_a5_cos_scalar_ineq_iff_arccos_interval
        (r := r) (y := y) (θ := θ) hr hy hθ).mp hineq
    · intro hθ
      have hθ0 : 0 ≤ θ := by
        have hleft_nonneg :
            0 ≤ Real.arccos ((r * y + 1) / 9) / Real.pi :=
          div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
        linarith [hθ.1, hleft_nonneg]
      have hθ1 : θ ≤ 1 := by
        have hright_le_one :
            Real.arccos ((r * y - 1) / 9) / Real.pi ≤ 1 := by
          rw [div_le_iff₀ Real.pi_pos]
          simpa using Real.arccos_le_pi ((r * y - 1) / 9)
        linarith [hθ.2, hright_le_one]
      exact ⟨⟨hθ0, hθ1⟩,
        (putnam_2024_a5_cos_scalar_ineq_iff_arccos_interval
          (r := r) (y := y) (θ := θ) hr hy ⟨hθ0, hθ1⟩).mpr hθ⟩
  rw [hset, Real.volume_Icc]
  unfold putnam_2024_a5_intervalMass
  congr 1
  ring

private def putnam_2024_a5_rect_event (r : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
    (9 * Real.cos (Real.pi * p.1) -
      r * Real.cos (Real.pi * p.2)) ^ 2 ≤ 1}

private def putnam_2024_a5_upper_rect_event (r : ℝ) : Set (ℝ × ℝ) :=
  putnam_2024_a5_rect_event r ∩ {p : ℝ × ℝ | p.1 ≤ p.2}

private def putnam_2024_a5_lower_rect_event (r : ℝ) : Set (ℝ × ℝ) :=
  putnam_2024_a5_rect_event r ∩ {p : ℝ × ℝ | p.2 ≤ p.1}

private def putnam_2024_a5_centerReflect (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 - p.1, 1 - p.2)

private lemma putnam_2024_a5_cos_pi_one_sub (x : ℝ) :
    Real.cos (Real.pi * (1 - x)) = -Real.cos (Real.pi * x) := by
  have hangle : Real.pi * (1 - x) = Real.pi - Real.pi * x := by ring
  rw [hangle, Real.cos_pi_sub]

private lemma putnam_2024_a5_rect_event_measurable (r : ℝ) :
    MeasurableSet (putnam_2024_a5_rect_event r) := by
  unfold putnam_2024_a5_rect_event
  measurability

private lemma putnam_2024_a5_upper_rect_event_measurable (r : ℝ) :
    MeasurableSet (putnam_2024_a5_upper_rect_event r) := by
  unfold putnam_2024_a5_upper_rect_event
  exact (putnam_2024_a5_rect_event_measurable r).inter
    (measurableSet_le measurable_fst measurable_snd)

private lemma putnam_2024_a5_lower_rect_event_measurable (r : ℝ) :
    MeasurableSet (putnam_2024_a5_lower_rect_event r) := by
  unfold putnam_2024_a5_lower_rect_event
  exact (putnam_2024_a5_rect_event_measurable r).inter
    (measurableSet_le measurable_snd measurable_fst)

private lemma putnam_2024_a5_rect_event_centerReflect_iff (r : ℝ) (p : ℝ × ℝ) :
    putnam_2024_a5_centerReflect p ∈ putnam_2024_a5_rect_event r ↔
      p ∈ putnam_2024_a5_rect_event r := by
  unfold putnam_2024_a5_centerReflect putnam_2024_a5_rect_event
  constructor
  · intro hp
    rcases hp with ⟨hp1, hp2, hpineq⟩
    have hp1' : p.1 ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> linarith [hp1.1, hp1.2]
    have hp2' : p.2 ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> linarith [hp2.1, hp2.2]
    refine ⟨hp1', hp2', ?_⟩
    rw [putnam_2024_a5_cos_pi_one_sub, putnam_2024_a5_cos_pi_one_sub] at hpineq
    ring_nf at hpineq ⊢
    exact hpineq
  · intro hp
    rcases hp with ⟨hp1, hp2, hpineq⟩
    have hp1' : 1 - p.1 ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> linarith [hp1.1, hp1.2]
    have hp2' : 1 - p.2 ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> linarith [hp2.1, hp2.2]
    refine ⟨hp1', hp2', ?_⟩
    rw [putnam_2024_a5_cos_pi_one_sub, putnam_2024_a5_cos_pi_one_sub]
    ring_nf
    ring_nf at hpineq
    exact hpineq

private lemma putnam_2024_a5_measurePreserving_one_sub :
    MeasurePreserving (fun x : ℝ => 1 - x) (volume : Measure ℝ) (volume : Measure ℝ) := by
  have hneg : MeasurePreserving (fun x : ℝ => -x) (volume : Measure ℝ) (volume : Measure ℝ) :=
    Measure.measurePreserving_neg (volume : Measure ℝ)
  have hadd : MeasurePreserving (fun x : ℝ => 1 + x) (volume : Measure ℝ) (volume : Measure ℝ) :=
    measurePreserving_add_left (volume : Measure ℝ) (1 : ℝ)
  convert hadd.comp hneg using 1

private lemma putnam_2024_a5_measurePreserving_centerReflect :
    MeasurePreserving putnam_2024_a5_centerReflect
      (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
  convert (putnam_2024_a5_measurePreserving_one_sub.prod
    putnam_2024_a5_measurePreserving_one_sub) using 1

private lemma putnam_2024_a5_centerReflect_preimage_upper_rect_event (r : ℝ) :
    putnam_2024_a5_centerReflect ⁻¹' putnam_2024_a5_upper_rect_event r =
      putnam_2024_a5_lower_rect_event r := by
  ext p
  unfold putnam_2024_a5_upper_rect_event putnam_2024_a5_lower_rect_event
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq]
  rw [putnam_2024_a5_rect_event_centerReflect_iff]
  unfold putnam_2024_a5_centerReflect
  constructor
  · rintro ⟨hp, hle⟩
    exact ⟨hp, by linarith⟩
  · rintro ⟨hp, hle⟩
    exact ⟨hp, by linarith⟩

private lemma putnam_2024_a5_lower_rect_event_volume_eq_upper (r : ℝ) :
    volume (putnam_2024_a5_lower_rect_event r) =
      volume (putnam_2024_a5_upper_rect_event r) := by
  rw [← putnam_2024_a5_centerReflect_preimage_upper_rect_event r]
  exact putnam_2024_a5_measurePreserving_centerReflect.measure_preimage
    (putnam_2024_a5_upper_rect_event_measurable r).nullMeasurableSet

private noncomputable def putnam_2024_a5_halfAngleLinear : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
  { toFun := fun p => ((p.2 - p.1) / 2, (p.2 + p.1) / 2)
    map_add' := by
      intro x y
      ext <;> simp [Prod.add_def] <;> ring_nf
    map_smul' := by
      intro a x
      ext <;> simp [Prod.smul_def] <;> ring_nf }

private lemma putnam_2024_a5_halfAngleLinear_det :
    LinearMap.det putnam_2024_a5_halfAngleLinear = (-(1 / 2) : ℝ) := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ)
    putnam_2024_a5_halfAngleLinear]
  have hmat :
      (LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
        putnam_2024_a5_halfAngleLinear) =
        !![-(1 / 2 : ℝ), (1 / 2 : ℝ); (1 / 2 : ℝ), (1 / 2 : ℝ)] := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals
      rw [LinearMap.toMatrix_apply]
      simp [putnam_2024_a5_halfAngleLinear]
      try norm_num
  rw [hmat]
  norm_num [Matrix.det_fin_two]

private lemma putnam_2024_a5_cos_mem_Icc_neg_one_one (φ : ℝ) :
    Real.cos (Real.pi * φ) ∈ Set.Icc (-(1 : ℝ)) 1 := by
  exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

private lemma putnam_2024_a5_rect_event_fiber_volume
    {r φ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 8) (hφ : φ ∈ Set.Icc (0 : ℝ) 1) :
    volume ((fun θ : ℝ => (θ, φ)) ⁻¹' putnam_2024_a5_rect_event r) =
      ENNReal.ofReal
        (putnam_2024_a5_intervalMass r (Real.cos (Real.pi * φ)) / Real.pi) := by
  have hfiber :
      ((fun θ : ℝ => (θ, φ)) ⁻¹' putnam_2024_a5_rect_event r) =
        {θ : ℝ | θ ∈ Set.Icc (0 : ℝ) 1 ∧
          (9 * Real.cos (Real.pi * θ) -
            r * Real.cos (Real.pi * φ)) ^ 2 ≤ 1} := by
    ext θ
    constructor
    · rintro ⟨hθ, _hφ, hineq⟩
      exact ⟨hθ, hineq⟩
    · rintro ⟨hθ, hineq⟩
      exact ⟨hθ, hφ, hineq⟩
  rw [hfiber]
  exact putnam_2024_a5_cos_scalar_fiber_volume
    (r := r) (y := Real.cos (Real.pi * φ)) hr
    (putnam_2024_a5_cos_mem_Icc_neg_one_one φ)

private lemma putnam_2024_a5_intervalMass_le_of_zero
    {r y : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 8)
    (hy : y ∈ Set.Icc (-(1 : ℝ)) 1) :
    putnam_2024_a5_intervalMass 0 y ≤ putnam_2024_a5_intervalMass r y := by
  by_cases hrzero : r = 0
  · subst r
    exact le_rfl
  have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hrzero)
  by_cases hyzero : y = 0
  · subst y
    unfold putnam_2024_a5_intervalMass
    ring_nf
    exact le_rfl
  · exact le_of_lt
      (putnam_2024_a5_intervalMass_strict_gt_zero
        (r := r) (y := y) hrpos hr.2 hy hyzero)

private lemma putnam_2024_a5_intervalMass_zero_pos (y : ℝ) :
    0 < putnam_2024_a5_intervalMass 0 y := by
  rw [putnam_2024_a5_intervalMass_zero]
  exact sub_pos.mpr
    (Real.arccos_lt_arccos
      (x := (-(1 / 9) : ℝ)) (y := (1 / 9 : ℝ))
      (by norm_num) (by norm_num) (by norm_num))

private lemma putnam_2024_a5_rect_event_fiber_volume_mono
    {r φ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 8) :
    volume ((fun θ : ℝ => (θ, φ)) ⁻¹' putnam_2024_a5_rect_event 0) ≤
      volume ((fun θ : ℝ => (θ, φ)) ⁻¹' putnam_2024_a5_rect_event r) := by
  by_cases hφ : φ ∈ Set.Icc (0 : ℝ) 1
  · rw [putnam_2024_a5_rect_event_fiber_volume (r := 0) (φ := φ) (by norm_num) hφ,
      putnam_2024_a5_rect_event_fiber_volume (r := r) (φ := φ) hr hφ]
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right
      (putnam_2024_a5_intervalMass_le_of_zero
        (r := r) (y := Real.cos (Real.pi * φ)) hr
        (putnam_2024_a5_cos_mem_Icc_neg_one_one φ))
      Real.pi_pos.le
  · have hzero :
        ((fun θ : ℝ => (θ, φ)) ⁻¹' putnam_2024_a5_rect_event 0) = ∅ := by
      ext θ
      constructor
      · intro h
        exact (hφ h.2.1).elim
      · intro h
        cases h
    have hrzero :
        ((fun θ : ℝ => (θ, φ)) ⁻¹' putnam_2024_a5_rect_event r) = ∅ := by
      ext θ
      constructor
      · intro h
        exact (hφ h.2.1).elim
      · intro h
        cases h
    rw [hzero, hrzero]

private lemma putnam_2024_a5_cos_pi_ne_zero_of_mem_Icc_third
    {φ : ℝ} (hφ : φ ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    Real.cos (Real.pi * φ) ≠ 0 := by
  have hangle : Real.pi * φ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor
    · have hnonneg : 0 ≤ Real.pi * φ := mul_nonneg Real.pi_pos.le hφ.1
      nlinarith [Real.pi_pos]
    · have hle : Real.pi * φ ≤ Real.pi * (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hφ.2 Real.pi_pos.le
      nlinarith [Real.pi_pos]
  exact (Real.cos_pos_of_mem_Ioo hangle).ne'

private lemma putnam_2024_a5_rect_event_fiber_volume_strict
    {r φ : ℝ} (hr0 : 0 < r) (hr8 : r ≤ 8)
    (hφ : φ ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    volume ((fun θ : ℝ => (θ, φ)) ⁻¹' putnam_2024_a5_rect_event 0) <
      volume ((fun θ : ℝ => (θ, φ)) ⁻¹' putnam_2024_a5_rect_event r) := by
  have hr : r ∈ Set.Icc (0 : ℝ) 8 := ⟨le_of_lt hr0, hr8⟩
  have hφ01 : φ ∈ Set.Icc (0 : ℝ) 1 := ⟨hφ.1, by nlinarith [hφ.2]⟩
  let y : ℝ := Real.cos (Real.pi * φ)
  have hy : y ∈ Set.Icc (-(1 : ℝ)) 1 := putnam_2024_a5_cos_mem_Icc_neg_one_one φ
  have hyne : y ≠ 0 := putnam_2024_a5_cos_pi_ne_zero_of_mem_Icc_third hφ
  have hstrict :
      putnam_2024_a5_intervalMass 0 y < putnam_2024_a5_intervalMass r y :=
    putnam_2024_a5_intervalMass_strict_gt_zero
      (r := r) (y := y) hr0 hr8 hy hyne
  have hright_pos :
      0 < putnam_2024_a5_intervalMass r y / Real.pi := by
    exact div_pos (lt_trans (putnam_2024_a5_intervalMass_zero_pos y) hstrict) Real.pi_pos
  rw [putnam_2024_a5_rect_event_fiber_volume (r := 0) (φ := φ) (by norm_num) hφ01,
    putnam_2024_a5_rect_event_fiber_volume (r := r) (φ := φ) hr hφ01]
  exact (ENNReal.ofReal_lt_ofReal_iff hright_pos).2
    (div_lt_div_of_pos_right hstrict Real.pi_pos)

private lemma putnam_2024_a5_rect_event_volume_fiber_integral (r : ℝ) :
    volume (putnam_2024_a5_rect_event r) =
      ∫⁻ φ, volume ((fun θ : ℝ => (θ, φ)) ⁻¹' putnam_2024_a5_rect_event r) := by
  rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ]
  exact MeasureTheory.Measure.prod_apply_symm (putnam_2024_a5_rect_event_measurable r)

private lemma putnam_2024_a5_rect_event_volume_mono_of_zero
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 8) :
    volume (putnam_2024_a5_rect_event 0) ≤ volume (putnam_2024_a5_rect_event r) := by
  rw [putnam_2024_a5_rect_event_volume_fiber_integral 0,
    putnam_2024_a5_rect_event_volume_fiber_integral r]
  exact lintegral_mono fun φ =>
    putnam_2024_a5_rect_event_fiber_volume_mono (r := r) (φ := φ) hr

private lemma putnam_2024_a5_rect_event_volume_ne_top (r : ℝ) :
    volume (putnam_2024_a5_rect_event r) ≠ ∞ := by
  have hsubset :
      putnam_2024_a5_rect_event r ⊆
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) := by
    intro p hp
    exact ⟨hp.1, hp.2.1⟩
  have hle :
      (volume : Measure (ℝ × ℝ)) (putnam_2024_a5_rect_event r) ≤
        (volume : Measure (ℝ × ℝ))
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) :=
    measure_mono (μ := (volume : Measure (ℝ × ℝ))) hsubset
  have hsquare :
      volume (Set.Icc ((0, 0) : ℝ × ℝ) (1, 1)) = 1 := by
    rw [← Set.Icc_prod_Icc (0 : ℝ) 1 (0 : ℝ) 1,
      MeasureTheory.Measure.volume_eq_prod ℝ ℝ, MeasureTheory.Measure.prod_prod]
    norm_num
  exact ne_of_lt
    (lt_of_le_of_lt (by simpa [Set.Icc_prod_Icc, hsquare] using hle) ENNReal.one_lt_top)

private lemma putnam_2024_a5_rect_event_volume_strict_of_zero
    {r : ℝ} (hr0 : 0 < r) (hr8 : r ≤ 8) :
    volume (putnam_2024_a5_rect_event 0) < volume (putnam_2024_a5_rect_event r) := by
  rw [putnam_2024_a5_rect_event_volume_fiber_integral 0,
    putnam_2024_a5_rect_event_volume_fiber_integral r]
  refine lintegral_strict_mono_of_ae_le_of_ae_lt_on
    ?_ ?_ ?_ (s := Set.Icc (0 : ℝ) (1 / 3)) ?_ ?_
  · exact (measurable_measure_prodMk_right
      (μ := (volume : Measure ℝ))
      (putnam_2024_a5_rect_event_measurable r)).aemeasurable
  · rw [← putnam_2024_a5_rect_event_volume_fiber_integral 0]
    exact putnam_2024_a5_rect_event_volume_ne_top 0
  · exact Filter.Eventually.of_forall fun φ =>
      putnam_2024_a5_rect_event_fiber_volume_mono
        (r := r) (φ := φ) ⟨le_of_lt hr0, hr8⟩
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_zero_iff.mpr (by norm_num)
  · exact Filter.Eventually.of_forall fun φ hφ =>
      putnam_2024_a5_rect_event_fiber_volume_strict
        (r := r) (φ := φ) hr0 hr8 hφ

private lemma putnam_2024_a5_line_inter_sphere_iff_exists_lineMap
    (r : ℝ) (P Q : EuclideanSpace ℝ (Fin 2)) :
    ((line[ℝ, P, Q] : Set (EuclideanSpace ℝ (Fin 2))) ∩
        Metric.sphere ((WithLp.equiv _ _).symm ![r, 0]) 1 ≠ ∅) ↔
      ∃ u : ℝ, dist (AffineMap.lineMap P Q u)
        ((WithLp.equiv _ _).symm ![r, 0]) = 1 := by
  constructor
  · intro h
    rcases Set.nonempty_iff_ne_empty.mpr h with ⟨X, hXline, hXsphere⟩
    rcases (mem_affineSpan_pair_iff_exists_lineMap_eq
        (k := ℝ) (p := X) (p₁ := P) (p₂ := Q)).mp hXline with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    simpa [hu] using hXsphere
  · rintro ⟨u, hu⟩
    apply Set.nonempty_iff_ne_empty.mp
    refine ⟨AffineMap.lineMap P Q u, ?_, ?_⟩
    · exact AffineMap.lineMap_mem_affineSpan_pair u P Q
    · simpa [Metric.mem_sphere] using hu

private lemma putnam_2024_a5_isIntersecting_iff_exists_lineMap
    (IsIntersecting : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Prop)
    (IsIntersecting_def : ∀ r P Q,
      IsIntersecting r P Q ↔ (line[ℝ,P,Q] : Set (EuclideanSpace ℝ (Fin 2)))
      ∩ Metric.sphere ((WithLp.equiv _ _).symm ![r, 0]) 1 ≠ ∅)
    (r : ℝ) (P Q : EuclideanSpace ℝ (Fin 2)) :
    IsIntersecting r P Q ↔ ∃ u : ℝ, dist (AffineMap.lineMap P Q u)
      ((WithLp.equiv _ _).symm ![r, 0]) = 1 := by
  rw [IsIntersecting_def, putnam_2024_a5_line_inter_sphere_iff_exists_lineMap]

private lemma putnam_2024_a5_sin_pi_sub_eq_zero_cases
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : Real.sin (Real.pi * (s - t)) = 0) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  rcases hs with ⟨hs0, hs1⟩
  rcases ht with ⟨ht0, ht1⟩
  rcases Real.sin_eq_zero_iff.mp hzero with ⟨n, hn⟩
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hn' : (n : ℝ) = s - t := by
    have hmul : Real.pi * (n : ℝ) = Real.pi * (s - t) := by
      simpa [mul_comm] using hn
    exact mul_left_cancel₀ hpi hmul
  have hnle : n ≤ 1 := by
    have hnle_real : (n : ℝ) ≤ 1 := by linarith
    exact_mod_cast hnle_real
  have hnge : -1 ≤ n := by
    have hnge_real : (-1 : ℝ) ≤ n := by linarith
    exact_mod_cast hnge_real
  interval_cases n <;> norm_num at hn'
  · right
    left
    constructor <;> linarith
  · left
    linarith
  · right
    right
    constructor <;> linarith

private lemma putnam_2024_a5_diagonal_volume_zero :
    volume ({p : ℝ × ℝ | p.1 = p.2} : Set (ℝ × ℝ)) = 0 := by
  let L : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ
  let S : Submodule ℝ (ℝ × ℝ) := LinearMap.ker L
  have hset : ({p : ℝ × ℝ | p.1 = p.2} : Set (ℝ × ℝ)) = (S : Set (ℝ × ℝ)) := by
    ext p
    change (p.1 = p.2) ↔ p ∈ LinearMap.ker L
    dsimp [L]
    constructor
    · intro h
      simp [h]
    · intro h
      simp at h
      linarith
  rw [hset]
  apply MeasureTheory.Measure.addHaar_submodule volume S
  intro htop
  have hmem : ((0 : ℝ), (1 : ℝ)) ∈ (S : Set (ℝ × ℝ)) := by
    rw [htop]
    simp
  change ((0 : ℝ), (1 : ℝ)) ∈ LinearMap.ker L at hmem
  dsimp [L] at hmem
  norm_num at hmem

private def putnam_2024_a5_reflectSecond (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, 1 - p.2)

private lemma putnam_2024_a5_measurePreserving_reflectSecond :
    MeasurePreserving putnam_2024_a5_reflectSecond
      (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
  convert ((MeasurePreserving.id (volume : Measure ℝ)).prod
    putnam_2024_a5_measurePreserving_one_sub) using 1

private lemma putnam_2024_a5_antidiagonal_volume_zero :
    volume ({p : ℝ × ℝ | p.1 + p.2 = 1} : Set (ℝ × ℝ)) = 0 := by
  have hpre :
      putnam_2024_a5_reflectSecond ⁻¹' ({p : ℝ × ℝ | p.1 = p.2} : Set (ℝ × ℝ)) =
        ({p : ℝ × ℝ | p.1 + p.2 = 1} : Set (ℝ × ℝ)) := by
    ext p
    unfold putnam_2024_a5_reflectSecond
    constructor
    · intro hp
      change p.1 = 1 - p.2 at hp
      change p.1 + p.2 = 1
      linarith
    · intro hp
      change p.1 + p.2 = 1 at hp
      change p.1 = 1 - p.2
      linarith
  rw [← hpre]
  rw [putnam_2024_a5_measurePreserving_reflectSecond.measure_preimage
    (NullMeasurableSet.of_null putnam_2024_a5_diagonal_volume_zero)]
  exact putnam_2024_a5_diagonal_volume_zero

private lemma putnam_2024_a5_rect_event_eq_upper_union_lower (r : ℝ) :
    putnam_2024_a5_rect_event r =
      putnam_2024_a5_upper_rect_event r ∪ putnam_2024_a5_lower_rect_event r := by
  ext p
  constructor
  · intro hp
    by_cases hle : p.1 ≤ p.2
    · left
      exact ⟨hp, hle⟩
    · right
      exact ⟨hp, le_of_lt (lt_of_not_ge hle)⟩
  · rintro (hp | hp) <;> exact hp.1

private lemma putnam_2024_a5_upper_lower_rect_event_inter_volume_zero (r : ℝ) :
    volume (putnam_2024_a5_upper_rect_event r ∩ putnam_2024_a5_lower_rect_event r) = 0 := by
  refine measure_mono_null ?_ putnam_2024_a5_diagonal_volume_zero
  intro p hp
  exact le_antisymm hp.1.2 hp.2.2

private lemma putnam_2024_a5_rect_event_volume_eq_upper_add_upper (r : ℝ) :
    volume (putnam_2024_a5_rect_event r) =
      volume (putnam_2024_a5_upper_rect_event r) +
        volume (putnam_2024_a5_upper_rect_event r) := by
  rw [putnam_2024_a5_rect_event_eq_upper_union_lower r]
  have h := measure_union_add_inter
    (μ := (volume : Measure (ℝ × ℝ)))
    (s := putnam_2024_a5_upper_rect_event r)
    (t := putnam_2024_a5_lower_rect_event r)
    (putnam_2024_a5_lower_rect_event_measurable r)
  rw [putnam_2024_a5_upper_lower_rect_event_inter_volume_zero,
    putnam_2024_a5_lower_rect_event_volume_eq_upper] at h
  simpa using h

private lemma putnam_2024_a5_degenerate_endpoint_volume_zero :
    volume {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      Real.sin (Real.pi * (p.1 - p.2)) = 0} = 0 := by
  let corners : Set (ℝ × ℝ) := {((0 : ℝ), (1 : ℝ)), ((1 : ℝ), (0 : ℝ))}
  refine measure_mono_null
    (t := ({p : ℝ × ℝ | p.1 = p.2} : Set (ℝ × ℝ)) ∪ corners) ?_ ?_
  · intro p hp
    rcases putnam_2024_a5_sin_pi_sub_eq_zero_cases hp.1 hp.2.1 hp.2.2 with
      hdiag | hcorner | hcorner
    · left
      exact hdiag
    · right
      left
      ext <;> simp [hcorner]
    · right
      right
      ext <;> simp [hcorner]
  · apply measure_union_null
    · exact putnam_2024_a5_diagonal_volume_zero
    · exact (Set.countable_insert.2
        (Set.countable_singleton ((1 : ℝ), (0 : ℝ)))).measure_zero volume

private def putnam_2024_a5_scalar_event (r : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
    (9 * Real.cos (Real.pi * (p.1 - p.2)) -
      r * Real.cos (Real.pi * (p.1 + p.2))) ^ 2 ≤ 1}

private def putnam_2024_a5_scalar_event_s_le_t_sum_le (r : ℝ) : Set (ℝ × ℝ) :=
  putnam_2024_a5_scalar_event r ∩ {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

private def putnam_2024_a5_scalar_event_t_le_s_sum_le (r : ℝ) : Set (ℝ × ℝ) :=
  putnam_2024_a5_scalar_event r ∩ {p : ℝ × ℝ | p.2 ≤ p.1 ∧ p.1 + p.2 ≤ 1}

private def putnam_2024_a5_scalar_event_s_le_t_one_le_sum (r : ℝ) : Set (ℝ × ℝ) :=
  putnam_2024_a5_scalar_event r ∩ {p : ℝ × ℝ | p.1 ≤ p.2 ∧ 1 ≤ p.1 + p.2}

private def putnam_2024_a5_scalar_event_t_le_s_one_le_sum (r : ℝ) : Set (ℝ × ℝ) :=
  putnam_2024_a5_scalar_event r ∩ {p : ℝ × ℝ | p.2 ≤ p.1 ∧ 1 ≤ p.1 + p.2}

private def putnam_2024_a5_scalar_event_sum_le (r : ℝ) : Set (ℝ × ℝ) :=
  putnam_2024_a5_scalar_event r ∩ {p : ℝ × ℝ | p.1 + p.2 ≤ 1}

private def putnam_2024_a5_scalar_event_one_le_sum (r : ℝ) : Set (ℝ × ℝ) :=
  putnam_2024_a5_scalar_event r ∩ {p : ℝ × ℝ | 1 ≤ p.1 + p.2}

private lemma putnam_2024_a5_scalar_event_measurable (r : ℝ) :
    MeasurableSet (putnam_2024_a5_scalar_event r) := by
  unfold putnam_2024_a5_scalar_event
  measurability

private lemma putnam_2024_a5_scalar_event_s_le_t_sum_le_measurable (r : ℝ) :
    MeasurableSet (putnam_2024_a5_scalar_event_s_le_t_sum_le r) := by
  unfold putnam_2024_a5_scalar_event_s_le_t_sum_le
  exact (putnam_2024_a5_scalar_event_measurable r).inter
    ((measurableSet_le measurable_fst measurable_snd).inter
      (measurableSet_le (by fun_prop : Measurable fun p : ℝ × ℝ => p.1 + p.2)
        measurable_const))

private lemma putnam_2024_a5_scalar_event_t_le_s_sum_le_measurable (r : ℝ) :
    MeasurableSet (putnam_2024_a5_scalar_event_t_le_s_sum_le r) := by
  unfold putnam_2024_a5_scalar_event_t_le_s_sum_le
  exact (putnam_2024_a5_scalar_event_measurable r).inter
    ((measurableSet_le measurable_snd measurable_fst).inter
      (measurableSet_le (by fun_prop : Measurable fun p : ℝ × ℝ => p.1 + p.2)
        measurable_const))

private lemma putnam_2024_a5_scalar_event_s_le_t_one_le_sum_measurable (r : ℝ) :
    MeasurableSet (putnam_2024_a5_scalar_event_s_le_t_one_le_sum r) := by
  unfold putnam_2024_a5_scalar_event_s_le_t_one_le_sum
  exact (putnam_2024_a5_scalar_event_measurable r).inter
    ((measurableSet_le measurable_fst measurable_snd).inter
      (measurableSet_le measurable_const
        (by fun_prop : Measurable fun p : ℝ × ℝ => p.1 + p.2)))

private lemma putnam_2024_a5_scalar_event_t_le_s_one_le_sum_measurable (r : ℝ) :
    MeasurableSet (putnam_2024_a5_scalar_event_t_le_s_one_le_sum r) := by
  unfold putnam_2024_a5_scalar_event_t_le_s_one_le_sum
  exact (putnam_2024_a5_scalar_event_measurable r).inter
    ((measurableSet_le measurable_snd measurable_fst).inter
      (measurableSet_le measurable_const
        (by fun_prop : Measurable fun p : ℝ × ℝ => p.1 + p.2)))

private lemma putnam_2024_a5_scalar_event_one_le_sum_measurable (r : ℝ) :
    MeasurableSet (putnam_2024_a5_scalar_event_one_le_sum r) := by
  unfold putnam_2024_a5_scalar_event_one_le_sum
  exact (putnam_2024_a5_scalar_event_measurable r).inter
    (measurableSet_le measurable_const
      (by fun_prop : Measurable fun p : ℝ × ℝ => p.1 + p.2))

private lemma putnam_2024_a5_scalar_event_swap_iff (r : ℝ) (p : ℝ × ℝ) :
    Prod.swap p ∈ putnam_2024_a5_scalar_event r ↔ p ∈ putnam_2024_a5_scalar_event r := by
  unfold putnam_2024_a5_scalar_event
  constructor
  · intro hp
    rcases hp with ⟨hp1, hp2, hpineq⟩
    refine ⟨hp2, hp1, ?_⟩
    have hcosdiff :
        Real.cos (Real.pi * (p.2 - p.1)) =
          Real.cos (Real.pi * (p.1 - p.2)) := by
      have harg : Real.pi * (p.2 - p.1) = -(Real.pi * (p.1 - p.2)) := by ring
      rw [harg, Real.cos_neg]
    have hcossum :
        Real.cos (Real.pi * (p.2 + p.1)) =
          Real.cos (Real.pi * (p.1 + p.2)) := by
      congr 1
      ring
    simpa [hcosdiff, hcossum] using hpineq
  · intro hp
    rcases hp with ⟨hp1, hp2, hpineq⟩
    refine ⟨hp2, hp1, ?_⟩
    have hcosdiff :
        Real.cos (Real.pi * (p.2 - p.1)) =
          Real.cos (Real.pi * (p.1 - p.2)) := by
      have harg : Real.pi * (p.2 - p.1) = -(Real.pi * (p.1 - p.2)) := by ring
      rw [harg, Real.cos_neg]
    have hcossum :
        Real.cos (Real.pi * (p.2 + p.1)) =
          Real.cos (Real.pi * (p.1 + p.2)) := by
      congr 1
      ring
    simpa [hcosdiff, hcossum] using hpineq

private lemma putnam_2024_a5_scalar_event_centerReflect_iff (r : ℝ) (p : ℝ × ℝ) :
    putnam_2024_a5_centerReflect p ∈ putnam_2024_a5_scalar_event r ↔
      p ∈ putnam_2024_a5_scalar_event r := by
  unfold putnam_2024_a5_centerReflect putnam_2024_a5_scalar_event
  constructor
  · intro hp
    rcases hp with ⟨hp1, hp2, hpineq⟩
    have hp1' : p.1 ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> linarith [hp1.1, hp1.2]
    have hp2' : p.2 ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> linarith [hp2.1, hp2.2]
    refine ⟨hp1', hp2', ?_⟩
    have hcosdiff :
        Real.cos (Real.pi * (p.2 - p.1)) =
          Real.cos (Real.pi * (p.1 - p.2)) := by
      have harg :
          Real.pi * (p.2 - p.1) =
            -(Real.pi * (p.1 - p.2)) := by ring
      rw [harg, Real.cos_neg]
    have hcossum :
        Real.cos (Real.pi * ((1 - p.1) + (1 - p.2))) =
          Real.cos (Real.pi * (p.1 + p.2)) := by
      have harg :
          Real.pi * ((1 - p.1) + (1 - p.2)) =
            2 * Real.pi - Real.pi * (p.1 + p.2) := by ring
      rw [harg, Real.cos_two_pi_sub]
    simpa [hcosdiff, hcossum] using hpineq
  · intro hp
    rcases hp with ⟨hp1, hp2, hpineq⟩
    have hp1' : 1 - p.1 ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> linarith [hp1.1, hp1.2]
    have hp2' : 1 - p.2 ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> linarith [hp2.1, hp2.2]
    refine ⟨hp1', hp2', ?_⟩
    have hcosdiff :
        Real.cos (Real.pi * (p.2 - p.1)) =
          Real.cos (Real.pi * (p.1 - p.2)) := by
      have harg :
          Real.pi * (p.2 - p.1) =
            -(Real.pi * (p.1 - p.2)) := by ring
      rw [harg, Real.cos_neg]
    have hcossum :
        Real.cos (Real.pi * ((1 - p.1) + (1 - p.2))) =
          Real.cos (Real.pi * (p.1 + p.2)) := by
      have harg :
          Real.pi * ((1 - p.1) + (1 - p.2)) =
            2 * Real.pi - Real.pi * (p.1 + p.2) := by ring
      rw [harg, Real.cos_two_pi_sub]
    simpa [hcosdiff, hcossum] using hpineq

private lemma putnam_2024_a5_measurePreserving_swap :
    MeasurePreserving Prod.swap
      (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
  convert (Measure.measurePreserving_swap
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))) using 1

private lemma putnam_2024_a5_swap_preimage_scalar_event_s_le_t_sum_le (r : ℝ) :
    Prod.swap ⁻¹' putnam_2024_a5_scalar_event_s_le_t_sum_le r =
      putnam_2024_a5_scalar_event_t_le_s_sum_le r := by
  ext p
  unfold putnam_2024_a5_scalar_event_s_le_t_sum_le
    putnam_2024_a5_scalar_event_t_le_s_sum_le
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq]
  rw [putnam_2024_a5_scalar_event_swap_iff]
  constructor
  · rintro ⟨hp, hle, hsum⟩
    exact ⟨hp, by simpa using hle, by simpa [Prod.swap, add_comm] using hsum⟩
  · rintro ⟨hp, hle, hsum⟩
    exact ⟨hp, by simpa using hle, by simpa [Prod.swap, add_comm] using hsum⟩

private lemma putnam_2024_a5_scalar_event_t_le_s_sum_le_volume (r : ℝ) :
    volume (putnam_2024_a5_scalar_event_t_le_s_sum_le r) =
      volume (putnam_2024_a5_scalar_event_s_le_t_sum_le r) := by
  rw [← putnam_2024_a5_swap_preimage_scalar_event_s_le_t_sum_le r]
  exact putnam_2024_a5_measurePreserving_swap.measure_preimage
    (putnam_2024_a5_scalar_event_s_le_t_sum_le_measurable r).nullMeasurableSet

private lemma putnam_2024_a5_centerReflect_preimage_scalar_event_s_le_t_sum_le (r : ℝ) :
    putnam_2024_a5_centerReflect ⁻¹' putnam_2024_a5_scalar_event_s_le_t_sum_le r =
      putnam_2024_a5_scalar_event_t_le_s_one_le_sum r := by
  ext p
  unfold putnam_2024_a5_scalar_event_s_le_t_sum_le
    putnam_2024_a5_scalar_event_t_le_s_one_le_sum
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq]
  rw [putnam_2024_a5_scalar_event_centerReflect_iff]
  unfold putnam_2024_a5_centerReflect
  constructor
  · rintro ⟨hp, hle, hsum⟩
    exact ⟨hp, by linarith, by linarith⟩
  · rintro ⟨hp, hle, hsum⟩
    exact ⟨hp, by linarith, by linarith⟩

private lemma putnam_2024_a5_scalar_event_t_le_s_one_le_sum_volume (r : ℝ) :
    volume (putnam_2024_a5_scalar_event_t_le_s_one_le_sum r) =
      volume (putnam_2024_a5_scalar_event_s_le_t_sum_le r) := by
  rw [← putnam_2024_a5_centerReflect_preimage_scalar_event_s_le_t_sum_le r]
  exact putnam_2024_a5_measurePreserving_centerReflect.measure_preimage
    (putnam_2024_a5_scalar_event_s_le_t_sum_le_measurable r).nullMeasurableSet

private lemma putnam_2024_a5_swap_preimage_scalar_event_s_le_t_one_le_sum (r : ℝ) :
    Prod.swap ⁻¹' putnam_2024_a5_scalar_event_s_le_t_one_le_sum r =
      putnam_2024_a5_scalar_event_t_le_s_one_le_sum r := by
  ext p
  unfold putnam_2024_a5_scalar_event_s_le_t_one_le_sum
    putnam_2024_a5_scalar_event_t_le_s_one_le_sum
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq]
  rw [putnam_2024_a5_scalar_event_swap_iff]
  constructor
  · rintro ⟨hp, hle, hsum⟩
    exact ⟨hp, by simpa using hle, by simpa [Prod.swap, add_comm] using hsum⟩
  · rintro ⟨hp, hle, hsum⟩
    exact ⟨hp, by simpa using hle, by simpa [Prod.swap, add_comm] using hsum⟩

private lemma putnam_2024_a5_scalar_event_s_le_t_one_le_sum_volume (r : ℝ) :
    volume (putnam_2024_a5_scalar_event_s_le_t_one_le_sum r) =
      volume (putnam_2024_a5_scalar_event_s_le_t_sum_le r) := by
  have hpre := putnam_2024_a5_measurePreserving_swap.measure_preimage
    (putnam_2024_a5_scalar_event_s_le_t_one_le_sum_measurable r).nullMeasurableSet
  rw [putnam_2024_a5_swap_preimage_scalar_event_s_le_t_one_le_sum] at hpre
  rw [← hpre, putnam_2024_a5_scalar_event_t_le_s_one_le_sum_volume]

private lemma putnam_2024_a5_halfAngleLinear_image_upper_rect_event (r : ℝ) :
    putnam_2024_a5_halfAngleLinear '' putnam_2024_a5_upper_rect_event r =
      putnam_2024_a5_scalar_event_s_le_t_sum_le r := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases q with ⟨θ, φ⟩
    rcases hq with ⟨hrect, hθφ⟩
    rcases hrect with ⟨hθ, hφ, hineq⟩
    change θ ≤ φ at hθφ
    change θ ∈ Set.Icc (0 : ℝ) 1 at hθ
    change φ ∈ Set.Icc (0 : ℝ) 1 at hφ
    have hs0 : 0 ≤ (φ - θ) / 2 := by nlinarith [hθφ]
    have hs1 : (φ - θ) / 2 ≤ 1 := by nlinarith [hθ.1, hφ.2]
    have ht0 : 0 ≤ (φ + θ) / 2 := by nlinarith [hθ.1, hφ.1]
    have ht1 : (φ + θ) / 2 ≤ 1 := by nlinarith [hθ.2, hφ.2]
    have hcosdiff :
        Real.cos (Real.pi * (((φ - θ) / 2) - ((φ + θ) / 2))) =
          Real.cos (Real.pi * θ) := by
      have harg :
          Real.pi * (((φ - θ) / 2) - ((φ + θ) / 2)) =
            -(Real.pi * θ) := by ring
      rw [harg, Real.cos_neg]
    have hcossum :
        Real.cos (Real.pi * (((φ - θ) / 2) + ((φ + θ) / 2))) =
          Real.cos (Real.pi * φ) := by
      congr 1
      ring
    refine ⟨?_, ?_⟩
    · refine ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩, ?_⟩
      simpa [putnam_2024_a5_halfAngleLinear, hcosdiff, hcossum] using hineq
    · constructor
      · simp [putnam_2024_a5_halfAngleLinear]
        nlinarith [hθ.1]
      · simp [putnam_2024_a5_halfAngleLinear]
        nlinarith [hφ.2]
  · intro hp
    rcases hp with ⟨hscalar, htri⟩
    rcases hscalar with ⟨hs, ht, hineq⟩
    rcases htri with ⟨hst, hsum⟩
    let θ : ℝ := p.2 - p.1
    let φ : ℝ := p.1 + p.2
    have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · dsimp [θ]
        linarith
      · dsimp [θ]
        nlinarith [ht.2, hs.1]
    have hφ : φ ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · dsimp [φ]
        nlinarith [hs.1, ht.1]
      · exact hsum
    have hθφ : θ ≤ φ := by
      dsimp [θ, φ]
      nlinarith [hs.1]
    have hcosθ :
        Real.cos (Real.pi * θ) =
          Real.cos (Real.pi * (p.1 - p.2)) := by
      dsimp [θ]
      have harg : Real.pi * (p.2 - p.1) = -(Real.pi * (p.1 - p.2)) := by ring
      rw [harg, Real.cos_neg]
    refine ⟨(θ, φ), ?_, ?_⟩
    · refine ⟨⟨hθ, hφ, ?_⟩, hθφ⟩
      simpa [φ, hcosθ] using hineq
    · ext <;> simp [putnam_2024_a5_halfAngleLinear, θ, φ] <;> ring

private lemma putnam_2024_a5_scalar_event_s_le_t_sum_le_volume (r : ℝ) :
    volume (putnam_2024_a5_scalar_event_s_le_t_sum_le r) =
      ENNReal.ofReal (1 / 2 : ℝ) * volume (putnam_2024_a5_upper_rect_event r) := by
  rw [← putnam_2024_a5_halfAngleLinear_image_upper_rect_event r,
    Measure.addHaar_image_linearMap,
    putnam_2024_a5_halfAngleLinear_det]
  norm_num

private lemma putnam_2024_a5_scalar_event_sum_le_eq_union (r : ℝ) :
    putnam_2024_a5_scalar_event_sum_le r =
      putnam_2024_a5_scalar_event_s_le_t_sum_le r ∪
        putnam_2024_a5_scalar_event_t_le_s_sum_le r := by
  ext p
  unfold putnam_2024_a5_scalar_event_sum_le
    putnam_2024_a5_scalar_event_s_le_t_sum_le
    putnam_2024_a5_scalar_event_t_le_s_sum_le
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union]
  constructor
  · rintro ⟨hp, hsum⟩
    by_cases hle : p.1 ≤ p.2
    · exact Or.inl ⟨hp, hle, hsum⟩
    · exact Or.inr ⟨hp, le_of_lt (lt_of_not_ge hle), hsum⟩
  · rintro (⟨hp, _hle, hsum⟩ | ⟨hp, _hle, hsum⟩) <;> exact ⟨hp, hsum⟩

private lemma putnam_2024_a5_scalar_event_one_le_sum_eq_union (r : ℝ) :
    putnam_2024_a5_scalar_event_one_le_sum r =
      putnam_2024_a5_scalar_event_s_le_t_one_le_sum r ∪
        putnam_2024_a5_scalar_event_t_le_s_one_le_sum r := by
  ext p
  unfold putnam_2024_a5_scalar_event_one_le_sum
    putnam_2024_a5_scalar_event_s_le_t_one_le_sum
    putnam_2024_a5_scalar_event_t_le_s_one_le_sum
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union]
  constructor
  · rintro ⟨hp, hsum⟩
    by_cases hle : p.1 ≤ p.2
    · exact Or.inl ⟨hp, hle, hsum⟩
    · exact Or.inr ⟨hp, le_of_lt (lt_of_not_ge hle), hsum⟩
  · rintro (⟨hp, _hle, hsum⟩ | ⟨hp, _hle, hsum⟩) <;> exact ⟨hp, hsum⟩

private lemma putnam_2024_a5_scalar_event_sum_le_inter_volume_zero (r : ℝ) :
    volume (putnam_2024_a5_scalar_event_s_le_t_sum_le r ∩
      putnam_2024_a5_scalar_event_t_le_s_sum_le r) = 0 := by
  refine measure_mono_null ?_ putnam_2024_a5_diagonal_volume_zero
  intro p hp
  rcases hp with ⟨hpA, hpB⟩
  rcases hpA with ⟨_hscalarA, hleA, _hsumA⟩
  rcases hpB with ⟨_hscalarB, hleB, _hsumB⟩
  exact le_antisymm hleA hleB

private lemma putnam_2024_a5_scalar_event_one_le_sum_inter_volume_zero (r : ℝ) :
    volume (putnam_2024_a5_scalar_event_s_le_t_one_le_sum r ∩
      putnam_2024_a5_scalar_event_t_le_s_one_le_sum r) = 0 := by
  refine measure_mono_null ?_ putnam_2024_a5_diagonal_volume_zero
  intro p hp
  rcases hp with ⟨hpA, hpB⟩
  rcases hpA with ⟨_hscalarA, hleA, _hsumA⟩
  rcases hpB with ⟨_hscalarB, hleB, _hsumB⟩
  exact le_antisymm hleA hleB

private lemma putnam_2024_a5_scalar_event_sum_le_volume (r : ℝ) :
    volume (putnam_2024_a5_scalar_event_sum_le r) =
      volume (putnam_2024_a5_scalar_event_s_le_t_sum_le r) +
        volume (putnam_2024_a5_scalar_event_s_le_t_sum_le r) := by
  rw [putnam_2024_a5_scalar_event_sum_le_eq_union r]
  have h := measure_union_add_inter
    (μ := (volume : Measure (ℝ × ℝ)))
    (s := putnam_2024_a5_scalar_event_s_le_t_sum_le r)
    (t := putnam_2024_a5_scalar_event_t_le_s_sum_le r)
    (putnam_2024_a5_scalar_event_t_le_s_sum_le_measurable r)
  rw [putnam_2024_a5_scalar_event_sum_le_inter_volume_zero,
    putnam_2024_a5_scalar_event_t_le_s_sum_le_volume] at h
  simpa using h

private lemma putnam_2024_a5_scalar_event_one_le_sum_volume (r : ℝ) :
    volume (putnam_2024_a5_scalar_event_one_le_sum r) =
      volume (putnam_2024_a5_scalar_event_s_le_t_sum_le r) +
        volume (putnam_2024_a5_scalar_event_s_le_t_sum_le r) := by
  rw [putnam_2024_a5_scalar_event_one_le_sum_eq_union r]
  have h := measure_union_add_inter
    (μ := (volume : Measure (ℝ × ℝ)))
    (s := putnam_2024_a5_scalar_event_s_le_t_one_le_sum r)
    (t := putnam_2024_a5_scalar_event_t_le_s_one_le_sum r)
    (putnam_2024_a5_scalar_event_t_le_s_one_le_sum_measurable r)
  rw [putnam_2024_a5_scalar_event_one_le_sum_inter_volume_zero,
    putnam_2024_a5_scalar_event_s_le_t_one_le_sum_volume,
    putnam_2024_a5_scalar_event_t_le_s_one_le_sum_volume] at h
  simpa using h

private lemma putnam_2024_a5_scalar_event_eq_sum_union (r : ℝ) :
    putnam_2024_a5_scalar_event r =
      putnam_2024_a5_scalar_event_sum_le r ∪
        putnam_2024_a5_scalar_event_one_le_sum r := by
  ext p
  unfold putnam_2024_a5_scalar_event_sum_le putnam_2024_a5_scalar_event_one_le_sum
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union]
  constructor
  · intro hp
    by_cases hsum : p.1 + p.2 ≤ 1
    · exact Or.inl ⟨hp, hsum⟩
    · exact Or.inr ⟨hp, le_of_lt (lt_of_not_ge hsum)⟩
  · rintro (⟨hp, _hsum⟩ | ⟨hp, _hsum⟩) <;> exact hp

private lemma putnam_2024_a5_scalar_event_sum_inter_volume_zero (r : ℝ) :
    volume (putnam_2024_a5_scalar_event_sum_le r ∩
      putnam_2024_a5_scalar_event_one_le_sum r) = 0 := by
  refine measure_mono_null ?_ putnam_2024_a5_antidiagonal_volume_zero
  intro p hp
  rcases hp with ⟨hpLow, hpHigh⟩
  rcases hpLow with ⟨_hscalarLow, hle⟩
  rcases hpHigh with ⟨_hscalarHigh, hge⟩
  exact le_antisymm hle hge

private lemma putnam_2024_a5_scalar_event_volume_four_first (r : ℝ) :
    volume (putnam_2024_a5_scalar_event r) =
      (volume (putnam_2024_a5_scalar_event_s_le_t_sum_le r) +
        volume (putnam_2024_a5_scalar_event_s_le_t_sum_le r)) +
      (volume (putnam_2024_a5_scalar_event_s_le_t_sum_le r) +
        volume (putnam_2024_a5_scalar_event_s_le_t_sum_le r)) := by
  rw [putnam_2024_a5_scalar_event_eq_sum_union r]
  have h := measure_union_add_inter
    (μ := (volume : Measure (ℝ × ℝ)))
    (s := putnam_2024_a5_scalar_event_sum_le r)
    (t := putnam_2024_a5_scalar_event_one_le_sum r)
    (putnam_2024_a5_scalar_event_one_le_sum_measurable r)
  rw [putnam_2024_a5_scalar_event_sum_inter_volume_zero,
    putnam_2024_a5_scalar_event_sum_le_volume,
    putnam_2024_a5_scalar_event_one_le_sum_volume] at h
  simpa using h

private lemma putnam_2024_a5_scalar_event_volume_eq_rect_event (r : ℝ) :
    volume (putnam_2024_a5_scalar_event r) =
      volume (putnam_2024_a5_rect_event r) := by
  rw [putnam_2024_a5_scalar_event_volume_four_first,
    putnam_2024_a5_rect_event_volume_eq_upper_add_upper,
    putnam_2024_a5_scalar_event_s_le_t_sum_le_volume]
  let U : ℝ≥0∞ := volume (putnam_2024_a5_upper_rect_event r)
  change (ENNReal.ofReal (1 / 2 : ℝ) * U + ENNReal.ofReal (1 / 2 : ℝ) * U) +
      (ENNReal.ofReal (1 / 2 : ℝ) * U + ENNReal.ofReal (1 / 2 : ℝ) * U) = U + U
  let a : ℝ≥0∞ := ENNReal.ofReal (1 / 2 : ℝ)
  have hhalf : a + a = 1 := by
    dsimp [a]
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ (1 / 2 : ℝ))
      (by positivity : 0 ≤ (1 / 2 : ℝ))]
    norm_num
  change (a * U + a * U) + (a * U + a * U) = U + U
  rw [← add_mul, ← add_mul, hhalf]
  rw [show (1 + 1 : ℝ≥0∞) = 2 by norm_num, two_mul]

private lemma putnam_2024_a5_endpoint_intersect_iff_scalar
    (IsIntersecting : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Prop)
    (IsIntersecting_def : ∀ r P Q,
      IsIntersecting r P Q ↔ (line[ℝ,P,Q] : Set (EuclideanSpace ℝ (Fin 2)))
      ∩ Metric.sphere ((WithLp.equiv _ _).symm ![r, 0]) 1 ≠ ∅)
    {s t r : ℝ} (hsin : Real.sin (Real.pi * (s - t)) ≠ 0) :
    IsIntersecting r (putnam_2024_a5_endpoint s) (putnam_2024_a5_endpoint t) ↔
      (9 * Real.cos (Real.pi * (s - t)) -
          r * Real.cos (Real.pi * (s + t))) ^ 2 ≤ 1 := by
  rw [putnam_2024_a5_isIntersecting_iff_exists_lineMap IsIntersecting IsIntersecting_def]
  exact putnam_2024_a5_endpoint_exists_lineMap_dist_one_iff hsin

private lemma putnam_2024_a5_prob_intersect_endpoint
    (IsIntersecting : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Prop)
    (ProbIntersect : ℝ → ℝ≥0∞)
    (ProbIntersect_def : ∀ r,
      ProbIntersect r = volume {(s, t) : ℝ × ℝ | s ∈ Set.Icc 0 1 ∧ t ∈ Set.Icc 0 1 ∧
        IsIntersecting r
          ((WithLp.equiv _ _).symm ![9 * Real.cos (2 * Real.pi * s),
            9 * Real.sin (2 * Real.pi * s)])
          ((WithLp.equiv _ _).symm ![9 * Real.cos (2 * Real.pi * t),
            9 * Real.sin (2 * Real.pi * t)]) })
    (r : ℝ) :
    ProbIntersect r = volume {(s, t) : ℝ × ℝ | s ∈ Set.Icc 0 1 ∧ t ∈ Set.Icc 0 1 ∧
      IsIntersecting r (putnam_2024_a5_endpoint s) (putnam_2024_a5_endpoint t)} := by
  simpa [putnam_2024_a5_endpoint] using ProbIntersect_def r

private lemma putnam_2024_a5_prob_intersect_scalar
    (IsIntersecting : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Prop)
    (IsIntersecting_def : ∀ r P Q,
      IsIntersecting r P Q ↔ (line[ℝ,P,Q] : Set (EuclideanSpace ℝ (Fin 2)))
      ∩ Metric.sphere ((WithLp.equiv _ _).symm ![r, 0]) 1 ≠ ∅)
    (ProbIntersect : ℝ → ℝ≥0∞)
    (ProbIntersect_def : ∀ r,
      ProbIntersect r = volume {(s, t) : ℝ × ℝ | s ∈ Set.Icc 0 1 ∧ t ∈ Set.Icc 0 1 ∧
        IsIntersecting r
          ((WithLp.equiv _ _).symm ![9 * Real.cos (2 * Real.pi * s),
            9 * Real.sin (2 * Real.pi * s)])
          ((WithLp.equiv _ _).symm ![9 * Real.cos (2 * Real.pi * t),
            9 * Real.sin (2 * Real.pi * t)]) })
    (r : ℝ) :
    ProbIntersect r = volume (putnam_2024_a5_scalar_event r) := by
  rw [putnam_2024_a5_prob_intersect_endpoint IsIntersecting ProbIntersect ProbIntersect_def]
  apply measure_congr
  rw [ae_eq_set]
  constructor
  · refine measure_mono_null ?_ putnam_2024_a5_degenerate_endpoint_volume_zero
    intro p hp
    rcases hp with ⟨hp_endpoint, hp_not_scalar⟩
    rcases hp_endpoint with ⟨hs, ht, hinter⟩
    refine ⟨hs, ht, ?_⟩
    by_contra hsin
    apply hp_not_scalar
    exact ⟨hs, ht,
      (putnam_2024_a5_endpoint_intersect_iff_scalar IsIntersecting IsIntersecting_def hsin).mp
        hinter⟩
  · refine measure_mono_null ?_ putnam_2024_a5_degenerate_endpoint_volume_zero
    intro p hp
    rcases hp with ⟨hp_scalar, hp_not_endpoint⟩
    rcases hp_scalar with ⟨hs, ht, hineq⟩
    refine ⟨hs, ht, ?_⟩
    by_contra hsin
    apply hp_not_endpoint
    exact ⟨hs, ht,
      (putnam_2024_a5_endpoint_intersect_iff_scalar IsIntersecting IsIntersecting_def hsin).mpr
        hineq⟩

private lemma putnam_2024_a5_prob_intersect_rect
    (IsIntersecting : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Prop)
    (IsIntersecting_def : ∀ r P Q,
      IsIntersecting r P Q ↔ (line[ℝ,P,Q] : Set (EuclideanSpace ℝ (Fin 2)))
      ∩ Metric.sphere ((WithLp.equiv _ _).symm ![r, 0]) 1 ≠ ∅)
    (ProbIntersect : ℝ → ℝ≥0∞)
    (ProbIntersect_def : ∀ r,
      ProbIntersect r = volume {(s, t) : ℝ × ℝ | s ∈ Set.Icc 0 1 ∧ t ∈ Set.Icc 0 1 ∧
        IsIntersecting r
          ((WithLp.equiv _ _).symm ![9 * Real.cos (2 * Real.pi * s),
            9 * Real.sin (2 * Real.pi * s)])
          ((WithLp.equiv _ _).symm ![9 * Real.cos (2 * Real.pi * t),
            9 * Real.sin (2 * Real.pi * t)]) })
    (r : ℝ) :
    ProbIntersect r = volume (putnam_2024_a5_rect_event r) := by
  rw [putnam_2024_a5_prob_intersect_scalar
    IsIntersecting IsIntersecting_def ProbIntersect ProbIntersect_def r,
    putnam_2024_a5_scalar_event_volume_eq_rect_event]

private lemma putnam_2024_a5_target_from_strict_min
    (ProbIntersect : ℝ → ℝ≥0∞)
    (hmin : ∀ x ∈ Set.Icc (0 : ℝ) 8, ProbIntersect 0 ≤ ProbIntersect x)
    (hstrict : ∀ x ∈ Set.Icc (0 : ℝ) 8, x ≠ 0 → ProbIntersect 0 < ProbIntersect x) :
    {r | r ∈ Set.Icc 0 8 ∧ ProbIntersect r = ⨅ x ∈ Set.Icc 0 8, ProbIntersect x} =
      putnam_2024_a5_solution := by
  rw [putnam_2024_a5_unique_minimizer_set ProbIntersect hmin hstrict]
/--
Consider a circle $\Omega$ with radius $9$ and center at the origin $(0, 0)$ and a disk $\Delta$ with radius $1$ and center at $(r, 0)$ where $0 \le r \le 8$. Two points $P$ and $Q$ are chosen independently and uniformly at random
on $\Omega$. Which value(s) of $r$ minimize the probability that the chord $\overline{PQ}$ intersects $\Delta$?
-/
theorem putnam_2024_a5
    (IsIntersecting : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Prop)
    (IsIntersecting_def : ∀ r P Q,
      IsIntersecting r P Q ↔ (line[ℝ,P,Q] : Set (EuclideanSpace ℝ (Fin 2)))
      ∩ Metric.sphere ((WithLp.equiv _ _).symm ![r, 0]) 1 ≠ ∅)
    (ProbIntersect : ℝ → ℝ≥0∞)
    (ProbIntersect_def : ∀ r,
      ProbIntersect r = volume {(s, t) : ℝ × ℝ | s ∈ Set.Icc 0 1 ∧ t ∈ Set.Icc 0 1 ∧
        IsIntersecting r
          ((WithLp.equiv _ _).symm ![9 * Real.cos (2 * Real.pi * s), 9 * Real.sin (2 * Real.pi * s)])
          ((WithLp.equiv _ _).symm ![9 * Real.cos (2 * Real.pi * t), 9 * Real.sin (2 * Real.pi * t)]) }) :
    {r | r ∈ Set.Icc 0 8 ∧ ProbIntersect r = ⨅ x ∈ Set.Icc 0 8, ProbIntersect x} =
      putnam_2024_a5_solution :=
  putnam_2024_a5_target_from_strict_min ProbIntersect
    (by
      intro x hx
      rw [putnam_2024_a5_prob_intersect_rect
        IsIntersecting IsIntersecting_def ProbIntersect ProbIntersect_def 0,
        putnam_2024_a5_prob_intersect_rect
          IsIntersecting IsIntersecting_def ProbIntersect ProbIntersect_def x]
      exact putnam_2024_a5_rect_event_volume_mono_of_zero hx)
    (by
      intro x hx hxne
      have hx0 : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxne)
      rw [putnam_2024_a5_prob_intersect_rect
        IsIntersecting IsIntersecting_def ProbIntersect ProbIntersect_def 0,
        putnam_2024_a5_prob_intersect_rect
          IsIntersecting IsIntersecting_def ProbIntersect ProbIntersect_def x]
      exact putnam_2024_a5_rect_event_volume_strict_of_zero hx0 hx.2)
