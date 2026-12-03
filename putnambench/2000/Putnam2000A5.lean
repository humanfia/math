import Mathlib

open Topology Filter

set_option maxHeartbeats 800000

private lemma putnam_2000_a5_gram
    (x1 y1 x2 y2 u v : ℝ) :
    (x1 * y2 - y1 * x2) ^ 2 * (u ^ 2 + v ^ 2) =
      (x1 ^ 2 + y1 ^ 2) * (u * x2 + v * y2) ^ 2 -
        2 * (x1 * x2 + y1 * y2) * (u * x1 + v * y1) * (u * x2 + v * y2) +
          (x2 ^ 2 + y2 ^ 2) * (u * x1 + v * y1) ^ 2 := by
  ring

private lemma putnam_2000_a5_subst
    (x1 y1 x2 y2 u v : ℝ)
    (h1 : x1 ^ 2 + y1 ^ 2 = 2 * (u * x1 + v * y1))
    (h2 : x2 ^ 2 + y2 ^ 2 = 2 * (u * x2 + v * y2)) :
    4 * ((x1 ^ 2 + y1 ^ 2) * (u * x2 + v * y2) ^ 2 -
      2 * (x1 * x2 + y1 * y2) * (u * x1 + v * y1) * (u * x2 + v * y2) +
        (x2 ^ 2 + y2 ^ 2) * (u * x1 + v * y1) ^ 2) =
      (x1 ^ 2 + y1 ^ 2) * (x2 ^ 2 + y2 ^ 2) *
        ((x1 - x2) ^ 2 + (y1 - y2) ^ 2) := by
  calc
    4 * ((x1 ^ 2 + y1 ^ 2) * (u * x2 + v * y2) ^ 2 -
      2 * (x1 * x2 + y1 * y2) * (u * x1 + v * y1) * (u * x2 + v * y2) +
        (x2 ^ 2 + y2 ^ 2) * (u * x1 + v * y1) ^ 2)
        = (x1 ^ 2 + y1 ^ 2) * (x2 ^ 2 + y2 ^ 2) *
            ((x1 ^ 2 + y1 ^ 2) + (x2 ^ 2 + y2 ^ 2) -
              2 * (x1 * x2 + y1 * y2)) := by
          rw [h1, h2]
          ring
    _ = (x1 ^ 2 + y1 ^ 2) * (x2 ^ 2 + y2 ^ 2) *
          ((x1 - x2) ^ 2 + (y1 - y2) ^ 2) := by
        ring

private lemma putnam_2000_a5_circle_det_identity
    (r x1 y1 x2 y2 u v : ℝ)
    (h1 : x1 ^ 2 + y1 ^ 2 = 2 * (u * x1 + v * y1))
    (h2 : x2 ^ 2 + y2 ^ 2 = 2 * (u * x2 + v * y2))
    (hr : u ^ 2 + v ^ 2 = r ^ 2) :
    4 * (x1 * y2 - y1 * x2) ^ 2 * r ^ 2 =
      (x1 ^ 2 + y1 ^ 2) * (x2 ^ 2 + y2 ^ 2) *
        ((x1 - x2) ^ 2 + (y1 - y2) ^ 2) := by
  calc
    4 * (x1 * y2 - y1 * x2) ^ 2 * r ^ 2 =
        4 * ((x1 * y2 - y1 * x2) ^ 2 * (u ^ 2 + v ^ 2)) := by
      rw [hr]
      ring
    _ = 4 * ((x1 ^ 2 + y1 ^ 2) * (u * x2 + v * y2) ^ 2 -
          2 * (x1 * x2 + y1 * y2) * (u * x1 + v * y1) * (u * x2 + v * y2) +
            (x2 ^ 2 + y2 ^ 2) * (u * x1 + v * y1) ^ 2) := by
        rw [putnam_2000_a5_gram]
    _ = (x1 ^ 2 + y1 ^ 2) * (x2 ^ 2 + y2 ^ 2) *
          ((x1 - x2) ^ 2 + (y1 - y2) ^ 2) := by
        exact putnam_2000_a5_subst x1 y1 x2 y2 u v h1 h2

private lemma putnam_2000_a5_int_cast_sq_ge_one (k : ℤ) (hk : k ≠ 0) :
    (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
  have hkabs_int : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
  have hkabs_real : (1 : ℝ) ≤ |(k : ℝ)| := by
    exact_mod_cast hkabs_int
  have hsqabs : (1 : ℝ) ≤ |(k : ℝ)| ^ 2 := by
    nlinarith [abs_nonneg (k : ℝ)]
  simpa [sq_abs] using hsqabs

private lemma putnam_2000_a5_sq_lt_sq_of_nonneg_of_lt {a t : ℝ}
    (ha0 : 0 ≤ a) (hat : a < t) :
    a ^ 2 < t ^ 2 := by
  nlinarith

private lemma putnam_2000_a5_product_sq_lt
    {a b c t r : ℝ}
    (ha : a ^ 2 < t ^ 2) (hb : b ^ 2 < t ^ 2) (hc : c ^ 2 < t ^ 2)
    (ht6 : t ^ 6 = r ^ 2) :
    a ^ 2 * b ^ 2 * c ^ 2 < r ^ 2 := by
  have hprod : a ^ 2 * b ^ 2 * c ^ 2 < (t ^ 2) * (t ^ 2) * (t ^ 2) := by
    gcongr
  calc
    a ^ 2 * b ^ 2 * c ^ 2 < (t ^ 2) * (t ^ 2) * (t ^ 2) := hprod
    _ = t ^ 6 := by ring
    _ = r ^ 2 := ht6

private lemma putnam_2000_a5_det_lower
    {D r sideProd : ℝ}
    (hdet : 4 * D ^ 2 * r ^ 2 = sideProd)
    (hDsq : (1 : ℝ) ≤ D ^ 2) :
    4 * r ^ 2 ≤ sideProd := by
  rw [← hdet]
  nlinarith [sq_nonneg r]

private lemma putnam_2000_a5_sqdist
    (r : ℝ) (z q : EuclideanSpace ℝ (Fin 2))
    (hq : q ∈ Metric.sphere z r) :
    (q 0 - z 0) ^ 2 + (q 1 - z 1) ^ 2 = r ^ 2 := by
  have hdist : dist q z = r := by
    simpa [Metric.mem_sphere] using hq
  have hsq := congrArg (fun t : ℝ => t ^ 2) hdist
  change dist q z ^ 2 = r ^ 2 at hsq
  rw [EuclideanSpace.dist_sq_eq] at hsq
  simp [Fin.sum_univ_two, Real.dist_eq] at hsq
  nlinarith

private lemma putnam_2000_a5_center_sq
    (r : ℝ) (z a : EuclideanSpace ℝ (Fin 2))
    (ha : a ∈ Metric.sphere z r) :
    (z 0 - a 0) ^ 2 + (z 1 - a 1) ^ 2 = r ^ 2 := by
  have h := putnam_2000_a5_sqdist r z a ha
  nlinarith

private lemma putnam_2000_a5_chord_dot
    (r : ℝ) (z a b : EuclideanSpace ℝ (Fin 2))
    (ha : a ∈ Metric.sphere z r) (hb : b ∈ Metric.sphere z r) :
    (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 =
      2 * ((z 0 - a 0) * (b 0 - a 0) + (z 1 - a 1) * (b 1 - a 1)) := by
  have ha' := putnam_2000_a5_sqdist r z a ha
  have hb' := putnam_2000_a5_sqdist r z b hb
  nlinarith

private lemma putnam_2000_a5_dist_sq
    (a b : EuclideanSpace ℝ (Fin 2)) :
    dist a b ^ 2 = (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [Fin.sum_univ_two, Real.dist_eq]
  ring

private lemma putnam_2000_a5_dist_sq_sub_base
    (a b c : EuclideanSpace ℝ (Fin 2)) :
    dist b c ^ 2 =
      ((b 0 - a 0) - (c 0 - a 0)) ^ 2 + ((b 1 - a 1) - (c 1 - a 1)) ^ 2 := by
  have h := putnam_2000_a5_dist_sq b c
  nlinarith

private lemma putnam_2000_a5_det_int
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (pint : ∀ n i, p n i = round (p n i)) :
    (p 1 0 - p 0 0) * (p 2 1 - p 0 1) -
        (p 1 1 - p 0 1) * (p 2 0 - p 0 0) =
      (((round (p 1 0) - round (p 0 0)) * (round (p 2 1) - round (p 0 1)) -
        (round (p 1 1) - round (p 0 1)) * (round (p 2 0) - round (p 0 0)) : ℤ) : ℝ) := by
  rw [pint 1 0, pint 0 0, pint 2 1, pint 0 1, pint 1 1, pint 2 0]
  norm_num

/--
Three distinct points with integer coordinates lie in the plane on a circle of radius $r>0$. Show that two of these points are separated by a distance of at least $r^{1/3}$.
-/
theorem putnam_2000_a5
  (r : ℝ)
  (z : EuclideanSpace ℝ (Fin 2))
  (p : Fin 3 → (EuclideanSpace ℝ (Fin 2)))
  (rpos : r > 0)
  (pdiff : ∀ n m, (n ≠ m) → (p n ≠ p m))
  (pint : ∀ n i, p n i = round (p n i))
  (pcirc : ∀ n, p n ∈ Metric.sphere z r) :
  ∃ n m, (n ≠ m) ∧ (dist (p n) (p m) ≥ r ^ ((1 : ℝ) / 3)) :=
by
  classical
  by_contra! hclose
  let x1 : ℝ := p 1 0 - p 0 0
  let y1 : ℝ := p 1 1 - p 0 1
  let x2 : ℝ := p 2 0 - p 0 0
  let y2 : ℝ := p 2 1 - p 0 1
  let u : ℝ := z 0 - p 0 0
  let v : ℝ := z 1 - p 0 1
  let D : ℝ := x1 * y2 - y1 * x2
  let sideProd : ℝ := dist (p 0) (p 1) ^ 2 * dist (p 0) (p 2) ^ 2 *
    dist (p 1) (p 2) ^ 2
  have hcenter : u ^ 2 + v ^ 2 = r ^ 2 := by
    simpa [u, v] using putnam_2000_a5_center_sq r z (p 0) (pcirc 0)
  have h1 : x1 ^ 2 + y1 ^ 2 = 2 * (u * x1 + v * y1) := by
    simpa [x1, y1, u, v] using putnam_2000_a5_chord_dot r z (p 0) (p 1) (pcirc 0) (pcirc 1)
  have h2 : x2 ^ 2 + y2 ^ 2 = 2 * (u * x2 + v * y2) := by
    simpa [x2, y2, u, v] using putnam_2000_a5_chord_dot r z (p 0) (p 2) (pcirc 0) (pcirc 2)
  have hdetCoord :
      4 * D ^ 2 * r ^ 2 =
        (x1 ^ 2 + y1 ^ 2) * (x2 ^ 2 + y2 ^ 2) *
          ((x1 - x2) ^ 2 + (y1 - y2) ^ 2) := by
    simpa [D] using putnam_2000_a5_circle_det_identity r x1 y1 x2 y2 u v h1 h2 hcenter
  have hside01 : dist (p 0) (p 1) ^ 2 = x1 ^ 2 + y1 ^ 2 := by
    simpa [x1, y1] using putnam_2000_a5_dist_sq (p 0) (p 1)
  have hside02 : dist (p 0) (p 2) ^ 2 = x2 ^ 2 + y2 ^ 2 := by
    simpa [x2, y2] using putnam_2000_a5_dist_sq (p 0) (p 2)
  have hside12 :
      dist (p 1) (p 2) ^ 2 = (x1 - x2) ^ 2 + (y1 - y2) ^ 2 := by
    simpa [x1, y1, x2, y2] using putnam_2000_a5_dist_sq_sub_base (p 0) (p 1) (p 2)
  have hdet :
      4 * D ^ 2 * r ^ 2 = sideProd := by
    dsimp [sideProd]
    rw [hside01, hside02, hside12]
    exact hdetCoord
  let k : ℤ :=
    (round (p 1 0) - round (p 0 0)) * (round (p 2 1) - round (p 0 1)) -
      (round (p 1 1) - round (p 0 1)) * (round (p 2 0) - round (p 0 0))
  have hDint : D = (k : ℝ) := by
    simpa [D, k, x1, y1, x2, y2] using putnam_2000_a5_det_int p pint
  have h01pos : 0 < dist (p 0) (p 1) := dist_pos.mpr (pdiff 0 1 (by decide))
  have h02pos : 0 < dist (p 0) (p 2) := dist_pos.mpr (pdiff 0 2 (by decide))
  have h12pos : 0 < dist (p 1) (p 2) := dist_pos.mpr (pdiff 1 2 (by decide))
  have hDne : D ≠ 0 := by
    intro hD0
    have hprod0 : sideProd = 0 := by
      simpa [hD0] using hdet.symm
    have hprodpos : 0 < sideProd := by
      dsimp [sideProd]
      positivity
    exact (ne_of_gt hprodpos) hprod0
  have hDsq : (1 : ℝ) ≤ D ^ 2 := by
    have hkne : k ≠ 0 := by
      intro hk
      apply hDne
      simp [hDint, hk]
    rw [hDint]
    exact putnam_2000_a5_int_cast_sq_ge_one k hkne
  let t : ℝ := r ^ ((1 : ℝ) / 3)
  have htpos : 0 < t := by
    dsimp [t]
    exact Real.rpow_pos_of_pos rpos _
  have ht6 : t ^ 6 = r ^ 2 := by
    dsimp [t]
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul rpos.le]
    norm_num
  have h01lt : dist (p 0) (p 1) < t := hclose 0 1 (by decide)
  have h02lt : dist (p 0) (p 2) < t := hclose 0 2 (by decide)
  have h12lt : dist (p 1) (p 2) < t := hclose 1 2 (by decide)
  have hupper : sideProd < r ^ 2 := by
    have h01sq : dist (p 0) (p 1) ^ 2 < t ^ 2 :=
      putnam_2000_a5_sq_lt_sq_of_nonneg_of_lt dist_nonneg h01lt
    have h02sq : dist (p 0) (p 2) ^ 2 < t ^ 2 :=
      putnam_2000_a5_sq_lt_sq_of_nonneg_of_lt dist_nonneg h02lt
    have h12sq : dist (p 1) (p 2) ^ 2 < t ^ 2 :=
      putnam_2000_a5_sq_lt_sq_of_nonneg_of_lt dist_nonneg h12lt
    dsimp [sideProd]
    exact putnam_2000_a5_product_sq_lt h01sq h02sq h12sq ht6
  have hlower : 4 * r ^ 2 ≤ sideProd := putnam_2000_a5_det_lower hdet hDsq
  nlinarith [sq_pos_of_pos rpos]
