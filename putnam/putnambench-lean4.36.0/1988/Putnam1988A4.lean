import Mathlib

open Set Filter Topology

-- (True, False)
/--
\begin{enumerate}
\item[(a)] If every point of the plane is painted one of three colors, do there necessarily exist two points of the same color exactly one inch apart?
\item[(b)] What if ``three'' is replaced by ``nine''?
\end{enumerate}
-/
theorem putnam_1988_a4
    (p : ℕ → Prop)
    (hp : ∀ n, p n ↔
      ∀ color : (EuclideanSpace ℝ (Fin 2)) → Fin n,
        ∃ p q : EuclideanSpace ℝ (Fin 2),
          color p = color q ∧ dist p q = 1) :
    (let (a, b) := ((True, False) : Prop × Prop ); (p 3 ↔ a) ∧ (p 9 ↔ b)) := by
  have hp3 : p 3 := by
    refine (hp 3).2 ?_
    intro color
    by_contra hnone
    let pt : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun x y => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]
    let O : EuclideanSpace ℝ (Fin 2) := pt 0 0
    let X : EuclideanSpace ℝ (Fin 2) := pt (Real.sqrt 3) 0
    let A : EuclideanSpace ℝ (Fin 2) := pt (Real.sqrt 3 / 2) (1 / 2)
    let B : EuclideanSpace ℝ (Fin 2) := pt (Real.sqrt 3 / 2) (-(1 / 2))
    let Y : EuclideanSpace ℝ (Fin 2) := pt (5 * Real.sqrt 3 / 6) (Real.sqrt 33 / 6)
    let C : EuclideanSpace ℝ (Fin 2) :=
      pt ((5 * Real.sqrt 3 - Real.sqrt 11) / 12) ((Real.sqrt 33 + 5) / 12)
    let D : EuclideanSpace ℝ (Fin 2) :=
      pt ((5 * Real.sqrt 3 + Real.sqrt 11) / 12) ((Real.sqrt 33 - 5) / 12)
    have hsqrt33 : Real.sqrt 33 = Real.sqrt 3 * Real.sqrt 11 := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have dist_pt_eq_one {x1 y1 x2 y2 : ℝ}
        (h : (x1 - x2)^2 + (y1 - y2)^2 = 1) :
        dist (pt x1 y1) (pt x2 y2) = 1 := by
      rw [EuclideanSpace.dist_eq]
      simp [pt, EuclideanSpace.equiv, Real.dist_eq, sq_abs]
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h
    have hOA : dist O A = 1 := by
      apply dist_pt_eq_one
      ring_nf
      rw [Real.sq_sqrt]
      norm_num
      norm_num
    have hOB : dist O B = 1 := by
      apply dist_pt_eq_one
      ring_nf
      rw [Real.sq_sqrt]
      norm_num
      norm_num
    have hXA : dist X A = 1 := by
      apply dist_pt_eq_one
      ring_nf
      rw [Real.sq_sqrt]
      norm_num
      norm_num
    have hXB : dist X B = 1 := by
      apply dist_pt_eq_one
      ring_nf
      rw [Real.sq_sqrt]
      norm_num
      norm_num
    have hAB : dist A B = 1 := by
      apply dist_pt_eq_one
      norm_num
    have hXY : dist X Y = 1 := by
      apply dist_pt_eq_one
      ring_nf
      rw [Real.sq_sqrt, Real.sq_sqrt]
      norm_num
      all_goals norm_num
    have hOC : dist O C = 1 := by
      apply dist_pt_eq_one
      ring_nf
      rw [Real.sq_sqrt, Real.sq_sqrt, Real.sq_sqrt]
      · rw [← hsqrt33]
        ring
      all_goals norm_num
    have hOD : dist O D = 1 := by
      apply dist_pt_eq_one
      ring_nf
      rw [Real.sq_sqrt, Real.sq_sqrt, Real.sq_sqrt]
      · rw [← hsqrt33]
        ring
      all_goals norm_num
    have hYC : dist Y C = 1 := by
      apply dist_pt_eq_one
      ring_nf
      rw [Real.sq_sqrt, Real.sq_sqrt, Real.sq_sqrt]
      · rw [← hsqrt33]
        ring
      all_goals norm_num
    have hYD : dist Y D = 1 := by
      apply dist_pt_eq_one
      ring_nf
      rw [Real.sq_sqrt, Real.sq_sqrt, Real.sq_sqrt]
      · rw [← hsqrt33]
        ring
      all_goals norm_num
    have hCD : dist C D = 1 := by
      apply dist_pt_eq_one
      ring_nf
      rw [Real.sq_sqrt]
      norm_num
      norm_num
    have no_same {P Q : EuclideanSpace ℝ (Fin 2)} (hd : dist P Q = 1) : color P ≠ color Q := by
      intro hc
      exact hnone ⟨P, Q, hc, hd⟩
    have fin3_forced : ∀ a b x y : Fin 3,
        a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → x = y := by
      decide
    have hOX : color O = color X := by
      exact fin3_forced (color A) (color B) (color O) (color X)
        (no_same hAB) (no_same hOA) (no_same hOB) (no_same hXA) (no_same hXB)
    have hOY : color O = color Y := by
      exact fin3_forced (color C) (color D) (color O) (color Y)
        (no_same hCD) (no_same hOC) (no_same hOD) (no_same hYC) (no_same hYD)
    exact hnone ⟨X, Y, hOX.symm.trans hOY, hXY⟩
  have hp9_false : ¬ p 9 := by
    intro hp9
    have hprop := (hp 9).1 hp9
    let idx : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℤ :=
      fun x i => Int.floor ((3 / 2 : ℝ) * x i)
    let res3 : ℤ → Fin 3 := fun z =>
      ⟨(z % 3).toNat, by
        rw [Int.toNat_lt (Int.emod_nonneg z (by norm_num : (3 : ℤ) ≠ 0))]
        exact Int.emod_lt_of_pos z (by norm_num : (0 : ℤ) < 3)⟩
    have res3_eq_emod {a b : ℤ} (h : res3 a = res3 b) : a % 3 = b % 3 := by
      have hval := congrArg Fin.val h
      dsimp [res3] at hval
      have hcast : ((a % 3).toNat : ℤ) = ((b % 3).toNat : ℤ) := by
        exact_mod_cast hval
      rw [Int.toNat_of_nonneg (Int.emod_nonneg a (by norm_num : (3 : ℤ) ≠ 0)),
          Int.toNat_of_nonneg (Int.emod_nonneg b (by norm_num : (3 : ℤ) ≠ 0))] at hcast
      exact hcast
    have same_cell_dist_lt {x y : ℝ}
        (hfloor : Int.floor ((3 / 2 : ℝ) * x) = Int.floor ((3 / 2 : ℝ) * y)) :
        dist x y < 2 / 3 := by
      let k : ℤ := Int.floor ((3 / 2 : ℝ) * x)
      have hxle : (k : ℝ) ≤ (3 / 2 : ℝ) * x := by
        change ((Int.floor ((3 / 2 : ℝ) * x) : ℤ) : ℝ) ≤ (3 / 2 : ℝ) * x
        exact Int.floor_le ((3 / 2 : ℝ) * x)
      have hxlt : (3 / 2 : ℝ) * x < (k : ℝ) + 1 := by
        change (3 / 2 : ℝ) * x < ((Int.floor ((3 / 2 : ℝ) * x) : ℤ) : ℝ) + 1
        exact Int.lt_floor_add_one ((3 / 2 : ℝ) * x)
      have hyle : (k : ℝ) ≤ (3 / 2 : ℝ) * y := by
        have hy := Int.floor_le ((3 / 2 : ℝ) * y)
        rw [← hfloor] at hy
        simpa [k] using hy
      have hylt : (3 / 2 : ℝ) * y < (k : ℝ) + 1 := by
        have hy := Int.lt_floor_add_one ((3 / 2 : ℝ) * y)
        rw [← hfloor] at hy
        simpa [k] using hy
      have h_abs_scaled : |(3 / 2 : ℝ) * (x - y)| < 1 := by
        rw [abs_lt]
        constructor <;> nlinarith
      have hscale_pos : 0 < (3 / 2 : ℝ) := by norm_num
      have h_abs : |x - y| < 2 / 3 := by
        have hrewrite : |(3 / 2 : ℝ) * (x - y)| = (3 / 2 : ℝ) * |x - y| := by
          rw [abs_mul, abs_of_pos hscale_pos]
        rw [hrewrite] at h_abs_scaled
        nlinarith
      simpa [Real.dist_eq] using h_abs
    have separated_cell_dist_gt_one {x y : ℝ}
        (hmod : Int.floor ((3 / 2 : ℝ) * x) % 3 = Int.floor ((3 / 2 : ℝ) * y) % 3)
        (hne : Int.floor ((3 / 2 : ℝ) * x) ≠ Int.floor ((3 / 2 : ℝ) * y)) :
        1 < dist x y := by
      let k : ℤ := Int.floor ((3 / 2 : ℝ) * x)
      let l : ℤ := Int.floor ((3 / 2 : ℝ) * y)
      have hxle : (k : ℝ) ≤ (3 / 2 : ℝ) * x := by
        change ((Int.floor ((3 / 2 : ℝ) * x) : ℤ) : ℝ) ≤ (3 / 2 : ℝ) * x
        exact Int.floor_le ((3 / 2 : ℝ) * x)
      have hxlt : (3 / 2 : ℝ) * x < (k : ℝ) + 1 := by
        change (3 / 2 : ℝ) * x < ((Int.floor ((3 / 2 : ℝ) * x) : ℤ) : ℝ) + 1
        exact Int.lt_floor_add_one ((3 / 2 : ℝ) * x)
      have hyle : (l : ℝ) ≤ (3 / 2 : ℝ) * y := by
        change ((Int.floor ((3 / 2 : ℝ) * y) : ℤ) : ℝ) ≤ (3 / 2 : ℝ) * y
        exact Int.floor_le ((3 / 2 : ℝ) * y)
      have hylt : (3 / 2 : ℝ) * y < (l : ℝ) + 1 := by
        change (3 / 2 : ℝ) * y < ((Int.floor ((3 / 2 : ℝ) * y) : ℤ) : ℝ) + 1
        exact Int.lt_floor_add_one ((3 / 2 : ℝ) * y)
      have hmodkl : k % 3 = l % 3 := by simpa [k, l] using hmod
      have hnekl : k ≠ l := by simpa [k, l] using hne
      rcases lt_or_gt_of_ne hnekl with hlt | hgt
      · have hgap : k + 3 ≤ l := by
          have hzero : (k - l) % 3 = 0 := (Int.emod_eq_emod_iff_emod_sub_eq_zero).1 hmodkl
          have hdiv : (3 : ℤ) ∣ k - l := Int.dvd_of_emod_eq_zero hzero
          omega
        have hgapR : (k : ℝ) + 3 ≤ (l : ℝ) := by exact_mod_cast hgap
        have hscaled : 2 < (3 / 2 : ℝ) * (y - x) := by nlinarith
        have hyx : 1 < y - x := by nlinarith
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (lt_trans zero_lt_one hyx)]
        exact hyx
      · have hgap : l + 3 ≤ k := by
          have hzero : (k - l) % 3 = 0 := (Int.emod_eq_emod_iff_emod_sub_eq_zero).1 hmodkl
          have hdiv : (3 : ℤ) ∣ k - l := Int.dvd_of_emod_eq_zero hzero
          omega
        have hgapR : (l : ℝ) + 3 ≤ (k : ℝ) := by exact_mod_cast hgap
        have hscaled : 2 < (3 / 2 : ℝ) * (x - y) := by nlinarith
        have hxy : 1 < x - y := by nlinarith
        rw [Real.dist_eq, abs_of_pos (lt_trans zero_lt_one hxy)]
        exact hxy
    let color : EuclideanSpace ℝ (Fin 2) → Fin 9 :=
      fun x => finProdFinEquiv (res3 (idx x 0), res3 (idx x 1))
    obtain ⟨x, y, hcolor, hdist⟩ := hprop color
    have hpair : (res3 (idx x 0), res3 (idx x 1)) =
        (res3 (idx y 0), res3 (idx y 1)) := by
      exact finProdFinEquiv.injective (by simpa [color] using hcolor)
    have hmod0 : idx x 0 % 3 = idx y 0 % 3 := res3_eq_emod (congrArg Prod.fst hpair)
    have hmod1 : idx x 1 % 3 = idx y 1 % 3 := res3_eq_emod (congrArg Prod.snd hpair)
    have hcoord0le : dist (x 0) (y 0) ≤ 1 := by
      simpa [hdist] using (PiLp.dist_apply_le x y (0 : Fin 2))
    have hcoord1le : dist (x 1) (y 1) ≤ 1 := by
      simpa [hdist] using (PiLp.dist_apply_le x y (1 : Fin 2))
    have hfloor0 : idx x 0 = idx y 0 := by
      by_contra hne
      have hfar : 1 < dist (x 0) (y 0) := by
        exact separated_cell_dist_gt_one (by simpa [idx] using hmod0) (by simpa [idx] using hne)
      exact (not_lt_of_ge hcoord0le) hfar
    have hfloor1 : idx x 1 = idx y 1 := by
      by_contra hne
      have hfar : 1 < dist (x 1) (y 1) := by
        exact separated_cell_dist_gt_one (by simpa [idx] using hmod1) (by simpa [idx] using hne)
      exact (not_lt_of_ge hcoord1le) hfar
    have hlt0 : dist (x 0) (y 0) < 2 / 3 := by
      exact same_cell_dist_lt (by simpa [idx] using hfloor0)
    have hlt1 : dist (x 1) (y 1) < 2 / 3 := by
      exact same_cell_dist_lt (by simpa [idx] using hfloor1)
    have hsq := PiLp.dist_sq_eq_of_L2 x y
    rw [hdist] at hsq
    simp at hsq
    nlinarith [(show 0 ≤ dist (x 0) (y 0) from dist_nonneg),
      (show 0 ≤ dist (x 1) (y 1) from dist_nonneg)]
  exact ⟨⟨fun _ => trivial, fun _ => hp3⟩, ⟨fun h => hp9_false h, fun h => False.elim h⟩⟩
