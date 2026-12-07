import Mathlib

open Set

abbrev putnam_2008_b1_solution : ℕ := 2
-- 2
def is_rational_point (p : Fin 2 → ℝ) : Prop := ∃ (a b : ℚ), a = p 0 ∧ b = p 1
def real_circle (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {p | dist p c = r}

private def putnam_2008_b1_pt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

private lemma putnam_2008_b1_center_chord_eq
    (p q c : EuclideanSpace ℝ (Fin 2)) (h : dist p c = dist q c) :
    2 * c 0 * (q 0 - p 0) + 2 * c 1 * (q 1 - p 1) =
      (q 0)^2 + (q 1)^2 - ((p 0)^2 + (p 1)^2) := by
  have hs : dist p c ^ 2 = dist q c ^ 2 := congrArg (fun t : ℝ => t ^ 2) h
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq] at hs
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs] at hs
  nlinarith

private lemma putnam_2008_b1_det_ne_zero_of_affineIndependent
    (p0 p1 p2 : EuclideanSpace ℝ (Fin 2))
    (haff : AffineIndependent ℝ ![p0, p1, p2]) :
    (p1 0 - p0 0) * (p2 1 - p0 1) -
        (p1 1 - p0 1) * (p2 0 - p0 0) ≠ 0 := by
  let f : Fin 2 → {x : Fin 3 // x ≠ 0} := fun i => ⟨Fin.succ i, by simp⟩
  have hf : Function.Injective f := by
    intro i j h
    apply Fin.succ_injective 2
    exact Subtype.ext_iff.mp h
  have hlin_sub :=
    (affineIndependent_iff_linearIndependent_vsub ℝ ![p0, p1, p2] 0).mp haff
  have hlin_euclid : LinearIndependent ℝ (fun i : Fin 2 =>
      ((![p0, p1, p2] (Fin.succ i) -ᵥ ![p0, p1, p2] 0 :
        EuclideanSpace ℝ (Fin 2)))) := by
    simpa [f, Function.comp_def] using hlin_sub.comp f hf
  have hlin_raw : LinearIndependent ℝ (fun i : Fin 2 =>
      (EuclideanSpace.equiv (Fin 2) ℝ)
        ((![p0, p1, p2] (Fin.succ i) -ᵥ ![p0, p1, p2] 0 :
          EuclideanSpace ℝ (Fin 2)))) := by
    simpa [Function.comp_def] using
      hlin_euclid.map (f := (EuclideanSpace.equiv (Fin 2) ℝ).toLinearMap) (by simp)
  let A : Matrix (Fin 2) (Fin 2) ℝ := fun row col =>
    ((![p0, p1, p2] (Fin.succ col) -ᵥ ![p0, p1, p2] 0 :
      EuclideanSpace ℝ (Fin 2)) row)
  have hcols : LinearIndependent ℝ A.col := by
    convert hlin_raw using 1
    first
      | rfl
      | (funext i j; simp [A, Matrix.col, Matrix.transpose])
  have hunitA : IsUnit A := Matrix.linearIndependent_cols_iff_isUnit.mp hcols
  have hunitdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hunitA
  have hdetA : A.det ≠ 0 := isUnit_iff_ne_zero.mp hunitdet
  rw [Matrix.det_fin_two] at hdetA
  simpa [A, mul_comm, mul_left_comm, mul_assoc] using hdetA

private lemma putnam_2008_b1_solve_rat
    (c0 c1 : ℝ) (a b d e R S : ℚ)
    (hdet : a * e - b * d ≠ 0)
    (h1 : 2 * c0 * (a : ℝ) + 2 * c1 * (b : ℝ) = (R : ℝ))
    (h2 : 2 * c0 * (d : ℝ) + 2 * c1 * (e : ℝ) = (S : ℝ)) :
    (∃ q : ℚ, (q : ℝ) = c0) ∧ (∃ q : ℚ, (q : ℝ) = c1) := by
  have hdetR : ((a : ℝ) * (e : ℝ) - (b : ℝ) * (d : ℝ)) ≠ 0 := by
    exact_mod_cast hdet
  have hnum0 : (R : ℝ) * (e : ℝ) - (S : ℝ) * (b : ℝ) =
      2 * c0 * ((a : ℝ) * (e : ℝ) - (b : ℝ) * (d : ℝ)) := by
    calc
      (R : ℝ) * (e : ℝ) - (S : ℝ) * (b : ℝ)
          = (2 * c0 * (a : ℝ) + 2 * c1 * (b : ℝ)) * (e : ℝ) -
              (2 * c0 * (d : ℝ) + 2 * c1 * (e : ℝ)) * (b : ℝ) := by
                rw [h1, h2]
      _ = 2 * c0 * ((a : ℝ) * (e : ℝ) - (b : ℝ) * (d : ℝ)) := by ring
  have hnum1 : (a : ℝ) * (S : ℝ) - (d : ℝ) * (R : ℝ) =
      2 * c1 * ((a : ℝ) * (e : ℝ) - (b : ℝ) * (d : ℝ)) := by
    calc
      (a : ℝ) * (S : ℝ) - (d : ℝ) * (R : ℝ)
          = (a : ℝ) * (2 * c0 * (d : ℝ) + 2 * c1 * (e : ℝ)) -
              (d : ℝ) * (2 * c0 * (a : ℝ) + 2 * c1 * (b : ℝ)) := by
                rw [h1, h2]
      _ = 2 * c1 * ((a : ℝ) * (e : ℝ) - (b : ℝ) * (d : ℝ)) := by ring
  constructor
  · refine ⟨(R * e - S * b) / (2 * (a * e - b * d)), ?_⟩
    rw [Rat.cast_div]
    norm_num [Rat.cast_sub, Rat.cast_mul]
    rw [hnum0]
    field_simp [hdetR]
  · refine ⟨(a * S - d * R) / (2 * (a * e - b * d)), ?_⟩
    rw [Rat.cast_div]
    norm_num [Rat.cast_sub, Rat.cast_mul]
    rw [hnum1]
    field_simp [hdetR]

private lemma putnam_2008_b1_center_rational_of_three
    {c p0 p1 p2 : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hp0 : p0 ∈ real_circle c r) (hp1 : p1 ∈ real_circle c r)
    (hp2 : p2 ∈ real_circle c r)
    (hq0 : is_rational_point p0) (hq1 : is_rational_point p1)
    (hq2 : is_rational_point p2)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2) :
    is_rational_point c := by
  rcases hq0 with ⟨x0, y0, hx0, hy0⟩
  rcases hq1 with ⟨x1, y1, hx1, hy1⟩
  rcases hq2 with ⟨x2, y2, hx2, hy2⟩
  have hcos : EuclideanGeometry.Cospherical
      ({p0, p1, p2} : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine ⟨c, r, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact hp0
    · exact hp1
    · exact hp2
  have haff := EuclideanGeometry.Cospherical.affineIndependent_of_ne hcos h01 h02 h12
  have hdetR := putnam_2008_b1_det_ne_zero_of_affineIndependent p0 p1 p2 haff
  have hdetR' : ((x1 : ℝ) - (x0 : ℝ)) * ((y2 : ℝ) - (y0 : ℝ)) -
      ((y1 : ℝ) - (y0 : ℝ)) * ((x2 : ℝ) - (x0 : ℝ)) ≠ 0 := by
    simpa [hx0, hy0, hx1, hy1, hx2, hy2] using hdetR
  have hdetQ : (x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0) ≠ 0 := by
    exact_mod_cast hdetR'
  let a : ℚ := x1 - x0
  let b : ℚ := y1 - y0
  let d : ℚ := x2 - x0
  let e : ℚ := y2 - y0
  let R : ℚ := x1^2 + y1^2 - (x0^2 + y0^2)
  let S : ℚ := x2^2 + y2^2 - (x0^2 + y0^2)
  have hdet_abde : a * e - b * d ≠ 0 := by
    simpa [a, b, d, e] using hdetQ
  have hdist01 : dist p0 c = dist p1 c := by rw [hp0, hp1]
  have hdist02 : dist p0 c = dist p2 c := by rw [hp0, hp2]
  have hlin1 : 2 * c 0 * (a : ℝ) + 2 * c 1 * (b : ℝ) = (R : ℝ) := by
    have h := putnam_2008_b1_center_chord_eq p0 p1 c hdist01
    simpa [a, b, R, hx0, hy0, hx1, hy1, Rat.cast_sub, Rat.cast_add, Rat.cast_pow]
      using h
  have hlin2 : 2 * c 0 * (d : ℝ) + 2 * c 1 * (e : ℝ) = (S : ℝ) := by
    have h := putnam_2008_b1_center_chord_eq p0 p2 c hdist02
    simpa [d, e, S, hx0, hy0, hx2, hy2, Rat.cast_sub, Rat.cast_add, Rat.cast_pow]
      using h
  have hrat := putnam_2008_b1_solve_rat (c 0) (c 1) a b d e R S
    hdet_abde hlin1 hlin2
  rcases hrat with ⟨⟨cx, hcx⟩, ⟨cy, hcy⟩⟩
  exact ⟨cx, cy, hcx, hcy⟩

private lemma putnam_2008_b1_rational_points_ncard_le_two
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hc : ¬ is_rational_point c) :
    Set.ncard {p : EuclideanSpace ℝ (Fin 2) |
      p ∈ real_circle c r ∧ is_rational_point p} ≤ 2 := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p ∈ real_circle c r ∧ is_rational_point p}
  change S.ncard ≤ 2
  by_cases hfin : S.Finite
  · by_contra hle
    have hlt : 2 < S.ncard := Nat.lt_of_not_ge hle
    rcases (Set.two_lt_ncard hfin).mp hlt with
      ⟨p0, hp0, p1, hp1, p2, hp2, h01, h02, h12⟩
    exact hc (putnam_2008_b1_center_rational_of_three hp0.1 hp1.1 hp2.1
      hp0.2 hp1.2 hp2.2 h01 h02 h12)
  · rw [Set.Infinite.ncard hfin]
    norm_num

private lemma putnam_2008_b1_two_mem :
    2 ∈ {n : ℕ | ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
      ¬ is_rational_point c ∧
      (Set.ncard {p : EuclideanSpace ℝ (Fin 2) |
        p ∈ real_circle c r ∧ is_rational_point p} = n)} := by
  let c : EuclideanSpace ℝ (Fin 2) := putnam_2008_b1_pt 0 (√2)
  let r : ℝ := √3
  refine ⟨c, r, ?_, ?_⟩
  · rintro ⟨a, b, ha, hb⟩
    exact irrational_sqrt_two ⟨b, by simpa [c, putnam_2008_b1_pt] using hb⟩
  · let pL : EuclideanSpace ℝ (Fin 2) := putnam_2008_b1_pt (-1) 0
    let pR : EuclideanSpace ℝ (Fin 2) := putnam_2008_b1_pt 1 0
    have hpLdist : dist pL c = r := by
      rw [← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)]
      rw [EuclideanSpace.dist_sq_eq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      norm_num [pL, c, r, putnam_2008_b1_pt, Fin.sum_univ_two,
        Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have hpRdist : dist pR c = r := by
      rw [← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)]
      rw [EuclideanSpace.dist_sq_eq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      norm_num [pR, c, r, putnam_2008_b1_pt, Fin.sum_univ_two,
        Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have hset : {p : EuclideanSpace ℝ (Fin 2) |
        p ∈ real_circle c r ∧ is_rational_point p} = {pL, pR} := by
      apply Set.Subset.antisymm
      · intro p hp
        rcases hp with ⟨hpdist, hprat⟩
        rcases hprat with ⟨a, b, ha, hb⟩
        have hsq : (p 0)^2 + (p 1 - √2)^2 = 3 := by
          have hs : dist p c ^ 2 = (√3 : ℝ) ^ 2 :=
            congrArg (fun t : ℝ => t ^ 2) hpdist
          rw [EuclideanSpace.dist_sq_eq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at hs
          simpa [c, r, putnam_2008_b1_pt, Fin.sum_univ_two, Real.dist_eq, sq_abs] using hs
        have hcoord : ((a:ℝ)^2 + ((b:ℝ) - √2)^2 = 3) := by
          simpa [ha, hb] using hsq
        have hb0 : b = 0 := by
          by_contra hbne
          have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hbne
          have hs2 : (√2 : ℝ)^2 = 2 := Real.sq_sqrt (by norm_num)
          have hlin : 2 * (b : ℝ) * √2 = (a : ℝ)^2 + (b : ℝ)^2 - 1 := by
            nlinarith
          have hsqrt_rat : ∃ q : ℚ, (q : ℝ) = √2 := by
            refine ⟨(a^2 + b^2 - 1) / (2*b), ?_⟩
            rw [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_sub, Rat.cast_add,
              Rat.cast_pow, Rat.cast_pow, Rat.cast_one]
            field_simp [hbR]
            nlinarith
          exact irrational_sqrt_two hsqrt_rat
        have ha2R : (a : ℝ)^2 = 1 := by
          subst b
          norm_num at hcoord
          nlinarith [hcoord]
        have ha2 : a ^ 2 = 1 := by exact_mod_cast ha2R
        rcases (sq_eq_one_iff.mp ha2) with ha1 | ham1
        · right
          ext i
          fin_cases i
          · change p 0 = pR 0
            rw [← ha, ha1]
            norm_num [pR, putnam_2008_b1_pt]
          · change p 1 = pR 1
            rw [← hb, hb0]
            norm_num [pR, putnam_2008_b1_pt]
        · left
          ext i
          fin_cases i
          · change p 0 = pL 0
            rw [← ha, ham1]
            norm_num [pL, putnam_2008_b1_pt]
          · change p 1 = pL 1
            rw [← hb, hb0]
            norm_num [pL, putnam_2008_b1_pt]
      · intro p hp
        rcases hp with hp | hp
        · subst p
          exact ⟨hpLdist, by use (-1 : ℚ), 0; norm_num [pL, putnam_2008_b1_pt]⟩
        · subst p
          exact ⟨hpRdist, by use (1 : ℚ), 0; norm_num [pR, putnam_2008_b1_pt]⟩
    have hne : pL ≠ pR := by
      intro h
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
      norm_num [pL, pR, putnam_2008_b1_pt] at this
    rw [hset, Set.ncard_pair hne]
/--
What is the maximum number of rational points that can lie on a circle in $\mathbb{R}^2$ whose center is not a rational point? (A \emph{rational point} is a point both of whose coordinates are rational numbers.)
-/
theorem putnam_2008_b1 :
  IsGreatest {n : ℕ | ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ¬ is_rational_point c ∧ (Set.ncard {p : EuclideanSpace ℝ (Fin 2) | p ∈ real_circle c r ∧ is_rational_point p} = n)} putnam_2008_b1_solution :=
by
  constructor
  · simpa [putnam_2008_b1_solution] using putnam_2008_b1_two_mem
  · intro n hn
    rcases hn with ⟨c, r, hc, hncard⟩
    rw [← hncard]
    exact putnam_2008_b1_rational_points_ncard_le_two hc
