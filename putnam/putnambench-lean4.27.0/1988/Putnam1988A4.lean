import Mathlib

private abbrev Putnam1988A4Plane := EuclideanSpace ℝ (Fin 2)

abbrev putnam_1988_a4_solution : Prop × Prop := (True, False)
-- (True, False)

private lemma putnam_1988_a4_dist_eq_one_of_inner_sub_eq_one
    {x y : Putnam1988A4Plane}
    (h : inner ℝ (x - y) (x - y) = 1) : dist x y = 1 := by
  rw [dist_eq_norm]
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
  change ‖x - y‖ ^ 2 = (1 : ℝ) ^ 2
  rw [← real_inner_self_eq_norm_sq]
  simpa using h

private lemma putnam_1988_a4_sqrt_three_mul_sqrt_eleven :
    Real.sqrt 3 * Real.sqrt 11 = Real.sqrt (33 : ℝ) := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private noncomputable def putnam_1988_a4_U : Putnam1988A4Plane := !₂[0, 0]
private noncomputable def putnam_1988_a4_V : Putnam1988A4Plane := !₂[Real.sqrt 3, 0]
private noncomputable def putnam_1988_a4_W : Putnam1988A4Plane :=
  !₂[(5 * Real.sqrt 3) / 6, Real.sqrt 33 / 6]
private noncomputable def putnam_1988_a4_A : Putnam1988A4Plane :=
  !₂[Real.sqrt 3 / 2, 1 / 2]
private noncomputable def putnam_1988_a4_B : Putnam1988A4Plane :=
  !₂[Real.sqrt 3 / 2, -1 / 2]
private noncomputable def putnam_1988_a4_C : Putnam1988A4Plane :=
  !₂[(5 * Real.sqrt 3 - Real.sqrt 11) / 12, (Real.sqrt 33 + 5) / 12]
private noncomputable def putnam_1988_a4_D : Putnam1988A4Plane :=
  !₂[(5 * Real.sqrt 3 + Real.sqrt 11) / 12, (Real.sqrt 33 - 5) / 12]

private lemma putnam_1988_a4_dist_UA :
    dist putnam_1988_a4_U putnam_1988_a4_A = 1 := by
  apply putnam_1988_a4_dist_eq_one_of_inner_sub_eq_one
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [putnam_1988_a4_U, putnam_1988_a4_A, dotProduct, Fin.sum_univ_two]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private lemma putnam_1988_a4_dist_UB :
    dist putnam_1988_a4_U putnam_1988_a4_B = 1 := by
  apply putnam_1988_a4_dist_eq_one_of_inner_sub_eq_one
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [putnam_1988_a4_U, putnam_1988_a4_B, dotProduct, Fin.sum_univ_two]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private lemma putnam_1988_a4_dist_VA :
    dist putnam_1988_a4_V putnam_1988_a4_A = 1 := by
  apply putnam_1988_a4_dist_eq_one_of_inner_sub_eq_one
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [putnam_1988_a4_V, putnam_1988_a4_A, dotProduct, Fin.sum_univ_two]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private lemma putnam_1988_a4_dist_VB :
    dist putnam_1988_a4_V putnam_1988_a4_B = 1 := by
  apply putnam_1988_a4_dist_eq_one_of_inner_sub_eq_one
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [putnam_1988_a4_V, putnam_1988_a4_B, dotProduct, Fin.sum_univ_two]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private lemma putnam_1988_a4_dist_AB :
    dist putnam_1988_a4_A putnam_1988_a4_B = 1 := by
  apply putnam_1988_a4_dist_eq_one_of_inner_sub_eq_one
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [putnam_1988_a4_A, putnam_1988_a4_B, dotProduct, Fin.sum_univ_two]
  ring_nf

private lemma putnam_1988_a4_dist_VW :
    dist putnam_1988_a4_V putnam_1988_a4_W = 1 := by
  apply putnam_1988_a4_dist_eq_one_of_inner_sub_eq_one
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [putnam_1988_a4_V, putnam_1988_a4_W, dotProduct, Fin.sum_univ_two]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 33)]
  norm_num

private lemma putnam_1988_a4_dist_UC :
    dist putnam_1988_a4_U putnam_1988_a4_C = 1 := by
  apply putnam_1988_a4_dist_eq_one_of_inner_sub_eq_one
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [putnam_1988_a4_U, putnam_1988_a4_C, dotProduct, Fin.sum_univ_two]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 33)]
  rw [putnam_1988_a4_sqrt_three_mul_sqrt_eleven]
  ring

private lemma putnam_1988_a4_dist_UD :
    dist putnam_1988_a4_U putnam_1988_a4_D = 1 := by
  apply putnam_1988_a4_dist_eq_one_of_inner_sub_eq_one
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [putnam_1988_a4_U, putnam_1988_a4_D, dotProduct, Fin.sum_univ_two]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 33)]
  rw [putnam_1988_a4_sqrt_three_mul_sqrt_eleven]
  ring

private lemma putnam_1988_a4_dist_WC :
    dist putnam_1988_a4_W putnam_1988_a4_C = 1 := by
  apply putnam_1988_a4_dist_eq_one_of_inner_sub_eq_one
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [putnam_1988_a4_W, putnam_1988_a4_C, dotProduct, Fin.sum_univ_two]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 33)]
  rw [putnam_1988_a4_sqrt_three_mul_sqrt_eleven]
  ring

private lemma putnam_1988_a4_dist_WD :
    dist putnam_1988_a4_W putnam_1988_a4_D = 1 := by
  apply putnam_1988_a4_dist_eq_one_of_inner_sub_eq_one
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [putnam_1988_a4_W, putnam_1988_a4_D, dotProduct, Fin.sum_univ_two]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 33)]
  rw [putnam_1988_a4_sqrt_three_mul_sqrt_eleven]
  ring

private lemma putnam_1988_a4_dist_CD :
    dist putnam_1988_a4_C putnam_1988_a4_D = 1 := by
  apply putnam_1988_a4_dist_eq_one_of_inner_sub_eq_one
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [putnam_1988_a4_C, putnam_1988_a4_D, dotProduct, Fin.sum_univ_two]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11)]
  norm_num

private lemma putnam_1988_a4_fin3_eq_of_ne_ne {a b u v : Fin 3}
    (hab : a ≠ b) (hua : u ≠ a) (hub : u ≠ b)
    (hva : v ≠ a) (hvb : v ≠ b) : u = v := by
  fin_cases a <;> fin_cases b <;> fin_cases u <;> fin_cases v <;> simp at *

private lemma putnam_1988_a4_same_color_of_unit_diamond
    (color : Putnam1988A4Plane → Fin 3)
    (edge_ne : ∀ {x y : Putnam1988A4Plane}, dist x y = 1 → color x ≠ color y)
    {u v a b : Putnam1988A4Plane}
    (hua : dist u a = 1) (hub : dist u b = 1)
    (hva : dist v a = 1) (hvb : dist v b = 1) (hab : dist a b = 1) :
    color u = color v := by
  exact putnam_1988_a4_fin3_eq_of_ne_ne (edge_ne hab) (edge_ne hua) (edge_ne hub)
    (edge_ne hva) (edge_ne hvb)

private theorem putnam_1988_a4_three_color_property :
    ∀ color : Putnam1988A4Plane → Fin 3,
      ∃ p q : Putnam1988A4Plane, color p = color q ∧ dist p q = 1 := by
  intro color
  by_contra hnone
  have edge_ne : ∀ {x y : Putnam1988A4Plane}, dist x y = 1 → color x ≠ color y := by
    intro x y hdist hcolor
    exact hnone ⟨x, y, hcolor, hdist⟩
  have hUV : color putnam_1988_a4_U = color putnam_1988_a4_V :=
    putnam_1988_a4_same_color_of_unit_diamond color edge_ne
      putnam_1988_a4_dist_UA putnam_1988_a4_dist_UB
      putnam_1988_a4_dist_VA putnam_1988_a4_dist_VB
      putnam_1988_a4_dist_AB
  have hUW : color putnam_1988_a4_U = color putnam_1988_a4_W :=
    putnam_1988_a4_same_color_of_unit_diamond color edge_ne
      putnam_1988_a4_dist_UC putnam_1988_a4_dist_UD
      putnam_1988_a4_dist_WC putnam_1988_a4_dist_WD
      putnam_1988_a4_dist_CD
  exact (edge_ne putnam_1988_a4_dist_VW) (hUV.symm.trans hUW)

private noncomputable def putnam_1988_a4_zmodPairEquivFin9 :
    (ZMod 3 × ZMod 3) ≃ Fin 9 := by
  refine (Fintype.equivFin (ZMod 3 × ZMod 3)).trans ?_
  refine finCongr ?_
  native_decide

private noncomputable def putnam_1988_a4_scaledFloor (x : ℝ) : ℤ :=
  ⌊(5 / 3 : ℝ) * x⌋

private noncomputable def putnam_1988_a4_gridColor (x : Putnam1988A4Plane) : Fin 9 :=
  putnam_1988_a4_zmodPairEquivFin9
    ((putnam_1988_a4_scaledFloor (x 0) : ZMod 3),
      (putnam_1988_a4_scaledFloor (x 1) : ZMod 3))

private lemma putnam_1988_a4_floor_scaled_eq_abs_sub_lt {x y : ℝ}
    (h : putnam_1988_a4_scaledFloor x = putnam_1988_a4_scaledFloor y) :
    |x - y| < 3 / 5 := by
  let k : ℤ := putnam_1988_a4_scaledFloor x
  have hx0 : (k : ℝ) ≤ (5 / 3 : ℝ) * x := by
    simpa [k, putnam_1988_a4_scaledFloor] using Int.floor_le ((5 / 3 : ℝ) * x)
  have hx1 : (5 / 3 : ℝ) * x < (k : ℝ) + 1 := by
    simp [k, putnam_1988_a4_scaledFloor]
  have hy0 : (k : ℝ) ≤ (5 / 3 : ℝ) * y := by
    simpa [k, putnam_1988_a4_scaledFloor, h] using Int.floor_le ((5 / 3 : ℝ) * y)
  have hy1 : (5 / 3 : ℝ) * y < (k : ℝ) + 1 := by
    simp [k, putnam_1988_a4_scaledFloor, h]
  have hdiff : |((5 / 3 : ℝ) * x) - ((5 / 3 : ℝ) * y)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have hscale : |(5 / 3 : ℝ) * (x - y)| < 1 := by
    convert hdiff using 2
    ring
  rw [abs_mul] at hscale
  have habs : |(5 / 3 : ℝ)| = 5 / 3 := abs_of_pos (by norm_num)
  rw [habs] at hscale
  nlinarith [abs_nonneg (x - y)]

private lemma putnam_1988_a4_floor_scaled_mod_ne_one_lt_abs_sub {x y : ℝ}
    (hmod : putnam_1988_a4_scaledFloor x ≡ putnam_1988_a4_scaledFloor y [ZMOD (3 : ℤ)])
    (hne : putnam_1988_a4_scaledFloor x ≠ putnam_1988_a4_scaledFloor y) :
    1 < |x - y| := by
  let a : ℤ := putnam_1988_a4_scaledFloor x
  let b : ℤ := putnam_1988_a4_scaledFloor y
  have hdiv : (3 : ℤ) ∣ b - a := by
    simpa [a, b] using (Int.modEq_iff_dvd.mp hmod)
  have hx1 : (5 / 3 : ℝ) * x < (a : ℝ) + 1 := by
    simp [a, putnam_1988_a4_scaledFloor]
  have hy0 : (b : ℝ) ≤ (5 / 3 : ℝ) * y := by
    simpa [b, putnam_1988_a4_scaledFloor] using Int.floor_le ((5 / 3 : ℝ) * y)
  have hy1 : (5 / 3 : ℝ) * y < (b : ℝ) + 1 := by
    simp [b, putnam_1988_a4_scaledFloor]
  have hx0 : (a : ℝ) ≤ (5 / 3 : ℝ) * x := by
    simpa [a, putnam_1988_a4_scaledFloor] using Int.floor_le ((5 / 3 : ℝ) * x)
  have hneab : a ≠ b := by simpa [a, b] using hne
  rcases lt_or_gt_of_ne hneab with hab | hba
  · have hagap : a + 3 ≤ b := by
      rcases hdiv with ⟨k, hk⟩
      have hkpos : 1 ≤ k := by omega
      omega
    have hscaled : 2 < (5 / 3 : ℝ) * (y - x) := by
      have : (2 : ℝ) < (5 / 3 : ℝ) * y - (5 / 3 : ℝ) * x := by
        have hbge : (a : ℝ) + 3 ≤ (b : ℝ) := by exact_mod_cast hagap
        linarith
      convert this using 1
      ring
    have hyx : 6 / 5 < y - x := by nlinarith
    rw [abs_of_neg]
    · linarith
    · linarith
  · have hdiv' : (3 : ℤ) ∣ a - b := by
      rcases hdiv with ⟨k, hk⟩
      use -k
      omega
    have hgap : b + 3 ≤ a := by
      rcases hdiv' with ⟨k, hk⟩
      have hkpos : 1 ≤ k := by omega
      omega
    have hscaled : 2 < (5 / 3 : ℝ) * (x - y) := by
      have : (2 : ℝ) < (5 / 3 : ℝ) * x - (5 / 3 : ℝ) * y := by
        have hage : (b : ℝ) + 3 ≤ (a : ℝ) := by exact_mod_cast hgap
        linarith
      convert this using 1
      ring
    have hxy : 6 / 5 < x - y := by nlinarith
    have hpos : 0 < x - y := by linarith
    rw [abs_of_pos hpos]
    linarith

private lemma putnam_1988_a4_one_lt_dist_of_one_lt_abs_coord
    {x y : Putnam1988A4Plane} {i : Fin 2}
    (h : 1 < |x i - y i|) : 1 < dist x y := by
  rw [dist_eq_norm]
  have hle : |(x - y) i| ≤ ‖x - y‖ := by
    simpa using (PiLp.norm_apply_le (p := (2 : ENNReal)) (x - y) i)
  have hcoord : |(x - y) i| = |x i - y i| := by simp
  linarith

private lemma putnam_1988_a4_dist_lt_one_of_abs_coords_lt
    {x y : Putnam1988A4Plane}
    (h0 : |x 0 - y 0| < 3 / 5) (h1 : |x 1 - y 1| < 3 / 5) :
    dist x y < 1 := by
  rw [dist_eq_norm]
  rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one]
  change ‖x - y‖ ^ 2 < (1 : ℝ) ^ 2
  rw [← real_inner_self_eq_norm_sq]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]
  have h0sq : (x 0 - y 0) ^ 2 < (3 / 5 : ℝ) ^ 2 := by
    rw [sq_lt_sq]
    simpa [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5)] using h0
  have h1sq : (x 1 - y 1) ^ 2 < (3 / 5 : ℝ) ^ 2 := by
    rw [sq_lt_sq]
    simpa [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5)] using h1
  nlinarith

private lemma putnam_1988_a4_gridColor_no_unit {x y : Putnam1988A4Plane}
    (hcolor : putnam_1988_a4_gridColor x = putnam_1988_a4_gridColor y) :
    dist x y ≠ 1 := by
  intro hdist
  have hpair :
      ((putnam_1988_a4_scaledFloor (x 0) : ZMod 3),
        (putnam_1988_a4_scaledFloor (x 1) : ZMod 3)) =
      ((putnam_1988_a4_scaledFloor (y 0) : ZMod 3),
        (putnam_1988_a4_scaledFloor (y 1) : ZMod 3)) := by
    exact putnam_1988_a4_zmodPairEquivFin9.injective hcolor
  have h0z : (putnam_1988_a4_scaledFloor (x 0) : ZMod 3) =
      (putnam_1988_a4_scaledFloor (y 0) : ZMod 3) :=
    congrArg Prod.fst hpair
  have h1z : (putnam_1988_a4_scaledFloor (x 1) : ZMod 3) =
      (putnam_1988_a4_scaledFloor (y 1) : ZMod 3) :=
    congrArg Prod.snd hpair
  have h0mod :
      putnam_1988_a4_scaledFloor (x 0) ≡ putnam_1988_a4_scaledFloor (y 0)
        [ZMOD (3 : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ 3).1 h0z
  have h1mod :
      putnam_1988_a4_scaledFloor (x 1) ≡ putnam_1988_a4_scaledFloor (y 1)
        [ZMOD (3 : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ 3).1 h1z
  by_cases h0eq : putnam_1988_a4_scaledFloor (x 0) = putnam_1988_a4_scaledFloor (y 0)
  · by_cases h1eq :
        putnam_1988_a4_scaledFloor (x 1) = putnam_1988_a4_scaledFloor (y 1)
    · have hlt : dist x y < 1 :=
        putnam_1988_a4_dist_lt_one_of_abs_coords_lt
          (putnam_1988_a4_floor_scaled_eq_abs_sub_lt h0eq)
          (putnam_1988_a4_floor_scaled_eq_abs_sub_lt h1eq)
      linarith
    · have hgtcoord : 1 < |x 1 - y 1| :=
        putnam_1988_a4_floor_scaled_mod_ne_one_lt_abs_sub h1mod h1eq
      have hgt : 1 < dist x y :=
        putnam_1988_a4_one_lt_dist_of_one_lt_abs_coord (i := 1) hgtcoord
      linarith
  · have hgtcoord : 1 < |x 0 - y 0| :=
      putnam_1988_a4_floor_scaled_mod_ne_one_lt_abs_sub h0mod h0eq
    have hgt : 1 < dist x y :=
      putnam_1988_a4_one_lt_dist_of_one_lt_abs_coord (i := 0) hgtcoord
    linarith

private theorem putnam_1988_a4_not_nine_color_property :
    ¬ ∀ color : Putnam1988A4Plane → Fin 9,
      ∃ p q : Putnam1988A4Plane, color p = color q ∧ dist p q = 1 := by
  intro h
  obtain ⟨p, q, hpq, hdist⟩ := h putnam_1988_a4_gridColor
  exact putnam_1988_a4_gridColor_no_unit hpq hdist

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
    (let (a, b) := putnam_1988_a4_solution; (p 3 ↔ a) ∧ (p 9 ↔ b)) :=
by
  dsimp [putnam_1988_a4_solution]
  constructor
  · rw [hp 3]
    exact ⟨fun _ => True.intro, fun _ => putnam_1988_a4_three_color_property⟩
  · rw [hp 9]
    exact ⟨fun h => False.elim (putnam_1988_a4_not_nine_color_property h), False.elim⟩
