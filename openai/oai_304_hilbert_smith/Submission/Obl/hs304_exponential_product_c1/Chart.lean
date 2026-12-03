import Submission.Obl.hs304_exponential_product_c1.Estimates

namespace Submission.Obl.hs304_exponential_product_c1

/-- A chart with a uniform quadratic error in its coordinate product. -/
structure QuadraticChart (E G : Type*) [NormedAddCommGroup E] [Group G]
    [TopologicalSpace G] where
  e : OpenPartialHomeomorph E G
  radius : ℝ
  bound : ℝ
  radius_pos : 0 < radius
  bound_nonneg : 0 ≤ bound
  source_ball : ∀ x : E, ‖x‖ < radius → x ∈ e.source
  zero_apply : e 0 = 1
  neg_apply : ∀ x : E, ‖x‖ < radius → e (-x) = (e x)⁻¹
  product_mem : ∀ x y : E, ‖x‖ < radius → ‖y‖ < radius → e x * e y ∈ e.target
  product_error : ∀ x y : E, ‖x‖ < radius → ‖y‖ < radius →
    ‖e.symm (e x * e y) - (x + y)‖ ≤ bound * ‖x‖ * ‖y‖

namespace QuadraticChart

variable {E G : Type*} [NormedAddCommGroup E] [Group G] [TopologicalSpace G]
variable (q : QuadraticChart E G)

def mul (x y : E) : E := q.e.symm (q.e x * q.e y)

lemma zero_mem_source : (0 : E) ∈ q.e.source :=
  q.source_ball 0 (by simpa using q.radius_pos)

lemma symm_one : q.e.symm 1 = 0 := by
  rw [← q.zero_apply]
  exact q.e.left_inv q.zero_mem_source

lemma mul_mem_source {x y : E} (hx : ‖x‖ < q.radius) (hy : ‖y‖ < q.radius) :
    q.mul x y ∈ q.e.source :=
  q.e.map_target (q.product_mem x y hx hy)

lemma apply_mul {x y : E} (hx : ‖x‖ < q.radius) (hy : ‖y‖ < q.radius) :
    q.e (q.mul x y) = q.e x * q.e y :=
  q.e.right_inv (q.product_mem x y hx hy)

lemma mul_error {x y : E} (hx : ‖x‖ < q.radius) (hy : ‖y‖ < q.radius) :
    ‖q.mul x y - (x + y)‖ ≤ q.bound * ‖x‖ * ‖y‖ :=
  q.product_error x y hx hy

lemma norm_mul_le {x y : E} (hx : ‖x‖ < q.radius) (hy : ‖y‖ < q.radius) :
    ‖q.mul x y‖ ≤ ‖x‖ + ‖y‖ + q.bound * ‖x‖ * ‖y‖ :=
  (norm_le_add_error x y (q.mul x y)).trans
    (add_le_add le_rfl (q.mul_error hx hy))

lemma norm_mul_lt_of_small {s : ℝ} (hs : 0 < s) (hsr : 3 * s ≤ q.radius)
    (hBs : q.bound * s ≤ 1) {x y : E} (hx : ‖x‖ < s) (hy : ‖y‖ < s) :
    ‖q.mul x y‖ < q.radius := by
  have hsr' : s < q.radius := by linarith
  have hxB : q.bound * ‖x‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hx.le q.bound_nonneg).trans hBs
  have he := q.norm_mul_le (hx.trans hsr') (hy.trans hsr')
  have hm := mul_le_mul_of_nonneg_right hxB (norm_nonneg y)
  linarith

lemma mul_zero {x : E} (hx : ‖x‖ < q.radius) : q.mul x 0 = x := by
  simp only [mul, q.zero_apply, mul_one]
  exact q.e.left_inv (q.source_ball x hx)

lemma zero_mul {x : E} (hx : ‖x‖ < q.radius) : q.mul 0 x = x := by
  simp only [mul, q.zero_apply, one_mul]
  exact q.e.left_inv (q.source_ball x hx)

lemma mul_neg_self {x : E} (hx : ‖x‖ < q.radius) : q.mul x (-x) = 0 := by
  simp only [mul, q.neg_apply x hx, mul_inv_cancel, q.symm_one]

lemma neg_mul_self {x : E} (hx : ‖x‖ < q.radius) : q.mul (-x) x = 0 := by
  simp only [mul, q.neg_apply x hx, inv_mul_cancel, q.symm_one]

lemma right_difference_cancel {x y : E}
    (hx : ‖x‖ < q.radius) (hy : ‖y‖ < q.radius)
    (hd : ‖q.mul y (-x)‖ < q.radius) : q.mul (q.mul y (-x)) x = y := by
  apply q.e.injOn (q.mul_mem_source hd hx) (q.source_ball y hy)
  rw [q.apply_mul hd hx, q.apply_mul hy (by simpa using hx), q.neg_apply x hx]
  group

lemma left_difference_cancel {x y : E}
    (hx : ‖x‖ < q.radius) (hy : ‖y‖ < q.radius)
    (hd : ‖q.mul (-x) y‖ < q.radius) : q.mul x (q.mul (-x) y) = y := by
  apply q.e.injOn (q.mul_mem_source hx hd) (q.source_ball y hy)
  rw [q.apply_mul hx hd, q.apply_mul (by simpa using hx) hy, q.neg_apply x hx]
  group

lemma norm_right_difference {x y : E}
    (hx : ‖x‖ < q.radius) (hy : ‖y‖ < q.radius)
    (hd : ‖q.mul y (-x)‖ < q.radius) (hsmall : q.bound * ‖x‖ ≤ 1 / 2) :
    ‖q.mul y (-x)‖ ≤ 2 * ‖y - x‖ := by
  apply norm_of_quadratic_error (a := x) (b := y)
  · have he := q.mul_error hd hx
    rw [q.right_difference_cancel hx hy hd] at he
    simpa only [add_comm, mul_right_comm, mul_assoc] using he
  · exact hsmall

lemma right_difference_error {x y : E}
    (hx : ‖x‖ < q.radius) (hy : ‖y‖ < q.radius)
    (hd : ‖q.mul y (-x)‖ < q.radius) (hsmall : q.bound * ‖x‖ ≤ 1 / 2) :
    ‖q.mul y (-x) - (y - x)‖ ≤ 2 * q.bound * ‖x‖ * ‖y - x‖ := by
  apply error_of_quadratic_error q.bound_nonneg (a := x) (b := y)
  · have he := q.mul_error hd hx
    rw [q.right_difference_cancel hx hy hd] at he
    simpa only [add_comm, mul_right_comm, mul_assoc] using he
  · exact hsmall

lemma right_difference_estimates {s : ℝ} (hs : 0 < s) (hsr : 3 * s ≤ q.radius)
    (hBs : q.bound * s ≤ 1 / 2) {x y : E} (hx : ‖x‖ < s) (hy : ‖y‖ < s) :
    ‖q.mul y (-x)‖ ≤ 2 * ‖y - x‖ ∧
      ‖q.mul y (-x) - (y - x)‖ ≤ 2 * q.bound * ‖x‖ * ‖y - x‖ := by
  have hsr' : s < q.radius := by linarith
  have hxr := hx.trans hsr'
  have hyr := hy.trans hsr'
  have hd := q.norm_mul_lt_of_small (x := y) (y := -x) hs hsr
    (hBs.trans (by norm_num)) hy
    (by simpa only [norm_neg] using hx)
  have hsmall : q.bound * ‖x‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hx.le q.bound_nonneg).trans hBs
  exact ⟨q.norm_right_difference hxr hyr hd hsmall,
    q.right_difference_error hxr hyr hd hsmall⟩

lemma continuousAt_mul [IsTopologicalGroup G] {x y : E}
    (hx : ‖x‖ < q.radius) (hy : ‖y‖ < q.radius) :
    ContinuousAt (fun p : E × E => q.mul p.1 p.2) (x, y) := by
  have hc : ContinuousAt (fun p : E × E => q.e p.1 * q.e p.2) (x, y) :=
    ((q.e.continuousAt (q.source_ball x hx)).comp (x := (x, y))
      continuous_fst.continuousAt).mul
    ((q.e.continuousAt (q.source_ball y hy)).comp (x := (x, y))
      continuous_snd.continuousAt)
  exact ContinuousAt.comp (f := fun p : E × E => q.e p.1 * q.e p.2)
    (q.e.symm.continuousAt (q.product_mem x y hx hy)) hc

lemma coordinateProd_error (xs : List E)
    (hsize : 2 * normSum xs < q.radius) (hsmall : q.bound * normSum xs ≤ 1) :
    ‖coordinateProd q.mul xs - xs.sum‖ ≤ q.bound * (normSum xs) ^ 2 ∧
      ‖coordinateProd q.mul xs‖ ≤ 2 * normSum xs :=
  hs304_exponential_product_c1.coordinateProd_error q.mul q.radius q.bound q.radius_pos
    q.bound_nonneg (fun _ _ hx hy => q.mul_error hx hy) xs hsize hsmall

lemma apply_coordinateProd (xs : List E)
    (hsize : 2 * normSum xs < q.radius) (hsmall : q.bound * normSum xs ≤ 1) :
    q.e (coordinateProd q.mul xs) = (xs.map q.e).prod := by
  induction xs with
  | nil => simp [coordinateProd, q.zero_apply]
  | cons x xs ih =>
    have hS := normSum_nonneg xs
    have hx := norm_nonneg x
    have htail : 2 * normSum xs < q.radius := by
      simp only [normSum_cons] at hsize
      linarith
    have hBtail : q.bound * normSum xs ≤ 1 := by
      have := mul_nonneg q.bound_nonneg hx
      simp only [normSum_cons, mul_add] at hsmall
      linarith
    have hxr : ‖x‖ < q.radius := by
      simp only [normSum_cons] at hsize
      linarith
    have hpr : ‖coordinateProd q.mul xs‖ < q.radius :=
      (q.coordinateProd_error xs htail hBtail).2.trans_lt htail
    simp only [coordinateProd, List.map_cons, List.prod_cons]
    rw [q.apply_mul hxr hpr, ih htail hBtail]

end QuadraticChart

end Submission.Obl.hs304_exponential_product_c1
