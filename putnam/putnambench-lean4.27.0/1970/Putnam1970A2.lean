import Mathlib

open Metric Set EuclideanGeometry

private lemma putnam_1970_a2_pos_quad_lower
    (A B C : ℝ) (hdisc : B^2 - 4*A*C < 0) (hApos : 0 < A) :
    ∃ k > 0, ∀ x y : ℝ, k * (x^2 + y^2) ≤ A*x^2 + B*x*y + C*y^2 := by
  let α : ℝ := B / (2 * A)
  let p : ℝ := C - B^2 / (4 * A)
  have h4Apos : 0 < 4 * A := by nlinarith
  have hp_pos : 0 < p := by
    have hlt : B^2 < C * (4 * A) := by nlinarith
    have hdiv : B^2 / (4 * A) < C := (div_lt_iff₀ h4Apos).mpr (by
      nlinarith [hlt])
    dsimp [p]
    linarith
  let m : ℝ := min A p
  let M : ℝ := 3 + 2 * α^2
  let k : ℝ := m / M
  have hm_pos : 0 < m := by
    dsimp [m]
    exact lt_min hApos hp_pos
  have hM_pos : 0 < M := by
    dsimp [M]
    nlinarith [sq_nonneg α]
  refine ⟨k, div_pos hm_pos hM_pos, ?_⟩
  intro x y
  let u : ℝ := x + α * y
  have hq_eq : A*x^2 + B*x*y + C*y^2 = A*u^2 + p*y^2 := by
    dsimp [u, α, p]
    field_simp [hApos.ne']
    ring
  have hs_le : x^2 + y^2 ≤ M * (u^2 + y^2) := by
    have hx_expr : x = u - α * y := by
      dsimp [u]
      ring
    have hx_sq_bound : x^2 ≤ 2 * u^2 + 2 * α^2 * y^2 := by
      rw [hx_expr]
      nlinarith [sq_nonneg (u + α * y)]
    dsimp [M]
    nlinarith [hx_sq_bound, sq_nonneg α, sq_nonneg u, sq_nonneg y]
  have hm_le_quad : m * (u^2 + y^2) ≤ A*u^2 + p*y^2 := by
    have hmu : m * u^2 ≤ A * u^2 :=
      mul_le_mul_of_nonneg_right (min_le_left A p) (sq_nonneg u)
    have hmy : m * y^2 ≤ p * y^2 :=
      mul_le_mul_of_nonneg_right (min_le_right A p) (sq_nonneg y)
    nlinarith
  have hk_nonneg : 0 ≤ k := (div_pos hm_pos hM_pos).le
  have hkM : k * (M * (u^2 + y^2)) = m * (u^2 + y^2) := by
    dsimp [k]
    field_simp [hM_pos.ne']
  calc
    k * (x^2 + y^2) ≤ k * (M * (u^2 + y^2)) :=
      mul_le_mul_of_nonneg_left hs_le hk_nonneg
    _ = m * (u^2 + y^2) := hkM
    _ ≤ A*u^2 + p*y^2 := hm_le_quad
    _ = A*x^2 + B*x*y + C*y^2 := hq_eq.symm

private lemma putnam_1970_a2_quad_abs_lower
    (A B C : ℝ) (hdisc : B^2 - 4*A*C < 0) :
    ∃ k > 0, ∀ x y : ℝ, k * (x^2 + y^2) ≤ |A*x^2 + B*x*y + C*y^2| := by
  have hA_ne : A ≠ 0 := by
    intro hA
    subst A
    nlinarith [sq_nonneg B]
  by_cases hApos : 0 < A
  · rcases putnam_1970_a2_pos_quad_lower A B C hdisc hApos with ⟨k, hk, hquad⟩
    refine ⟨k, hk, ?_⟩
    intro x y
    exact (hquad x y).trans (le_abs_self _)
  · have hAle : A ≤ 0 := le_of_not_gt hApos
    have hAneg : A < 0 := lt_of_le_of_ne hAle hA_ne
    have hnegApos : 0 < -A := by linarith
    have hnegdisc : (-B)^2 - 4*(-A)*(-C) < 0 := by
      nlinarith [hdisc]
    rcases putnam_1970_a2_pos_quad_lower (-A) (-B) (-C) hnegdisc hnegApos with
      ⟨k, hk, hquad⟩
    refine ⟨k, hk, ?_⟩
    intro x y
    have hnegq :
        (-A)*x^2 + (-B)*x*y + (-C)*y^2 = -(A*x^2 + B*x*y + C*y^2) := by
      ring
    have hquad' : k * (x^2 + y^2) ≤ (-A)*x^2 + (-B)*x*y + (-C)*y^2 :=
      hquad x y
    rw [hnegq] at hquad'
    calc
      k * (x^2 + y^2) ≤ -(A*x^2 + B*x*y + C*y^2) := hquad'
      _ ≤ |A*x^2 + B*x*y + C*y^2| := neg_le_abs _

private lemma putnam_1970_a2_cubic_bound
    (D E F G δ x y : ℝ) (hδ : 0 ≤ δ) (hx : |x| ≤ δ) (hy : |y| ≤ δ) :
    |D*x^3 + E*x^2*y + F*x*y^2 + G*y^3| ≤
      (|D| + |E| + |F| + |G|) * δ * (x^2 + y^2) := by
  let s : ℝ := x^2 + y^2
  have hx2_le_s : x^2 ≤ s := by
    dsimp [s]
    nlinarith [sq_nonneg y]
  have hy2_le_s : y^2 ≤ s := by
    dsimp [s]
    nlinarith [sq_nonneg x]
  have hD :
      |D*x^3| ≤ |D| * δ * s := by
    calc
      |D*x^3| = |D| * |x|^3 := by
        rw [abs_mul, abs_pow]
      _ = |D| * |x| * x^2 := by
        rw [show |x|^3 = |x| * |x|^2 by ring_nf, sq_abs]
        ring_nf
      _ ≤ |D| * δ * x^2 := by
        gcongr
      _ ≤ |D| * δ * s := by
        gcongr
  have hE :
      |E*x^2*y| ≤ |E| * δ * s := by
    calc
      |E*x^2*y| = |E| * x^2 * |y| := by
        rw [abs_mul, abs_mul, abs_pow, sq_abs]
      _ ≤ |E| * δ * x^2 := by
        nlinarith [mul_le_mul_of_nonneg_left hy (mul_nonneg (abs_nonneg E) (sq_nonneg x))]
      _ ≤ |E| * δ * s := by
        gcongr
  have hF :
      |F*x*y^2| ≤ |F| * δ * s := by
    calc
      |F*x*y^2| = |F| * |x| * y^2 := by
        rw [abs_mul, abs_mul, abs_pow, sq_abs]
      _ ≤ |F| * δ * y^2 := by
        gcongr
      _ ≤ |F| * δ * s := by
        gcongr
  have hG :
      |G*y^3| ≤ |G| * δ * s := by
    calc
      |G*y^3| = |G| * |y|^3 := by
        rw [abs_mul, abs_pow]
      _ = |G| * |y| * y^2 := by
        rw [show |y|^3 = |y| * |y|^2 by ring_nf, sq_abs]
        ring_nf
      _ ≤ |G| * δ * y^2 := by
        gcongr
      _ ≤ |G| * δ * s := by
        gcongr
  have htri :
      |D*x^3 + E*x^2*y + F*x*y^2 + G*y^3| ≤
        |D*x^3| + |E*x^2*y| + |F*x*y^2| + |G*y^3| := by
    have h1 :
        |D*x^3 + E*x^2*y + F*x*y^2 + G*y^3| ≤
          |D*x^3| + |E*x^2*y + F*x*y^2 + G*y^3| := by
      convert abs_add_le (D*x^3) (E*x^2*y + F*x*y^2 + G*y^3) using 1
      ring_nf
    have h2 :
        |E*x^2*y + F*x*y^2 + G*y^3| ≤
          |E*x^2*y| + |F*x*y^2 + G*y^3| := by
      convert abs_add_le (E*x^2*y) (F*x*y^2 + G*y^3) using 1
      ring_nf
    have h3 :
        |F*x*y^2 + G*y^3| ≤ |F*x*y^2| + |G*y^3| := abs_add_le _ _
    nlinarith
  calc
    |D*x^3 + E*x^2*y + F*x*y^2 + G*y^3|
        ≤ |D*x^3| + |E*x^2*y| + |F*x*y^2| + |G*y^3| := htri
    _ ≤ |D| * δ * s + |E| * δ * s + |F| * δ * s + |G| * δ * s := by
      nlinarith
    _ = (|D| + |E| + |F| + |G|) * δ * (x^2 + y^2) := by
      dsimp [s]
      ring

/--
Let $A$, $B$, $C$, $D$, $E$, $F$, and $G$ be real numbers satisfying $B^2 - 4AC < 0$. Prove that there exists some $\delta > 0$ such that no points $(x, y)$ in the punctured disk $0 < x^2 + y^2 < \delta$ satisfy $$Ax^2 + Bxy + Cy^2 + Dx^3 + Ex^2y + Fxy^2 + Gy^3 = 0.$$
-/
theorem putnam_1970_a2
(A B C D E F G : ℝ)
(hle : B^2 - 4*A*C < 0)
: ∃ δ > 0, ¬∃ x y : ℝ, x^2 + y^2 ∈ Set.Ioo 0 (δ^2) ∧
A*x^2 + B*x*y + C*y^2 + D*x^3 + E*x^2*y + F*x*y^2 + G*y^3 = 0 :=
by
  rcases putnam_1970_a2_quad_abs_lower A B C hle with ⟨k, hkpos, hquad⟩
  let L : ℝ := |D| + |E| + |F| + |G|
  let δ : ℝ := k / (2 * (L + 1))
  have hRpos : 0 < L + 1 := by
    dsimp [L]
    positivity
  have hδpos : 0 < δ := by
    dsimp [δ]
    positivity
  refine ⟨δ, hδpos, ?_⟩
  rintro ⟨x, y, hxy, hzero⟩
  let s : ℝ := x^2 + y^2
  let q : ℝ := A*x^2 + B*x*y + C*y^2
  let c : ℝ := D*x^3 + E*x^2*y + F*x*y^2 + G*y^3
  have hspos : 0 < s := by
    simpa [s] using hxy.1
  have hslt : s < δ^2 := by
    simpa [s] using hxy.2
  have hxabs : |x| ≤ δ := by
    have hx2_le_s : x^2 ≤ s := by
      dsimp [s]
      nlinarith [sq_nonneg y]
    exact (abs_lt_of_sq_lt_sq (lt_of_le_of_lt hx2_le_s hslt) hδpos.le).le
  have hyabs : |y| ≤ δ := by
    have hy2_le_s : y^2 ≤ s := by
      dsimp [s]
      nlinarith [sq_nonneg x]
    exact (abs_lt_of_sq_lt_sq (lt_of_le_of_lt hy2_le_s hslt) hδpos.le).le
  have hq_lower : k * s ≤ |q| := by
    simpa [q, s] using hquad x y
  have hc_bound : |c| ≤ L * δ * s := by
    simpa [c, L, s] using putnam_1970_a2_cubic_bound D E F G δ x y hδpos.le hxabs hyabs
  have hcoef_lt : L * δ < k := by
    have hLle : L ≤ L + 1 := by linarith
    have hcoef_le : L * δ ≤ (L + 1) * δ :=
      mul_le_mul_of_nonneg_right hLle hδpos.le
    have hRδ : (L + 1) * δ = k / 2 := by
      dsimp [δ]
      field_simp [hRpos.ne']
    have hhalf : k / 2 < k := by nlinarith
    exact lt_of_le_of_lt (hcoef_le.trans_eq hRδ) hhalf
  have hc_lt : |c| < k * s := by
    exact lt_of_le_of_lt hc_bound (mul_lt_mul_of_pos_right hcoef_lt hspos)
  have hq_eq_negc : q = -c := by
    dsimp [q, c]
    linarith [hzero]
  have hq_lt : |q| < k * s := by
    simpa [hq_eq_negc, abs_neg] using hc_lt
  linarith
