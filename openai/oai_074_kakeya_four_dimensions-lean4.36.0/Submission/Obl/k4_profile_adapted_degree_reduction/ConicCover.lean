import Mathlib
import Submission.Lib.K4ConicFactorNets
import Submission.Obl.k4_real_conic_restoration
import Submission.Lib.K4ScalarActualSwitching.LongRowFits
import Submission.Lib.K4PotentialPlaneMenus.Basic
import Submission.Lib.K4PolynomialRemezThree.PolynomialNorm
import Submission.Obl.k4_quadratic_slope_volume.PolynomialSlices

/-!
# A fixed-conic class cover for approximately factoring conics

Let `P` be a polynomial curve of degree at most `q` in direction space (evaluated at directions
`(1, ω)`), nonsmall somewhere on the unit square. Consider normalized symmetric conics `Q` that
pass approximately through `2q+2` spread directions which are also approximate zeros of `P`.
`exists_conic_cover` shows that all such conics fall into polynomially many classes, the number
of classes NOT depending on the class resolution `s`. Each class is represented by seven spread
exact directions, at which every conic of the class is `s`-small.

The proof:
* `conic_interpolation`: `P` is small on the whole real conic near one witness. This is a
  rational parametrization through a second witness, followed by Lagrange interpolation of a
  binary form of degree `2q` at `2q+1` spread parameters.
* Finitely many local frames (grid point and one of seven directions) make every such conic a
  monic graph over the local unit interval. The local graph is found by the intermediate value
  theorem.
* The lib net `exists_affordable_conic_parameter_net` bounds the number of separated conics per
  frame by `q`.
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction

namespace ConicEngine

open MvPolynomial Set Matrix
open Submission.Lib.K4ConicFactorNets.ConicFactors

noncomputable section

/-! ## Quadratic forms -/

/-- The quadratic form of a matrix. -/
def qform (Q : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ) : ℝ := ∑ a, ∑ b, p a * Q a b * p b

/-- The coefficient mass of a matrix. -/
def qmass (Q : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := ∑ a, ∑ b, |Q a b|

/-- The bilinear form of a matrix. -/
def bil (Q : Matrix (Fin 3) (Fin 3) ℝ) (p r : Fin 3 → ℝ) : ℝ := ∑ a, ∑ b, p a * Q a b * r b

theorem qform_eq_bil (Q : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ) : qform Q p = bil Q p p := rfl

theorem bil_expand (Q : Matrix (Fin 3) (Fin 3) ℝ) (p r : Fin 3 → ℝ) :
    bil Q p r = p 0 * Q 0 0 * r 0 + p 0 * Q 0 1 * r 1 + p 0 * Q 0 2 * r 2 +
      p 1 * Q 1 0 * r 0 + p 1 * Q 1 1 * r 1 + p 1 * Q 1 2 * r 2 +
      p 2 * Q 2 0 * r 0 + p 2 * Q 2 1 * r 1 + p 2 * Q 2 2 * r 2 := by
  simp only [bil, Fin.sum_univ_three]
  ring

theorem bil_comm {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.IsSymm) (p r : Fin 3 → ℝ) :
    bil Q p r = bil Q r p := by
  have h10 := hQ.apply 0 1
  have h20 := hQ.apply 0 2
  have h21 := hQ.apply 1 2
  rw [bil_expand, bil_expand]
  rw [h10, h20, h21]
  ring

theorem qform_add {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.IsSymm) (p r : Fin 3 → ℝ) :
    qform Q (p + r) = qform Q p + 2 * bil Q p r + qform Q r := by
  have h10 := hQ.apply 0 1
  have h20 := hQ.apply 0 2
  have h21 := hQ.apply 1 2
  rw [qform_eq_bil, qform_eq_bil, qform_eq_bil, bil_expand, bil_expand, bil_expand, bil_expand]
  simp only [Pi.add_apply]
  rw [h10, h20, h21]
  ring

theorem qform_smul (Q : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (p : Fin 3 → ℝ) :
    qform Q (c • p) = c ^ 2 * qform Q p := by
  rw [qform_eq_bil, qform_eq_bil, bil_expand, bil_expand]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem bil_smul_right (Q : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (p r : Fin 3 → ℝ) :
    bil Q p (c • r) = c * bil Q p r := by
  rw [bil_expand, bil_expand]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem qform_sub_qform {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.IsSymm) (u w : Fin 3 → ℝ) :
    qform Q u - qform Q w = bil Q (u - w) (u + w) := by
  have h10 := hQ.apply 0 1
  have h20 := hQ.apply 0 2
  have h21 := hQ.apply 1 2
  rw [qform_eq_bil, qform_eq_bil, bil_expand, bil_expand, bil_expand]
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [h10, h20, h21]
  ring

theorem abs_apply_le_norm (p : Fin 3 → ℝ) (a : Fin 3) : |p a| ≤ ‖p‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm p a

theorem abs_bil_le {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ1 : qmass Q ≤ 1) (p r : Fin 3 → ℝ) :
    |bil Q p r| ≤ ‖p‖ * ‖r‖ := by
  have hterm (a b : Fin 3) : |p a * Q a b * r b| ≤ ‖p‖ * ‖r‖ * |Q a b| := by
    rw [abs_mul, abs_mul]
    have h1 := abs_apply_le_norm p a
    have h2 := abs_apply_le_norm r b
    have := mul_le_mul (mul_le_mul h1 (le_refl |Q a b|) (abs_nonneg _) (norm_nonneg _)) h2
      (abs_nonneg _) (mul_nonneg (norm_nonneg _) (abs_nonneg _))
    nlinarith
  have hpr : 0 ≤ ‖p‖ * ‖r‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc |bil Q p r| ≤ ∑ a, ∑ b, |p a * Q a b * r b| := by
        unfold bil
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        exact Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, ∑ b, ‖p‖ * ‖r‖ * |Q a b| :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
    _ = ‖p‖ * ‖r‖ * qmass Q := by
        unfold qmass
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
    _ ≤ ‖p‖ * ‖r‖ * 1 := mul_le_mul_of_nonneg_left hQ1 hpr
    _ = _ := mul_one _

theorem abs_qform_le {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ1 : qmass Q ≤ 1) (p : Fin 3 → ℝ) :
    |qform Q p| ≤ ‖p‖ ^ 2 := by
  rw [qform_eq_bil, sq]
  exact abs_bil_le hQ1 p p

theorem abs_entry_le_qmass (Q : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3) : |Q a b| ≤ qmass Q :=
  Submission.Obl.k4_real_conic_restoration.entry_le_coeff Q a b

/-! ## Determinants of rows -/

/-- The determinant of three rows. -/
def det3 (x y z : Fin 3 → ℝ) : ℝ := (Matrix.of ![x, y, z]).det

theorem det3_expand (x y z : Fin 3 → ℝ) :
    det3 x y z = x 0 * y 1 * z 2 - x 0 * y 2 * z 1 - x 1 * y 0 * z 2 + x 1 * y 2 * z 0 +
      x 2 * y 0 * z 1 - x 2 * y 1 * z 0 := by
  simp only [det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

/-- For rows of the form `(1, ω)`, the triple determinant is a planar determinant. -/
theorem det3_affine (b x y : Fin 3 → ℝ) (hb : b 0 = 1) (hx : x 0 = 1) (hy : y 0 = 1) :
    det3 b x y = (x 1 - b 1) * (y 2 - b 2) - (x 2 - b 2) * (y 1 - b 1) := by
  rw [det3_expand, hb, hx, hy]
  ring

/-- **The three-point formula.** For three exact zeros of a symmetric conic,
`2 B(x,y) B(x,z) B(y,z) = det(x,y,z)² det Q`. -/
theorem three_point {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.IsSymm) (x y z : Fin 3 → ℝ)
    (hx : qform Q x = 0) (hy : qform Q y = 0) (hz : qform Q z = 0) :
    2 * bil Q x y * bil Q x z * bil Q y z = det3 x y z ^ 2 * Q.det := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![x, y, z]
  let S : Matrix (Fin 3) (Fin 3) ℝ := M * Q * M.transpose
  have hS (i j : Fin 3) : S i j = bil Q (M i) (M j) := by
    simp only [S, Matrix.mul_apply, Matrix.transpose_apply, bil, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hdet : S.det = det3 x y z ^ 2 * Q.det := by
    simp only [S, Matrix.det_mul, Matrix.det_transpose, det3]
    ring
  have hM0 : M 0 = x := rfl
  have hM1 : M 1 = y := rfl
  have hM2 : M 2 = z := rfl
  rw [← hdet, Matrix.det_fin_three]
  simp only [hS, hM0, hM1, hM2]
  rw [← qform_eq_bil, ← qform_eq_bil, ← qform_eq_bil, hx, hy, hz,
    bil_comm hQ y x, bil_comm hQ z x, bil_comm hQ z y]
  ring

/-- The bilinear pairing of two exact zeros is bounded below by a third spread zero. -/
theorem bil_lower {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.IsSymm) (hQ1 : qmass Q ≤ 1)
    (x y z : Fin 3 → ℝ) (hx : qform Q x = 0) (hy : qform Q y = 0) (hz : qform Q z = 0)
    {A₁ : ℝ} (hA₁ : 0 ≤ A₁) (hxA : ‖x‖ ≤ A₁) (hyA : ‖y‖ ≤ A₁) (hzA : ‖z‖ ≤ A₁) :
    det3 x y z ^ 2 * |Q.det| ≤ 2 * A₁ ^ 4 * |bil Q x y| := by
  have h := three_point hQ x y z hx hy hz
  have hxz : |bil Q x z| ≤ A₁ ^ 2 := by
    have := abs_bil_le hQ1 x z
    nlinarith [norm_nonneg x, norm_nonneg z]
  have hyz : |bil Q y z| ≤ A₁ ^ 2 := by
    have := abs_bil_le hQ1 y z
    nlinarith [norm_nonneg y, norm_nonneg z]
  have habs : det3 x y z ^ 2 * |Q.det| = 2 * |bil Q x y| * |bil Q x z| * |bil Q y z| := by
    have := congrArg abs h
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two, abs_pow, sq_abs] at this
    linarith
  rw [habs]
  have hp : 0 ≤ |bil Q x y| := abs_nonneg _
  have := mul_le_mul hxz hyz (abs_nonneg _) (by positivity)
  nlinarith

/-! ## Univariate Lagrange bounds -/

theorem eval_lagrange_basis {D : ℕ} (τs : Fin (D + 1) → ℝ) (i : Fin (D + 1)) (τ : ℝ) :
    (Lagrange.basis Finset.univ τs i).eval τ =
      ∏ j ∈ Finset.univ.erase i, ((τs i - τs j)⁻¹ * (τ - τs j)) := by
  simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]

/-- **Lagrange value bound.** A polynomial of degree at most `D` which is at most `ε` at
`D+1` nodes of mutual gap `sep`, all of absolute value at most `T`, is at most
`(D+1) ε ((|τ|+T)/sep)^D` everywhere. -/
theorem lagrange_value_bound (D : ℕ) (g : Polynomial ℝ) (hg : g.natDegree ≤ D)
    (τs : Fin (D + 1) → ℝ) {sep T ε : ℝ} (hsep : 0 < sep)
    (hgap : ∀ i j, i ≠ j → sep ≤ |τs i - τs j|) (hT : ∀ i, |τs i| ≤ T)
    (hε : ∀ i, |g.eval (τs i)| ≤ ε) (τ : ℝ) :
    |g.eval τ| ≤ (D + 1) * ε * ((|τ| + T) / sep) ^ D := by
  classical
  have hinj : Set.InjOn τs (Finset.univ : Finset (Fin (D + 1))) := by
    intro i _ j _ hij
    by_contra hne
    have := hgap i j hne
    rw [hij, sub_self, abs_zero] at this
    linarith
  have hdeg : g.degree < (Finset.univ : Finset (Fin (D + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (Polynomial.degree_le_natDegree) (by exact_mod_cast Nat.lt_succ_of_le hg)
  have hrep := Lagrange.eq_interpolate hinj hdeg
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0)
  have hT0 : 0 ≤ T := (abs_nonneg _).trans (hT 0)
  have hbasis (i : Fin (D + 1)) :
      |(Lagrange.basis Finset.univ τs i).eval τ| ≤ ((|τ| + T) / sep) ^ D := by
    rw [eval_lagrange_basis, Finset.abs_prod]
    have hcard : (Finset.univ.erase i).card = D := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      simp
    calc ∏ j ∈ Finset.univ.erase i, |(τs i - τs j)⁻¹ * (τ - τs j)|
        ≤ ∏ j ∈ Finset.univ.erase i, ((|τ| + T) / sep) := by
          refine Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) ?_
          intro j hj
          have hji : j ≠ i := Finset.ne_of_mem_erase hj
          have hg := hgap i j (Ne.symm hji)
          have hpos : 0 < |τs i - τs j| := lt_of_lt_of_le hsep hg
          rw [abs_mul, abs_inv]
          have hnum : |τ - τs j| ≤ |τ| + T :=
            (abs_sub _ _).trans (add_le_add le_rfl (hT j))
          calc |τs i - τs j|⁻¹ * |τ - τs j| ≤ sep⁻¹ * (|τ| + T) := by
                apply mul_le_mul _ hnum (abs_nonneg _) (inv_nonneg.mpr hsep.le)
                exact inv_anti₀ hsep hg
            _ = (|τ| + T) / sep := by rw [div_eq_inv_mul]
      _ = ((|τ| + T) / sep) ^ D := by rw [Finset.prod_const, hcard]
  rw [hrep, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  calc |∑ i, (Polynomial.C (g.eval (τs i)) * Lagrange.basis Finset.univ τs i).eval τ|
      ≤ ∑ i : Fin (D + 1), |(Polynomial.C (g.eval (τs i)) * Lagrange.basis Finset.univ τs i).eval τ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (D + 1), ε * ((|τ| + T) / sep) ^ D := by
        apply Finset.sum_le_sum
        intro i _
        rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul]
        exact mul_le_mul (hε i) (hbasis i) (abs_nonneg _) hε0
    _ = (D + 1) * ε * ((|τ| + T) / sep) ^ D := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-! ## Homogenized evaluation -/

/-- The degree of a monomial exponent. -/
def mdeg (m : Fin 3 →₀ ℕ) : ℕ := m.sum fun _ e => e

/-- The value at `x` of the degree-`q` homogenization of `P` in the first variable. -/
def homEval (q : ℕ) (P : MvPolynomial (Fin 3) ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ m ∈ P.support, P.coeff m * (∏ i, x i ^ m i) * x 0 ^ (q - mdeg m)

/-- The same homogenization along polynomial coordinates. -/
def homPoly (q : ℕ) (P : MvPolynomial (Fin 3) ℝ) (f : Fin 3 → Polynomial ℝ) : Polynomial ℝ :=
  ∑ m ∈ P.support, Polynomial.C (P.coeff m) * (∏ i, f i ^ m i) * f 0 ^ (q - mdeg m)

theorem eval_homPoly (q : ℕ) (P : MvPolynomial (Fin 3) ℝ) (f : Fin 3 → Polynomial ℝ) (τ : ℝ) :
    (homPoly q P f).eval τ = homEval q P (fun i => (f i).eval τ) := by
  simp only [homPoly, homEval, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_pow]

theorem natDegree_homPoly (q : ℕ) (P : MvPolynomial (Fin 3) ℝ) (hP : P.totalDegree ≤ q)
    (f : Fin 3 → Polynomial ℝ) (hf : ∀ i, (f i).natDegree ≤ 2) :
    (homPoly q P f).natDegree ≤ 2 * q := by
  unfold homPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  have hmq : mdeg m ≤ q := (le_totalDegree hm).trans hP
  have hsum : ∑ i, m i = mdeg m := by
    unfold mdeg
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have hprod : (∏ i, f i ^ m i).natDegree ≤ 2 * mdeg m := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ i, (f i ^ m i).natDegree ≤ ∑ i, 2 * m i := by
          apply Finset.sum_le_sum
          intro i _
          exact (Polynomial.natDegree_pow_le).trans
            (by simpa [mul_comm] using Nat.mul_le_mul_left (m i) (hf i))
      _ = 2 * mdeg m := by rw [← Finset.mul_sum, hsum]
  have hlast : (f 0 ^ (q - mdeg m)).natDegree ≤ 2 * (q - mdeg m) :=
    (Polynomial.natDegree_pow_le).trans (by simpa [mul_comm] using Nat.mul_le_mul_left (q - mdeg m) (hf 0))
  have hfirst : (Polynomial.C (P.coeff m) * ∏ i, f i ^ m i).natDegree ≤ 2 * mdeg m :=
    (Polynomial.natDegree_C_mul_le _ _).trans hprod
  refine (Polynomial.natDegree_mul_le).trans ?_
  omega

theorem homEval_of_first_one (q : ℕ) (P : MvPolynomial (Fin 3) ℝ) (x : Fin 3 → ℝ)
    (hx : x 0 = 1) : homEval q P x = MvPolynomial.eval x P := by
  rw [MvPolynomial.eval_eq', homEval]
  apply Finset.sum_congr rfl
  intro m _
  rw [hx, one_pow, mul_one]

theorem homEval_smul (q : ℕ) (P : MvPolynomial (Fin 3) ℝ) (hP : P.totalDegree ≤ q)
    (c : ℝ) (x : Fin 3 → ℝ) : homEval q P (c • x) = c ^ q * homEval q P x := by
  unfold homEval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hmq : mdeg m ≤ q := (le_totalDegree hm).trans hP
  have hsum : ∑ i, m i = mdeg m := by
    unfold mdeg
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have hprod : ∏ i, (c • x) i ^ m i = c ^ mdeg m * ∏ i, x i ^ m i := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hsum]
  rw [hprod]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  have hq : c ^ q = c ^ mdeg m * c ^ (q - mdeg m) := by
    rw [← pow_add, Nat.add_sub_cancel' hmq]
  rw [hq]
  ring

/-! ## The pencil through a base zero -/

/-- The second intersection map of the pencil through `b₀`. -/
def pencil (Q : Matrix (Fin 3) (Fin 3) ℝ) (b₀ v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  qform Q v • b₀ - (2 * bil Q b₀ v) • v

theorem pencil_smul (Q : Matrix (Fin 3) (Fin 3) ℝ) (b₀ v : Fin 3 → ℝ) (c : ℝ) :
    pencil Q b₀ (c • v) = (c ^ 2) • pencil Q b₀ v := by
  unfold pencil
  rw [qform_smul, bil_smul_right]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The pencil hits the zero.** For an exact zero `x` with `x 0 = 1` and `v = x - b₀`,
the pencil value is `qform Q v • x`. -/
theorem pencil_of_zero {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.IsSymm) (b₀ x : Fin 3 → ℝ)
    (hb : qform Q b₀ = 0) (hx : qform Q x = 0) :
    pencil Q b₀ (x - b₀) = qform Q (x - b₀) • x := by
  have hsplit := qform_add hQ b₀ (x - b₀)
  have hsum : b₀ + (x - b₀) = x := by abel
  rw [hsum, hx, hb] at hsplit
  have h2 : 2 * bil Q b₀ (x - b₀) = -qform Q (x - b₀) := by linarith
  unfold pencil
  rw [h2]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The pencil value of a zero, homogenized. -/
theorem homEval_pencil_of_zero {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.IsSymm)
    (q : ℕ) (P : MvPolynomial (Fin 3) ℝ) (hP : P.totalDegree ≤ q) (b₀ x : Fin 3 → ℝ)
    (hb : qform Q b₀ = 0) (hx : qform Q x = 0) (hx0 : x 0 = 1) :
    homEval q P (pencil Q b₀ (x - b₀)) = qform Q (x - b₀) ^ q * MvPolynomial.eval x P := by
  rw [pencil_of_zero hQ b₀ x hb hx, homEval_smul q P hP, homEval_of_first_one q P x hx0]

/-- The chart line of directions `τ c + c^⊥`, in the plane `v 0 = 0`. -/
def chartVec (c₁ c₂ τ : ℝ) : Fin 3 → ℝ := ![0, τ * c₁ - c₂, τ * c₂ + c₁]

/-- Every direction of the plane `v 0 = 0` off the chart's infinity is a multiple of a chart vector. -/
theorem div_chart_sub (D N den a b : ℝ) (hD : D ≠ 0) :
    D / den * (N / D * a - b) = (N * a - D * b) / den := by
  rw [div_mul_eq_mul_div, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hD]
  try ring

theorem div_chart_add (D N den a b : ℝ) (hD : D ≠ 0) :
    D / den * (N / D * a + b) = (N * a + D * b) / den := by
  rw [div_mul_eq_mul_div, mul_add, ← mul_assoc, mul_div_cancel₀ _ hD]
  try ring

theorem eq_smul_chartVec (c₁ c₂ : ℝ) (v : Fin 3 → ℝ) (hv : v 0 = 0)
    (hD : c₁ * v 2 - c₂ * v 1 ≠ 0) (hc : c₁ ^ 2 + c₂ ^ 2 ≠ 0) :
    v = ((c₁ * v 2 - c₂ * v 1) / (c₁ ^ 2 + c₂ ^ 2)) •
      chartVec c₁ c₂ ((c₁ * v 1 + c₂ * v 2) / (c₁ * v 2 - c₂ * v 1)) := by
  have e1 : v 1 = ((c₁ * v 2 - c₂ * v 1) / (c₁ ^ 2 + c₂ ^ 2)) *
      ((c₁ * v 1 + c₂ * v 2) / (c₁ * v 2 - c₂ * v 1) * c₁ - c₂) := by
    rw [div_chart_sub _ _ _ _ _ hD, eq_div_iff hc]
    ring
  have e2 : v 2 = ((c₁ * v 2 - c₂ * v 1) / (c₁ ^ 2 + c₂ ^ 2)) *
      ((c₁ * v 1 + c₂ * v 2) / (c₁ * v 2 - c₂ * v 1) * c₂ + c₁) := by
    rw [div_chart_add _ _ _ _ _ hD, eq_div_iff hc]
    ring
  ext i
  fin_cases i
  · simp [chartVec, hv]
  · simpa [chartVec] using e1
  · simpa [chartVec] using e2

/-- The pencil along the chart, as polynomial coordinates. -/
def pencilPoly (Q : Matrix (Fin 3) (Fin 3) ℝ) (b₀ : Fin 3 → ℝ) (c₁ c₂ : ℝ) :
    Fin 3 → Polynomial ℝ :=
  let V : Fin 3 → Polynomial ℝ :=
    ![0, Polynomial.C c₁ * Polynomial.X - Polynomial.C c₂,
      Polynomial.C c₂ * Polynomial.X + Polynomial.C c₁]
  fun i => (∑ a, ∑ b, V a * Polynomial.C (Q a b) * V b) * Polynomial.C (b₀ i) -
    Polynomial.C 2 * (∑ a, ∑ b, Polynomial.C (b₀ a) * Polynomial.C (Q a b) * V b) * V i

theorem eval_pencilPoly (Q : Matrix (Fin 3) (Fin 3) ℝ) (b₀ : Fin 3 → ℝ) (c₁ c₂ τ : ℝ) :
    (fun i => (pencilPoly Q b₀ c₁ c₂ i).eval τ) = pencil Q b₀ (chartVec c₁ c₂ τ) := by
  ext i
  have hV (a : Fin 3) : (![0, Polynomial.C c₁ * Polynomial.X - Polynomial.C c₂,
      Polynomial.C c₂ * Polynomial.X + Polynomial.C c₁] a : Polynomial ℝ).eval τ =
      chartVec c₁ c₂ τ a := by
    fin_cases a <;> simp [chartVec] <;> ring
  simp only [pencilPoly, pencil, qform, bil, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_finsetSum, Polynomial.eval_C, hV, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  try ring

theorem natDegree_pencilPoly (Q : Matrix (Fin 3) (Fin 3) ℝ) (b₀ : Fin 3 → ℝ) (c₁ c₂ : ℝ)
    (i : Fin 3) : (pencilPoly Q b₀ c₁ c₂ i).natDegree ≤ 2 := by
  set V : Fin 3 → Polynomial ℝ := ![0, Polynomial.C c₁ * Polynomial.X - Polynomial.C c₂,
      Polynomial.C c₂ * Polynomial.X + Polynomial.C c₁] with hVdef
  have hV (a : Fin 3) : (V a).natDegree ≤ 1 := by
    fin_cases a
    · simp [hVdef]
    · simp only [hVdef, Matrix.cons_val_one, Matrix.head_cons]
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
    · simp only [hVdef, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have hquad : (∑ a, ∑ b, V a * Polynomial.C (Q a b) * V b).natDegree ≤ 2 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro a _
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro b _
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 : (V a * Polynomial.C (Q a b)).natDegree ≤ 1 :=
      (Polynomial.natDegree_mul_C_le _ _).trans (hV a)
    have h2 := hV b
    omega
  have hlin : (∑ a, ∑ b, Polynomial.C (b₀ a) * Polynomial.C (Q a b) * V b).natDegree ≤ 1 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro a _
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro b _
    rw [← Polynomial.C_mul]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hV b)
  have hi : (pencilPoly Q b₀ c₁ c₂ i) = (∑ a, ∑ b, V a * Polynomial.C (Q a b) * V b) *
      Polynomial.C (b₀ i) - Polynomial.C 2 *
        (∑ a, ∑ b, Polynomial.C (b₀ a) * Polynomial.C (Q a b) * V b) * V i := rfl
  rw [hi]
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_mul_C_le _ _).trans hquad
  · refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 : (Polynomial.C 2 * ∑ a, ∑ b, Polynomial.C (b₀ a) * Polynomial.C (Q a b) * V b).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans hlin
    have h2 := hV i
    omega

/-- The binary form of the pencil, in the chart. -/
def pencilForm (q : ℕ) (P : MvPolynomial (Fin 3) ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (b₀ : Fin 3 → ℝ) (c₁ c₂ : ℝ) : Polynomial ℝ :=
  homPoly q P (pencilPoly Q b₀ c₁ c₂)

theorem eval_pencilForm (q : ℕ) (P : MvPolynomial (Fin 3) ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (b₀ : Fin 3 → ℝ) (c₁ c₂ τ : ℝ) :
    (pencilForm q P Q b₀ c₁ c₂).eval τ = homEval q P (pencil Q b₀ (chartVec c₁ c₂ τ)) := by
  rw [pencilForm, eval_homPoly, eval_pencilPoly]

theorem natDegree_pencilForm (q : ℕ) (P : MvPolynomial (Fin 3) ℝ) (hP : P.totalDegree ≤ q)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (b₀ : Fin 3 → ℝ) (c₁ c₂ : ℝ) :
    (pencilForm q P Q b₀ c₁ c₂).natDegree ≤ 2 * q :=
  natDegree_homPoly q P hP _ (natDegree_pencilPoly Q b₀ c₁ c₂)

/-- **The pencil identity at a zero.** For an exact zero `x` with `x 0 = 1`, off the chart's
infinity, the binary form at the chart parameter of `x - b₀` recovers `P(x)`. -/
theorem pencilForm_at_zero {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.IsSymm)
    (q : ℕ) (P : MvPolynomial (Fin 3) ℝ) (hP : P.totalDegree ≤ q) (b₀ x : Fin 3 → ℝ)
    (hb : qform Q b₀ = 0) (hb0 : b₀ 0 = 1) (hx : qform Q x = 0) (hx0 : x 0 = 1)
    (c₁ c₂ : ℝ) (hc : c₁ ^ 2 + c₂ ^ 2 ≠ 0)
    (hD : c₁ * (x 2 - b₀ 2) - c₂ * (x 1 - b₀ 1) ≠ 0) :
    ((c₁ * (x 2 - b₀ 2) - c₂ * (x 1 - b₀ 1)) / (c₁ ^ 2 + c₂ ^ 2)) ^ (2 * q) *
        (pencilForm q P Q b₀ c₁ c₂).eval
          ((c₁ * (x 1 - b₀ 1) + c₂ * (x 2 - b₀ 2)) / (c₁ * (x 2 - b₀ 2) - c₂ * (x 1 - b₀ 1))) =
      qform Q (x - b₀) ^ q * MvPolynomial.eval x P := by
  have hv0 : (x - b₀) 0 = 0 := by simp [hx0, hb0]
  have hrep := eq_smul_chartVec c₁ c₂ (x - b₀) hv0 (by simpa using hD) hc
  simp only [Pi.sub_apply] at hrep
  set lam := (c₁ * (x 2 - b₀ 2) - c₂ * (x 1 - b₀ 1)) / (c₁ ^ 2 + c₂ ^ 2) with hlam
  set τ := (c₁ * (x 1 - b₀ 1) + c₂ * (x 2 - b₀ 2)) / (c₁ * (x 2 - b₀ 2) - c₂ * (x 1 - b₀ 1))
    with hτ
  have hpen : pencil Q b₀ (x - b₀) = (lam ^ 2) • pencil Q b₀ (chartVec c₁ c₂ τ) := by
    rw [hrep, pencil_smul]
  rw [eval_pencilForm, ← homEval_pencil_of_zero hQ q P hP b₀ x hb hx hx0, hpen,
    homEval_smul q P hP, pow_mul]

/-! ## A chart of the pencil avoiding all nodes -/

/-- Among `n+1` candidate slopes `(1, k)`, one is uniformly transverse to `n` given nonzero
planar vectors. -/
theorem chart_candidate (n : ℕ) (ω : Fin n → ℝ × ℝ) (hω : ∀ j, 0 < |(ω j).1| + |(ω j).2|) :
    ∃ k : Fin (n + 1), ∀ j, (1 / (4 * ((n : ℝ) + 1) ^ 2)) * ((1 + (k : ℝ)) *
      (|(ω j).1| + |(ω j).2|)) ≤ |(ω j).2 - (k : ℝ) * (ω j).1| := by
  by_contra hcon
  push_neg at hcon
  choose J hJ using hcon
  obtain ⟨k, k', hkk', hJk⟩ := Fintype.exists_ne_map_eq_of_card_lt J (by simp)
  set θ : ℝ := 1 / (4 * ((n : ℝ) + 1) ^ 2) with hθ
  set w := ω (J k) with hw
  have h1 := hJ k
  have h2 := hJ k'
  rw [← hJk] at h2
  rw [← hw] at h1 h2
  have hpos := hω (J k)
  rw [← hw] at hpos
  have hk : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
  have hk' : (k' : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp k'.isLt
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hk0' : (0 : ℝ) ≤ k' := Nat.cast_nonneg _
  have hdiff : (1 : ℝ) ≤ |(k' : ℝ) - k| := by
    have hne : (k : ℕ) ≠ k' := fun h => hkk' (Fin.ext h)
    rcases lt_or_gt_of_ne hne with h | h
    · have : (k : ℝ) + 1 ≤ k' := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (k' : ℝ) + 1 ≤ k := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]; linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθn : θ * ((n : ℝ) + 1) * (2 * n + 3) < 1 := by
    rw [hθ]
    rw [show 1 / (4 * ((n : ℝ) + 1) ^ 2) * ((n : ℝ) + 1) * (2 * n + 3) =
      (2 * n + 3) / (4 * ((n : ℝ) + 1)) by field_simp; try ring]
    rw [div_lt_one (by positivity)]
    linarith
  set W := |w.1| + |w.2| with hW
  -- the first coordinate is small
  have hW0 : 0 ≤ W := hpos.le
  have hb1 : θ * ((1 + (k : ℝ)) * W) ≤ θ * (((n : ℝ) + 1) * W) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hW0) hθ0.le
  have hb2 : θ * ((1 + (k' : ℝ)) * W) ≤ θ * (((n : ℝ) + 1) * W) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hW0) hθ0.le
  have hw1 : |(k' : ℝ) - k| * |w.1| ≤ θ * (2 * ((n : ℝ) + 1)) * W := by
    have : |((k' : ℝ) - k) * w.1| ≤ |w.2 - (k : ℝ) * w.1| + |w.2 - (k' : ℝ) * w.1| := by
      rw [show ((k' : ℝ) - k) * w.1 = (w.2 - (k : ℝ) * w.1) - (w.2 - (k' : ℝ) * w.1) by ring]
      exact abs_sub _ _
    rw [abs_mul] at this
    have e : θ * (2 * ((n : ℝ) + 1)) * W = θ * (((n : ℝ) + 1) * W) + θ * (((n : ℝ) + 1) * W) := by
      ring
    linarith
  have hw1' : |w.1| ≤ θ * (2 * ((n : ℝ) + 1)) * W := by
    have := mul_le_mul_of_nonneg_right hdiff (abs_nonneg w.1)
    linarith
  have hw2 : |w.2| ≤ θ * ((n : ℝ) + 1) * W + n * |w.1| := by
    have h3 : |w.2| ≤ |w.2 - (k : ℝ) * w.1| + |(k : ℝ) * w.1| := by
      calc |w.2| = |(w.2 - (k : ℝ) * w.1) + (k : ℝ) * w.1| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    rw [abs_mul, abs_of_nonneg hk0] at h3
    have h4 : (k : ℝ) * |w.1| ≤ n * |w.1| := mul_le_mul_of_nonneg_right hk (abs_nonneg _)
    nlinarith
  have hWle : W ≤ θ * ((n : ℝ) + 1) * (2 * n + 3) * W := by
    have : W = |w.1| + |w.2| := rfl
    nlinarith [abs_nonneg w.1, hW]
  nlinarith

/-! ## Interpolation along the conic -/

/-- The radius, around a node, of the conic arc controlled by the interpolation. -/
def a1Rad (q : ℕ) (A₁ δ : ℝ) : ℝ :=
  (1 / (4 * (2 * (q : ℝ) + 2) ^ 2)) * δ / (16 * (2 * (q : ℝ) + 2) * A₁ ^ 7)

/-- The constant of the interpolation bound. -/
def a1C (q : ℕ) : ℝ :=
  (5 * (2 * (q : ℝ) + 2)) ^ (2 * q) * (2 * q + 1) * 4 ^ q *
    (16 * (2 * (q : ℝ) + 2) ^ 4) ^ (2 * q) * (2624 * (2 * (q : ℝ) + 2) ^ 5) ^ (2 * q) * 2 ^ q

theorem bil_sub_right (Q : Matrix (Fin 3) (Fin 3) ℝ) (p r w : Fin 3 → ℝ) :
    bil Q p (r - w) = bil Q p r - bil Q p w := by
  rw [bil_expand, bil_expand, bil_expand]
  simp only [Pi.sub_apply]
  ring

theorem a1Rad_pos (q : ℕ) {A₁ δ : ℝ} (hA₁ : 2 ≤ A₁) (hδ : 0 < δ) : 0 < a1Rad q A₁ δ := by
  unfold a1Rad
  have : 0 < A₁ := by linarith
  positivity

/-- The radius conditions used by the interpolation. -/
theorem a1Rad_facts (q : ℕ) {A₁ δ : ℝ} (hA₁ : 2 ≤ A₁) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (2 * (q : ℝ) + 2) * a1Rad q A₁ δ ≤ (1 / (4 * (2 * (q : ℝ) + 2) ^ 2)) / (8 * A₁ ^ 2) ∧
      a1Rad q A₁ δ ≤ 1 / 2 ∧ a1Rad q A₁ δ * (4 * A₁ + 1) ≤ δ / (2 * A₁ ^ 6) := by
  have hA0 : 0 < A₁ := by linarith
  have hA1 : 1 ≤ A₁ := by linarith
  set κ : ℝ := 2 * (q : ℝ) + 2 with hκ
  have hκ2 : 2 ≤ κ := by have : (0 : ℝ) ≤ q := Nat.cast_nonneg q; linarith
  have hκ0 : 0 < κ := by linarith
  set θ : ℝ := 1 / (4 * κ ^ 2) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by positivity)]
    nlinarith
  have hA5 : 1 ≤ A₁ ^ 5 := one_le_pow₀ hA1
  have hA7 : 1 ≤ A₁ ^ 7 := one_le_pow₀ hA1
  have hrad : a1Rad q A₁ δ = θ * δ / (16 * κ * A₁ ^ 7) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hrad]
    have e1 : κ * (θ * δ / (16 * κ * A₁ ^ 7)) = θ * δ / (16 * A₁ ^ 7) := by
      field_simp
    rw [e1, div_le_div_iff₀ (by positivity) (by positivity)]
    have hδA : δ ≤ 2 * A₁ ^ 5 := by linarith
    calc θ * δ * (8 * A₁ ^ 2) ≤ θ * (2 * A₁ ^ 5) * (8 * A₁ ^ 2) := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδA hθ0.le) (by positivity)
      _ = θ * (16 * A₁ ^ 7) := by ring
  · rw [hrad, div_le_iff₀ (by positivity)]
    have h1 : θ * δ ≤ 1 := by
      calc θ * δ ≤ 1 * 1 := mul_le_mul hθ1 hδ1 hδ.le zero_le_one
        _ = 1 := by ring
    have h2 : 16 ≤ 1 / 2 * (16 * κ * A₁ ^ 7) := by
      have : 2 * 1 ≤ κ * A₁ ^ 7 := mul_le_mul hκ2 hA7 zero_le_one hκ0.le
      linarith
    linarith
  · rw [hrad]
    have h41 : 4 * A₁ + 1 ≤ 5 * A₁ := by linarith
    calc θ * δ / (16 * κ * A₁ ^ 7) * (4 * A₁ + 1) ≤ θ * δ / (16 * κ * A₁ ^ 7) * (5 * A₁) :=
          mul_le_mul_of_nonneg_left h41 (by positivity)
      _ = 5 * θ * δ / (16 * κ * A₁ ^ 6) := by field_simp; try ring
      _ ≤ δ / (2 * A₁ ^ 6) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h5 : 5 * θ * 2 ≤ 16 * κ := by linarith
          have hδA : 0 ≤ δ * A₁ ^ 6 := by positivity
          calc 5 * θ * δ * (2 * A₁ ^ 6) = (5 * θ * 2) * (δ * A₁ ^ 6) := by ring
            _ ≤ (16 * κ) * (δ * A₁ ^ 6) := mul_le_mul_of_nonneg_right h5 hδA
            _ = δ * (16 * κ * A₁ ^ 6) := by ring

theorem abs_add_mul_le (a b c : ℝ) (hc : 0 ≤ c) :
    |a + c * b| ≤ (1 + c) * (|a| + |b|) := by
  have h := abs_add_le a (c * b)
  rw [abs_mul, abs_of_nonneg hc] at h
  have e : (1 + c) * (|a| + |b|) = |a| + c * |b| + (|b| + c * |a|) := by ring
  have h1 := mul_nonneg hc (abs_nonneg a)
  linarith [abs_nonneg b]

theorem abs_sub_mul_le (a b c : ℝ) (hc : 0 ≤ c) :
    |a - c * b| ≤ (1 + c) * (|a| + |b|) := by
  have h := abs_sub a (c * b)
  rw [abs_mul, abs_of_nonneg hc] at h
  have e : (1 + c) * (|a| + |b|) = |a| + c * |b| + (|b| + c * |a|) := by ring
  have h1 := mul_nonneg hc (abs_nonneg a)
  linarith [abs_nonneg b]

theorem a1_const_identity (q : ℕ) (κ A₁ δ η' : ℝ) (hA : 0 < A₁) (hδ : 0 < δ) :
    (5 * κ * A₁) ^ (2 * q) * ((2 * q + 1) * ((4 * A₁ ^ 2) ^ q * (16 * κ ^ 4 * A₁ ^ 2) ^ (2 * q) * η') *
      (2624 * κ ^ 5 * A₁ ^ 6) ^ (2 * q)) / (δ / (2 * A₁ ^ 6)) ^ q =
    (5 * κ) ^ (2 * q) * (2 * q + 1) * 4 ^ q * (16 * κ ^ 4) ^ (2 * q) * (2624 * κ ^ 5) ^ (2 * q) * 2 ^ q *
      A₁ ^ (26 * q) * δ⁻¹ ^ q * η' := by
  rw [div_pow, div_div_eq_mul_div, inv_pow]
  have hA26 : A₁ ^ (26 * q) = (A₁ ^ 2) ^ q * ((A₁ ^ 2) ^ (2 * q) * (A₁ ^ (2 * q) *
      ((A₁ ^ 6) ^ (2 * q) * (A₁ ^ 6) ^ q))) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    ring
  rw [hA26, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
  field_simp
  ring

set_option maxHeartbeats 1600000 in
/-- **Interpolation along the conic.** If `2q+1` spread exact zeros of a nondegenerate
normalized conic are `η'`-zeros of a degree-`q` polynomial `P`, then `P` is small on the
whole conic arc of radius `a1Rad` around the first of them. -/
theorem conic_interpolation (q : ℕ) (hq : 1 ≤ q) {P : MvPolynomial (Fin 3) ℝ}
    (hP : P.totalDegree ≤ q) {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.IsSymm) (hQ1 : qmass Q ≤ 1)
    {A₁ δ η' : ℝ} (hA₁ : 2 ≤ A₁) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hdet : δ ≤ |Q.det|) (hη : 0 ≤ η')
    (b₀ : Fin 3 → ℝ) (hb0 : b₀ 0 = 1) (hbz : qform Q b₀ = 0) (hbA : ‖b₀‖ ≤ A₁)
    (p : Fin (2 * q + 1) → Fin 3 → ℝ)
    (hp : ∀ j, p j 0 = 1 ∧ qform Q (p j) = 0 ∧ ‖p j‖ ≤ A₁ ∧ |MvPolynomial.eval (p j) P| ≤ η')
    (hdetp : ∀ j k, j ≠ k → A₁⁻¹ ≤ |det3 b₀ (p j) (p k)|)
    (x : Fin 3 → ℝ) (hx0 : x 0 = 1) (hxz : qform Q x = 0)
    (hxr : ‖x - p ⟨0, by omega⟩‖ ≤ a1Rad q A₁ δ) :
    |MvPolynomial.eval x P| ≤ a1C q * A₁ ^ (26 * q) * δ⁻¹ ^ q * η' := by
  classical
  have hA0 : 0 < A₁ := by linarith
  have hA1 : 1 ≤ A₁ := by linarith
  set κ : ℝ := 2 * (q : ℝ) + 2 with hκ
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hκ4 : 4 ≤ κ := by linarith
  have hκ0 : 0 < κ := by linarith
  set θ : ℝ := 1 / (4 * κ ^ 2) with hθ
  have hθ0 : 0 < θ := by positivity
  obtain ⟨hrad1, hrad2, hrad3⟩ := a1Rad_facts q hA₁ hδ hδ1
  rw [← hκ, ← hθ] at hrad1
  set r₁ := a1Rad q A₁ δ with hr₁
  have hr0 : 0 ≤ r₁ := (a1Rad_pos q hA₁ hδ).le
  set i0 : Fin (2 * q + 1) := ⟨0, by omega⟩ with hi0
  set i1 : Fin (2 * q + 1) := ⟨1, by omega⟩ with hi1
  have hi01 : i0 ≠ i1 := by simp [hi0, hi1, Fin.ext_iff]
  -- planar nodes
  set ω : Fin (2 * q + 1) → ℝ × ℝ := fun j => (p j 1 - b₀ 1, p j 2 - b₀ 2) with hωdef
  have hcomp (j : Fin (2 * q + 1)) (i : Fin 3) : |p j i - b₀ i| ≤ 2 * A₁ := by
    have h1 := abs_apply_le_norm (p j) i
    have h2 := abs_apply_le_norm b₀ i
    have := abs_sub (p j i) (b₀ i)
    linarith [(hp j).2.2.1]
  have hΩup (j : Fin (2 * q + 1)) : |(ω j).1| + |(ω j).2| ≤ 4 * A₁ := by
    simp only [hωdef]
    linarith [hcomp j 1, hcomp j 2]
  have hdet2 (j k : Fin (2 * q + 1)) :
      det3 b₀ (p j) (p k) = (ω j).1 * (ω k).2 - (ω j).2 * (ω k).1 := by
    rw [det3_affine b₀ (p j) (p k) hb0 (hp j).1 (hp k).1]
  have hdet2le (a b : ℝ × ℝ) : |a.1 * b.2 - a.2 * b.1| ≤ (|a.1| + |a.2|) * (|b.1| + |b.2|) := by
    have h := abs_sub (a.1 * b.2) (a.2 * b.1)
    rw [abs_mul, abs_mul] at h
    have e : (|a.1| + |a.2|) * (|b.1| + |b.2|) =
        |a.1| * |b.2| + |a.2| * |b.1| + (|a.1| * |b.1| + |a.2| * |b.2|) := by ring
    have h1 := mul_nonneg (abs_nonneg a.1) (abs_nonneg b.1)
    have h2 := mul_nonneg (abs_nonneg a.2) (abs_nonneg b.2)
    linarith
  have hΩlow (j : Fin (2 * q + 1)) : 1 / (4 * A₁ ^ 2) ≤ |(ω j).1| + |(ω j).2| := by
    obtain ⟨k, hk⟩ : ∃ k, k ≠ j := by
      by_cases h : j = i0
      · exact ⟨i1, by rw [h]; exact hi01.symm⟩
      · exact ⟨i0, Ne.symm h⟩
    have h1 := hdetp j k hk.symm
    rw [hdet2] at h1
    have h2 := h1.trans (hdet2le (ω j) (ω k))
    have hΩ0 : 0 ≤ |(ω j).1| + |(ω j).2| := by positivity
    have h3 : A₁⁻¹ ≤ (|(ω j).1| + |(ω j).2|) * (4 * A₁) :=
      h2.trans (mul_le_mul_of_nonneg_left (hΩup k) hΩ0)
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) = A₁⁻¹ * A₁ := (inv_mul_cancel₀ hA0.ne').symm
      _ ≤ (|(ω j).1| + |(ω j).2|) * (4 * A₁) * A₁ := mul_le_mul_of_nonneg_right h3 hA0.le
      _ = _ := by ring
  -- the chart
  obtain ⟨k, hk⟩ := chart_candidate (2 * q + 1) ω (fun j => by
    have := hΩlow j
    have : 0 < 1 / (4 * A₁ ^ 2) := by positivity
    linarith)
  have hθk : 1 / (4 * (((2 * q + 1 : ℕ) : ℝ) + 1) ^ 2) = θ := by
    rw [hθ, hκ]; push_cast; ring
  rw [hθk] at hk
  set c₂ : ℝ := (k : ℝ) with hc₂
  have hc20 : 0 ≤ c₂ := Nat.cast_nonneg _
  have hc2κ : 1 + c₂ ≤ κ := by
    have : (k : ℝ) ≤ 2 * q + 1 := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
    rw [hκ]; linarith
  set den : ℝ := (1 : ℝ) ^ 2 + c₂ ^ 2 with hden
  have hden1 : 1 ≤ den := by rw [hden, one_pow]; exact le_add_of_nonneg_right (sq_nonneg c₂)
  have hden0 : den ≠ 0 := by linarith
  set D : Fin (2 * q + 1) → ℝ := fun j => 1 * (p j 2 - b₀ 2) - c₂ * (p j 1 - b₀ 1) with hD
  set N : Fin (2 * q + 1) → ℝ := fun j => 1 * (p j 1 - b₀ 1) + c₂ * (p j 2 - b₀ 2) with hN
  have hDω (j : Fin (2 * q + 1)) : D j = (ω j).2 - c₂ * (ω j).1 := by simp [hD, hωdef]
  have hDlow (j : Fin (2 * q + 1)) : θ * (1 / (4 * A₁ ^ 2)) ≤ |D j| := by
    rw [hDω]
    have h1 := hk j
    have h3 : 1 / (4 * A₁ ^ 2) ≤ (1 + c₂) * (|(ω j).1| + |(ω j).2|) :=
      (hΩlow j).trans (le_mul_of_one_le_left (by positivity) (by linarith))
    exact (mul_le_mul_of_nonneg_left h3 hθ0.le).trans h1
  have hDup (j : Fin (2 * q + 1)) : |D j| ≤ κ * (4 * A₁) := by
    rw [hDω]
    exact (abs_sub_mul_le _ _ c₂ hc20).trans (by
      have := hΩup j
      calc (1 + c₂) * (|(ω j).2| + |(ω j).1|) = (1 + c₂) * (|(ω j).1| + |(ω j).2|) := by ring
        _ ≤ κ * (4 * A₁) := mul_le_mul hc2κ this (by positivity) hκ0.le)
  have hNup (j : Fin (2 * q + 1)) : |N j| ≤ (1 + c₂) * (|(ω j).1| + |(ω j).2|) := by
    have : N j = (ω j).1 + c₂ * (ω j).2 := by simp [hN, hωdef]
    rw [this]
    exact abs_add_mul_le _ _ c₂ hc20
  set τs : Fin (2 * q + 1) → ℝ := fun j => N j / D j with hτs
  have hDpos (j : Fin (2 * q + 1)) : 0 < |D j| :=
    lt_of_lt_of_le (by positivity) (hDlow j)
  have hτ (j : Fin (2 * q + 1)) : |τs j| ≤ 4 * κ ^ 2 := by
    simp only [hτs, abs_div]
    rw [div_le_iff₀ (hDpos j)]
    have h1 := hk j
    rw [← hDω] at h1
    have e : (1 + c₂) * (|(ω j).1| + |(ω j).2|) =
        4 * κ ^ 2 * (θ * ((1 + c₂) * (|(ω j).1| + |(ω j).2|))) := by
      rw [hθ]; field_simp
    calc |N j| ≤ (1 + c₂) * (|(ω j).1| + |(ω j).2|) := hNup j
      _ = 4 * κ ^ 2 * (θ * ((1 + c₂) * (|(ω j).1| + |(ω j).2|))) := e
      _ ≤ 4 * κ ^ 2 * |D j| := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hgap (j l : Fin (2 * q + 1)) (hjl : j ≠ l) :
      1 / (16 * κ ^ 2 * A₁ ^ 3) ≤ |τs j - τs l| := by
    have hid : τs j - τs l = den * ((ω j).1 * (ω l).2 - (ω j).2 * (ω l).1) / (D j * D l) := by
      have hDj : D j ≠ 0 := abs_pos.mp (hDpos j)
      have hDl : D l ≠ 0 := abs_pos.mp (hDpos l)
      simp only [hτs]
      rw [div_sub_div _ _ hDj hDl]
      congr 1
      simp only [hN, hD, hden, hωdef]
      ring
    rw [hid, abs_div, abs_mul, abs_mul, abs_of_pos (by linarith : (0:ℝ) < den)]
    have hdj := hdetp j l hjl
    rw [hdet2] at hdj
    have hprod : |D j| * |D l| ≤ (κ * (4 * A₁)) ^ 2 := by
      rw [sq]
      exact mul_le_mul (hDup j) (hDup l) (abs_nonneg _) (by positivity)
    rw [le_div_iff₀ (mul_pos (hDpos j) (hDpos l))]
    have key : 1 / (16 * κ ^ 2 * A₁ ^ 3) * (κ * (4 * A₁)) ^ 2 = A₁⁻¹ := by
      field_simp
      ring
    have h1 : 1 / (16 * κ ^ 2 * A₁ ^ 3) * (|D j| * |D l|) ≤ A₁⁻¹ := by
      rw [← key]
      exact mul_le_mul_of_nonneg_left hprod (by positivity)
    have h2 : A₁⁻¹ ≤ den * |(ω j).1 * (ω l).2 - (ω j).2 * (ω l).1| :=
      hdj.trans (le_mul_of_one_le_left (abs_nonneg _) hden1)
    linarith
  -- the binary form and its nodes
  set g := pencilForm q P Q b₀ 1 c₂ with hg
  have hgdeg : g.natDegree ≤ 2 * q := natDegree_pencilForm q P hP Q b₀ 1 c₂
  have hden' : (1 : ℝ) ^ 2 + c₂ ^ 2 ≠ 0 := hden0
  have hdenκ : den ≤ κ ^ 2 := by
    have e : (1 + c₂) ^ 2 = den + 2 * c₂ := by rw [hden]; ring
    have := pow_le_pow_left₀ (by positivity) hc2κ 2
    linarith
  have hnode (j : Fin (2 * q + 1)) :
      |g.eval (τs j)| ≤ (4 * A₁ ^ 2) ^ q * (16 * κ ^ 4 * A₁ ^ 2) ^ (2 * q) * η' := by
    have hDj : D j ≠ 0 := abs_pos.mp (hDpos j)
    have hid := pencilForm_at_zero hQ q P hP b₀ (p j) hbz hb0 (hp j).2.1 (hp j).1 1 c₂ hden' hDj
    have hl : θ / (4 * κ ^ 2 * A₁ ^ 2) ≤ |D j / den| := by
      rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < den),
        div_le_div_iff₀ (by positivity) (by linarith)]
      have h0 := hDlow j
      have e : θ * (1 / (4 * A₁ ^ 2)) * (4 * κ ^ 2) = θ * κ ^ 2 / A₁ ^ 2 := by field_simp
      calc θ * den ≤ θ * κ ^ 2 := mul_le_mul_of_nonneg_left hdenκ hθ0.le
        _ = θ * (1 / (4 * A₁ ^ 2)) * (4 * κ ^ 2 * A₁ ^ 2) := by field_simp
        _ ≤ |D j| * (4 * κ ^ 2 * A₁ ^ 2) := mul_le_mul_of_nonneg_right h0 (by positivity)
    have hq' : |qform Q (p j - b₀)| ≤ 4 * A₁ ^ 2 := by
      have h1 := abs_qform_le hQ1 (p j - b₀)
      have h2 : ‖p j - b₀‖ ≤ 2 * A₁ := (norm_sub_le _ _).trans (by linarith [(hp j).2.2.1])
      have h3 : ‖p j - b₀‖ ^ 2 ≤ (2 * A₁) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      calc |qform Q (p j - b₀)| ≤ ‖p j - b₀‖ ^ 2 := h1
        _ ≤ (2 * A₁) ^ 2 := h3
        _ = 4 * A₁ ^ 2 := by ring
    have habs := congrArg abs hid
    rw [abs_mul, abs_mul, abs_pow, abs_pow] at habs
    have hlpos : 0 < θ / (4 * κ ^ 2 * A₁ ^ 2) := by positivity
    have hlpow : (θ / (4 * κ ^ 2 * A₁ ^ 2)) ^ (2 * q) ≤ |D j / den| ^ (2 * q) :=
      pow_le_pow_left₀ hlpos.le hl (2 * q)
    have hrhs : |qform Q (p j - b₀)| ^ q * |MvPolynomial.eval (p j) P| ≤ (4 * A₁ ^ 2) ^ q * η' :=
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hq' q) (hp j).2.2.2 (abs_nonneg _)
        (by positivity)
    have hinv : (θ / (4 * κ ^ 2 * A₁ ^ 2))⁻¹ = 16 * κ ^ 4 * A₁ ^ 2 := by
      rw [hθ]; field_simp; ring
    have hgle : |g.eval (τs j)| * (θ / (4 * κ ^ 2 * A₁ ^ 2)) ^ (2 * q) ≤ (4 * A₁ ^ 2) ^ q * η' := by
      calc |g.eval (τs j)| * (θ / (4 * κ ^ 2 * A₁ ^ 2)) ^ (2 * q)
          ≤ |g.eval (τs j)| * |D j / den| ^ (2 * q) :=
            mul_le_mul_of_nonneg_left hlpow (abs_nonneg _)
        _ = |D j / den| ^ (2 * q) * |g.eval (τs j)| := by ring
        _ = |qform Q (p j - b₀)| ^ q * |MvPolynomial.eval (p j) P| := habs
        _ ≤ _ := hrhs
    have hpos : 0 < (θ / (4 * κ ^ 2 * A₁ ^ 2)) ^ (2 * q) := by positivity
    calc |g.eval (τs j)| ≤ (4 * A₁ ^ 2) ^ q * η' / (θ / (4 * κ ^ 2 * A₁ ^ 2)) ^ (2 * q) :=
          (le_div_iff₀ hpos).mpr hgle
      _ = (4 * A₁ ^ 2) ^ q * ((θ / (4 * κ ^ 2 * A₁ ^ 2))⁻¹) ^ (2 * q) * η' := by
          rw [inv_pow, div_eq_mul_inv]; ring
      _ = _ := by rw [hinv]
  -- Lagrange
  set εg := (4 * A₁ ^ 2) ^ q * (16 * κ ^ 4 * A₁ ^ 2) ^ (2 * q) * η' with hεg
  have hsep : 0 < 1 / (16 * κ ^ 2 * A₁ ^ 3) := by positivity
  have hlag := lagrange_value_bound (2 * q) g hgdeg τs hsep hgap hτ hnode
  -- the target
  set D₀ := D i0
  set Dx := 1 * (x 2 - b₀ 2) - c₂ * (x 1 - b₀ 1) with hDx
  set Nx := 1 * (x 1 - b₀ 1) + c₂ * (x 2 - b₀ 2) with hNx
  have hxp (i : Fin 3) : |x i - p i0 i| ≤ r₁ := by
    have := abs_apply_le_norm (x - p i0) i
    simp only [Pi.sub_apply] at this
    linarith
  have hDxD0 : |Dx - D₀| ≤ κ * r₁ := by
    have e : Dx - D₀ = (x 2 - p i0 2) - c₂ * (x 1 - p i0 1) := by
      simp only [hDx, D₀, hD]; ring
    rw [e]
    have h0 := abs_sub (x 2 - p i0 2) (c₂ * (x 1 - p i0 1))
    rw [abs_mul, abs_of_nonneg hc20] at h0
    have h1 := hxp 1
    have h2 := hxp 2
    have h3 : c₂ * |x 1 - p i0 1| ≤ c₂ * r₁ := mul_le_mul_of_nonneg_left h1 hc20
    have h4 : (1 + c₂) * r₁ ≤ κ * r₁ := mul_le_mul_of_nonneg_right hc2κ hr0
    linarith
  have hDxlow : θ / (8 * A₁ ^ 2) ≤ |Dx| := by
    have h0 : θ * (1 / (4 * A₁ ^ 2)) ≤ |D₀| := hDlow i0
    have h1 : θ * (1 / (4 * A₁ ^ 2)) = 2 * (θ / (8 * A₁ ^ 2)) := by field_simp; try ring
    have h2 : |D₀| - |Dx| ≤ |D₀ - Dx| := abs_sub_abs_le_abs_sub D₀ Dx
    have h3 : |D₀ - Dx| = |Dx - D₀| := abs_sub_comm _ _
    linarith
  have hDxpos : 0 < |Dx| := lt_of_lt_of_le (by positivity) hDxlow
  have hxb (i : Fin 3) : |x i - b₀ i| ≤ 2 * A₁ + r₁ := by
    have h1 := hxp i
    have h2 := hcomp i0 i
    have := abs_add_le (x i - p i0 i) (p i0 i - b₀ i)
    rw [show x i - p i0 i + (p i0 i - b₀ i) = x i - b₀ i by ring] at this
    linarith
  have hΩx : |x 1 - b₀ 1| + |x 2 - b₀ 2| ≤ 5 * A₁ := by
    linarith [hxb 1, hxb 2]
  have hNxup : |Nx| ≤ κ * (5 * A₁) := by
    have e : Nx = (x 1 - b₀ 1) + c₂ * (x 2 - b₀ 2) := by rw [hNx]; ring
    rw [e]
    refine (abs_add_mul_le _ _ c₂ hc20).trans ?_
    exact mul_le_mul hc2κ hΩx (by positivity) hκ0.le
  have hDxup : |Dx| ≤ κ * (5 * A₁) := by
    have e : Dx = (x 2 - b₀ 2) - c₂ * (x 1 - b₀ 1) := by rw [hDx]; ring
    rw [e]
    refine (abs_sub_mul_le _ _ c₂ hc20).trans ?_
    calc (1 + c₂) * (|x 2 - b₀ 2| + |x 1 - b₀ 1|) = (1 + c₂) * (|x 1 - b₀ 1| + |x 2 - b₀ 2|) := by
          ring
      _ ≤ κ * (5 * A₁) := mul_le_mul hc2κ hΩx (by positivity) hκ0.le
  set τx := Nx / Dx with hτx
  have hτxle : |τx| + 4 * κ ^ 2 ≤ 164 * κ ^ 3 * A₁ ^ 3 := by
    have h1 : |τx| ≤ 160 * κ ^ 3 * A₁ ^ 3 := by
      rw [hτx, abs_div, div_le_iff₀ hDxpos]
      have e : 160 * κ ^ 3 * A₁ ^ 3 * (θ / (8 * A₁ ^ 2)) = κ * (5 * A₁) := by
        rw [hθ]; field_simp; ring
      calc |Nx| ≤ κ * (5 * A₁) := hNxup
        _ = 160 * κ ^ 3 * A₁ ^ 3 * (θ / (8 * A₁ ^ 2)) := e.symm
        _ ≤ 160 * κ ^ 3 * A₁ ^ 3 * |Dx| := mul_le_mul_of_nonneg_left hDxlow (by positivity)
    have h3 : 4 * κ ^ 2 ≤ 4 * κ ^ 3 * A₁ ^ 3 := by
      have hk3 : κ ^ 2 ≤ κ ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have hA3 : 1 ≤ A₁ ^ 3 := one_le_pow₀ hA1
      calc 4 * κ ^ 2 ≤ 4 * κ ^ 3 := by linarith
        _ = 4 * κ ^ 3 * 1 := by ring
        _ ≤ 4 * κ ^ 3 * A₁ ^ 3 := mul_le_mul_of_nonneg_left hA3 (by positivity)
    linarith
  have hgx : |g.eval τx| ≤ (2 * q + 1) * εg * (2624 * κ ^ 5 * A₁ ^ 6) ^ (2 * q) := by
    have h := hlag τx
    have hfac : (|τx| + 4 * κ ^ 2) / (1 / (16 * κ ^ 2 * A₁ ^ 3)) ≤ 2624 * κ ^ 5 * A₁ ^ 6 := by
      rw [div_div_eq_mul_div, div_one]
      calc (|τx| + 4 * κ ^ 2) * (16 * κ ^ 2 * A₁ ^ 3)
          ≤ 164 * κ ^ 3 * A₁ ^ 3 * (16 * κ ^ 2 * A₁ ^ 3) :=
            mul_le_mul_of_nonneg_right hτxle (by positivity)
        _ = 2624 * κ ^ 5 * A₁ ^ 6 := by ring
    have hfac' := pow_le_pow_left₀ (by positivity) hfac (2 * q)
    have hcast : ((2 * q : ℕ) : ℝ) + 1 = 2 * q + 1 := by push_cast; ring
    rw [hcast] at h
    calc |g.eval τx| ≤ (2 * q + 1) * εg *
          ((|τx| + 4 * κ ^ 2) / (1 / (16 * κ ^ 2 * A₁ ^ 3))) ^ (2 * q) := h
      _ ≤ _ := mul_le_mul_of_nonneg_left hfac' (by positivity)
  -- the quadratic value at the target
  have hb_p0 : qform Q (p i0 - b₀) = -2 * bil Q b₀ (p i0) := by
    have h := qform_add hQ b₀ (p i0 - b₀)
    rw [show b₀ + (p i0 - b₀) = p i0 by abel, (hp i0).2.1, hbz, bil_sub_right] at h
    rw [← qform_eq_bil, hbz] at h
    linarith
  have hbil := bil_lower hQ hQ1 b₀ (p i0) (p i1) hbz (hp i0).2.1 (hp i1).2.1 hA0.le hbA
    (hp i0).2.2.1 (hp i1).2.2.1
  have hdd := hdetp i0 i1 hi01
  have hq0 : δ / A₁ ^ 6 ≤ |qform Q (p i0 - b₀)| := by
    rw [hb_p0, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    have h1 : A₁⁻¹ ^ 2 * δ ≤ det3 b₀ (p i0) (p i1) ^ 2 * |Q.det| := by
      have h := pow_le_pow_left₀ (by positivity) hdd 2
      rw [sq_abs] at h
      exact mul_le_mul h hdet hδ.le (sq_nonneg _)
    have h2 := h1.trans hbil
    rw [div_le_iff₀ (by positivity)]
    have e : A₁⁻¹ ^ 2 * δ = δ / A₁ ^ 2 := by field_simp
    rw [e] at h2
    have h3 : δ ≤ 2 * A₁ ^ 4 * |bil Q b₀ (p i0)| * A₁ ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at h2
      exact h2
    calc δ ≤ 2 * A₁ ^ 4 * |bil Q b₀ (p i0)| * A₁ ^ 2 := h3
      _ = 2 * |bil Q b₀ (p i0)| * A₁ ^ 6 := by ring
  have hqx : δ / (2 * A₁ ^ 6) ≤ |qform Q (x - b₀)| := by
    have hlip : |qform Q (x - b₀) - qform Q (p i0 - b₀)| ≤ r₁ * (4 * A₁ + 1) := by
      rw [qform_sub_qform hQ]
      have hdiff : (x - b₀) - (p i0 - b₀) = x - p i0 := by abel
      rw [hdiff]
      refine (abs_bil_le hQ1 _ _).trans ?_
      have hs : ‖(x - b₀) + (p i0 - b₀)‖ ≤ 4 * A₁ + 1 := by
        have e : (x - b₀) + (p i0 - b₀) = (x - p i0) + (2 : ℝ) • (p i0 - b₀) := by
          ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_two]
        have h2 : ‖p i0 - b₀‖ ≤ 2 * A₁ := (norm_sub_le _ _).trans (by linarith [(hp i0).2.2.1])
        linarith
      exact mul_le_mul hxr hs (norm_nonneg _) hr0
    have h := abs_sub_abs_le_abs_sub (qform Q (p i0 - b₀)) (qform Q (x - b₀))
    rw [abs_sub_comm] at h
    have e : δ / A₁ ^ 6 = 2 * (δ / (2 * A₁ ^ 6)) := by field_simp; try ring
    linarith
  -- combine at the target
  have hDx0 : Dx ≠ 0 := abs_pos.mp hDxpos
  have hidx := pencilForm_at_zero hQ q P hP b₀ x hbz hb0 hxz hx0 1 c₂ hden' hDx0
  have habs := congrArg abs hidx
  rw [abs_mul, abs_mul, abs_pow, abs_pow] at habs
  have hlam : |Dx / den| ≤ 5 * κ * A₁ := by
    rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < den), div_le_iff₀ (by linarith)]
    have : 5 * κ * A₁ ≤ 5 * κ * A₁ * den := le_mul_of_one_le_right (by positivity) hden1
    linarith [hDxup]
  have hqpos : 0 < (δ / (2 * A₁ ^ 6)) ^ q := by positivity
  have hqpow : (δ / (2 * A₁ ^ 6)) ^ q ≤ |qform Q (x - b₀)| ^ q :=
    pow_le_pow_left₀ (by positivity) hqx q
  have hmain : |MvPolynomial.eval x P| * (δ / (2 * A₁ ^ 6)) ^ q ≤
      (5 * κ * A₁) ^ (2 * q) * ((2 * q + 1) * εg * (2624 * κ ^ 5 * A₁ ^ 6) ^ (2 * q)) := by
    calc |MvPolynomial.eval x P| * (δ / (2 * A₁ ^ 6)) ^ q
        ≤ |MvPolynomial.eval x P| * |qform Q (x - b₀)| ^ q :=
          mul_le_mul_of_nonneg_left hqpow (abs_nonneg _)
      _ = |Dx / den| ^ (2 * q) * |g.eval τx| := by rw [habs]; ring
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hlam _) hgx (abs_nonneg _)
          (by positivity)
  have hfinal : |MvPolynomial.eval x P| ≤
      (5 * κ * A₁) ^ (2 * q) * ((2 * q + 1) * εg * (2624 * κ ^ 5 * A₁ ^ 6) ^ (2 * q)) /
        (δ / (2 * A₁ ^ 6)) ^ q := (le_div_iff₀ hqpos).mpr hmain
  refine hfinal.trans (le_of_eq ?_)
  rw [hεg, a1_const_identity q κ A₁ δ η' hA0 hδ]
  unfold a1C
  rw [← hκ]

/-! ## Local frames -/

/-- The frame matrix of grid point `(g₁, g₂)`, slope `k` and scale `ρ`: it sends `(1, x, y)` to
the direction `(1, g + ρ (x e_x + y e_y))` with `e_y = (1, k)` and `e_x = (-k, 1)`. -/
def frameM (g₁ g₂ k ρ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; g₁, -(ρ * k), ρ; g₂, ρ, ρ * k]

/-- A conic pulled back to a frame. -/
def frameMat (Q : Matrix (Fin 3) (Fin 3) ℝ) (g₁ g₂ k ρ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (frameM g₁ g₂ k ρ).transpose * Q * frameM g₁ g₂ k ρ

/-- The local direction of a frame. -/
def frameDir (g₁ g₂ k ρ x y : ℝ) : Fin 3 → ℝ :=
  ![1, g₁ - ρ * k * x + ρ * y, g₂ + ρ * x + ρ * k * y]

theorem frameM_mulVec (g₁ g₂ k ρ x y : ℝ) :
    (frameM g₁ g₂ k ρ).mulVec ![1, x, y] = frameDir g₁ g₂ k ρ x y := by
  ext i
  fin_cases i <;>
    simp [frameM, frameDir, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- The quadratic form of a pulled-back matrix. -/
theorem qform_pullback (Q M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    qform (M.transpose * Q * M) v = qform Q (M.mulVec v) := by
  simp only [qform, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]
  ring

theorem frameMat_symm {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.IsSymm) (g₁ g₂ k ρ : ℝ) :
    (frameMat Q g₁ g₂ k ρ).IsSymm := by
  unfold Matrix.IsSymm frameMat
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hQ.eq, Matrix.mul_assoc]

theorem qform_eq_matrixQuadratic (Q : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    MvPolynomial.eval v (Submission.Lib.K4CubicTests.matrixQuadratic Q) = qform Q v := by
  rw [Submission.Lib.K4CubicTests.eval_matrixQuadratic]
  rfl

/-- **The local conic equation.** In a frame with nonzero pivot, the monic graph equation at
`(x, y)` is the conic value at the local direction, divided by the pivot. -/
theorem frame_monic_equation {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.IsSymm) (g₁ g₂ k ρ : ℝ)
    (h22 : frameMat Q g₁ g₂ k ρ 2 2 ≠ 0) (x y : ℝ) :
    y ^ 2 + (monicConicB (frameMat Q g₁ g₂ k ρ)).eval x * y +
        (monicConicC (frameMat Q g₁ g₂ k ρ)).eval x =
      qform Q (frameDir g₁ g₂ k ρ x y) / frameMat Q g₁ g₂ k ρ 2 2 := by
  rw [monic_conic_equation _ (frameMat_symm hQ g₁ g₂ k ρ) h22, qform_eq_matrixQuadratic,
    frameMat, qform_pullback, frameM_mulVec]

/-- The pivot of a frame. -/
theorem frame_pivot (Q : Matrix (Fin 3) (Fin 3) ℝ) (g₁ g₂ k ρ : ℝ) :
    frameMat Q g₁ g₂ k ρ 2 2 = ρ ^ 2 * qform Q ![0, 1, k] := by
  have h := qform_pullback Q (frameM g₁ g₂ k ρ) ![0, 0, 1]
  have hv : (frameM g₁ g₂ k ρ).mulVec ![0, 0, 1] = ρ • ![0, 1, k] := by
    ext i
    fin_cases i <;> simp [frameM, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hv, qform_smul] at h
  unfold frameMat
  rw [← h]
  simp [qform, Fin.sum_univ_three]

/-- Local coordinates of a direction in a frame. -/
def frameX (g₁ g₂ k ρ : ℝ) (w : Fin 3 → ℝ) : ℝ :=
  (-k * ((w 1 - g₁) / ρ) + (w 2 - g₂) / ρ) / (k ^ 2 + 1)

def frameY (g₁ g₂ k ρ : ℝ) (w : Fin 3 → ℝ) : ℝ :=
  ((w 1 - g₁) / ρ + k * ((w 2 - g₂) / ρ)) / (k ^ 2 + 1)

theorem frameDir_coords (g₁ g₂ k ρ : ℝ) (hρ : ρ ≠ 0) (w : Fin 3 → ℝ) (hw : w 0 = 1) :
    frameDir g₁ g₂ k ρ (frameX g₁ g₂ k ρ w) (frameY g₁ g₂ k ρ w) = w := by
  have hk : k ^ 2 + 1 ≠ 0 := by positivity
  have e1 : g₁ - ρ * k * frameX g₁ g₂ k ρ w + ρ * frameY g₁ g₂ k ρ w = w 1 := by
    simp only [frameX, frameY]
    field_simp
    ring
  have e2 : g₂ + ρ * frameX g₁ g₂ k ρ w + ρ * k * frameY g₁ g₂ k ρ w = w 2 := by
    simp only [frameX, frameY]
    field_simp
    ring
  ext i
  fin_cases i
  · simp [frameDir, hw]
  · simpa [frameDir] using e1
  · simpa [frameDir] using e2

theorem abs_eval_le_of_natDegree_le_one (p : Polynomial ℝ) (hp : p.natDegree ≤ 1) (x : ℝ) :
    |p.eval x| ≤ p.supNorm * (1 + |x|) := by
  rw [eval_linear_coefficients p hp x]
  have h1 := coeff_abs_le_supNorm p 1
  have h0 := coeff_abs_le_supNorm p 0
  have := abs_add_le (p.coeff 1 * x) (p.coeff 0)
  rw [abs_mul] at this
  have h2 : |p.coeff 1| * |x| ≤ p.supNorm * |x| := mul_le_mul_of_nonneg_right h1 (abs_nonneg x)
  have e : p.supNorm * (1 + |x|) = p.supNorm + p.supNorm * |x| := by ring
  linarith

theorem abs_eval_le_of_natDegree_le_two (p : Polynomial ℝ) (hp : p.natDegree ≤ 2) (x : ℝ) :
    |p.eval x| ≤ p.supNorm * (1 + |x|) ^ 2 := by
  rw [Polynomial.eval_eq_sum_range' (show p.natDegree < 3 by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
  have h0 := coeff_abs_le_supNorm p 0
  have h1 := coeff_abs_le_supNorm p 1
  have h2 := coeff_abs_le_supNorm p 2
  have hs : 0 ≤ p.supNorm := (abs_nonneg _).trans h0
  have t1 : |p.coeff 1 * x| ≤ p.supNorm * |x| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right h1 (abs_nonneg x)
  have t2 : |p.coeff 2 * x ^ 2| ≤ p.supNorm * |x| ^ 2 := by
    rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have t3 := abs_add_le (p.coeff 0 + p.coeff 1 * x) (p.coeff 2 * x ^ 2)
  have t4 := abs_add_le (p.coeff 0) (p.coeff 1 * x)
  have e : p.supNorm * (1 + |x|) ^ 2 = p.supNorm + p.supNorm * |x| + p.supNorm * |x| ^ 2 +
      p.supNorm * |x| := by ring
  have : 0 ≤ p.supNorm * |x| := mul_nonneg hs (abs_nonneg x)
  linarith

theorem natDegree_monicConicB_sub (Q Q' : Matrix (Fin 3) (Fin 3) ℝ) :
    (monicConicB Q - monicConicB Q').natDegree ≤ 1 :=
  (Polynomial.natDegree_sub_le _ _).trans (max_le (monicConicB_degree Q) (monicConicB_degree Q'))

theorem natDegree_monicConicC_sub (Q Q' : Matrix (Fin 3) (Fin 3) ℝ) :
    (monicConicC Q - monicConicC Q').natDegree ≤ 2 :=
  (Polynomial.natDegree_sub_le _ _).trans (max_le (monicConicC_degree Q) (monicConicC_degree Q'))

/-- **Transfer of monic closeness.** If two conics have `ε`-close monic forms in one frame,
then the first nearly vanishes at every exact zero of the second, with the frame's pivot and
local coordinates as the only costs. -/
theorem qform_le_of_monic_close {Q Q' : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.IsSymm) (hQ' : Q'.IsSymm)
    (g₁ g₂ k ρ : ℝ) (hρ : ρ ≠ 0)
    (h22 : frameMat Q g₁ g₂ k ρ 2 2 ≠ 0) (h22' : frameMat Q' g₁ g₂ k ρ 2 2 ≠ 0)
    {ε : ℝ}
    (hb : (monicConicB (frameMat Q g₁ g₂ k ρ) - monicConicB (frameMat Q' g₁ g₂ k ρ)).supNorm ≤ ε)
    (hc : (monicConicC (frameMat Q g₁ g₂ k ρ) - monicConicC (frameMat Q' g₁ g₂ k ρ)).supNorm ≤ ε)
    (w : Fin 3 → ℝ) (hw0 : w 0 = 1) (hwz : qform Q' w = 0) :
    |qform Q w| ≤ |frameMat Q g₁ g₂ k ρ 2 2| * (ε *
      (1 + |frameX g₁ g₂ k ρ w| + |frameY g₁ g₂ k ρ w|) ^ 2) := by
  have hdir := frameDir_coords g₁ g₂ k ρ hρ w hw0
  have e1 := frame_monic_equation hQ g₁ g₂ k ρ h22 (frameX g₁ g₂ k ρ w) (frameY g₁ g₂ k ρ w)
  have e2 := frame_monic_equation hQ' g₁ g₂ k ρ h22' (frameX g₁ g₂ k ρ w) (frameY g₁ g₂ k ρ w)
  rw [hdir] at e1 e2
  rw [hwz, zero_div] at e2
  set x := frameX g₁ g₂ k ρ w
  set y := frameY g₁ g₂ k ρ w
  set π₀ := frameMat Q g₁ g₂ k ρ 2 2
  set b := monicConicB (frameMat Q g₁ g₂ k ρ)
  set c := monicConicC (frameMat Q g₁ g₂ k ρ)
  set b' := monicConicB (frameMat Q' g₁ g₂ k ρ)
  set c' := monicConicC (frameMat Q' g₁ g₂ k ρ)
  have hq : qform Q w = π₀ * ((b - b').eval x * y + (c - c').eval x) := by
    rw [Polynomial.eval_sub, Polynomial.eval_sub]
    have : qform Q w = π₀ * (y ^ 2 + b.eval x * y + c.eval x) := by
      rw [e1]; field_simp
    rw [this]
    linear_combination π₀ * e2
  rw [hq, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hε : 0 ≤ ε := ((abs_nonneg _).trans (coeff_abs_le_supNorm (b - b') 0)).trans hb
  have t1 := abs_eval_le_of_natDegree_le_one (b - b') (natDegree_monicConicB_sub _ _) x
  have t2 := abs_eval_le_of_natDegree_le_two (c - c') (natDegree_monicConicC_sub _ _) x
  have t1' : |(b - b').eval x| ≤ ε * (1 + |x|) :=
    t1.trans (mul_le_mul_of_nonneg_right hb (by positivity))
  have t2' : |(c - c').eval x| ≤ ε * (1 + |x|) ^ 2 :=
    t2.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  have t4 := abs_add_le ((b - b').eval x * y) ((c - c').eval x)
  rw [abs_mul] at t4
  have t3 : |(b - b').eval x| * |y| ≤ ε * (1 + |x|) * |y| :=
    mul_le_mul_of_nonneg_right t1' (abs_nonneg y)
  have e : ε * (1 + |x| + |y|) ^ 2 = ε * (1 + |x|) ^ 2 + ε * (1 + |x|) * |y| +
      (ε * (1 + |x|) * |y| + ε * |y| ^ 2) := by ring
  have : 0 ≤ ε * (1 + |x|) * |y| + ε * |y| ^ 2 := by positivity
  linarith

/-! ## Choosing the frame direction -/

/-- The transversal coefficient of a frame direction at a zero `p₀`. -/
def frameBeta (Q : Matrix (Fin 3) (Fin 3) ℝ) (p₀ : Fin 3 → ℝ) (k : ℝ) : ℝ :=
  2 * bil Q p₀ ![0, 1, k]

theorem entries_le_one {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ1 : qmass Q ≤ 1) (a b : Fin 3) :
    |Q a b| ≤ 1 :=
  (abs_entry_le_qmass Q a b).trans hQ1

/-- Every zero `p₀` of a nondegenerate normalized conic has a non-small gradient row. -/
theorem det_le_of_row_small {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.IsSymm) (hQ1 : qmass Q ≤ 1)
    (p₀ : Fin 3 → ℝ) (hp0 : p₀ 0 = 1) {τ : ℝ}
    (hu : ∀ b, |∑ a, p₀ a * Q a b| ≤ τ) : |Q.det| ≤ 6 * τ := by
  have hadj := Submission.Obl.k4_real_conic_restoration.adjugate_bound (Q := Q) (B := 1)
    (entries_le_one hQ1)
  have hmul : (Q.adjugate).mulVec (Q.mulVec p₀) = Q.det • p₀ := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h0 := congrFun hmul 0
  simp only [Pi.smul_apply, smul_eq_mul, hp0, mul_one] at h0
  have hrow (b : Fin 3) : Q.mulVec p₀ b = ∑ a, p₀ a * Q a b := by
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro a _
    rw [hQ.apply b a]
    ring
  have hsum : (Q.adjugate.mulVec (Q.mulVec p₀)) 0 = ∑ b, Q.adjugate 0 b * (Q.mulVec p₀) b := rfl
  rw [← h0, hsum]
  have hτ : 0 ≤ τ := (abs_nonneg _).trans (hu 0)
  calc |∑ b, Q.adjugate 0 b * (Q.mulVec p₀) b| ≤ ∑ b, |Q.adjugate 0 b * (Q.mulVec p₀) b| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : Fin 3, 2 * τ := by
        apply Finset.sum_le_sum
        intro b _
        rw [abs_mul, hrow]
        calc |Q.adjugate 0 b| * |∑ a, p₀ a * Q a b| ≤ 2 * 1 ^ 2 * τ :=
              mul_le_mul (hadj 0 b) (hu b) (abs_nonneg _) (by norm_num)
          _ = 2 * τ := by ring
    _ = 6 * τ := by simp; ring

/-- **Frame direction.** Among the seven slopes `k = 0, …, 6`, one has both a non-small
transversal coefficient and a non-small pivot. -/
theorem exists_frame_direction {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.IsSymm) (hQ1 : qmass Q ≤ 1)
    {δ A₁ : ℝ} (hδ : 0 < δ) (hdet : δ ≤ |Q.det|) (hA₁ : 1 ≤ A₁)
    (p₀ : Fin 3 → ℝ) (hp0 : p₀ 0 = 1) (hpz : qform Q p₀ = 0) (hpA : ‖p₀‖ ≤ A₁) :
    ∃ k : Fin 7, δ / (100 * A₁) ≤ |frameBeta Q p₀ k| ∧ δ / 3600 ≤ |qform Q ![0, 1, (k : ℝ)]| := by
  classical
  set u : Fin 3 → ℝ := fun b => ∑ a, p₀ a * Q a b with hu
  have hA0 : 0 < A₁ := by linarith
  have hbeta (t : ℝ) : frameBeta Q p₀ t = 2 * (u 1 + t * u 2) := by
    simp only [frameBeta, bil, hu, Fin.sum_univ_three]
    simp
    ring
  have hub (b : Fin 3) : |u b| ≤ A₁ := by
    simp only [hu]
    calc |∑ a, p₀ a * Q a b| ≤ ∑ a, |p₀ a * Q a b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, A₁ * |Q a b| := by
          apply Finset.sum_le_sum
          intro a _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right ((abs_apply_le_norm p₀ a).trans hpA) (abs_nonneg _)
      _ = A₁ * ∑ a, |Q a b| := by rw [Finset.mul_sum]
      _ ≤ A₁ * qmass Q := by
          apply mul_le_mul_of_nonneg_left _ hA0.le
          unfold qmass
          rw [Finset.sum_comm]
          exact Finset.single_le_sum (f := fun b' => ∑ a, |Q a b'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ b)
      _ ≤ A₁ * 1 := mul_le_mul_of_nonneg_left hQ1 hA0.le
      _ = A₁ := mul_one _
  have hu0 : u 0 = -(u 1 * p₀ 1 + u 2 * p₀ 2) := by
    have h := hpz
    simp only [qform, Fin.sum_univ_three] at h
    simp only [hu, Fin.sum_univ_three]
    rw [hp0] at h ⊢
    linarith
  -- at most one bad transversal slope
  set τt := δ / (100 * A₁) with hτt
  have hτt0 : 0 < τt := by positivity
  have hbadβ : ∀ k k' : Fin 7, k ≠ k' → |frameBeta Q p₀ k| < τt → |frameBeta Q p₀ k'| < τt →
      False := by
    intro k k' hkk' h1 h2
    rw [hbeta] at h1 h2
    have hdiff : (1 : ℝ) ≤ |(k : ℝ) - k'| := by
      have hne : (k : ℕ) ≠ k' := fun h => hkk' (Fin.ext h)
      rcases lt_or_gt_of_ne hne with h | h
      · have : (k : ℝ) + 1 ≤ k' := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith)]; linarith
      · have : (k' : ℝ) + 1 ≤ k := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; linarith
    have hk6 : (k : ℝ) ≤ 6 := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have h2u : |u 2| ≤ τt := by
      have e : 2 * (u 1 + (k : ℝ) * u 2) - 2 * (u 1 + (k' : ℝ) * u 2) = 2 * (((k : ℝ) - k') * u 2) := by
        ring
      have := abs_sub (2 * (u 1 + (k : ℝ) * u 2)) (2 * (u 1 + (k' : ℝ) * u 2))
      rw [e, abs_mul, abs_mul, abs_two] at this
      have : |u 2| ≤ |(k : ℝ) - k'| * |u 2| := le_mul_of_one_le_left (abs_nonneg _) hdiff
      linarith
    have h1u : |u 1| ≤ 7 * τt := by
      have := abs_sub (u 1 + (k : ℝ) * u 2) ((k : ℝ) * u 2)
      rw [show u 1 + (k : ℝ) * u 2 - (k : ℝ) * u 2 = u 1 by ring, abs_mul, abs_of_nonneg hk0] at this
      have hh : |u 1 + (k : ℝ) * u 2| < τt / 2 := by
        rw [abs_mul, abs_two] at h1
        linarith
      have : (k : ℝ) * |u 2| ≤ 6 * τt := mul_le_mul hk6 h2u (abs_nonneg _) (by norm_num)
      linarith
    have h0u : |u 0| ≤ 8 * τt * A₁ := by
      rw [hu0, abs_neg]
      have := abs_add_le (u 1 * p₀ 1) (u 2 * p₀ 2)
      rw [abs_mul, abs_mul] at this
      have hp1 := (abs_apply_le_norm p₀ 1).trans hpA
      have hp2 := (abs_apply_le_norm p₀ 2).trans hpA
      have := mul_le_mul h1u hp1 (abs_nonneg _) (by positivity)
      have := mul_le_mul h2u hp2 (abs_nonneg _) (by positivity)
      linarith
    have hall : ∀ b, |∑ a, p₀ a * Q a b| ≤ 8 * τt * A₁ := by
      intro b
      have hb := hub b
      fin_cases b
      · exact h0u
      · have : 7 * τt ≤ 8 * τt * A₁ := by nlinarith
        exact h1u.trans this
      · have : τt ≤ 8 * τt * A₁ := by nlinarith
        exact h2u.trans this
    have hd := det_le_of_row_small hQ hQ1 p₀ hp0 hall
    have e : τt * A₁ = δ / 100 := by rw [hτt]; field_simp
    have : 6 * (8 * τt * A₁) < δ := by
      rw [show 6 * (8 * τt * A₁) = 48 * (τt * A₁) by ring, e]; linarith
    linarith
  -- at most two bad pivot slopes
  set τp := δ / 3600 with hτp
  have hτp0 : 0 < τp := by positivity
  have hpi (t : ℝ) : qform Q ![0, 1, t] = Q 1 1 + 2 * Q 1 2 * t + Q 2 2 * t ^ 2 := by
    simp only [qform, Fin.sum_univ_three]
    simp
    rw [hQ.apply 1 2]
    ring
  have hbadπ : ∀ k₁ k₂ k₃ : Fin 7, k₁ ≠ k₂ → k₁ ≠ k₃ → k₂ ≠ k₃ →
      |qform Q ![0, 1, (k₁ : ℝ)]| < τp → |qform Q ![0, 1, (k₂ : ℝ)]| < τp →
      |qform Q ![0, 1, (k₃ : ℝ)]| < τp → False := by
    intro k₁ k₂ k₃ h12 h13 h23 b1 b2 b3
    let πp : Polynomial ℝ := Polynomial.C (Q 1 1) + Polynomial.C (2 * Q 1 2) * Polynomial.X +
      Polynomial.C (Q 2 2) * Polynomial.X ^ 2
    have hπev (t : ℝ) : πp.eval t = qform Q ![0, 1, t] := by
      rw [hpi]; simp [πp]; try ring
    have hπdeg : πp.natDegree ≤ 2 := by
      simp only [πp]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    let ks : Fin 3 → ℝ := ![(k₁ : ℝ), (k₂ : ℝ), (k₃ : ℝ)]
    have hcast (a b : Fin 7) (hab : a ≠ b) : (1 : ℝ) ≤ |(a : ℝ) - b| := by
      have hne : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
      rcases lt_or_gt_of_ne hne with h | h
      · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith)]; linarith
      · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; linarith
    have hgap : ∀ i j : Fin 3, i ≠ j → (1 : ℝ) ≤ |ks i - ks j| := by
      intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first
        | exact absurd rfl hij
        | exact hcast _ _ h12
        | exact hcast _ _ h13
        | exact hcast _ _ h23
        | exact hcast _ _ (Ne.symm h12)
        | exact hcast _ _ (Ne.symm h13)
        | exact hcast _ _ (Ne.symm h23)
    have hks : ∀ i, |ks i| ≤ 6 := by
      intro i
      have hb (a : Fin 7) : |(a : ℝ)| ≤ 6 := by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast Nat.lt_succ_iff.mp a.isLt
      fin_cases i <;> simp only [ks, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons] <;> exact hb _
    have hnodes : ∀ i, |πp.eval (ks i)| ≤ τp := by
      intro i
      rw [hπev]
      fin_cases i <;> simp only [ks, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      · exact b1.le
      · exact b2.le
      · exact b3.le
    have hL := lagrange_value_bound 2 πp hπdeg ks one_pos hgap hks hnodes
    have h0 := hL 0
    have h1 := hL 1
    have hm1 := hL (-1)
    rw [hπev] at h0 h1 hm1
    rw [hpi] at h0 h1 hm1
    norm_num at h0 h1 hm1
    have hQ11 : |Q 1 1| ≤ 108 * τp := by
      have : (2 + 1 : ℝ) * τp * 6 ^ 2 = 108 * τp := by ring
      linarith [h0]
    have hQ22 : |Q 2 2| ≤ 402 * τp := by
      have e : Q 2 2 = ((Q 1 1 + 2 * Q 1 2 + Q 2 2) + (Q 1 1 - 2 * Q 1 2 + Q 2 2)) / 2 - Q 1 1 := by ring
      rw [e]
      have := abs_sub (((Q 1 1 + 2 * Q 1 2 + Q 2 2) + (Q 1 1 - 2 * Q 1 2 + Q 2 2)) / 2) (Q 1 1)
      have h2 := abs_add_le (Q 1 1 + 2 * Q 1 2 + Q 2 2) (Q 1 1 - 2 * Q 1 2 + Q 2 2)
      rw [abs_div, abs_two] at this
      have hh1 : |Q 1 1 + 2 * Q 1 2 + Q 2 2| ≤ 147 * τp := by linarith [h1]
      have hh2 : |Q 1 1 + -(2 * Q 1 2) + Q 2 2| ≤ 147 * τp := by linarith [hm1]
      rw [show Q 1 1 + -(2 * Q 1 2) + Q 2 2 = Q 1 1 - 2 * Q 1 2 + Q 2 2 by ring] at hh2
      linarith
    have hQ12 : |Q 1 2| ≤ 74 * τp := by
      have e : Q 1 2 = ((Q 1 1 + 2 * Q 1 2 + Q 2 2) - (Q 1 1 - 2 * Q 1 2 + Q 2 2)) / 4 := by ring
      rw [e, abs_div, show |(4 : ℝ)| = 4 by norm_num]
      have hh1 : |Q 1 1 + 2 * Q 1 2 + Q 2 2| ≤ 147 * τp := by linarith [h1]
      have hh2 : |Q 1 1 + -(2 * Q 1 2) + Q 2 2| ≤ 147 * τp := by linarith [hm1]
      rw [show Q 1 1 + -(2 * Q 1 2) + Q 2 2 = Q 1 1 - 2 * Q 1 2 + Q 2 2 by ring] at hh2
      have := abs_sub (Q 1 1 + 2 * Q 1 2 + Q 2 2) (Q 1 1 - 2 * Q 1 2 + Q 2 2)
      rw [div_le_iff₀ (by norm_num)]
      linarith
    have hdetb : |Q.det| ≤ 1000 * τp := by
      rw [Matrix.det_fin_three]
      have e1 := entries_le_one hQ1
      have h21 : Q 2 1 = Q 1 2 := hQ.apply 1 2
      rw [h21]
      have t (a b c : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b * c| ≤ |c| := by
        rw [abs_mul, abs_mul]
        have := mul_le_mul ha hb (abs_nonneg _) zero_le_one
        nlinarith [abs_nonneg c, abs_nonneg a, abs_nonneg b]
      have t1 : |Q 0 0 * Q 1 1 * Q 2 2| ≤ 108 * τp := by
        have := t (Q 0 0) (Q 2 2) (Q 1 1) (e1 0 0) (e1 2 2)
        rw [show Q 0 0 * Q 1 1 * Q 2 2 = Q 0 0 * Q 2 2 * Q 1 1 by ring]; linarith
      have t2 : |Q 0 0 * Q 1 2 * Q 1 2| ≤ 74 * τp := by
        have := t (Q 0 0) (Q 1 2) (Q 1 2) (e1 0 0) (e1 1 2)
        rw [show Q 0 0 * Q 1 2 * Q 1 2 = Q 0 0 * Q 1 2 * Q 1 2 by ring]; linarith
      have t3 : |Q 0 1 * Q 1 0 * Q 2 2| ≤ 402 * τp := by
        have := t (Q 0 1) (Q 1 0) (Q 2 2) (e1 0 1) (e1 1 0); linarith
      have t4 : |Q 0 1 * Q 1 2 * Q 2 0| ≤ 74 * τp := by
        have := t (Q 0 1) (Q 2 0) (Q 1 2) (e1 0 1) (e1 2 0)
        rw [show Q 0 1 * Q 1 2 * Q 2 0 = Q 0 1 * Q 2 0 * Q 1 2 by ring]; linarith
      have t5 : |Q 0 2 * Q 1 0 * Q 1 2| ≤ 74 * τp := by
        have := t (Q 0 2) (Q 1 0) (Q 1 2) (e1 0 2) (e1 1 0); linarith
      have t6 : |Q 0 2 * Q 1 1 * Q 2 0| ≤ 108 * τp := by
        have := t (Q 0 2) (Q 2 0) (Q 1 1) (e1 0 2) (e1 2 0)
        rw [show Q 0 2 * Q 1 1 * Q 2 0 = Q 0 2 * Q 2 0 * Q 1 1 by ring]; linarith
      have s1 := abs_sub (Q 0 0 * Q 1 1 * Q 2 2) (Q 0 0 * Q 1 2 * Q 1 2)
      have s2 := abs_sub (Q 0 0 * Q 1 1 * Q 2 2 - Q 0 0 * Q 1 2 * Q 1 2) (Q 0 1 * Q 1 0 * Q 2 2)
      have s3 := abs_add_le (Q 0 0 * Q 1 1 * Q 2 2 - Q 0 0 * Q 1 2 * Q 1 2 - Q 0 1 * Q 1 0 * Q 2 2)
        (Q 0 1 * Q 1 2 * Q 2 0)
      have s4 := abs_add_le (Q 0 0 * Q 1 1 * Q 2 2 - Q 0 0 * Q 1 2 * Q 1 2 - Q 0 1 * Q 1 0 * Q 2 2 +
        Q 0 1 * Q 1 2 * Q 2 0) (Q 0 2 * Q 1 0 * Q 1 2)
      have s5 := abs_sub (Q 0 0 * Q 1 1 * Q 2 2 - Q 0 0 * Q 1 2 * Q 1 2 - Q 0 1 * Q 1 0 * Q 2 2 +
        Q 0 1 * Q 1 2 * Q 2 0 + Q 0 2 * Q 1 0 * Q 1 2) (Q 0 2 * Q 1 1 * Q 2 0)
      linarith
    have : 1000 * τp < δ := by rw [hτp]; linarith
    linarith
  -- combine
  by_contra hno
  push_neg at hno
  let Sβ := Finset.univ.filter (fun k : Fin 7 => |frameBeta Q p₀ k| < τt)
  let Sπ := Finset.univ.filter (fun k : Fin 7 => |qform Q ![0, 1, (k : ℝ)]| < τp)
  have hSβ : Sβ.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    exact hbadβ a b hab (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have hSπ : Sπ.card ≤ 2 := by
    by_contra h
    push_neg at h
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h
    exact hbadπ a b c hab hac hbc (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
      (Finset.mem_filter.mp hc).2
  have hcover : (Finset.univ : Finset (Fin 7)) ⊆ Sβ ∪ Sπ := by
    intro k _
    rcases lt_or_ge (|frameBeta Q p₀ k|) τt with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno k h⟩)
  have := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  simp only [Finset.card_univ, Fintype.card_fin] at this
  omega

/-! ## The local branch -/

theorem norm_le_of_abs_le {v : Fin 3 → ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, |v i| ≤ B) : ‖v‖ ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).mpr fun i => by simpa only [Real.norm_eq_abs] using h i

theorem continuous_qform (Q : Matrix (Fin 3) (Fin 3) ℝ) : Continuous (qform Q) := by
  unfold qform
  fun_prop

/-- **The local branch.** In a frame whose grid point is `ρ`-close to a zero `p₀` and whose
direction is transversal, the conic has a root over every local abscissa in `[-1, 1]`. -/
theorem exists_local_root {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.IsSymm) (hQ1 : qmass Q ≤ 1)
    {A₁ : ℝ} (hA₁ : 1 ≤ A₁) (p₀ : Fin 3 → ℝ) (hp0 : p₀ 0 = 1) (hpz : qform Q p₀ = 0)
    (hpA : ‖p₀‖ ≤ A₁)
    (g₁ g₂ ρ : ℝ) (k : Fin 7) (hρ : 0 < ρ) (hg₁ : |g₁ - p₀ 1| ≤ ρ) (hg₂ : |g₂ - p₀ 2| ≤ ρ)
    {β₀ : ℝ} (hβ₀ : 0 < β₀) (hβ : β₀ ≤ |frameBeta Q p₀ k|)
    (hρsmall : ρ * (7 + 6 * (60 * A₁ / β₀)) ^ 2 ≤ 30 * A₁)
    (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    ∃ y, |y| ≤ 60 * A₁ / β₀ ∧ qform Q (frameDir g₁ g₂ k ρ x y) = 0 ∧
      ‖frameDir g₁ g₂ k ρ x y - p₀‖ ≤ ρ * (7 + 6 * (60 * A₁ / β₀)) := by
  set Y := 60 * A₁ / β₀ with hY
  have hA0 : 0 < A₁ := by linarith
  have hY0 : 0 < Y := by positivity
  have hk6 : |((k : ℕ) : ℝ)| ≤ 6 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast Nat.lt_succ_iff.mp k.isLt
  have hx1 : |x| ≤ 1 := abs_le.mpr ⟨hx.1, hx.2⟩
  set kk : ℝ := ((k : ℕ) : ℝ) with hkk
  -- the displacement
  set V₀ : Fin 3 → ℝ := ![0, g₁ - p₀ 1 - ρ * kk * x, g₂ - p₀ 2 + ρ * x] with hV₀
  set e : Fin 3 → ℝ := ![0, 1, kk] with he
  have hdir (y : ℝ) : frameDir g₁ g₂ kk ρ x y = p₀ + (V₀ + (ρ * y) • e) := by
    ext i
    fin_cases i
    · simp [frameDir, hV₀, he, hp0]
    · simp [frameDir, hV₀, he]; ring
    · simp [frameDir, hV₀, he]; ring
  have hV₀n : ‖V₀‖ ≤ 7 * ρ := by
    apply norm_le_of_abs_le (by positivity)
    intro i
    fin_cases i
    · simp [hV₀]; positivity
    · simp only [hV₀]
      simp
      have h1 := abs_sub (g₁ - p₀ 1) (ρ * kk * x)
      rw [abs_mul, abs_mul, abs_of_pos hρ] at h1
      have : ρ * |kk| * |x| ≤ ρ * 6 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hk6 hρ.le) hx1 (abs_nonneg _) (by positivity)
      linarith
    · simp only [hV₀]
      simp
      have h1 := abs_add_le (g₂ - p₀ 2) (ρ * x)
      rw [abs_mul, abs_of_pos hρ] at h1
      have : ρ * |x| ≤ ρ * 1 := mul_le_mul_of_nonneg_left hx1 hρ.le
      linarith
  have hen : ‖e‖ ≤ 6 := by
    apply norm_le_of_abs_le (by norm_num)
    intro i
    fin_cases i <;> simp [he]
    · exact hk6
  have hVn (y : ℝ) (hy : |y| ≤ Y) : ‖V₀ + (ρ * y) • e‖ ≤ ρ * (7 + 6 * Y) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hρ]
    have : ρ * |y| * ‖e‖ ≤ ρ * Y * 6 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hy hρ.le) hen (norm_nonneg _) (by positivity)
    nlinarith
  -- the value along the vertical line
  set F : ℝ → ℝ := fun y => qform Q (frameDir g₁ g₂ kk ρ x y) with hF
  have hFeq (y : ℝ) : F y = 2 * bil Q p₀ V₀ + ρ * y * frameBeta Q p₀ kk +
      qform Q (V₀ + (ρ * y) • e) := by
    simp only [hF]
    rw [hdir, qform_add hQ, hpz]
    have hb : bil Q p₀ (V₀ + (ρ * y) • e) = bil Q p₀ V₀ + (ρ * y) * bil Q p₀ e := by
      rw [bil_expand, bil_expand, bil_expand]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hb]
    simp only [frameBeta, he]
    ring
  have hbilV : |2 * bil Q p₀ V₀| ≤ 14 * A₁ * ρ := by
    rw [abs_mul, abs_two]
    have := abs_bil_le hQ1 p₀ V₀
    have : ‖p₀‖ * ‖V₀‖ ≤ A₁ * (7 * ρ) := mul_le_mul hpA hV₀n (norm_nonneg _) hA0.le
    nlinarith
  have hrest (y : ℝ) (hy : |y| ≤ Y) :
      |2 * bil Q p₀ V₀ + qform Q (V₀ + (ρ * y) • e)| < ρ * Y * β₀ := by
    have h1 := abs_qform_le hQ1 (V₀ + (ρ * y) • e)
    have h2 := hVn y hy
    have h3 : ‖V₀ + (ρ * y) • e‖ ^ 2 ≤ (ρ * (7 + 6 * Y)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h4 : (ρ * (7 + 6 * Y)) ^ 2 ≤ ρ * (30 * A₁) := by
      have : (ρ * (7 + 6 * Y)) ^ 2 = ρ * (ρ * (7 + 6 * Y) ^ 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hρsmall hρ.le
    have h5 : ρ * Y * β₀ = 60 * A₁ * ρ := by rw [hY]; field_simp
    have := abs_add_le (2 * bil Q p₀ V₀) (qform Q (V₀ + (ρ * y) • e))
    nlinarith
  have hYabs : |Y| ≤ Y := le_of_eq (abs_of_pos hY0)
  have hmYabs : |-Y| ≤ Y := by rw [abs_neg]; exact hYabs
  have hcont : Continuous F := by
    simp only [hF]
    apply (continuous_qform Q).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp [frameDir] <;> fun_prop
  obtain ⟨y, hyI, hyF⟩ : ∃ y ∈ Icc (-Y) Y, F y = 0 := by
    have hβ' := hβ
    rcases le_or_gt 0 (frameBeta Q p₀ kk) with hpos | hneg
    · rw [abs_of_nonneg hpos] at hβ'
      have hFY : 0 ≤ F Y := by
        rw [hFeq]
        have := hrest Y hYabs
        have h6 : ρ * Y * β₀ ≤ ρ * Y * frameBeta Q p₀ kk :=
          mul_le_mul_of_nonneg_left hβ' (by positivity)
        have := neg_abs_le (2 * bil Q p₀ V₀ + qform Q (V₀ + (ρ * Y) • e))
        nlinarith
      have hFmY : F (-Y) ≤ 0 := by
        rw [hFeq]
        have := hrest (-Y) hmYabs
        have h6 : ρ * Y * β₀ ≤ ρ * Y * frameBeta Q p₀ kk :=
          mul_le_mul_of_nonneg_left hβ' (by positivity)
        have := le_abs_self (2 * bil Q p₀ V₀ + qform Q (V₀ + (ρ * -Y) • e))
        nlinarith
      have := intermediate_value_Icc (show -Y ≤ Y by linarith) hcont.continuousOn
        ⟨hFmY, hFY⟩
      obtain ⟨y, hy, hy0⟩ := this
      exact ⟨y, hy, hy0⟩
    · rw [abs_of_neg hneg] at hβ'
      have hFY : F Y ≤ 0 := by
        rw [hFeq]
        have := hrest Y hYabs
        have h6 : ρ * Y * β₀ ≤ ρ * Y * -frameBeta Q p₀ kk :=
          mul_le_mul_of_nonneg_left hβ' (by positivity)
        have := le_abs_self (2 * bil Q p₀ V₀ + qform Q (V₀ + (ρ * Y) • e))
        nlinarith
      have hFmY : 0 ≤ F (-Y) := by
        rw [hFeq]
        have := hrest (-Y) hmYabs
        have h6 : ρ * Y * β₀ ≤ ρ * Y * -frameBeta Q p₀ kk :=
          mul_le_mul_of_nonneg_left hβ' (by positivity)
        have := neg_abs_le (2 * bil Q p₀ V₀ + qform Q (V₀ + (ρ * -Y) • e))
        nlinarith
      have := intermediate_value_Icc' (show -Y ≤ Y by linarith) hcont.continuousOn
        ⟨hFY, hFmY⟩
      obtain ⟨y, hy, hy0⟩ := this
      exact ⟨y, hy, hy0⟩
  have hyY : |y| ≤ Y := abs_le.mpr ⟨hyI.1, hyI.2⟩
  refine ⟨y, hyY, hyF, ?_⟩
  rw [hdir, add_sub_cancel_left]
  exact hVn y hyY

/-! ## The curve in a frame, and Remez -/

/-- The affine substitution of a frame. -/
def frameSubst (g₁ g₂ k ρ : ℝ) : Fin 3 → MvPolynomial (Fin 2) ℝ :=
  ![MvPolynomial.C 1,
    MvPolynomial.C g₁ - MvPolynomial.C (ρ * k) * MvPolynomial.X 0 + MvPolynomial.C ρ * MvPolynomial.X 1,
    MvPolynomial.C g₂ + MvPolynomial.C ρ * MvPolynomial.X 0 + MvPolynomial.C (ρ * k) * MvPolynomial.X 1]

/-- The curve `P` in the local coordinates of a frame. -/
def framePoly (P : MvPolynomial (Fin 3) ℝ) (g₁ g₂ k ρ : ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.bind₁ (frameSubst g₁ g₂ k ρ) P

theorem eval_framePoly (P : MvPolynomial (Fin 3) ℝ) (g₁ g₂ k ρ x y : ℝ) :
    MvPolynomial.eval ![x, y] (framePoly P g₁ g₂ k ρ) =
      MvPolynomial.eval (frameDir g₁ g₂ k ρ x y) P := by
  rw [framePoly, Submission.Lib.K4ChartLifting.eval_bind₁']
  apply congrArg (fun z => MvPolynomial.eval z P)
  funext i
  fin_cases i <;> simp [frameSubst, frameDir] <;> ring

theorem totalDegree_framePoly (P : MvPolynomial (Fin 3) ℝ) (g₁ g₂ k ρ : ℝ) :
    (framePoly P g₁ g₂ k ρ).totalDegree ≤ P.totalDegree := by
  apply Submission.Lib.K4PotentialPlaneMenus.totalDegree_bind_affine
  intro i
  have hX (a : ℝ) (j : Fin 2) : (MvPolynomial.C a * MvPolynomial.X j : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  fin_cases i
  · simp [frameSubst]
  · simp only [frameSubst, Matrix.cons_val_one, Matrix.head_cons]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (hX _ _))
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (hX _ _))
  · simp only [frameSubst, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (hX _ _))
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (hX _ _))

/-- One-variable extrapolation from an interval of half-width `r` to `[-R, R]`. -/
theorem remez_extrapolate (q : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ q) {R c r ε : ℝ}
    (hr : 0 < r) (hcr : |c| + r ≤ R) (hrR : 2 * r ≤ R) (hε : 0 ≤ ε)
    (hb : ∀ t ∈ Icc (c - r) (c + r), |p.eval t| ≤ ε) :
    ∀ t, |t| ≤ R → |p.eval t| ≤ (8 * ((q : ℝ) + 1) * R / r) ^ q * ε := by
  intro t ht
  have hR : 0 < R := by have := abs_nonneg c; linarith
  set p' := p.comp (Polynomial.C R * Polynomial.X) with hp'
  have hp'deg : p'.natDegree ≤ q := by
    refine (Polynomial.natDegree_comp_le).trans ?_
    have : (Polynomial.C R * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    calc p.natDegree * (Polynomial.C R * Polynomial.X).natDegree ≤ q * 1 :=
          Nat.mul_le_mul hp this
      _ = q := mul_one q
  have hev (s : ℝ) : p'.eval s = p.eval (R * s) := by
    simp [hp', Polynomial.eval_comp]
  set S := Icc ((c - r) / R) ((c + r) / R) with hS
  have hSsub : S ⊆ Icc (-1 : ℝ) 1 := by
    intro s hs
    have h1 : -1 ≤ (c - r) / R := by
      rw [le_div_iff₀ hR]
      have := neg_abs_le c
      linarith
    have h2 : (c + r) / R ≤ 1 := by
      rw [div_le_iff₀ hR]
      have := le_abs_self c
      linarith
    exact ⟨h1.trans hs.1, hs.2.trans h2⟩
  have hη : 0 < 2 * r / R := by positivity
  have hη1 : 2 * r / R ≤ 1 := by rw [div_le_one hR]; exact hrR
  have hmass : ENNReal.ofReal (2 * r / R) ≤ MeasureTheory.volume S := by
    rw [hS, Real.volume_Icc]
    apply ENNReal.ofReal_le_ofReal
    rw [show (c + r) / R - (c - r) / R = 2 * r / R by ring]
  have hbound : ∀ s ∈ S, |p'.eval s| ≤ ε := by
    intro s hs
    rw [hev]
    apply hb
    have h1 := hs.1
    have h2 := hs.2
    rw [div_le_iff₀ hR] at h1
    rw [le_div_iff₀ hR] at h2
    constructor <;> nlinarith
  have hts : t / R ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, le_div_iff₀ hR, div_le_iff₀ hR]
    have := abs_le.mp ht
    constructor <;> linarith [this.1, this.2]
  have h := Submission.Lib.K4ScalarActualSwitching.polynomial_remez_signed_interval p' q hp'deg S
    hη hη1 hε hSsub hmass hbound (t / R) hts
  rw [hev, show R * (t / R) = t by field_simp] at h
  calc |p.eval t| ≤ (16 * ((q : ℝ) + 1) / (2 * r / R)) ^ q * ε := h
    _ = (8 * ((q : ℝ) + 1) * R / r) ^ q * ε := by
        congr 2
        field_simp
        ring

theorem eval_lineRestrR_second (P : MvPolynomial (Fin 3) ℝ) (a t : ℝ) :
    (Submission.Lib.K4PotentialPlaneMenus.lineRestrR P ![1, 0, a] ![0, 1, 0]).eval t =
      MvPolynomial.eval ![1, t, a] P := by
  rw [Submission.Lib.K4PotentialPlaneMenus.eval_lineRestrR]
  apply congrArg (fun z => MvPolynomial.eval z P)
  funext i
  fin_cases i <;> simp

theorem eval_lineRestrR_third (P : MvPolynomial (Fin 3) ℝ) (a t : ℝ) :
    (Submission.Lib.K4PotentialPlaneMenus.lineRestrR P ![1, a, 0] ![0, 0, 1]).eval t =
      MvPolynomial.eval ![1, a, t] P := by
  rw [Submission.Lib.K4PotentialPlaneMenus.eval_lineRestrR]
  apply congrArg (fun z => MvPolynomial.eval z P)
  funext i
  fin_cases i <;> simp

/-- **Two-variable Remez.** A degree-`q` curve bounded by `ε` on a square of half-width `r`
inside `[-R, R]²` is bounded by `(8(q+1)R/r)^(2q) ε` on all of `[-R, R]²`. -/
theorem remez_square (q : ℕ) (P : MvPolynomial (Fin 3) ℝ) (hP : P.totalDegree ≤ q)
    {R c₁ c₂ r ε : ℝ} (hr : 0 < r) (hc₁ : |c₁| + r ≤ R) (hc₂ : |c₂| + r ≤ R) (hrR : 2 * r ≤ R)
    (hε : 0 ≤ ε)
    (hb : ∀ a ∈ Icc (c₁ - r) (c₁ + r), ∀ b ∈ Icc (c₂ - r) (c₂ + r),
      |MvPolynomial.eval ![1, a, b] P| ≤ ε) :
    ∀ a b, |a| ≤ R → |b| ≤ R →
      |MvPolynomial.eval ![1, a, b] P| ≤ (8 * ((q : ℝ) + 1) * R / r) ^ q *
        ((8 * ((q : ℝ) + 1) * R / r) ^ q * ε) := by
  intro a b ha hb'
  have hdeg2 (z : ℝ) : (Submission.Lib.K4PotentialPlaneMenus.lineRestrR P ![1, 0, z]
      ![0, 1, 0]).natDegree ≤ q :=
    (Submission.Lib.K4PotentialPlaneMenus.natDegree_lineRestrR_le _ _ _).trans hP
  have hdeg3 (z : ℝ) : (Submission.Lib.K4PotentialPlaneMenus.lineRestrR P ![1, z, 0]
      ![0, 0, 1]).natDegree ≤ q :=
    (Submission.Lib.K4PotentialPlaneMenus.natDegree_lineRestrR_le _ _ _).trans hP
  have hstep1 : ∀ z ∈ Icc (c₂ - r) (c₂ + r), |MvPolynomial.eval ![1, a, z] P| ≤
      (8 * ((q : ℝ) + 1) * R / r) ^ q * ε := by
    intro z hz
    have h := remez_extrapolate q _ (hdeg2 z) hr hc₁ hrR hε (fun t ht => by
      rw [eval_lineRestrR_second]; exact hb t ht z hz) a ha
    rwa [eval_lineRestrR_second] at h
  have hε' : 0 ≤ (8 * ((q : ℝ) + 1) * R / r) ^ q * ε := by
    have hR0 : 0 < R := by have := abs_nonneg c₁; linarith
    positivity
  have h := remez_extrapolate q _ (hdeg3 a) (ε := (8 * ((q : ℝ) + 1) * R / r) ^ q * ε) hr hc₂ hrR
    hε' (fun t ht => by rw [eval_lineRestrR_third]; exact hstep1 t ht) b hb'
  rwa [eval_lineRestrR_third] at h

/-- **A large value in every frame square.** -/
theorem frame_large_point (q : ℕ) (P : MvPolynomial (Fin 3) ℝ) (hP : P.totalDegree ≤ q)
    (hnorm : ∃ ω : Fin 3 → ℝ, ω 0 = 1 ∧ |ω 1| ≤ 1 ∧ |ω 2| ≤ 1 ∧ 1 ≤ |MvPolynomial.eval ω P|)
    {R g₁ g₂ ρ : ℝ} (k : Fin 7) (hρ : 0 < ρ) (hR : 1 ≤ R)
    (hg₁ : |g₁| + ρ / 7 ≤ R) (hg₂ : |g₂| + ρ / 7 ≤ R) (hrR : 2 * (ρ / 7) ≤ R) :
    ∃ x y : ℝ, |x| ≤ 1 ∧ |y| ≤ 1 ∧
      (((8 * ((q : ℝ) + 1) * R / (ρ / 7)) ^ q) ^ 2)⁻¹ / 2 <
        |MvPolynomial.eval ![x, y] (framePoly P g₁ g₂ (k : ℕ) ρ)| := by
  obtain ⟨ω, hω0, hω1, hω2, hω⟩ := hnorm
  set r := ρ / 7 with hr
  have hr0 : 0 < r := by positivity
  set Λ := (8 * ((q : ℝ) + 1) * R / r) ^ q with hΛ
  have hΛ0 : 0 < Λ := by
    have : 0 < R := by linarith
    positivity
  by_contra hcon
  push_neg at hcon
  have hk6 : ((k : ℕ) : ℝ) ≤ 6 := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
  have hk0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  have hsq : ∀ a ∈ Icc (g₁ - r) (g₁ + r), ∀ b ∈ Icc (g₂ - r) (g₂ + r),
      |MvPolynomial.eval ![1, a, b] P| ≤ (Λ ^ 2)⁻¹ / 2 := by
    intro a ha b hb
    set w : Fin 3 → ℝ := ![1, a, b] with hw
    have hw0 : w 0 = 1 := by simp [hw]
    have hda : |(a - g₁) / ρ| ≤ 1 / 7 := by
      rw [abs_div, abs_of_pos hρ, div_le_iff₀ hρ]
      have : |a - g₁| ≤ r := abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
      linarith
    have hdb : |(b - g₂) / ρ| ≤ 1 / 7 := by
      rw [abs_div, abs_of_pos hρ, div_le_iff₀ hρ]
      have : |b - g₂| ≤ r := abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
      linarith
    have hkk : 1 ≤ ((k : ℕ) : ℝ) ^ 2 + 1 := by nlinarith
    have hw1 : w 1 = a := rfl
    have hw2 : w 2 = b := rfl
    have hx : |frameX g₁ g₂ (k : ℕ) ρ w| ≤ 1 := by
      simp only [frameX, hw1, hw2]
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < ((k : ℕ) : ℝ) ^ 2 + 1), div_le_one (by positivity)]
      have := abs_add_le (-((k : ℕ) : ℝ) * ((a - g₁) / ρ)) ((b - g₂) / ρ)
      rw [abs_mul, abs_neg, abs_of_nonneg hk0] at this
      have : ((k : ℕ) : ℝ) * |(a - g₁) / ρ| ≤ 6 * (1 / 7) := mul_le_mul hk6 hda (abs_nonneg _) (by norm_num)
      linarith
    have hy : |frameY g₁ g₂ (k : ℕ) ρ w| ≤ 1 := by
      simp only [frameY, hw1, hw2]
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < ((k : ℕ) : ℝ) ^ 2 + 1), div_le_one (by positivity)]
      have := abs_add_le ((a - g₁) / ρ) (((k : ℕ) : ℝ) * ((b - g₂) / ρ))
      rw [abs_mul, abs_of_nonneg hk0] at this
      have : ((k : ℕ) : ℝ) * |(b - g₂) / ρ| ≤ 6 * (1 / 7) := mul_le_mul hk6 hdb (abs_nonneg _) (by norm_num)
      linarith
    have h := hcon _ _ hx hy
    rw [eval_framePoly, frameDir_coords g₁ g₂ (k : ℕ) ρ hρ.ne' w hw0] at h
    exact h
  have hrem := remez_square q P hP hr0 hg₁ hg₂ hrR (by positivity) hsq (ω 1) (ω 2)
    (hω1.trans hR) (hω2.trans hR)
  have hωeq : ω = ![1, ω 1, ω 2] := by
    ext i; fin_cases i <;> simp [hω0]
  rw [← hωeq] at hrem
  have : Λ * (Λ * ((Λ ^ 2)⁻¹ / 2)) = 1 / 2 := by field_simp
  rw [← hΛ] at hrem
  linarith

/-! ## Nets of conics in one frame -/

/-- The monic coefficient distance of two conics in one frame. -/
def mdist (Fr : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (Q Q' : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  max (monicConicB (Fr Q) - monicConicB (Fr Q')).supNorm
    (monicConicC (Fr Q) - monicConicC (Fr Q')).supNorm

theorem mdist_triangle (Fr : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (Q₁ Q₂ Q₃ : Matrix (Fin 3) (Fin 3) ℝ) :
    mdist Fr Q₁ Q₃ ≤ mdist Fr Q₁ Q₂ + mdist Fr Q₂ Q₃ := by
  unfold mdist
  have hb := supNorm_add_le (monicConicB (Fr Q₁) - monicConicB (Fr Q₂))
    (monicConicB (Fr Q₂) - monicConicB (Fr Q₃))
  have hc := supNorm_add_le (monicConicC (Fr Q₁) - monicConicC (Fr Q₂))
    (monicConicC (Fr Q₂) - monicConicC (Fr Q₃))
  simp only [sub_add_sub_cancel] at hb hc
  apply max_le
  · refine hb.trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · refine hc.trans (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem mdist_comm (Fr : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (Q Q' : Matrix (Fin 3) (Fin 3) ℝ) : mdist Fr Q Q' = mdist Fr Q' Q := by
  unfold mdist
  rw [supNorm_sub_comm, supNorm_sub_comm (monicConicC (Fr Q))]

theorem mdist_self (Fr : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) : mdist Fr Q Q = 0 := by
  simp [mdist]

/-- The good conics of one frame, for the conic net. -/
def NetGood (P2 : MvPolynomial (Fin 2) ℝ) (Fr : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (K E : ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  (monicConicB (Fr Q)).supNorm ≤ K ∧ (monicConicC (Fr Q)).supNorm ≤ K ∧
    K⁻¹ ≤ |polynomialBinaryDisc (conicDiscriminant (monicConicB (Fr Q)) (monicConicC (Fr Q)))| ∧
    ∀ x ∈ Icc (-1 : ℝ) 1, ∃ y, |y| ≤ K ∧
      y ^ 2 + (monicConicB (Fr Q)).eval x * y + (monicConicC (Fr Q)).eval x = 0 ∧
      |MvPolynomial.eval ![x, y] P2| ≤ E

/-- **Frame net.** In one frame, the good conics are covered by at most `q` representatives at
monic resolution `2/K`. -/
theorem exists_frame_net (q : ℕ) :
    ∃ Cn : ℝ, 0 < Cn ∧ ∀ (P2 : MvPolynomial (Fin 2) ℝ)
      (Fr : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
      (Extra : Matrix (Fin 3) (Fin 3) ℝ → Prop) (K E : ℝ),
      P2.totalDegree ≤ q → 2 ≤ K → 0 ≤ E →
      (∃ x y : ℝ, |x| ≤ 1 ∧ |y| ≤ 1 ∧ Cn * K ^ (386 * q) * E < |MvPolynomial.eval ![x, y] P2|) →
      ∃ S : Finset (Matrix (Fin 3) (Fin 3) ℝ), S.card ≤ q ∧
        (∀ Q ∈ S, NetGood P2 Fr K E Q ∧ Extra Q) ∧
        ∀ Q, NetGood P2 Fr K E Q → Extra Q → ∃ Q' ∈ S, mdist Fr Q Q' < 2 * K⁻¹ := by
  classical
  obtain ⟨Cn, hCn, hnet⟩ := exists_affordable_conic_parameter_net q
  refine ⟨Cn, hCn, ?_⟩
  intro P2 Fr Extra K E hP2 hK hE hlarge
  obtain ⟨x₀, y₀, hx₀, hy₀, hlarge⟩ := hlarge
  set G : Matrix (Fin 3) (Fin 3) ℝ → Prop := fun Q => NetGood P2 Fr K E Q ∧ Extra Q with hG
  -- separated good families have at most `q` members
  have hsep : ∀ F : Finset (Matrix (Fin 3) (Fin 3) ℝ), (∀ Q ∈ F, G Q) →
      (∀ Q ∈ F, ∀ Q' ∈ F, Q ≠ Q' → 2 * K⁻¹ ≤ mdist Fr Q Q') → F.card ≤ q := by
    intro F hFG hFsep
    let b : F → Polynomial ℝ := fun i => monicConicB (Fr i.1)
    let c : F → Polynomial ℝ := fun i => monicConicC (Fr i.1)
    let gb : F → ℝ → ℝ := fun i x =>
      if h : ∃ y, |y| ≤ K ∧ y ^ 2 + (b i).eval x * y + (c i).eval x = 0 ∧
          |MvPolynomial.eval ![x, y] P2| ≤ E then Classical.choose h else 0
    have hgb (i : F) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
        |gb i x| ≤ K ∧ (gb i x) ^ 2 + (b i).eval x * gb i x + (c i).eval x = 0 ∧
          |MvPolynomial.eval ![x, gb i x] P2| ≤ E := by
      have hex := ((hFG i.1 i.2).1).2.2.2 x hx
      have hex' : ∃ y, |y| ≤ K ∧ y ^ 2 + (b i).eval x * y + (c i).eval x = 0 ∧
          |MvPolynomial.eval ![x, y] P2| ≤ E := hex
      simp only [gb, dif_pos hex']
      exact Classical.choose_spec hex'
    obtain ⟨S, hScard, _hSgood, hcover⟩ := hnet P2 b c gb (fun _ => True) K E hP2 hK hE
      (fun i _ => ⟨monicConicB_degree _, monicConicC_degree _⟩)
      (fun i _ => ⟨((hFG i.1 i.2).1).1, ((hFG i.1 i.2).1).2.1⟩)
      (fun i _ => ((hFG i.1 i.2).1).2.2.1)
      (fun i _ x hx => ⟨(hgb i x hx).1, (hgb i x hx).2.1⟩)
      (fun i _ x hx => (hgb i x hx).2.2)
      x₀ y₀ hx₀ hy₀ hlarge
    choose f hfS hfd using fun i : F => hcover i trivial
    have hinj : Function.Injective (fun i : F => (⟨f i, hfS i⟩ : S)) := by
      intro i i' hii'
      simp only [Subtype.mk.injEq] at hii'
      by_contra hne
      have hne' : i.1 ≠ i'.1 := fun h => hne (Subtype.ext h)
      have h1 := hfd i
      have h2 := hfd i'
      rw [hii'] at h1
      have hd1 : mdist Fr i.1 (f i').1 < K⁻¹ := h1
      have hd2 : mdist Fr (f i').1 i'.1 < K⁻¹ := by
        rw [mdist_comm]; exact h2
      have := mdist_triangle Fr i.1 (f i').1 i'.1
      have := hFsep i.1 i.2 i'.1 i'.2 hne'
      linarith
    have := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_coe] at this
    exact this.trans hScard
  -- a maximal separated family
  let Ach : ℕ → Prop := fun n => ∃ F : Finset (Matrix (Fin 3) (Fin 3) ℝ), F.card = n ∧
    (∀ Q ∈ F, G Q) ∧ (∀ Q ∈ F, ∀ Q' ∈ F, Q ≠ Q' → 2 * K⁻¹ ≤ mdist Fr Q Q')
  have hA0 : Ach 0 := ⟨∅, by simp, by simp, by simp⟩
  set n := Nat.findGreatest Ach q with hn
  have hAn : Ach n := Nat.findGreatest_spec (Nat.zero_le q) hA0
  obtain ⟨F, hFcard, hFG, hFsep⟩ := hAn
  refine ⟨F, ?_, hFG, ?_⟩
  · rw [hFcard]; exact Nat.findGreatest_le q
  intro Q hQ hQx
  by_contra hfar
  push_neg at hfar
  have hQF : Q ∉ F := by
    intro hmem
    have := hfar Q hmem
    rw [mdist_self] at this
    have : 0 < K⁻¹ := by positivity
    linarith
  have hnew : Ach (n + 1) := by
    refine ⟨insert Q F, by rw [Finset.card_insert_of_notMem hQF, hFcard], ?_, ?_⟩
    · intro Q' hQ'
      rcases Finset.mem_insert.mp hQ' with h | h
      · rw [h]; exact ⟨hQ, hQx⟩
      · exact hFG Q' h
    · intro Q₁ h₁ Q₂ h₂ hne
      rcases Finset.mem_insert.mp h₁ with e₁ | e₁ <;> rcases Finset.mem_insert.mp h₂ with e₂ | e₂
      · exact absurd (e₁.trans e₂.symm) hne
      · rw [e₁]; exact hfar Q₂ e₂
      · rw [e₂, mdist_comm]; exact hfar Q₁ e₁
      · exact hFsep Q₁ e₁ Q₂ e₂ hne
  have hle : n + 1 ≤ q := by
    obtain ⟨F', hF'card, hF'G, hF'sep⟩ := hnew
    rw [← hF'card]
    exact hsep F' hF'G hF'sep
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self n) hle hnew

/-! ## A Lipschitz bound for the curve -/

-- Adapted from `Submission.Lib.K4PolynomialRemezThree.norm_complex_eval_le_of_coeff_bound`
-- (lib file `Submission/Lib/K4PolynomialRemezThree/PolynomialNorm.lean`), real version.
theorem abs_eval_le_of_coeff (D : ℕ) (F : MvPolynomial (Fin 3) ℝ) (hF : F.totalDegree ≤ D)
    {E R : ℝ} (hE : 0 ≤ E) (hR : 1 ≤ R) (hcoeff : ∀ d, |F.coeff d| ≤ E) (z : Fin 3 → ℝ)
    (hz : ∀ i, |z i| ≤ R) :
    |MvPolynomial.eval z F| ≤ ((D + 1 : ℕ) : ℝ) ^ 3 * R ^ D * E := by
  classical
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hmonomial (d : Fin 3 →₀ ℕ) (hd : d ∈ F.support) :
      |d.prod (fun i k => z i ^ k)| ≤ R ^ D := by
    rw [Finsupp.prod, Finset.abs_prod]
    calc
      _ ≤ ∏ i ∈ d.support, R ^ d i := by
        apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
        intro i _
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hz i) _
      _ = R ^ (d.sum fun _ k => k) := by
        rw [Finset.prod_pow_eq_pow_sum]
        rfl
      _ ≤ R ^ D := pow_le_pow_right₀ hR ((le_totalDegree hd).trans hF)
  have hterm (d : Fin 3 →₀ ℕ) (hd : d ∈ F.support) :
      |MvPolynomial.eval z (monomial d (F.coeff d))| ≤ E * R ^ D := by
    rw [MvPolynomial.eval_monomial, abs_mul]
    exact mul_le_mul (hcoeff d) (hmonomial d hd) (abs_nonneg _) hE
  have hcard : (F.support.card : ℝ) ≤ ((D + 1 : ℕ) : ℝ) ^ 3 := by
    exact_mod_cast Submission.Lib.K4PolynomialRemezThree.card_support_le_degree_box 3 D F hF
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  calc
    _ ≤ ∑ d ∈ F.support, |MvPolynomial.eval z (monomial d (F.coeff d))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ F.support, E * R ^ D := Finset.sum_le_sum hterm
    _ = (F.support.card : ℝ) * (E * R ^ D) := by simp [nsmul_eq_mul]
    _ ≤ (((D + 1 : ℕ) : ℝ) ^ 3) * (E * R ^ D) :=
      mul_le_mul_of_nonneg_right hcard (mul_nonneg hE (pow_nonneg hR0 _))
    _ = _ := by ring

theorem coeff_pderiv_le (q : ℕ) (P : MvPolynomial (Fin 3) ℝ) (hP : P.totalDegree ≤ q) {E : ℝ}
    (hE : 0 ≤ E) (hc : ∀ m, |P.coeff m| ≤ E) (i : Fin 3) (m : Fin 3 →₀ ℕ) :
    |(pderiv i P).coeff m| ≤ q * E := by
  classical
  rw [MvPolynomial.coeff_pderiv]
  by_cases h0 : P.coeff (m + Finsupp.single i 1) = 0
  · rw [h0, zero_mul, abs_zero]; positivity
  · have hmem : m + Finsupp.single i 1 ∈ P.support := MvPolynomial.mem_support_iff.mpr h0
    have hdeg := (le_totalDegree hmem).trans hP
    have hmi : m i + 1 ≤ q := by
      set n : Fin 3 →₀ ℕ := m + Finsupp.single i 1 with hn
      have h1 : n i ≤ n.sum (fun _ e => e) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact Finset.single_le_sum (f := fun j => n j) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      have h2 : n i = m i + 1 := by
        rw [hn, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
      omega
    rw [abs_mul]
    have hcast : |((m i : ℝ) + 1)| ≤ q := by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast hmi
    calc |P.coeff (m + Finsupp.single i 1)| * |(↑(m i) + 1 : ℝ)| ≤ E * q :=
          mul_le_mul (hc _) (by exact_mod_cast hcast) (abs_nonneg _) hE
      _ = q * E := by ring

/-- **Lipschitz bound.** A degree-`q` polynomial with coefficients at most `E` is Lipschitz on
the sup-ball of radius `R ≥ 1`. -/
theorem abs_eval_sub_le (q : ℕ) (P : MvPolynomial (Fin 3) ℝ) (hP : P.totalDegree ≤ q) {E R : ℝ}
    (hE : 0 ≤ E) (hR : 1 ≤ R) (hc : ∀ m, |P.coeff m| ≤ E) (x y : Fin 3 → ℝ)
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    |MvPolynomial.eval x P - MvPolynomial.eval y P| ≤
      3 * (((q + 1 : ℕ) : ℝ) ^ 3 * R ^ q * (q * E)) * ‖x - y‖ := by
  classical
  set v : Fin 3 → ℝ := x - y with hv
  set B : ℝ := ((q + 1 : ℕ) : ℝ) ^ 3 * R ^ q * (q * E) with hB
  have hB0 : 0 ≤ B := by positivity
  have hzR (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin 3) : |y i + t * v i| ≤ R := by
    have e : y i + t * v i = (1 - t) * y i + t * x i := by simp only [hv, Pi.sub_apply]; ring
    rw [e]
    have h1 := (abs_apply_le_norm y i).trans hy
    have h2 := (abs_apply_le_norm x i).trans hx
    have := abs_add_le ((1 - t) * y i) (t * x i)
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2] : (0:ℝ) ≤ 1 - t),
      abs_of_nonneg ht.1] at this
    nlinarith [ht.1, ht.2]
  have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      |MvPolynomial.eval (fun i => y i + t * v i)
        (Submission.Lib.K4CubicTests.polynomialDirectionalDerivative v P)| ≤ 3 * B * ‖v‖ := by
    unfold Submission.Lib.K4CubicTests.polynomialDirectionalDerivative
    rw [map_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm (i : Fin 3) : |MvPolynomial.eval (fun i => y i + t * v i)
        (MvPolynomial.C (v i) * pderiv i P)| ≤ ‖v‖ * B := by
      rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, abs_mul]
      have hpd : (pderiv i P).totalDegree ≤ q :=
        (Submission.Obl.k4_quadratic_slope_volume.totalDegree_pderiv_le P i).trans
          (by have := hP; omega)
      have hval := abs_eval_le_of_coeff q (pderiv i P) hpd (by positivity) hR
        (coeff_pderiv_le q P hP hE hc i) _ (hzR t ht)
      exact mul_le_mul (abs_apply_le_norm v i) hval (abs_nonneg _) (norm_nonneg _)
    calc ∑ i, |MvPolynomial.eval (fun i => y i + t * v i) (MvPolynomial.C (v i) * pderiv i P)|
        ≤ ∑ _i : Fin 3, ‖v‖ * B := Finset.sum_le_sum fun i _ => hterm i
      _ = 3 * B * ‖v‖ := by simp; ring
  have hderiv (t : ℝ) : HasDerivAt (fun s => MvPolynomial.eval (fun i => y i + s * v i) P)
      (MvPolynomial.eval (fun i => y i + t * v i)
        (Submission.Lib.K4CubicTests.polynomialDirectionalDerivative v P)) t :=
    Submission.Lib.K4CubicTests.hasDerivAt_eval_polynomial_line P y v t
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s => MvPolynomial.eval (fun i => y i + s * v i) P)
    (fun t _ => (hderiv t).hasDerivWithinAt)
    (fun t ht => by
      simpa only [Real.norm_eq_abs] using hder t ⟨ht.1, ht.2.le⟩) 1 ⟨zero_le_one, le_rfl⟩
  have e1 : (fun i => y i + 1 * v i) = x := by
    funext i; simp only [hv, Pi.sub_apply]; ring
  have e0 : (fun i => y i + 0 * v i) = y := by
    funext i; ring
  simp only [e1, e0, Real.norm_eq_abs, sub_zero, mul_one] at h
  exact h

/-! ## Restoring all witnesses -/

theorem supNorm_le_euclid (d : EuclideanSpace ℝ (Fin 3)) : ‖(⇑d : Fin 3 → ℝ)‖ ≤ ‖d‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => PiLp.norm_apply_le d i

theorem rows_eq_of (x y z : EuclideanSpace ℝ (Fin 3)) :
    Submission.Obl.k4_real_conic_restoration.rows (⇑x) (⇑y) (⇑z) =
      Matrix.of fun r t : Fin 3 => (![x, y, z] r) t := by
  ext r t
  fin_cases r <;> rfl

/-- The constant of the Lipschitz transfer of the curve, at scale `A`. -/
def lipC (q : ℕ) (A : ℝ) : ℝ := 3 * (((q + 1 : ℕ) : ℝ) ^ 3 * (2 * A) ^ q * (q * A))

theorem lipC_nonneg (q : ℕ) {A : ℝ} (hA : 0 ≤ A) : 0 ≤ lipC q A := by
  unfold lipC; positivity

set_option maxRecDepth 16384 in
/-- **Restoration of all witnesses.** -/
theorem restore_witnesses (q : ℕ) (hq : 3 ≤ q) {P : MvPolynomial (Fin 3) ℝ} (hP : P.totalDegree ≤ q)
    {A η : ℝ} (hA : 2 ≤ A) (hPc : ∀ m, |P.coeff m| ≤ A) (hη : 0 ≤ η)
    (hηs : η * A ^ 10000 * 144 ≤ 1)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.IsSymm) (hQm : qmass Q = 1)
    (d : Fin (2 * q + 2) → EuclideanSpace ℝ (Fin 3))
    (hd : ∀ j, d j 0 = 1 ∧ ‖d j‖ ≤ A)
    (hdet : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      A⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![d i, d j, d k] r) t)|)
    (hqd : ∀ j, |qform Q (d j)| ≤ η) (hPd : ∀ j, |MvPolynomial.eval (d j) P| ≤ η) :
    (A ^ 760)⁻¹ ≤ |Q.det| ∧ ∃ p : Fin (2 * q + 2) → EuclideanSpace ℝ (Fin 3),
      (∀ j, p j 0 = 1 ∧ qform Q (p j) = 0 ∧ ‖p j - d j‖ ≤ A ^ 771 * η ∧ ‖p j‖ ≤ 2 * A ∧
        |MvPolynomial.eval (p j) P| ≤ η + lipC q A * (A ^ 771 * η)) ∧
      ∀ i j k, i ≠ j → i ≠ k → j ≠ k → (2 * A)⁻¹ ≤ |det3 (p i) (p j) (p k)| := by
  classical
  have hA0 : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hQ1 : qmass Q ≤ 1 := hQm.le
  have hQu : ∀ i j, |Q i j| ≤ A := fun i j => (entries_le_one hQ1 i j).trans hA1
  have hpow (n : ℕ) (hn : n ≤ 10000) : η * A ^ n ≤ 1 := by
    have h1 : A ^ n ≤ A ^ 10000 := pow_le_pow_right₀ hA1 hn
    have h2 : η * A ^ n ≤ η * A ^ 10000 := mul_le_mul_of_nonneg_left h1 hη
    have bound (x : ℝ) (hx : x * 144 ≤ 1) : x ≤ 1 := by linarith only [hx]
    exact h2.trans (bound _ hηs)
  have hs10000 : η * A ^ 10000 ≤ 1 := hpow 10000 le_rfl
  have hcomp (j : Fin (2 * q + 2)) (i : Fin 3) : |d j i| ≤ A := by
    have := PiLp.norm_apply_le (d j) i
    rw [Real.norm_eq_abs] at this
    exact this.trans (hd j).2
  -- the determinant of the conic, from seven of the witnesses
  have h7 : 7 ≤ 2 * q + 2 := by omega
  let emb : Fin 7 → Fin (2 * q + 2) := fun i => ⟨i, by omega⟩
  have hemb : Function.Injective emb := by
    intro a b h; simp only [emb, Fin.mk.injEq] at h; exact Fin.ext h
  have hdQ : 1 ≤ A ^ 760 * |Q.det| := by
    apply Submission.Obl.k4_real_conic_restoration.conditioned_det (p := fun i => ⇑(d (emb i)))
      (ε := η) hA (fun i j => hcomp _ j)
    · intro i j k hij hik hjk
      have h := hdet (emb i) (emb j) (emb k) (hemb.ne hij) (hemb.ne hik) (hemb.ne hjk)
      rw [← rows_eq_of] at h
      calc (1 : ℝ) = A * A⁻¹ := (mul_inv_cancel₀ hA0.ne').symm
        _ ≤ A * |(Submission.Obl.k4_real_conic_restoration.rows (⇑(d (emb i))) (⇑(d (emb j)))
              (⇑(d (emb k)))).det| := mul_le_mul_of_nonneg_left h hA0.le
    · exact hQ
    · change 1 ≤ A * qmass Q
      rw [hQm]; linarith
    · exact hQu
    · exact hη
    · exact hpow 1000 (by norm_num)
    · intro i; exact hqd _
  have hδ : (A ^ 760)⁻¹ ≤ |Q.det| := by
    rw [inv_le_iff_one_le_mul₀ (by positivity), mul_comm]
    exact hdQ
  refine ⟨hδ, ?_⟩
  -- restore every witness
  have hrest (j : Fin (2 * q + 2)) : ∃ p' : EuclideanSpace ℝ (Fin 3),
      p' 0 = 1 ∧ Submission.Obl.k4_real_conic_restoration.quad Q p' = 0 ∧
        ‖p' - d j‖ ≤ A ^ 771 * η :=
    Submission.Obl.k4_real_conic_restoration.restore_point hA hη hs10000 (hd j).1 (hcomp j) hQ
      hQu (hqd j) hdQ
  choose p hp0 hpz hpd using hrest
  have hshift : A ^ 771 * η ≤ 1 := by
    have := hpow 771 (by norm_num); linarith
  have hpn (j : Fin (2 * q + 2)) : ‖p j‖ ≤ 2 * A := by
    have := norm_le_norm_add_norm_sub' (p j) (d j)
    have h2 : ‖p j‖ ≤ ‖d j‖ + ‖p j - d j‖ := by
      calc ‖p j‖ = ‖d j + (p j - d j)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith [(hd j).2, hpd j]
  refine ⟨p, fun j => ⟨hp0 j, hpz j, hpd j, hpn j, ?_⟩, ?_⟩
  · -- the curve at the restored point
    have hlip := abs_eval_sub_le q P hP (E := A) (R := 2 * A) hA0.le (by linarith) hPc
      (⇑(p j)) (⇑(d j)) ((supNorm_le_euclid _).trans (hpn j))
      ((supNorm_le_euclid _).trans (by linarith [(hd j).2]))
    have hdiff : ‖(⇑(p j) : Fin 3 → ℝ) - ⇑(d j)‖ ≤ A ^ 771 * η := by
      have e : (⇑(p j) : Fin 3 → ℝ) - ⇑(d j) = ⇑(p j - d j) := by ext i; simp
      rw [e]
      exact (supNorm_le_euclid _).trans (hpd j)
    have h1 : |MvPolynomial.eval (⇑(p j)) P - MvPolynomial.eval (⇑(d j)) P| ≤
        lipC q A * (A ^ 771 * η) :=
      hlip.trans (mul_le_mul_of_nonneg_left hdiff (lipC_nonneg q hA0.le))
    have h2 := hPd j
    have := abs_sub_abs_le_abs_sub (MvPolynomial.eval (⇑(p j)) P) (MvPolynomial.eval (⇑(d j)) P)
    linarith
  · -- triple determinants survive
    intro i j k hij hik hjk
    have h0 := hdet i j k hij hik hjk
    rw [← rows_eq_of] at h0
    have hent (x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ ≤ 2 * A) (a : Fin 3) : |x a| ≤ 2 * A := by
      have := PiLp.norm_apply_le x a
      rw [Real.norm_eq_abs] at this
      exact this.trans hx
    have hP' : ∀ a b, |(Submission.Obl.k4_real_conic_restoration.rows (⇑(p i)) (⇑(p j)) (⇑(p k))) a b|
        ≤ 2 * A := by
      intro a b
      fin_cases a
      · exact hent _ (hpn i) b
      · exact hent _ (hpn j) b
      · exact hent _ (hpn k) b
    have hD' : ∀ a b, |(Submission.Obl.k4_real_conic_restoration.rows (⇑(d i)) (⇑(d j)) (⇑(d k))) a b|
        ≤ 2 * A := by
      intro a b
      fin_cases a
      · exact (hcomp i b).trans (by linarith)
      · exact (hcomp j b).trans (by linarith)
      · exact (hcomp k b).trans (by linarith)
    have hdiff (x y : EuclideanSpace ℝ (Fin 3)) (hxy : ‖x - y‖ ≤ A ^ 771 * η) (a : Fin 3) :
        |x a - y a| ≤ A ^ 771 * η := by
      have := PiLp.norm_apply_le (x - y) a
      rw [Real.norm_eq_abs] at this
      simpa using this.trans hxy
    have hd' : ∀ a b, |(Submission.Obl.k4_real_conic_restoration.rows (⇑(p i)) (⇑(p j)) (⇑(p k))) a b -
        (Submission.Obl.k4_real_conic_restoration.rows (⇑(d i)) (⇑(d j)) (⇑(d k))) a b| ≤ A ^ 771 * η := by
      intro a b
      fin_cases a
      · exact hdiff _ _ (hpd i) b
      · exact hdiff _ _ (hpd j) b
      · exact hdiff _ _ (hpd k) b
    have hsub := Submission.Obl.k4_real_conic_restoration.det_sub_bound
      (B := 2 * A) (δ := A ^ 771 * η) (by linarith) (mul_nonneg (pow_nonneg hA0.le 771) hη)
      hP' hD' hd'
    have hsmall : 18 * (2 * A) ^ 2 * (A ^ 771 * η) ≤ (2 * A)⁻¹ := by
      have hA774 : A ^ 774 ≤ A ^ 10000 := pow_le_pow_right₀ hA1 (by norm_num)
      have h1 : 144 * (η * A ^ 774) ≤ 1 := by
        have : η * A ^ 774 ≤ η * A ^ 10000 := mul_le_mul_of_nonneg_left hA774 hη
        linarith
      have e : 18 * (2 * A) ^ 2 * (A ^ 771 * η) = (144 * (η * A ^ 774)) * (2 * A)⁻¹ := by
        field_simp
        ring
      rw [e]
      exact mul_le_of_le_one_left (by positivity) h1
    have := abs_sub_abs_le_abs_sub
      (Submission.Obl.k4_real_conic_restoration.rows (⇑(d i)) (⇑(d j)) (⇑(d k))).det
      (Submission.Obl.k4_real_conic_restoration.rows (⇑(p i)) (⇑(p j)) (⇑(p k))).det
    rw [abs_sub_comm] at this
    have hinv : A⁻¹ = 2 * (2 * A)⁻¹ := by field_simp
    unfold det3
    change (2 * A)⁻¹ ≤ |(Submission.Obl.k4_real_conic_restoration.rows (⇑(p i)) (⇑(p j)) (⇑(p k))).det|
    linarith

/-! ## A conic is good in its frame -/

theorem frameM_det (g₁ g₂ k ρ : ℝ) : (frameM g₁ g₂ k ρ).det = -(ρ ^ 2 * (k ^ 2 + 1)) := by
  simp [frameM, Matrix.det_fin_three]
  ring

theorem frameMat_det (Q : Matrix (Fin 3) (Fin 3) ℝ) (g₁ g₂ k ρ : ℝ) :
    (frameMat Q g₁ g₂ k ρ).det = (ρ ^ 2 * (k ^ 2 + 1)) ^ 2 * Q.det := by
  simp only [frameMat, Matrix.det_mul, Matrix.det_transpose, frameM_det]
  ring

theorem frameMat_entry_le {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ1 : qmass Q ≤ 1)
    {g₁ g₂ k ρ m : ℝ} (hm : ∀ a b, |frameM g₁ g₂ k ρ a b| ≤ m) (a b : Fin 3) :
    |frameMat Q g₁ g₂ k ρ a b| ≤ m ^ 2 := by
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0 0)
  have e : frameMat Q g₁ g₂ k ρ a b =
      ∑ c, ∑ d, frameM g₁ g₂ k ρ c a * Q c d * frameM g₁ g₂ k ρ d b := by
    simp only [frameMat, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [e]
  calc |∑ c, ∑ d, frameM g₁ g₂ k ρ c a * Q c d * frameM g₁ g₂ k ρ d b|
      ≤ ∑ c, ∑ d, |frameM g₁ g₂ k ρ c a * Q c d * frameM g₁ g₂ k ρ d b| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        exact Finset.sum_le_sum fun c _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c, ∑ d, m ^ 2 * |Q c d| := by
        apply Finset.sum_le_sum; intro c _
        apply Finset.sum_le_sum; intro d _
        rw [abs_mul, abs_mul]
        have h1 := hm c a
        have h2 := hm d b
        have : |frameM g₁ g₂ k ρ c a| * |frameM g₁ g₂ k ρ d b| ≤ m * m :=
          mul_le_mul h1 h2 (abs_nonneg _) hm0
        nlinarith [abs_nonneg (Q c d)]
    _ = m ^ 2 * qmass Q := by
        unfold qmass
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by rw [Finset.mul_sum]
    _ ≤ m ^ 2 * 1 := mul_le_mul_of_nonneg_left hQ1 (by positivity)
    _ = m ^ 2 := mul_one _

/-- **A restored conic is good in its frame.** -/
theorem frame_good (q : ℕ) (hq : 3 ≤ q) {P : MvPolynomial (Fin 3) ℝ} (hP : P.totalDegree ≤ q)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.IsSymm) (hQ1 : qmass Q ≤ 1)
    {A δ η' ρ K E : ℝ} (hA : 2 ≤ A) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hdet : δ ≤ |Q.det|)
    (hη' : 0 ≤ η')
    (p : Fin (2 * q + 2) → Fin 3 → ℝ)
    (hp : ∀ j, p j 0 = 1 ∧ qform Q (p j) = 0 ∧ ‖p j‖ ≤ 2 * A ∧ |MvPolynomial.eval (p j) P| ≤ η')
    (hdetp : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → (2 * A)⁻¹ ≤ |det3 (p i) (p j) (p k)|)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hρY2 : ρ * (7 + 6 * (60 * (2 * A) / (δ / (100 * (2 * A))))) ^ 2 ≤ 30 * (2 * A))
    (hρY : ρ * (7 + 6 * (60 * (2 * A) / (δ / (100 * (2 * A))))) ≤ a1Rad q (2 * A) δ)
    (hKY : 60 * (2 * A) / (δ / (100 * (2 * A))) ≤ K)
    (hKnorm : 2 * (2 * A + 7) ^ 2 / (ρ ^ 2 * (δ / 3600)) ≤ K)
    (hKdisc : K⁻¹ ≤ 64 * (ρ ^ 4 * δ) / (36 * ρ ^ 2) ^ 3)
    (hE : a1C q * (2 * A) ^ (26 * q) * δ⁻¹ ^ q * η' ≤ E)
    (g₁ g₂ : ℝ) (k : Fin 7)
    (hkβ : δ / (100 * (2 * A)) ≤ |frameBeta Q (p 0) ((k : ℕ) : ℝ)|)
    (hkπ : δ / 3600 ≤ |qform Q ![0, 1, ((k : ℕ) : ℝ)]|)
    (hg₁ : |g₁ - p 0 1| ≤ ρ) (hg₂ : |g₂ - p 0 2| ≤ ρ)
    (hgR₁ : |g₁| ≤ 2 * A + 2) (hgR₂ : |g₂| ≤ 2 * A + 2) :
    NetGood (framePoly P g₁ g₂ ((k : ℕ) : ℝ) ρ) (fun Q => frameMat Q g₁ g₂ ((k : ℕ) : ℝ) ρ) K E Q ∧
      frameMat Q g₁ g₂ ((k : ℕ) : ℝ) ρ 2 2 ≠ 0 := by
  have hA0 : 0 < A := by linarith
  set kk : ℝ := ((k : ℕ) : ℝ) with hkk
  have hk6 : kk ≤ 6 := by rw [hkk]; exact_mod_cast Nat.lt_succ_iff.mp k.isLt
  have hk0 : 0 ≤ kk := Nat.cast_nonneg _
  -- the pivot
  have hpiv : frameMat Q g₁ g₂ kk ρ 2 2 = ρ ^ 2 * qform Q ![0, 1, kk] := frame_pivot Q g₁ g₂ kk ρ
  have hpivlow : ρ ^ 2 * (δ / 3600) ≤ |frameMat Q g₁ g₂ kk ρ 2 2| := by
    rw [hpiv, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hkπ (by positivity)
  have hpiv0 : frameMat Q g₁ g₂ kk ρ 2 2 ≠ 0 := by
    intro h; rw [h, abs_zero] at hpivlow
    have : 0 < ρ ^ 2 * (δ / 3600) := by positivity
    linarith
  have hpivup : |frameMat Q g₁ g₂ kk ρ 2 2| ≤ 36 * ρ ^ 2 := by
    rw [hpiv, abs_mul, abs_of_nonneg (by positivity)]
    have h1 := abs_qform_le hQ1 ![0, 1, kk]
    have h2 : ‖(![0, 1, kk] : Fin 3 → ℝ)‖ ≤ 6 := by
      apply norm_le_of_abs_le (by norm_num)
      intro i; fin_cases i <;> simp [abs_of_nonneg hk0, hk6]
    have h3 : ‖(![0, 1, kk] : Fin 3 → ℝ)‖ ^ 2 ≤ 36 := by nlinarith [norm_nonneg (![0, 1, kk] : Fin 3 → ℝ)]
    calc ρ ^ 2 * |qform Q ![0, 1, kk]| ≤ ρ ^ 2 * 36 :=
          mul_le_mul_of_nonneg_left (h1.trans h3) (by positivity)
      _ = 36 * ρ ^ 2 := by ring
  have hρk : |ρ * kk| ≤ 6 := by
    rw [abs_mul, abs_of_pos hρ, abs_of_nonneg hk0]
    nlinarith
  have hρa : |ρ| ≤ 1 := by rw [abs_of_pos hρ]; exact hρ1
  have hρk' : |ρ| * |kk| ≤ 6 := by rw [← abs_mul]; exact hρk
  have hmM : ∀ a b, |frameM g₁ g₂ kk ρ a b| ≤ 2 * A + 7 := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [frameM] <;>
      first
      | linarith
      | (rw [abs_neg]; linarith)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hpiv0⟩
  -- coefficient norms
  · have hm : ∀ a b, |frameM g₁ g₂ kk ρ a b| ≤ 2 * A + 7 := hmM
    have hent := frameMat_entry_le hQ1 hm
    have hn := monic_conic_norms (frameMat Q g₁ g₂ kk ρ) (R := (2 * A + 7) ^ 2)
      (r := ρ ^ 2 * (δ / 3600)) (by positivity) (by positivity) hpivlow hent
    exact hn.1.trans hKnorm
  · have hm : ∀ a b, |frameM g₁ g₂ kk ρ a b| ≤ 2 * A + 7 := hmM
    have hent := frameMat_entry_le hQ1 hm
    have hn := monic_conic_norms (frameMat Q g₁ g₂ kk ρ) (R := (2 * A + 7) ^ 2)
      (r := ρ ^ 2 * (δ / 3600)) (by positivity) (by positivity) hpivlow hent
    exact hn.2.trans hKnorm
  -- discriminant floor
  · have hdetF : ρ ^ 4 * δ ≤ |(frameMat Q g₁ g₂ kk ρ).det| := by
      rw [frameMat_det, abs_mul, abs_of_nonneg (by positivity)]
      have h1 : ρ ^ 4 ≤ (ρ ^ 2 * (kk ^ 2 + 1)) ^ 2 := by
        have : ρ ^ 2 ≤ ρ ^ 2 * (kk ^ 2 + 1) := le_mul_of_one_le_right (by positivity) (by nlinarith)
        calc ρ ^ 4 = (ρ ^ 2) ^ 2 := by ring
          _ ≤ _ := pow_le_pow_left₀ (by positivity) this 2
      exact mul_le_mul h1 hdet hδ.le (by positivity)
    have hfl := monic_conic_discriminant_floor (frameMat Q g₁ g₂ kk ρ)
      (frameMat_symm hQ g₁ g₂ kk ρ) hpiv0 (R := 36 * ρ ^ 2) (delta := ρ ^ 4 * δ)
      (by positivity) (by positivity) hdetF hpivup
    exact hKdisc.trans hfl
  -- the branch
  · intro x hx
    set Y := 60 * (2 * A) / (δ / (100 * (2 * A))) with hY
    have hβ₀ : 0 < δ / (100 * (2 * A)) := by positivity
    have hp0 := hp 0
    obtain ⟨y, hyY, hyz, hyd⟩ := exists_local_root hQ hQ1 (A₁ := 2 * A) (by linarith) (p 0)
      hp0.1 hp0.2.1 hp0.2.2.1 g₁ g₂ ρ k hρ hg₁ hg₂ hβ₀ hkβ hρY2 x hx
    refine ⟨y, hyY.trans hKY, ?_, ?_⟩
    · have e := frame_monic_equation hQ g₁ g₂ kk ρ hpiv0 x y
      rw [e, hyz, zero_div]
    · rw [eval_framePoly]
      -- interpolation along the conic
      have hq1 : 1 ≤ q := by omega
      set nodes : Fin (2 * q + 1) → Fin 3 → ℝ := fun j => p (Fin.castSucc j) with hnodes
      set b₀ := p (Fin.last (2 * q + 1)) with hb₀
      have hnode0 : nodes ⟨0, by omega⟩ = p 0 := by
        simp only [hnodes]
        rfl
      have hA1 := conic_interpolation q hq1 hP hQ hQ1 (A₁ := 2 * A) (δ := δ) (η' := η')
        (by linarith) hδ hδ1 hdet hη' b₀ (hp _).1 (hp _).2.1 (hp _).2.2.1 nodes
        (fun j => hp _)
        (fun j l hjl => hdetp _ _ _ (Fin.castSucc_lt_last j).ne' (Fin.castSucc_lt_last l).ne'
          (fun h => hjl (Fin.castSucc_injective _ h)))
        (frameDir g₁ g₂ kk ρ x y) (by simp [frameDir]) hyz
        (by rw [hnode0]; exact hyd.trans hρY)
      exact hA1.trans hE

/-! ## The cover -/

theorem frame_pivot_le {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ1 : qmass Q ≤ 1) (g₁ g₂ k ρ : ℝ)
    (hk0 : 0 ≤ k) (hk6 : k ≤ 6) : |frameMat Q g₁ g₂ k ρ 2 2| ≤ 36 * ρ ^ 2 := by
  rw [frame_pivot, abs_mul, abs_of_nonneg (by positivity)]
  have h1 := abs_qform_le hQ1 ![0, 1, k]
  have h2 : ‖(![0, 1, k] : Fin 3 → ℝ)‖ ≤ 6 := by
    apply norm_le_of_abs_le (by norm_num)
    intro a; fin_cases a <;> simp [abs_of_nonneg hk0, hk6]
  have h3 : ‖(![0, 1, k] : Fin 3 → ℝ)‖ ^ 2 ≤ 6 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  calc ρ ^ 2 * |qform Q ![0, 1, k]| ≤ ρ ^ 2 * 6 ^ 2 :=
        mul_le_mul_of_nonneg_left (h1.trans h3) (by positivity)
    _ = 36 * ρ ^ 2 := by ring


theorem abs_frameX_le (g₁ g₂ k ρ : ℝ) (hρ : 0 < ρ) (hk0 : 0 ≤ k) (hk6 : k ≤ 6) (w : Fin 3 → ℝ)
    {M : ℝ} (h1 : |w 1 - g₁| ≤ M) (h2 : |w 2 - g₂| ≤ M) : |frameX g₁ g₂ k ρ w| ≤ 7 * M / ρ := by
  have hM : 0 ≤ M := (abs_nonneg _).trans h1
  unfold frameX
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < k ^ 2 + 1)]
  rw [div_le_iff₀ (by positivity)]
  have := abs_add_le (-k * ((w 1 - g₁) / ρ)) ((w 2 - g₂) / ρ)
  rw [abs_mul, abs_neg, abs_of_nonneg hk0, abs_div, abs_div, abs_of_pos hρ] at this
  have e1 : k * (|w 1 - g₁| / ρ) ≤ 6 * (M / ρ) :=
    mul_le_mul hk6 (div_le_div_of_nonneg_right h1 hρ.le) (by positivity) (by norm_num)
  have e2 : |w 2 - g₂| / ρ ≤ M / ρ := div_le_div_of_nonneg_right h2 hρ.le
  have e3 : 7 * M / ρ ≤ 7 * M / ρ * (k ^ 2 + 1) := le_mul_of_one_le_right (by positivity) (by nlinarith)
  have e4 : 6 * (M / ρ) + M / ρ = 7 * M / ρ := by ring
  linarith

theorem abs_frameY_le (g₁ g₂ k ρ : ℝ) (hρ : 0 < ρ) (hk0 : 0 ≤ k) (hk6 : k ≤ 6) (w : Fin 3 → ℝ)
    {M : ℝ} (h1 : |w 1 - g₁| ≤ M) (h2 : |w 2 - g₂| ≤ M) : |frameY g₁ g₂ k ρ w| ≤ 7 * M / ρ := by
  have hM : 0 ≤ M := (abs_nonneg _).trans h1
  unfold frameY
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < k ^ 2 + 1)]
  rw [div_le_iff₀ (by positivity)]
  have := abs_add_le ((w 1 - g₁) / ρ) (k * ((w 2 - g₂) / ρ))
  rw [abs_mul, abs_of_nonneg hk0, abs_div, abs_div, abs_of_pos hρ] at this
  have e1 : k * (|w 2 - g₂| / ρ) ≤ 6 * (M / ρ) :=
    mul_le_mul hk6 (div_le_div_of_nonneg_right h2 hρ.le) (by positivity) (by norm_num)
  have e2 : |w 1 - g₁| / ρ ≤ M / ρ := div_le_div_of_nonneg_right h1 hρ.le
  have e3 : 7 * M / ρ ≤ 7 * M / ρ * (k ^ 2 + 1) := le_mul_of_one_le_right (by positivity) (by nlinarith)
  have e4 : 6 * (M / ρ) + M / ρ = 7 * M / ρ := by ring
  linarith

/-- The extra data of a representative: its normalization, its frame pivot, a lower bound for
its determinant and seven spread exact zeros. -/
def RepData (A : ℝ) (Fr : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  Q.IsSymm ∧ Fr Q 2 2 ≠ 0 ∧ qmass Q = 1 ∧ (A ^ 760)⁻¹ ≤ |Q.det| ∧
    ∃ z : Fin 7 → EuclideanSpace ℝ (Fin 3),
    (∀ i, z i 0 = 1 ∧ ‖z i‖ ≤ 2 * A ∧ qform Q (z i) = 0) ∧
    ∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
      (2 * A)⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![z i, z j, z k] r) t)|

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
/-- **The cover, with explicit parameters.** -/
theorem cover_core (q : ℕ) (hq : 3 ≤ q) (Cn : ℝ)
    (hnet : ∀ (P2 : MvPolynomial (Fin 2) ℝ)
      (Fr : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
      (Extra : Matrix (Fin 3) (Fin 3) ℝ → Prop) (K E : ℝ),
      P2.totalDegree ≤ q → 2 ≤ K → 0 ≤ E →
      (∃ x y : ℝ, |x| ≤ 1 ∧ |y| ≤ 1 ∧ Cn * K ^ (386 * q) * E < |MvPolynomial.eval ![x, y] P2|) →
      ∃ S : Finset (Matrix (Fin 3) (Fin 3) ℝ), S.card ≤ q ∧
        (∀ Q ∈ S, NetGood P2 Fr K E Q ∧ Extra Q) ∧
        ∀ Q, NetGood P2 Fr K E Q → Extra Q → ∃ Q' ∈ S, mdist Fr Q Q' < 2 * K⁻¹)
    (P : MvPolynomial (Fin 3) ℝ) (A s η ρ K E : ℝ) (N : ℕ)
    (hP : P.totalDegree ≤ q) (hPc : ∀ m, |P.coeff m| ≤ A) (hA : 2 ≤ A) (hη : 0 ≤ η)
    (hnorm : ∃ ω : Fin 3 → ℝ, ω 0 = 1 ∧ |ω 1| ≤ 1 ∧ |ω 2| ≤ 1 ∧ 1 ≤ |MvPolynomial.eval ω P|)
    (hηs : η * A ^ 10000 * 144 ≤ 1)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hρY2 : ρ * (7 + 6 * (60 * (2 * A) / ((A ^ 760)⁻¹ / (100 * (2 * A))))) ^ 2 ≤ 30 * (2 * A))
    (hρY : ρ * (7 + 6 * (60 * (2 * A) / ((A ^ 760)⁻¹ / (100 * (2 * A))))) ≤
      a1Rad q (2 * A) (A ^ 760)⁻¹)
    (hN1 : (4 * A + 2) / ρ < N) (hN2 : ((N : ℝ) - 1) * ρ ≤ 4 * A + 3)
    (hK2 : 2 ≤ K)
    (hKY : 60 * (2 * A) / ((A ^ 760)⁻¹ / (100 * (2 * A))) ≤ K)
    (hKnorm : 2 * (2 * A + 7) ^ 2 / (ρ ^ 2 * ((A ^ 760)⁻¹ / 3600)) ≤ K)
    (hKdisc : K⁻¹ ≤ 64 * (ρ ^ 4 * (A ^ 760)⁻¹) / (36 * ρ ^ 2) ^ 3)
    (hKs : 36 * ρ ^ 2 * (2 * K⁻¹ * (1 + 7 * (4 * A + 2) / ρ + 7 * (4 * A + 2) / ρ) ^ 2) ≤ s)
    (hE : a1C q * (2 * A) ^ (26 * q) * ((A ^ 760)⁻¹)⁻¹ ^ q *
      (η + lipC q A * (A ^ 771 * η)) ≤ E)
    (hlarge : Cn * K ^ (386 * q) * E ≤
      (((8 * ((q : ℝ) + 1) * (2 * A + 3) / (ρ / 7)) ^ q) ^ 2)⁻¹ / 2) :
    ∃ T : Finset (Matrix (Fin 3) (Fin 3) ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 3))),
      T.card ≤ 7 * N * N * q ∧
      (∀ x ∈ T, x.1.IsSymm ∧ qmass x.1 = 1 ∧ (A ^ 760)⁻¹ ≤ |x.1.det| ∧
        (∀ i, x.2 i 0 = 1 ∧ ‖x.2 i‖ ≤ 2 * A ∧ qform x.1 (x.2 i) = 0) ∧
        ∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
          (2 * A)⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![x.2 i, x.2 j, x.2 k] r) t)|) ∧
      ∀ (Q : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin (2 * q + 2) → EuclideanSpace ℝ (Fin 3)),
        Q.IsSymm → qmass Q = 1 →
        (∀ j, d j 0 = 1 ∧ ‖d j‖ ≤ A) →
        (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
          A⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![d i, d j, d k] r) t)|) →
        (∀ j, |qform Q (d j)| ≤ η) → (∀ j, |MvPolynomial.eval (d j) P| ≤ η) →
        ∃ x ∈ T, ∀ i, |qform Q (x.2 i)| ≤ s := by
  classical
  have hA0 : 0 < A := by linarith
  set δ : ℝ := (A ^ 760)⁻¹ with hδdef
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδdef]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  set Rg : ℝ := 2 * A + 1 with hRg
  set gp : Fin N → ℝ := fun i => -Rg + (i : ℝ) * ρ with hgp
  have hgpR (i : Fin N) : |gp i| ≤ 2 * A + 2 := by
    have hi : (i : ℝ) ≤ (N : ℝ) - 1 := by
      have := i.isLt
      have : (i : ℕ) + 1 ≤ N := this
      have : ((i : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast this
      linarith
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    have h1 : (i : ℝ) * ρ ≤ 4 * A + 3 := (mul_le_mul_of_nonneg_right hi hρ.le).trans hN2
    have h2 : 0 ≤ (i : ℝ) * ρ := mul_nonneg hi0 hρ.le
    simp only [hgp]
    rw [abs_le]
    constructor <;> linarith
  -- one net per frame
  let Fr : Fin 7 × Fin N × Fin N → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun f Q => frameMat Q (gp f.2.1) (gp f.2.2) ((f.1 : ℕ) : ℝ) ρ
  let P2 : Fin 7 × Fin N × Fin N → MvPolynomial (Fin 2) ℝ :=
    fun f => framePoly P (gp f.2.1) (gp f.2.2) ((f.1 : ℕ) : ℝ) ρ
  have hE0 : 0 ≤ E := by
    refine le_trans ?_ hE
    have : 0 ≤ lipC q A := lipC_nonneg q hA0.le
    unfold a1C
    positivity
  have hframe (f : Fin 7 × Fin N × Fin N) : ∃ S : Finset (Matrix (Fin 3) (Fin 3) ℝ), S.card ≤ q ∧
      (∀ Q ∈ S, NetGood (P2 f) (Fr f) K E Q ∧ RepData A (Fr f) Q) ∧
      ∀ Q, NetGood (P2 f) (Fr f) K E Q → RepData A (Fr f) Q →
        ∃ Q' ∈ S, mdist (Fr f) Q Q' < 2 * K⁻¹ := by
    apply hnet (P2 f) (Fr f) (RepData A (Fr f)) K E
      ((totalDegree_framePoly P _ _ _ _).trans hP) hK2 hE0
    obtain ⟨x, y, hx, hy, hxy⟩ := frame_large_point q P hP hnorm (R := 2 * A + 3)
      (g₁ := gp f.2.1) (g₂ := gp f.2.2) f.1 hρ (by linarith)
      (by have := hgpR f.2.1; linarith) (by have := hgpR f.2.2; linarith) (by linarith)
    exact ⟨x, y, hx, hy, lt_of_le_of_lt hlarge hxy⟩
  choose S hScard hSgood hScover using hframe
  -- the representatives' zeros
  let zeros : (Fin 7 × Fin N × Fin N) → Matrix (Fin 3) (Fin 3) ℝ → (Fin 7 → EuclideanSpace ℝ (Fin 3)) :=
    fun f Q => if h : RepData A (Fr f) Q then Classical.choose h.2.2.2.2 else fun _ => 0
  have hzeros (f : Fin 7 × Fin N × Fin N) (Q : Matrix (Fin 3) (Fin 3) ℝ) (h : RepData A (Fr f) Q) :
      (∀ i, zeros f Q i 0 = 1 ∧ ‖zeros f Q i‖ ≤ 2 * A ∧ qform Q (zeros f Q i) = 0) ∧
        ∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k → (2 * A)⁻¹ ≤
          |Matrix.det (Matrix.of fun r t : Fin 3 => (![zeros f Q i, zeros f Q j, zeros f Q k] r) t)| := by
    simp only [zeros, dif_pos h]
    exact Classical.choose_spec h.2.2.2.2
  let T : Finset (Matrix (Fin 3) (Fin 3) ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 3))) :=
    (Finset.univ : Finset (Fin 7 × Fin N × Fin N)).biUnion fun f =>
      (S f).image fun Q => (Q, zeros f Q)
  refine ⟨T, ?_, ?_, ?_⟩
  · -- the number of classes
    calc T.card ≤ ∑ f : Fin 7 × Fin N × Fin N, ((S f).image fun Q => (Q, zeros f Q)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _f : Fin 7 × Fin N × Fin N, q := by
          apply Finset.sum_le_sum
          intro f _
          exact Finset.card_image_le.trans (hScard f)
      _ = 7 * N * N * q := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
          ring
  · intro x hx
    obtain ⟨f, _, hxf⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.mp hxf
    have hr := (hSgood f Q' hQ').2
    have h := hzeros f Q' hr
    exact ⟨hr.1, hr.2.2.1, hr.2.2.2.1, h.1, h.2⟩
  · intro Q d hQ hQm hd hdet hqd hPd
    have hQ1 : qmass Q ≤ 1 := hQm.le
    obtain ⟨hdetQ, p, hp, hpdet⟩ := restore_witnesses q hq hP hA hPc hη hηs hQ hQm d hd hdet hqd hPd
    set η' := η + lipC q A * (A ^ 771 * η) with hη'
    have hη'0 : 0 ≤ η' := by
      have := lipC_nonneg q hA0.le
      positivity
    -- functions
    set pf : Fin (2 * q + 2) → Fin 3 → ℝ := fun j => ⇑(p j) with hpf
    have hpf_props (j : Fin (2 * q + 2)) : pf j 0 = 1 ∧ qform Q (pf j) = 0 ∧ ‖pf j‖ ≤ 2 * A ∧
        |MvPolynomial.eval (pf j) P| ≤ η' :=
      ⟨(hp j).1, (hp j).2.1, (supNorm_le_euclid _).trans (hp j).2.2.2.1, (hp j).2.2.2.2⟩
    -- the frame
    have hdetδ : δ ≤ |Q.det| := by rw [hδdef]; exact hdetQ
    obtain ⟨k, hkβ, hkπ⟩ := exists_frame_direction (δ := δ) (A₁ := 2 * A)
      hQ hQ1 hδ0 hdetδ (by linarith only [hA])
      (pf 0) (hpf_props 0).1 (hpf_props 0).2.1 (hpf_props 0).2.2.1
    have hcoord (a : Fin 3) : |pf 0 a| ≤ 2 * A :=
      (abs_apply_le_norm _ a).trans (hpf_props 0).2.2.1
    have hidx (t : ℝ) (ht : |t| ≤ 2 * A) : ∃ i : Fin N, |gp i - t| ≤ ρ := by
      set u := (t + Rg) / ρ with hu
      have hu0 : 0 ≤ u := by
        rw [hu]; apply div_nonneg _ hρ.le
        have := neg_abs_le t; linarith
      have hfl : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0
      have hfl' : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
      have hlt : ⌊u⌋₊ < N := by
        have hu' : u ≤ (4 * A + 2) / ρ := by
          rw [hu]; apply div_le_div_of_nonneg_right _ hρ.le
          have := le_abs_self t; linarith
        have : (⌊u⌋₊ : ℝ) < N := lt_of_le_of_lt (hfl.trans hu') hN1
        exact_mod_cast this
      refine ⟨⟨⌊u⌋₊, hlt⟩, ?_⟩
      simp only [hgp]
      have e : u * ρ = t + Rg := by rw [hu]; field_simp
      rw [abs_le]
      constructor
      · have : (⌊u⌋₊ : ℝ) * ρ ≥ (u - 1) * ρ := by
          apply mul_le_mul_of_nonneg_right _ hρ.le; linarith
        rw [sub_mul, one_mul, e] at this
        linarith only [this]
      · have : (⌊u⌋₊ : ℝ) * ρ ≤ u * ρ := mul_le_mul_of_nonneg_right hfl hρ.le
        linarith
    obtain ⟨i₁, hi₁⟩ := hidx (pf 0 1) (hcoord 1)
    obtain ⟨i₂, hi₂⟩ := hidx (pf 0 2) (hcoord 2)
    set f : Fin 7 × Fin N × Fin N := (k, i₁, i₂) with hf
    have hgood := frame_good q hq hP hQ hQ1 (A := A) (δ := δ) (η' := η') (ρ := ρ) (K := K) (E := E)
      hA hδ0 hδ1 hdetQ hη'0 pf hpf_props
      (fun i j l hij hil hjl => hpdet i j l hij hil hjl) hρ hρ1 hρY2 hρY hKY hKnorm hKdisc hE
      (gp i₁) (gp i₂) k hkβ hkπ hi₁ hi₂ (hgpR i₁) (hgpR i₂)
    have hrep : RepData A (Fr f) Q := by
      refine ⟨hQ, hgood.2, hQm, hdetQ, fun i => p ⟨i, by omega⟩,
        fun i => ⟨(hp _).1, (hp _).2.2.2.1, (hp _).2.1⟩, ?_⟩
      intro i j l hij hil hjl
      have h := hpdet ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨l, by omega⟩
        (by simp [Fin.ext_iff] at hij ⊢; omega) (by simp [Fin.ext_iff] at hil ⊢; omega)
        (by simp [Fin.ext_iff] at hjl ⊢; omega)
      unfold det3 at h
      rw [← rows_eq_of]
      exact h
    obtain ⟨Q', hQ'S, hQQ'⟩ := hScover f Q hgood.1 hrep
    obtain ⟨hQ'good, hQ'rep⟩ := hSgood f Q' hQ'S
    refine ⟨(Q', zeros f Q'), Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨Q', hQ'S, rfl⟩⟩, ?_⟩
    intro i
    show |qform Q (zeros f Q' i)| ≤ s
    obtain ⟨hz0, hzn, hzq⟩ := (hzeros f Q' hQ'rep).1 i
    have hb : (monicConicB (Fr f Q) - monicConicB (Fr f Q')).supNorm ≤ 2 * K⁻¹ :=
      (le_max_left _ _).trans hQQ'.le
    have hc : (monicConicC (Fr f Q) - monicConicC (Fr f Q')).supNorm ≤ 2 * K⁻¹ :=
      (le_max_right _ _).trans hQQ'.le
    have htr := qform_le_of_monic_close hQ hQ'rep.1 (gp i₁) (gp i₂) ((k : ℕ) : ℝ) ρ hρ.ne'
      hgood.2 hQ'rep.2.1 hb hc (⇑(zeros f Q' i)) hz0 hzq
    have hk0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
    have hk6 : ((k : ℕ) : ℝ) ≤ 6 := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
    have hwc (a : Fin 3) : |(zeros f Q' i) a| ≤ 2 * A := by
      have := PiLp.norm_apply_le (zeros f Q' i) a
      rw [Real.norm_eq_abs] at this
      exact this.trans hzn
    have hw1 : |(zeros f Q' i) 1 - gp i₁| ≤ 4 * A + 2 := by
      have := abs_sub ((zeros f Q' i) 1) (gp i₁)
      linarith [hwc 1, hgpR i₁]
    have hw2 : |(zeros f Q' i) 2 - gp i₂| ≤ 4 * A + 2 := by
      have := abs_sub ((zeros f Q' i) 2) (gp i₂)
      linarith [hwc 2, hgpR i₂]
    have hx := abs_frameX_le (gp i₁) (gp i₂) ((k : ℕ) : ℝ) ρ hρ hk0 hk6 (⇑(zeros f Q' i)) hw1 hw2
    have hy := abs_frameY_le (gp i₁) (gp i₂) ((k : ℕ) : ℝ) ρ hρ hk0 hk6 (⇑(zeros f Q' i)) hw1 hw2
    have hpivup : |Fr f Q 2 2| ≤ 36 * ρ ^ 2 := frame_pivot_le hQ1 _ _ _ ρ hk0 hk6
    have hK0 : 0 < K := by linarith
    have hsum : (1 + |frameX (gp i₁) (gp i₂) ((k : ℕ) : ℝ) ρ (⇑(zeros f Q' i))| +
        |frameY (gp i₁) (gp i₂) ((k : ℕ) : ℝ) ρ (⇑(zeros f Q' i))|) ^ 2 ≤
        (1 + 7 * (4 * A + 2) / ρ + 7 * (4 * A + 2) / ρ) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    calc |qform Q (zeros f Q' i)| ≤ |Fr f Q 2 2| * (2 * K⁻¹ *
          (1 + |frameX (gp i₁) (gp i₂) ((k : ℕ) : ℝ) ρ (⇑(zeros f Q' i))| +
            |frameY (gp i₁) (gp i₂) ((k : ℕ) : ℝ) ρ (⇑(zeros f Q' i))|) ^ 2) := htr
      _ ≤ 36 * ρ ^ 2 * (2 * K⁻¹ * (1 + 7 * (4 * A + 2) / ρ + 7 * (4 * A + 2) / ρ) ^ 2) := by
          apply mul_le_mul hpivup _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ s := hKs

/-! ## The fixed-conic class cover -/

set_option maxRecDepth 16384 in
/-- The numeric core of the final budget: a product of explicit powers. -/
theorem large_budget (q : ℕ) (hq : 1 ≤ q) {Cn cK cE cL Cρ A s X η ρ K E : ℝ}
    (hCn : 0 < Cn) (hcK : 0 ≤ cK) (hcL : cL = 56 * ((q : ℝ) + 1) * 4 * Cρ) (hCρ : 0 < Cρ)
    (hcE : cE = a1C q * 2 ^ (26 * q) * (4 * (((q + 1 : ℕ) : ℝ) ^ 3 * 2 ^ q * q)))
    (hA : 2 ≤ A) (hs : 0 < s) (hXA : A ≤ X) (hsX : 1 / s ≤ X) (hη : 0 ≤ η)
    (hρ : ρ = 1 / (Cρ * A ^ 1529)) (hK : K = cK * A ^ 3820 / s)
    (hE : E = a1C q * (2 * A) ^ (26 * q) * ((A ^ 760)⁻¹)⁻¹ ^ q *
      (η + lipC q A * (A ^ 771 * η))) :
    Cn * K ^ (386 * q) * E * (2 * (((8 * ((q : ℝ) + 1) * (2 * A + 3) / (ρ / 7)) ^ q) ^ 2)) ≤
      (2 * Cn * cK ^ (386 * q) * cE * cL ^ (2 * q)) *
        X ^ (3821 * (386 * q) + (26 * q + 760 * q + (q + 772)) + 1530 * (2 * q)) * η := by
  have hA0 : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hX0 : 0 < X := lt_of_lt_of_le hA0 hXA
  have hX1 : 1 ≤ X := hA1.trans hXA
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  -- K
  have hKle : K ≤ cK * X ^ 3821 := by
    rw [hK, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hcK
    rw [show X ^ 3821 = X ^ 3820 * X by ring, div_eq_mul_one_div]
    exact mul_le_mul (pow_le_pow_left₀ hA0.le hXA 3820) hsX (div_nonneg zero_le_one hs.le)
      (pow_nonneg hX0.le _)
  have hK0 : 0 ≤ K := by rw [hK]; exact div_nonneg (mul_nonneg hcK (pow_nonneg hA0.le _)) hs.le
  have hKpow : K ^ (386 * q) ≤ cK ^ (386 * q) * X ^ (3821 * (386 * q)) := by
    calc K ^ (386 * q) ≤ (cK * X ^ 3821) ^ (386 * q) := pow_le_pow_left₀ hK0 hKle _
      _ = cK ^ (386 * q) * X ^ (3821 * (386 * q)) := by rw [mul_pow, ← pow_mul]
  -- E
  have hlip : 1 + lipC q A * A ^ 771 ≤ 4 * (((q + 1 : ℕ) : ℝ) ^ 3 * 2 ^ q * q) * X ^ (q + 772) := by
    have e : lipC q A * A ^ 771 = 3 * (((q + 1 : ℕ) : ℝ) ^ 3 * 2 ^ q * q) * A ^ (q + 772) := by
      unfold lipC; rw [mul_pow, pow_add]; ring
    have h1 : 1 ≤ ((q + 1 : ℕ) : ℝ) ^ 3 * 2 ^ q * q * A ^ (q + 772) := by
      have a1 : 1 ≤ ((q + 1 : ℕ) : ℝ) ^ 3 := one_le_pow₀ (by push_cast; linarith)
      have a2 : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
      have a3 : 1 ≤ A ^ (q + 772) := one_le_pow₀ hA1
      have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le a1 a2) hq1) a3
      linarith
    have h2 : A ^ (q + 772) ≤ X ^ (q + 772) := pow_le_pow_left₀ hA0.le hXA _
    rw [e]
    have hc0 : 0 ≤ ((q + 1 : ℕ) : ℝ) ^ 3 * 2 ^ q * q := by positivity
    rw [mul_assoc (3 : ℝ), mul_assoc (4 : ℝ)]
    linarith only [h1, mul_le_mul_of_nonneg_left h2 hc0]
  have hE0 : 0 ≤ E := by
    rw [hE]; have := lipC_nonneg q hA0.le; unfold a1C; positivity
  have ha1C : 0 ≤ a1C q := by unfold a1C; positivity
  have hcE0 : 0 ≤ cE := by rw [hcE]; positivity
  have hlip0 : 0 ≤ (1 + lipC q A * A ^ 771) * η := by
    have := lipC_nonneg q hA0.le; positivity
  have hEle : E ≤ cE * X ^ (26 * q + 760 * q + (q + 772)) * η := by
    rw [hE, hcE, inv_inv]
    have h1 : (2 * A) ^ (26 * q) ≤ 2 ^ (26 * q) * X ^ (26 * q) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA0.le hXA _) (by positivity)
    have h2 : (A ^ 760) ^ q ≤ X ^ (760 * q) := by
      rw [← pow_mul]; exact pow_le_pow_left₀ hA0.le hXA _
    have h3 : η + lipC q A * (A ^ 771 * η) = (1 + lipC q A * A ^ 771) * η := by ring
    rw [h3]
    calc a1C q * (2 * A) ^ (26 * q) * (A ^ 760) ^ q * ((1 + lipC q A * A ^ 771) * η)
        ≤ a1C q * (2 ^ (26 * q) * X ^ (26 * q)) * X ^ (760 * q) *
            ((4 * (((q + 1 : ℕ) : ℝ) ^ 3 * 2 ^ q * q) * X ^ (q + 772)) * η) := by
          gcongr
      _ = a1C q * 2 ^ (26 * q) * (4 * (((q + 1 : ℕ) : ℝ) ^ 3 * 2 ^ q * q)) *
            X ^ (26 * q + 760 * q + (q + 772)) * η := by
          rw [pow_add, pow_add]; ring
  -- the large-point factor
  have hLle : ((8 * ((q : ℝ) + 1) * (2 * A + 3) / (ρ / 7)) ^ q) ^ 2 ≤
      cL ^ (2 * q) * X ^ (1530 * (2 * q)) := by
    have hbase : 8 * ((q : ℝ) + 1) * (2 * A + 3) / (ρ / 7) ≤ cL * X ^ 1530 := by
      rw [hρ, hcL]
      have e : 8 * ((q : ℝ) + 1) * (2 * A + 3) / (1 / (Cρ * A ^ 1529) / 7) =
          56 * ((q : ℝ) + 1) * Cρ * ((2 * A + 3) * A ^ 1529) := by
        field_simp; ring
      rw [e]
      have h1 : (2 * A + 3) * A ^ 1529 ≤ 4 * X ^ 1530 := by
        have : 2 * A + 3 ≤ 4 * A := by linarith
        calc (2 * A + 3) * A ^ 1529 ≤ 4 * A * A ^ 1529 :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ = 4 * A ^ 1530 := by ring
          _ ≤ 4 * X ^ 1530 := by gcongr
      calc 56 * ((q : ℝ) + 1) * Cρ * ((2 * A + 3) * A ^ 1529)
          ≤ 56 * ((q : ℝ) + 1) * Cρ * (4 * X ^ 1530) := by gcongr
        _ = 56 * ((q : ℝ) + 1) * 4 * Cρ * X ^ 1530 := by ring
    have hb0 : 0 ≤ 8 * ((q : ℝ) + 1) * (2 * A + 3) / (ρ / 7) := by
      rw [hρ]; positivity
    calc ((8 * ((q : ℝ) + 1) * (2 * A + 3) / (ρ / 7)) ^ q) ^ 2
        = (8 * ((q : ℝ) + 1) * (2 * A + 3) / (ρ / 7)) ^ (2 * q) := by rw [← pow_mul, Nat.mul_comm q 2]
      _ ≤ (cL * X ^ 1530) ^ (2 * q) := pow_le_pow_left₀ hb0 hbase _
      _ = cL ^ (2 * q) * X ^ (1530 * (2 * q)) := by rw [mul_pow, ← pow_mul]
  have hL0 : 0 ≤ ((8 * ((q : ℝ) + 1) * (2 * A + 3) / (ρ / 7)) ^ q) ^ 2 := by positivity
  calc Cn * K ^ (386 * q) * E * (2 * (((8 * ((q : ℝ) + 1) * (2 * A + 3) / (ρ / 7)) ^ q) ^ 2))
      ≤ Cn * (cK ^ (386 * q) * X ^ (3821 * (386 * q))) * (cE * X ^ (26 * q + 760 * q + (q + 772)) * η) *
          (2 * (cL ^ (2 * q) * X ^ (1530 * (2 * q)))) := by
        gcongr
    _ = (2 * Cn * cK ^ (386 * q) * cE * cL ^ (2 * q)) *
        X ^ (3821 * (386 * q) + (26 * q + 760 * q + (q + 772)) + 1530 * (2 * q)) * η := by
        rw [pow_add, pow_add]; ring

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
/-- **The fixed-conic class cover, with representative conics.** Let `P` be a polynomial curve
of degree at most `q` with coefficients at most `A`, which is at least `1` somewhere on the unit
square of directions. All normalized conics through `2q+2` spread directions that are `η`-zeros
of the conic and of `P` fall into at most `C A^C` classes. The class count does not depend on
`s`. Each class is a normalized, nondegenerate representative conic `Q₀` with seven spread
exact zeros, at which every conic of the class is `s`-small. -/
theorem exists_conic_cover_with_matrix (q : ℕ) (hq : 3 ≤ q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (P : MvPolynomial (Fin 3) ℝ) (A s η : ℝ),
      P.totalDegree ≤ q → (∀ m, |P.coeff m| ≤ A) → 2 ≤ A → 0 < s → s ≤ 1 → 0 ≤ η →
      (∃ ω : Fin 3 → ℝ, ω 0 = 1 ∧ |ω 1| ≤ 1 ∧ |ω 2| ≤ 1 ∧ 1 ≤ |MvPolynomial.eval ω P|) →
      C * (A / s) ^ C * η ≤ 1 →
      ∃ T : Finset (Matrix (Fin 3) (Fin 3) ℝ × (Fin 7 → EuclideanSpace ℝ (Fin 3))),
        (T.card : ℝ) ≤ C * A ^ C ∧
        (∀ x ∈ T, x.1.IsSymm ∧ qmass x.1 = 1 ∧ (A ^ 760)⁻¹ ≤ |x.1.det| ∧
          (∀ i, x.2 i 0 = 1 ∧ ‖x.2 i‖ ≤ 2 * A ∧ qform x.1 (x.2 i) = 0) ∧
          ∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
            (2 * A)⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![x.2 i, x.2 j, x.2 k] r) t)|) ∧
        ∀ (Q : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin (2 * q + 2) → EuclideanSpace ℝ (Fin 3)),
          Q.IsSymm → qmass Q = 1 →
          (∀ j, d j 0 = 1 ∧ ‖d j‖ ≤ A) →
          (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
            A⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![d i, d j, d k] r) t)|) →
          (∀ j, |qform Q (d j)| ≤ η) → (∀ j, |MvPolynomial.eval (d j) P| ≤ η) →
          ∃ x ∈ T, ∀ i, |qform Q (x.2 i)| ≤ s := by
  obtain ⟨Cn, hCn, hnet⟩ := exists_frame_net q
  have hq1 : 1 ≤ q := by omega
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 2 * (q : ℝ) + 2 := ⟨_, rfl⟩
  have hκ1 : 1 ≤ κ := by have : (0:ℝ) ≤ q := Nat.cast_nonneg q; rw [hκ]; linarith
  have hκ0 : 0 < κ := by linarith
  obtain ⟨Cρ, hCρ⟩ : ∃ c : ℝ, c = 8192 * κ ^ 3 * 150000 := ⟨_, rfl⟩
  have hCρ1 : 1 ≤ Cρ := by
    have : 1 ≤ κ ^ 3 := one_le_pow₀ hκ1
    rw [hCρ]; linarith
  have hCρ0 : 0 < Cρ := by linarith
  obtain ⟨cK, hcK⟩ : ∃ c : ℝ, c = 362952 * Cρ ^ 2 := ⟨_, rfl⟩
  have hcK1 : 362952 ≤ cK := by
    have : 1 ≤ Cρ ^ 2 := one_le_pow₀ hCρ1
    rw [hcK]; linarith
  have hcK0 : 0 ≤ cK := by linarith
  obtain ⟨cL, hcL⟩ : ∃ c : ℝ, c = 56 * ((q : ℝ) + 1) * 4 * Cρ := ⟨_, rfl⟩
  obtain ⟨cE, hcE⟩ : ∃ c : ℝ, c = a1C q * 2 ^ (26 * q) * (4 * (((q + 1 : ℕ) : ℝ) ^ 3 * 2 ^ q * q)) :=
    ⟨_, rfl⟩
  obtain ⟨ctot, hctot⟩ : ∃ c : ℝ, c = 2 * Cn * cK ^ (386 * q) * cE * cL ^ (2 * q) := ⟨_, rfl⟩
  obtain ⟨eX, heX⟩ : ∃ e : ℕ, e = 3821 * (386 * q) + (26 * q + 760 * q + (q + 772)) + 1530 * (2 * q) :=
    ⟨_, rfl⟩
  obtain ⟨Nbig, hNbig⟩ : ∃ n : ℕ, n = ⌈ctot⌉₊ + ⌈448 * (q : ℝ) * Cρ ^ 2⌉₊ + eX + 13204 := ⟨_, rfl⟩
  have hNbig1 : (13204 : ℝ) ≤ Nbig := by
    have : 13204 ≤ Nbig := by omega
    exact_mod_cast this
  have hNctot : ctot ≤ Nbig := by
    have h1 := Nat.le_ceil ctot
    have : ⌈ctot⌉₊ ≤ Nbig := by omega
    have : ((⌈ctot⌉₊ : ℕ) : ℝ) ≤ Nbig := by exact_mod_cast this
    linarith
  have hNcard : 448 * (q : ℝ) * Cρ ^ 2 ≤ Nbig := by
    have h1 := Nat.le_ceil (448 * (q : ℝ) * Cρ ^ 2)
    have : ⌈448 * (q : ℝ) * Cρ ^ 2⌉₊ ≤ Nbig := by omega
    have : ((⌈448 * (q : ℝ) * Cρ ^ 2⌉₊ : ℕ) : ℝ) ≤ Nbig := by exact_mod_cast this
    linarith
  refine ⟨(Nbig : ℝ), by linarith, ?_⟩
  intro P A s η hP hPc hA hs hs1 hη hnorm hsmall
  have hA0 : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  obtain ⟨X, hX⟩ : ∃ x : ℝ, x = A / s := ⟨_, rfl⟩
  have hXA : A ≤ X := by
    rw [hX, le_div_iff₀ hs]
    exact mul_le_of_le_one_right hA0.le hs1
  have hX1 : 1 ≤ X := hA1.trans hXA
  have hsX : 1 / s ≤ X := by
    rw [hX, div_le_div_iff_of_pos_right hs]; linarith
  have hsmall' : (Nbig : ℝ) * X ^ Nbig * η ≤ 1 := by
    rw [← hX, Real.rpow_natCast] at hsmall; exact hsmall
  -- parameters
  obtain ⟨ρ, hρ⟩ : ∃ r : ℝ, r = 1 / (Cρ * A ^ 1529) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, div_le_one (by positivity)]
    have : 1 ≤ A ^ 1529 := one_le_pow₀ hA1
    have := one_le_mul_of_one_le_of_one_le hCρ1 this
    linarith
  have hρinv : 1 / ρ = Cρ * A ^ 1529 := by rw [hρ, one_div_one_div]
  obtain ⟨K, hK⟩ : ∃ k : ℝ, k = cK * A ^ 3820 / s := ⟨_, rfl⟩
  have hK0 : 0 < K := by
    have positive (n : ℕ) (h : K = cK * A ^ n / s) : 0 < K := by
      rw [h]
      exact div_pos (mul_pos (by linarith only [hcK1]) (pow_pos hA0 n)) hs
    exact positive 3820 hK
  obtain ⟨E, hE⟩ : ∃ e : ℝ, e = a1C q * (2 * A) ^ (26 * q) * ((A ^ 760)⁻¹)⁻¹ ^ q *
      (η + lipC q A * (A ^ 771 * η)) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ n : ℕ, n = ⌈(4 * A + 2) / ρ⌉₊ + 1 := ⟨_, rfl⟩
  have hY : 60 * (2 * A) / ((A ^ 760)⁻¹ / (100 * (2 * A))) = 24000 * A ^ 762 := by
    field_simp; ring
  have hrad : a1Rad q (2 * A) (A ^ 760)⁻¹ = 1 / (8192 * κ ^ 3 * A ^ 767) := by
    unfold a1Rad; rw [← hκ]; field_simp; ring
  have hA762 : 1 ≤ A ^ 762 := one_le_pow₀ hA1
  have h7Y : 7 + 6 * (24000 * A ^ 762) ≤ 150000 * A ^ 762 := by linarith
  have hceil : (⌈(4 * A + 2) / ρ⌉₊ : ℝ) ≤ (4 * A + 2) / ρ + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hcore := cover_core q hq Cn hnet P A s η ρ K E N hP hPc hA hη hnorm ?hηs hρ0 hρ1 ?hρY2 ?hρY
    ?hN1 ?hN2 ?hK2 ?hKY ?hKnorm ?hKdisc ?hKs (le_of_eq hE.symm) ?hlarge
  · obtain ⟨T, hTcard, hTprops, hTcover⟩ := hcore
    refine ⟨T, ?_, hTprops, hTcover⟩
    have hNle : (N : ℝ) ≤ 8 * Cρ * A ^ 1530 := by
      have e : (4 * A + 2) / ρ = (4 * A + 2) * (Cρ * A ^ 1529) := by
        rw [div_eq_mul_one_div, hρinv]
      have hA1529 : 1 ≤ A ^ 1529 := one_le_pow₀ hA1
      have hCA : 1 ≤ Cρ * A ^ 1529 := one_le_mul_of_one_le_of_one_le hCρ1 hA1529
      rw [hN]; push_cast
      rw [e] at hceil ⊢
      have h1530 : 8 * Cρ * A ^ 1530 = 8 * A * (Cρ * A ^ 1529) := by ring
      rw [h1530]
      obtain ⟨W, hW⟩ : ∃ w : ℝ, w = Cρ * A ^ 1529 := ⟨_, rfl⟩
      rw [← hW] at hceil hCA ⊢
      rw [add_mul (4 * A) 2 W] at hceil ⊢
      linarith only [hceil, hCA, mul_le_mul_of_nonneg_right hA (zero_le_one.trans hCA)]
    have hcard : (T.card : ℝ) ≤ 7 * N * N * q := by exact_mod_cast hTcard
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hM0 : (0 : ℝ) ≤ 8 * Cρ * A ^ 1530 :=
      mul_nonneg (by linarith) (pow_nonneg hA0.le _)
    have hNN : (N : ℝ) * N ≤ (8 * Cρ * A ^ 1530) * (8 * Cρ * A ^ 1530) :=
      mul_le_mul hNle hNle hN0 hM0
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    calc (T.card : ℝ) ≤ 7 * N * N * q := hcard
      _ = 7 * ((N : ℝ) * N) * q := by ring
      _ ≤ 7 * ((8 * Cρ * A ^ 1530) * (8 * Cρ * A ^ 1530)) * q := by
          apply mul_le_mul_of_nonneg_right _ hq0
          linarith
      _ = (448 * (q : ℝ) * Cρ ^ 2) * A ^ 3060 := by ring
      _ ≤ (Nbig : ℝ) * A ^ Nbig := by
          apply mul_le_mul hNcard (pow_le_pow_right₀ hA1 (by omega)) (pow_nonneg hA0.le _)
            (Nat.cast_nonneg _)
      _ = (Nbig : ℝ) * A ^ (Nbig : ℝ) := by rw [Real.rpow_natCast]
  case hηs =>
    have h1 : A ^ 10000 ≤ X ^ Nbig :=
      (pow_le_pow_left₀ hA0.le hXA 10000).trans (pow_le_pow_right₀ hX1 (by omega))
    have h2 : (144 : ℝ) ≤ Nbig := by linarith
    calc η * A ^ 10000 * 144 ≤ η * X ^ Nbig * Nbig := by gcongr
      _ = (Nbig : ℝ) * X ^ Nbig * η := by ring
      _ ≤ 1 := hsmall'
  case hρY2 =>
    rw [hY]
    have hA5 : 1 ≤ A ^ 5 := one_le_pow₀ hA1
    have hk3 : 1 ≤ κ ^ 3 := one_le_pow₀ hκ1
    calc ρ * (7 + 6 * (24000 * A ^ 762)) ^ 2 ≤ ρ * (150000 * A ^ 762) ^ 2 := by gcongr
      _ = 150000 / (8192 * κ ^ 3 * A ^ 5) := by rw [hρ, hCρ]; field_simp; try ring
      _ ≤ 150000 / 8192 := by
          apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          have := one_le_mul_of_one_le_of_one_le hk3 hA5
          linarith
      _ ≤ 30 * (2 * A) := by linarith
  case hρY =>
    rw [hY, hrad]
    calc ρ * (7 + 6 * (24000 * A ^ 762)) ≤ ρ * (150000 * A ^ 762) := by gcongr
      _ = 1 / (8192 * κ ^ 3 * A ^ 767) := by rw [hρ, hCρ]; field_simp; try ring
  case hN1 =>
    rw [hN]; push_cast
    have := Nat.le_ceil ((4 * A + 2) / ρ)
    linarith
  case hN2 =>
    rw [hN]; push_cast
    have e : ((4 * A + 2) / ρ + 1) * ρ = 4 * A + 2 + ρ := by field_simp
    calc ((⌈(4 * A + 2) / ρ⌉₊ : ℝ) + 1 - 1) * ρ = (⌈(4 * A + 2) / ρ⌉₊ : ℝ) * ρ := by ring
      _ ≤ ((4 * A + 2) / ρ + 1) * ρ := mul_le_mul_of_nonneg_right hceil hρ0.le
      _ ≤ 4 * A + 3 := by rw [e]; linarith
  case hK2 =>
    rw [hK, le_div_iff₀ hs]
    have h1 : 1 ≤ A ^ 3820 := one_le_pow₀ hA1
    have h2 : 362952 ≤ cK * A ^ 3820 := by
      calc (362952 : ℝ) = 362952 * 1 := by ring
        _ ≤ cK * A ^ 3820 := mul_le_mul hcK1 h1 zero_le_one hcK0
    have h3 : 2 * s ≤ 2 := by linarith
    linarith
  case hKY =>
    rw [hY, hK, le_div_iff₀ hs]
    have h1 : A ^ 762 ≤ A ^ 3820 := pow_le_pow_right₀ hA1 (by norm_num)
    have h2 : 24000 * A ^ 762 * s ≤ 24000 * A ^ 762 := by
      have : 0 ≤ 24000 * A ^ 762 := by positivity
      exact mul_le_of_le_one_right this hs1
    have h3 : 24000 * A ^ 762 ≤ cK * A ^ 3820 :=
      mul_le_mul (by linarith) h1 (by positivity) hcK0
    linarith
  case hKnorm =>
    rw [hK]
    have den (a : ℝ) (ha : 1 ≤ a) : 0 < ρ ^ 2 * (a⁻¹ / 3600) :=
      mul_pos (pow_pos hρ0 2) (div_pos (inv_pos.mpr (zero_lt_one.trans_le ha)) (by norm_num))
    have hden := den (A ^ (760 : ℕ)) (one_le_pow₀ hA1)
    rw [div_le_div_iff₀ hden hs]
    have hr : cK * A ^ 3820 * (ρ ^ 2 * ((A ^ 760)⁻¹ / 3600)) = cK / (Cρ ^ 2 * 3600) * A ^ 2 := by
      rw [hρ]; field_simp; try ring
    rw [hr]
    have hcK' : cK / (Cρ ^ 2 * 3600) = 362952 / 3600 := by
      rw [hcK]; field_simp
    rw [hcK']
    have h2A : (2 * A + 7) ^ 2 ≤ 36 * A ^ 2 := by
      have hb : 2 * A + 7 ≤ 6 * A := by linarith only [hA]
      have hsq := pow_le_pow_left₀ (by linarith only [hA] : 0 ≤ 2 * A + 7) hb 2
      rw [mul_pow, show (6 : ℝ) ^ 2 = 36 by norm_num] at hsq
      exact hsq
    have h4 : 2 * (2 * A + 7) ^ 2 * s ≤ 2 * (2 * A + 7) ^ 2 := by
      have : 0 ≤ 2 * (2 * A + 7) ^ 2 := by positivity
      exact mul_le_of_le_one_right this hs1
    linarith only [h4, h2A, sq_nonneg A]
  case hKdisc =>
    rw [hK]
    have h1 : 64 * (ρ ^ 4 * (A ^ 760)⁻¹) / (36 * ρ ^ 2) ^ 3 = 64 / (46656 * ρ ^ 2 * A ^ 760) := by
      field_simp; ring
    have hcKp : 0 < cK := by linarith
    rw [h1, inv_div, div_le_div_iff₀ (mul_pos hcKp (pow_pos hA0 _))
      (mul_pos (mul_pos (by norm_num) (pow_pos hρ0 2)) (pow_pos hA0 _))]
    have h2 : ρ ^ 2 ≤ 1 := by
      have := mul_le_mul hρ1 hρ1 hρ0.le zero_le_one
      simpa only [pow_two, one_mul] using this
    have h3 : A ^ 760 ≤ A ^ 3820 := pow_le_pow_right₀ hA1 (by norm_num)
    have h4 : s * (46656 * ρ ^ 2 * A ^ 760) ≤ 46656 * A ^ 3820 := by
      have hsr : s * ρ ^ 2 ≤ 1 := by
        have := mul_le_mul hs1 h2 (by positivity) zero_le_one
        linarith
      calc s * (46656 * ρ ^ 2 * A ^ 760) = 46656 * (s * ρ ^ 2) * A ^ 760 := by ring
        _ ≤ 46656 * 1 * A ^ 3820 := by gcongr
        _ = 46656 * A ^ 3820 := by ring
    have h5 : 46656 * A ^ 3820 ≤ cK * A ^ 3820 * 64 := by
      have : 0 ≤ A ^ 3820 := pow_nonneg hA0.le _
      obtain ⟨Z, hZ⟩ : ∃ z : ℝ, z = A ^ 3820 := ⟨_, rfl⟩
      rw [← hZ] at this ⊢
      rw [mul_right_comm cK Z (64 : ℝ)]
      exact mul_le_mul_of_nonneg_right (by linarith only [hcK1]) this
    exact (h4.trans h5).trans_eq (mul_comm _ _)
  case hKs =>
    have hb : 1 + 7 * (4 * A + 2) / ρ + 7 * (4 * A + 2) / ρ ≤ 71 * A / ρ := by
      have hρA : 1 ≤ A / ρ := by
        rw [le_div_iff₀ hρ0]; linarith
      have e : 7 * (4 * A + 2) / ρ + 7 * (4 * A + 2) / ρ = (56 * A + 28) / ρ := by ring
      have hle : (56 * A + 28) / ρ ≤ 70 * A / ρ := by
        apply div_le_div_of_nonneg_right _ hρ0.le; linarith
      have e2 : 71 * A / ρ = A / ρ + 70 * A / ρ := by ring
      linarith
    have hpos : 0 ≤ 1 + 7 * (4 * A + 2) / ρ + 7 * (4 * A + 2) / ρ := by positivity
    calc 36 * ρ ^ 2 * (2 * K⁻¹ * (1 + 7 * (4 * A + 2) / ρ + 7 * (4 * A + 2) / ρ) ^ 2)
        ≤ 36 * ρ ^ 2 * (2 * K⁻¹ * (71 * A / ρ) ^ 2) := by gcongr
      _ = 362952 * A ^ 2 / K := by field_simp; ring
      _ ≤ s := by
          rw [div_le_iff₀ hK0, hK]
          have h1 : A ^ 2 ≤ A ^ 3820 := pow_le_pow_right₀ hA1 (by norm_num)
          rw [show s * (cK * A ^ 3820 / s) = cK * A ^ 3820 by field_simp]
          exact mul_le_mul hcK1 h1 (pow_nonneg hA0.le _) hcK0
  case hlarge =>
    have hbud := large_budget q hq1 hCn hcK0 hcL hCρ0 hcE hA hs hXA hsX hη hρ hK hE
    rw [← hctot, ← heX] at hbud
    have hfin : ctot * X ^ eX * η ≤ 1 := by
      have h1 : X ^ eX ≤ X ^ Nbig := pow_le_pow_right₀ hX1 (by omega)
      calc ctot * X ^ eX * η ≤ Nbig * X ^ Nbig * η := by
            apply mul_le_mul_of_nonneg_right _ hη
            exact mul_le_mul hNctot h1 (by positivity) (Nat.cast_nonneg _)
        _ ≤ 1 := hsmall'
    obtain ⟨Lv, hLv⟩ : ∃ l : ℝ, l = ((8 * ((q : ℝ) + 1) * (2 * A + 3) / (ρ / 7)) ^ q) ^ 2 :=
      ⟨_, rfl⟩
    have hL0 : 0 < Lv := by rw [hLv]; positivity
    rw [← hLv] at hbud ⊢
    have hprod : Cn * K ^ (386 * q) * E * 2 * Lv ≤ 1 := by
      calc Cn * K ^ (386 * q) * E * 2 * Lv = Cn * K ^ (386 * q) * E * (2 * Lv) := by ring
        _ ≤ ctot * X ^ eX * η := hbud
        _ ≤ 1 := hfin
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    calc Cn * K ^ (386 * q) * E * 2 = (Cn * K ^ (386 * q) * E * 2 * Lv) * Lv⁻¹ := by
          rw [mul_assoc _ Lv, mul_inv_cancel₀ hL0.ne', mul_one]
      _ ≤ 1 * Lv⁻¹ := mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr hL0.le)
      _ = Lv⁻¹ := one_mul _

/-- **The fixed-conic class cover.** Let `P` be a polynomial curve of degree at most `q` with
coefficients at most `A`, which is at least `1` somewhere on the unit square of directions.
All normalized conics through `2q+2` spread directions that are `η`-zeros of the conic and of
`P` fall into at most `C A^C` classes. The class count does not depend on `s`. Each class has
seven spread exact directions, at which every conic of the class is `s`-small. -/
theorem exists_conic_cover (q : ℕ) (hq : 3 ≤ q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (P : MvPolynomial (Fin 3) ℝ) (A s η : ℝ),
      P.totalDegree ≤ q → (∀ m, |P.coeff m| ≤ A) → 2 ≤ A → 0 < s → s ≤ 1 → 0 ≤ η →
      (∃ ω : Fin 3 → ℝ, ω 0 = 1 ∧ |ω 1| ≤ 1 ∧ |ω 2| ≤ 1 ∧ 1 ≤ |MvPolynomial.eval ω P|) →
      C * (A / s) ^ C * η ≤ 1 →
      ∃ T : Finset (Fin 7 → EuclideanSpace ℝ (Fin 3)), (T.card : ℝ) ≤ C * A ^ C ∧
        (∀ p ∈ T, (∀ i, p i 0 = 1 ∧ ‖p i‖ ≤ 2 * A) ∧
          ∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
            (2 * A)⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![p i, p j, p k] r) t)|) ∧
        ∀ (Q : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin (2 * q + 2) → EuclideanSpace ℝ (Fin 3)),
          Q.IsSymm → qmass Q = 1 →
          (∀ j, d j 0 = 1 ∧ ‖d j‖ ≤ A) →
          (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
            A⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![d i, d j, d k] r) t)|) →
          (∀ j, |qform Q (d j)| ≤ η) → (∀ j, |MvPolynomial.eval (d j) P| ≤ η) →
          ∃ p ∈ T, ∀ i, |qform Q (p i)| ≤ s := by
  classical
  obtain ⟨C, hC, hcov⟩ := exists_conic_cover_with_matrix q hq
  refine ⟨C, hC, ?_⟩
  intro P A s η hP hPc hA hs hs1 hη hnorm hsmall
  obtain ⟨T, hTcard, hTprops, hTcover⟩ := hcov P A s η hP hPc hA hs hs1 hη hnorm hsmall
  refine ⟨T.image Prod.snd, ?_, ?_, ?_⟩
  · have : ((T.image Prod.snd).card : ℝ) ≤ T.card := by exact_mod_cast Finset.card_image_le
    linarith
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨-, -, -, hz, hspread⟩ := hTprops x hx
    exact ⟨fun i => ⟨(hz i).1, (hz i).2.1⟩, hspread⟩
  · intro Q d hQ hQm hd hdet hqd hPd
    obtain ⟨x, hx, hxs⟩ := hTcover Q d hQ hQm hd hdet hqd hPd
    exact ⟨x.2, Finset.mem_image_of_mem _ hx, hxs⟩

end

end ConicEngine

end Submission.Obl.k4_profile_adapted_degree_reduction
