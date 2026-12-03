import Mathlib
import Submission.Lib.HS304LocalInterfaces

set_option autoImplicit false

namespace Submission.Obl.hs304_sphere_semialgebraic_approximation

open Submission.Lib.HS304LocalInterfaces

/-- The `i`-th ambient coordinate on the standard sphere. -/
noncomputable def sphereCoord (d : ℕ) (i : Fin (d + 1)) : C(Sphere d, ℝ) :=
  ⟨fun y => y.val i, by fun_prop⟩

theorem aeval_sphereCoord_apply (d : ℕ) (q : MvPolynomial (Fin (d + 1)) ℝ) (y : Sphere d) :
    MvPolynomial.aeval (sphereCoord d) q y = MvPolynomial.eval (fun j => y.val j) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, sphereCoord]

/-- Polynomials in the ambient coordinates separate the points of the sphere. -/
theorem separatesPoints (d : ℕ) :
    (MvPolynomial.aeval (R := ℝ) (sphereCoord d)).range.SeparatesPoints := by
  intro x y hxy
  obtain ⟨i, hi⟩ : ∃ i, x.val i ≠ y.val i := by
    by_contra h
    exact hxy (Subtype.ext (PiLp.ext fun i => not_not.mp fun hi => h ⟨i, hi⟩))
  refine ⟨_, ⟨sphereCoord d i, ⟨MvPolynomial.X i, by simp⟩, rfl⟩, ?_⟩
  simpa [sphereCoord] using hi

/-- Stone--Weierstrass on the sphere: every continuous function is uniformly close to a
polynomial in the ambient coordinates. -/
theorem exists_mvPolynomial_near (d : ℕ) (u : C(Sphere d, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : MvPolynomial (Fin (d + 1)) ℝ, ∀ y : Sphere d,
      |MvPolynomial.eval (fun j => y.val j) q - u y| < ε := by
  obtain ⟨⟨g, hg⟩, h⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    _ (separatesPoints d) u u.continuous ε hε
  obtain ⟨q, rfl⟩ := hg
  exact ⟨q, fun y => by simpa [aeval_sphereCoord_apply, Real.norm_eq_abs] using h y⟩

/-- Coordinatewise polynomial approximation of a sphere self-map, within total square
error less than one. -/
theorem exists_mvPolynomial_close (d : ℕ) (f : C(Sphere d, Sphere d)) :
    ∃ q : Fin (d + 1) → MvPolynomial (Fin (d + 1)) ℝ, ∀ y : Sphere d,
      ∑ i, (MvPolynomial.eval (fun j => y.val j) (q i) - (f y).val i) ^ 2 < 1 := by
  have hpos : (0 : ℝ) < 1 / (d + 1 : ℝ) := by positivity
  choose q hq using fun i : Fin (d + 1) =>
    exists_mvPolynomial_near d ⟨fun y => (f y).val i, by fun_prop⟩ (1 / (d + 1 : ℝ)) hpos
  refine ⟨q, fun y => ?_⟩
  calc ∑ i, (MvPolynomial.eval (fun j => y.val j) (q i) - (f y).val i) ^ 2
      < ∑ _i : Fin (d + 1), (1 / (d + 1 : ℝ)) ^ 2 := by
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        intro i _
        have h := abs_lt.mp (hq i y)
        exact sq_lt_sq' h.1 h.2
    _ = 1 / (d + 1 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
    _ ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

/-- The polynomial map with coordinate polynomials `q`, restricted to the sphere. -/
noncomputable def polyMap (d : ℕ) (q : Fin (d + 1) → MvPolynomial (Fin (d + 1)) ℝ) :
    C(Sphere d, EuclideanSpace ℝ (Fin (d + 1))) :=
  ⟨fun y => WithLp.toLp 2 (fun i => MvPolynomial.eval (fun j => y.val j) (q i)),
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      (MvPolynomial.continuous_eval (q i)).comp (continuous_pi fun j => by fun_prop))⟩

@[simp] theorem polyMap_apply (d : ℕ) (q : Fin (d + 1) → MvPolynomial (Fin (d + 1)) ℝ)
    (y : Sphere d) (i : Fin (d + 1)) :
    polyMap d q y i = MvPolynomial.eval (fun j => y.val j) (q i) := rfl

/-- Every sphere self-map is within distance less than one of a polynomial map. -/
theorem exists_polyMap_close (d : ℕ) (f : C(Sphere d, Sphere d)) :
    ∃ q : Fin (d + 1) → MvPolynomial (Fin (d + 1)) ℝ, ∀ y : Sphere d,
      ‖polyMap d q y - (f y : EuclideanSpace ℝ (Fin (d + 1)))‖ < 1 := by
  obtain ⟨q, hq⟩ := exists_mvPolynomial_close d f
  refine ⟨q, fun y => ?_⟩
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos, one_pow]
  simpa [Real.norm_eq_abs, sq_abs] using hq y

theorem polyMap_ne_zero (d : ℕ) (f : C(Sphere d, Sphere d))
    (q : Fin (d + 1) → MvPolynomial (Fin (d + 1)) ℝ)
    (hq : ∀ y : Sphere d, ‖polyMap d q y - (f y : EuclideanSpace ℝ (Fin (d + 1)))‖ < 1)
    (y : Sphere d) : polyMap d q y ≠ 0 := by
  intro h
  have := hq y
  rw [h, zero_sub, norm_neg, mem_sphere_zero_iff_norm.mp (f y).property] at this
  exact lt_irrefl _ this

end Submission.Obl.hs304_sphere_semialgebraic_approximation
