import Mathlib

open Filter Topology
open scoped Polynomial

noncomputable section

private def putnam_1994_b2_poly (c m b : ℝ) : ℝ[X] :=
  (Polynomial.X : ℝ[X]) ^ 4 + Polynomial.C (9 : ℝ) * (Polynomial.X : ℝ[X]) ^ 3 +
    Polynomial.C c * (Polynomial.X : ℝ[X]) ^ 2 + Polynomial.C (9 - m) *
      (Polynomial.X : ℝ[X]) + Polynomial.C (4 - b)

private lemma putnam_1994_b2_poly_ne (c m b : ℝ) : putnam_1994_b2_poly c m b ≠ 0 := by
  intro hp
  have hcoeff : (putnam_1994_b2_poly c m b).coeff 4 = 1 := by
    simp [putnam_1994_b2_poly]
  rw [hp] at hcoeff
  norm_num at hcoeff

private lemma putnam_1994_b2_poly_eval_zero_iff (c m b x : ℝ) :
    (putnam_1994_b2_poly c m b).eval x = 0 ↔
      m * x + b = x ^ 4 + 9 * x ^ 3 + c * x ^ 2 + 9 * x + 4 := by
  have h :
      (putnam_1994_b2_poly c m b).eval x =
        x ^ 4 + 9 * x ^ 3 + c * x ^ 2 + (9 - m) * x + (4 - b) := by
    simp [putnam_1994_b2_poly]
  rw [h]
  constructor <;> intro hx <;> nlinarith

private lemma putnam_1994_b2_second_eval_eq (c m b u : ℝ)
    (h : (putnam_1994_b2_poly c m b).derivative.derivative.eval u = 0) :
    12 * u ^ 2 + 54 * u + 2 * c = 0 := by
  simp [putnam_1994_b2_poly] at h
  nlinarith

private def putnam_1994_b2_slope (t : ℝ) : ℝ :=
  9 - (729 / 16 - (45 / 2) * t ^ 2)

private def putnam_1994_b2_intercept (t : ℝ) : ℝ :=
  4 - (6561 / 256 - (405 / 16) * t ^ 2 + 4 * t ^ 4)

private lemma putnam_1994_b2_centered_product_zero_iff (t x : ℝ) :
    ((((x + 9 / 4) ^ 2 - t ^ 2) * (((x + 9 / 4) ^ 2) - (2 * t) ^ 2)) = 0) ↔
      x = -9 / 4 + t ∨ x = -9 / 4 - t ∨ x = -9 / 4 + 2 * t ∨
        x = -9 / 4 - 2 * t := by
  constructor
  · intro hzero
    rcases mul_eq_zero.mp hzero with hzero | hzero
    · have hsquares : (x + 9 / 4) ^ 2 = t ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsquares with hxt | hxt
      · left
        linarith
      · right; left
        linarith
    · have hsquares : (x + 9 / 4) ^ 2 = (2 * t) ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsquares with hxt | hxt
      · right; right; left
        linarith
      · right; right; right
        linarith
  · intro hx
    rcases hx with hx | hx | hx | hx <;> subst x <;> ring

private lemma putnam_1994_b2_constructed_line_iff (c t x : ℝ)
    (hc_eq : c = 243 / 8 - 5 * t ^ 2) :
    (putnam_1994_b2_slope t * x + putnam_1994_b2_intercept t =
        x ^ 4 + 9 * x ^ 3 + c * x ^ 2 + 9 * x + 4) ↔
      ((((x + 9 / 4) ^ 2 - t ^ 2) * (((x + 9 / 4) ^ 2) - (2 * t) ^ 2)) = 0) := by
  subst c
  have hdiff :
      x ^ 4 + 9 * x ^ 3 + (243 / 8 - 5 * t ^ 2) * x ^ 2 + 9 * x + 4 -
          (putnam_1994_b2_slope t * x + putnam_1994_b2_intercept t) =
        (((x + 9 / 4) ^ 2 - t ^ 2) * (((x + 9 / 4) ^ 2) - (2 * t) ^ 2)) := by
    simp [putnam_1994_b2_slope, putnam_1994_b2_intercept]
    ring
  constructor <;> intro h
  · rw [← hdiff]
    linarith
  · rw [← hdiff] at h
    linarith

private lemma putnam_1994_b2_necessary (c m b : ℝ)
    (henc :
      {x : ℝ | m * x + b = x ^ 4 + 9 * x ^ 3 + c * x ^ 2 + 9 * x + 4}.encard = 4) :
    c < 243 / 8 := by
  let p := putnam_1994_b2_poly c m b
  have hpne : p ≠ 0 := by simpa [p] using putnam_1994_b2_poly_ne c m b
  have hset :
      ({x : ℝ | m * x + b = x ^ 4 + 9 * x ^ 3 + c * x ^ 2 + 9 * x + 4} : Set ℝ) =
        (p.roots.toFinset : Set ℝ) := by
    ext x
    rw [Set.mem_setOf_eq, Finset.mem_coe, Multiset.mem_toFinset]
    rw [Polynomial.mem_roots hpne, Polynomial.IsRoot.def]
    exact (putnam_1994_b2_poly_eval_zero_iff c m b x).symm
  have hroots_encard : ((p.roots.toFinset : Set ℝ).encard) = 4 := by
    simpa [hset] using henc
  have hroots_card_enat : (p.roots.toFinset.card : ℕ∞) = 4 := by
    simpa using hroots_encard
  have hroots_card : p.roots.toFinset.card = 4 := by
    exact_mod_cast hroots_card_enat
  have hder_ge : 3 ≤ p.derivative.roots.toFinset.card := by
    have hle := Polynomial.card_roots_toFinset_le_derivative p
    omega
  have hsecond_ge : 2 ≤ p.derivative.derivative.roots.toFinset.card := by
    have hle := Polynomial.card_roots_toFinset_le_derivative p.derivative
    omega
  have hsecond_one : 1 < p.derivative.derivative.roots.toFinset.card := by omega
  rcases Finset.one_lt_card.mp hsecond_one with ⟨u, hu, v, hv, huv⟩
  have huroot : (p.derivative.derivative).IsRoot u :=
    Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hu)
  have hvroot : (p.derivative.derivative).IsRoot v :=
    Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hv)
  have huq : 12 * u ^ 2 + 54 * u + 2 * c = 0 := by
    simpa [p] using putnam_1994_b2_second_eval_eq c m b u (Polynomial.IsRoot.def.mp huroot)
  have hvq : 12 * v ^ 2 + 54 * v + 2 * c = 0 := by
    simpa [p] using putnam_1994_b2_second_eval_eq c m b v (Polynomial.IsRoot.def.mp hvroot)
  have hsum : u + v = -9 / 2 := by
    have hmul : (u - v) * (12 * (u + v) + 54) = 0 := by
      nlinarith
    have huvsub : u - v ≠ 0 := sub_ne_zero.mpr huv
    have hlin : 12 * (u + v) + 54 = 0 := by
      exact (mul_eq_zero.mp hmul).resolve_left huvsub
    nlinarith
  have hcenter_ne : u + 9 / 4 ≠ 0 := by
    intro hcenter
    have : u = v := by nlinarith
    exact huv this
  have hsqpos : 0 < (u + 9 / 4) ^ 2 := sq_pos_of_ne_zero hcenter_ne
  nlinarith [huq, hsqpos]

private lemma putnam_1994_b2_sufficient (c : ℝ) (hc : c < 243 / 8) :
    ∃ m b : ℝ,
      {x : ℝ | m * x + b = x ^ 4 + 9 * x ^ 3 + c * x ^ 2 + 9 * x + 4}.encard = 4 := by
  let t : ℝ := Real.sqrt ((243 / 8 - c) / 5)
  have hnum_pos : 0 < 243 / 8 - c := by linarith
  have ht_arg_pos : 0 < (243 / 8 - c) / 5 := by positivity
  have htpos : 0 < t := by
    dsimp [t]
    rw [Real.sqrt_pos]
    exact ht_arg_pos
  have ht2 : t ^ 2 = (243 / 8 - c) / 5 := by
    dsimp [t]
    rw [Real.sq_sqrt]
    linarith
  have hc_eq : c = 243 / 8 - 5 * t ^ 2 := by nlinarith
  refine ⟨putnam_1994_b2_slope t, putnam_1994_b2_intercept t, ?_⟩
  let r1 : ℝ := -9 / 4 + t
  let r2 : ℝ := -9 / 4 - t
  let r3 : ℝ := -9 / 4 + 2 * t
  let r4 : ℝ := -9 / 4 - 2 * t
  have hset :
      ({x : ℝ | putnam_1994_b2_slope t * x + putnam_1994_b2_intercept t =
        x ^ 4 + 9 * x ^ 3 + c * x ^ 2 + 9 * x + 4} : Set ℝ) = {r1, r2, r3, r4} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [putnam_1994_b2_constructed_line_iff c t x hc_eq]
    dsimp [r1, r2, r3, r4]
    exact putnam_1994_b2_centered_product_zero_iff t x
  have hcard : ({r1, r2, r3, r4} : Set ℝ).encard = 4 := by
    rw [Set.encard_eq_four]
    refine ⟨r1, r2, r3, r4, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    all_goals dsimp [r1, r2, r3, r4]; nlinarith [htpos]
  simpa [hset] using hcard

abbrev putnam_1994_b2_solution : Set ℝ := {c : ℝ | c < 243 / 8}
-- {c : ℝ | c < 243 / 8}
/--
For which real numbers $c$ is there a straight line that intersects the curve $x^4+9x^3+cx^2+9x+4$ in four distinct points?
-/
theorem putnam_1994_b2
  (c : ℝ) :
  (∃ m b : ℝ,
    {x : ℝ | m * x + b = x ^ 4 + 9 * x ^ 3 + c * x ^ 2 + 9 * x + 4}.encard = 4)
  ↔ c ∈ putnam_1994_b2_solution :=
by
  rw [putnam_1994_b2_solution]
  constructor
  · rintro ⟨m, b, henc⟩
    exact putnam_1994_b2_necessary c m b henc
  · exact putnam_1994_b2_sufficient c
