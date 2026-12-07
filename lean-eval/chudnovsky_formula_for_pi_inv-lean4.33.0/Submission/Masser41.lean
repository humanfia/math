import Submission.Masser41Jet21
import Mathlib.RingTheory.PowerSeries.Derivative

namespace Submission.Helpers

open PowerSeries

lemma derivative_intCast_powerSeries (n : ℤ) :
    d⁄dX ℂ (n : ℂ⟦X⟧) = 0 := by
  rw [show (n : ℂ⟦X⟧) = C (n : ℂ) by
    ext k
    cases k <;> simp]
  simp

lemma derivative_natCast_powerSeries (n : ℕ) :
    d⁄dX ℂ (n : ℂ⟦X⟧) = 0 := by
  rw [show (n : ℂ⟦X⟧) = C (n : ℂ) by
    ext k
    cases k <;> simp]
  simp

lemma phi41DensePartial_zero_zero {R : Type*} [CommRing R] (x y : R) :
    phi41DensePartial 0 0 x y = phi41EvalDense x y := by
  simp [phi41DensePartial, phi41EvalDense]

lemma derivative_phi41DensePartial (a b : ℕ) (x y : ℂ⟦X⟧) :
    d⁄dX ℂ (phi41DensePartial a b x y) =
      phi41DensePartial (a + 1) b x y * d⁄dX ℂ x +
        phi41DensePartial a (b + 1) x y * d⁄dX ℂ y := by
  unfold phi41DensePartial
  simp_rw [map_sum, Derivation.leibniz, derivative_pow]
  simp only [smul_eq_mul]
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [derivative_intCast_powerSeries, derivative_natCast_powerSeries,
    derivative_natCast_powerSeries, Nat.descFactorial_succ,
    Nat.descFactorial_succ, Nat.sub_sub, Nat.sub_sub]
  push_cast
  ring

lemma derivative_phi41EvalDense (x y : ℂ⟦X⟧) :
    d⁄dX ℂ (phi41EvalDense x y) =
      phi41DensePartial 1 0 x y * d⁄dX ℂ x +
        phi41DensePartial 0 1 x y * d⁄dX ℂ y := by
  rw [← phi41DensePartial_zero_zero, derivative_phi41DensePartial]

lemma derivative_two_phi41EvalDense (x y : ℂ⟦X⟧) :
    d⁄dX ℂ (d⁄dX ℂ (phi41EvalDense x y)) =
      phi41DensePartial 2 0 x y * (d⁄dX ℂ x) ^ 2 +
        phi41DensePartial 1 1 x y * d⁄dX ℂ x * d⁄dX ℂ y +
        phi41DensePartial 1 1 x y * d⁄dX ℂ x * d⁄dX ℂ y +
        phi41DensePartial 0 2 x y * (d⁄dX ℂ y) ^ 2 +
        phi41DensePartial 1 0 x y * d⁄dX ℂ (d⁄dX ℂ x) +
        phi41DensePartial 0 1 x y * d⁄dX ℂ (d⁄dX ℂ y) := by
  rw [derivative_phi41EvalDense]
  simp only [map_add, Derivation.leibniz]
  rw [derivative_phi41DensePartial, derivative_phi41DensePartial]
  ring

lemma derivative_three_phi41EvalDense (x y : ℂ⟦X⟧) :
    d⁄dX ℂ (d⁄dX ℂ (d⁄dX ℂ (phi41EvalDense x y))) =
      phi41DensePartial 3 0 x y * (d⁄dX ℂ x) ^ 3 +
        3 * phi41DensePartial 2 1 x y * (d⁄dX ℂ x) ^ 2 * d⁄dX ℂ y +
        3 * phi41DensePartial 1 2 x y * d⁄dX ℂ x * (d⁄dX ℂ y) ^ 2 +
        phi41DensePartial 0 3 x y * (d⁄dX ℂ y) ^ 3 +
        3 * phi41DensePartial 2 0 x y * d⁄dX ℂ x *
          d⁄dX ℂ (d⁄dX ℂ x) +
        3 * phi41DensePartial 1 1 x y *
          (d⁄dX ℂ (d⁄dX ℂ x) * d⁄dX ℂ y +
            d⁄dX ℂ x * d⁄dX ℂ (d⁄dX ℂ y)) +
        3 * phi41DensePartial 0 2 x y * d⁄dX ℂ y *
          d⁄dX ℂ (d⁄dX ℂ y) +
        phi41DensePartial 1 0 x y *
          d⁄dX ℂ (d⁄dX ℂ (d⁄dX ℂ x)) +
        phi41DensePartial 0 1 x y *
          d⁄dX ℂ (d⁄dX ℂ (d⁄dX ℂ y)) := by
  rw [derivative_two_phi41EvalDense]
  simp only [map_add, Derivation.leibniz, derivative_pow]
  repeat' rw [derivative_phi41DensePartial]
  ring

lemma constantCoeff_phi41DensePartial (a b : ℕ) (x y : ℂ⟦X⟧) :
    constantCoeff (phi41DensePartial a b x y) =
      phi41DensePartial a b (constantCoeff x) (constantCoeff y) := by
  simp [phi41DensePartial, map_sum]

lemma phi41DensePartial_comm {R : Type*} [CommRing R]
    (a b : ℕ) (x y : R) :
    phi41DensePartial a b x y = phi41DensePartial b a y x := by
  unfold phi41DensePartial
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  rw [phi41Coeff_comm]
  ring

theorem phi41DensePartial_jet :
    phi41DensePartial 0 0 phi41J0 phi41J0 = 0 ∧
    phi41DensePartial 1 0 phi41J0 phi41J0 = 0 ∧
    phi41DensePartial 2 0 phi41J0 phi41J0 = phi41AtJ0XX ∧
    phi41DensePartial 1 1 phi41J0 phi41J0 = phi41AtJ0XY ∧
    phi41DensePartial 3 0 phi41J0 phi41J0 = phi41AtJ0XXX ∧
    phi41DensePartial 2 1 phi41J0 phi41J0 = phi41AtJ0XXY :=
  ⟨phi41DensePartial_jet00, phi41DensePartial_jet10,
    phi41DensePartial_jet20, phi41DensePartial_jet11,
    phi41DensePartial_jet30, phi41DensePartial_jet21⟩

lemma cast_phi41DensePartial (a b : ℕ) (x y : ℤ) :
    ((phi41DensePartial a b x y : ℤ) : ℂ) =
      phi41DensePartial a b (x : ℂ) (y : ℂ) := by
  unfold phi41DensePartial
  push_cast
  rfl

theorem phi41DensePartial_jet_complex :
    phi41DensePartial 0 0 (phi41J0 : ℂ) (phi41J0 : ℂ) = 0 ∧
    phi41DensePartial 1 0 (phi41J0 : ℂ) (phi41J0 : ℂ) = 0 ∧
    phi41DensePartial 2 0 (phi41J0 : ℂ) (phi41J0 : ℂ) = (phi41AtJ0XX : ℂ) ∧
    phi41DensePartial 1 1 (phi41J0 : ℂ) (phi41J0 : ℂ) = (phi41AtJ0XY : ℂ) ∧
    phi41DensePartial 3 0 (phi41J0 : ℂ) (phi41J0 : ℂ) = (phi41AtJ0XXX : ℂ) ∧
    phi41DensePartial 2 1 (phi41J0 : ℂ) (phi41J0 : ℂ) =
      (phi41AtJ0XXY : ℂ) := by
  have castEq (a b : ℕ) (u v : ℤ) (w : ℤ) (h : phi41DensePartial a b u v = w) :
      phi41DensePartial a b (u : ℂ) (v : ℂ) = (w : ℂ) := by
    rw [← cast_phi41DensePartial]
    exact congrArg (· : ℤ → ℂ) h
  refine ⟨?_, ?_, castEq 2 0 _ _ _ phi41DensePartial_jet.2.2.1,
    castEq 1 1 _ _ _ phi41DensePartial_jet.2.2.2.1,
    castEq 3 0 _ _ _ phi41DensePartial_jet.2.2.2.2.1,
    castEq 2 1 _ _ _ phi41DensePartial_jet.2.2.2.2.2⟩
  · simpa using castEq 0 0 _ _ _ phi41DensePartial_jet.1
  · simpa using castEq 1 0 _ _ _ phi41DensePartial_jet.2.1

lemma phi41_hessian_relation_of_series {x y : ℂ⟦X⟧}
    (hx : constantCoeff x = (phi41J0 : ℂ))
    (hy : constantCoeff y = (phi41J0 : ℂ))
    (hzero : phi41EvalDense x y = 0) :
    (phi41AtJ0XX : ℂ) * constantCoeff (d⁄dX ℂ x) ^ 2 +
      2 * (phi41AtJ0XY : ℂ) * constantCoeff (d⁄dX ℂ x) *
        constantCoeff (d⁄dX ℂ y) +
      (phi41AtJ0XX : ℂ) * constantCoeff (d⁄dX ℂ y) ^ 2 = 0 := by
  have hD2 : d⁄dX ℂ (d⁄dX ℂ (phi41EvalDense x y)) = 0 := by
    rw [hzero]
    simp
  rw [derivative_two_phi41EvalDense] at hD2
  have h := congrArg constantCoeff hD2
  simp only [map_add, map_mul, map_pow, map_zero] at h
  simp only [constantCoeff_phi41DensePartial, hx, hy] at h
  have hjet := phi41DensePartial_jet_complex
  have h02 := phi41DensePartial_comm (R := ℂ) 0 2 (phi41J0 : ℂ) (phi41J0 : ℂ)
  have h01 := phi41DensePartial_comm (R := ℂ) 0 1 (phi41J0 : ℂ) (phi41J0 : ℂ)
  rw [hjet.2.2.1, hjet.2.2.2.1, h02, hjet.2.2.1,
    hjet.2.1, h01, hjet.2.1] at h
  ring_nf at h ⊢
  exact h

lemma phi41_third_relation_of_series {x y : ℂ⟦X⟧}
    (hx : constantCoeff x = (phi41J0 : ℂ))
    (hy : constantCoeff y = (phi41J0 : ℂ))
    (hzero : phi41EvalDense x y = 0) :
    (phi41AtJ0XXX : ℂ) * constantCoeff (d⁄dX ℂ x) ^ 3 +
      3 * (phi41AtJ0XXY : ℂ) * constantCoeff (d⁄dX ℂ x) ^ 2 *
        constantCoeff (d⁄dX ℂ y) +
      3 * (phi41AtJ0XXY : ℂ) * constantCoeff (d⁄dX ℂ x) *
        constantCoeff (d⁄dX ℂ y) ^ 2 +
      (phi41AtJ0XXX : ℂ) * constantCoeff (d⁄dX ℂ y) ^ 3 +
      3 * (phi41AtJ0XX : ℂ) * constantCoeff (d⁄dX ℂ x) *
        constantCoeff (d⁄dX ℂ (d⁄dX ℂ x)) +
      3 * (phi41AtJ0XY : ℂ) *
        (constantCoeff (d⁄dX ℂ (d⁄dX ℂ x)) *
            constantCoeff (d⁄dX ℂ y) +
          constantCoeff (d⁄dX ℂ x) *
            constantCoeff (d⁄dX ℂ (d⁄dX ℂ y))) +
      3 * (phi41AtJ0XX : ℂ) * constantCoeff (d⁄dX ℂ y) *
        constantCoeff (d⁄dX ℂ (d⁄dX ℂ y)) = 0 := by
  have hD3 :
      d⁄dX ℂ (d⁄dX ℂ (d⁄dX ℂ (phi41EvalDense x y))) = 0 := by
    rw [hzero]
    simp
  rw [derivative_three_phi41EvalDense] at hD3
  have h := congrArg constantCoeff hD3
  simp only [map_add, map_mul, map_pow, map_zero] at h
  simp only [constantCoeff_phi41DensePartial, hx, hy] at h
  have hjet := phi41DensePartial_jet_complex
  have h12 := phi41DensePartial_comm (R := ℂ) 1 2 (phi41J0 : ℂ) (phi41J0 : ℂ)
  have h03 := phi41DensePartial_comm (R := ℂ) 0 3 (phi41J0 : ℂ) (phi41J0 : ℂ)
  have h02 := phi41DensePartial_comm (R := ℂ) 0 2 (phi41J0 : ℂ) (phi41J0 : ℂ)
  have h01 := phi41DensePartial_comm (R := ℂ) 0 1 (phi41J0 : ℂ) (phi41J0 : ℂ)
  rw [hjet.2.2.2.2.1, hjet.2.2.2.2.2, h12, hjet.2.2.2.2.2,
    h03, hjet.2.2.2.2.1, hjet.2.2.1, hjet.2.2.2.1,
    h02, hjet.2.2.1, hjet.2.1, h01, hjet.2.1] at h
  have hthree : constantCoeff (3 : ℂ⟦X⟧) = (3 : ℂ) :=
    map_natCast constantCoeff 3
  rw [hthree] at h
  ring_nf at h ⊢
  exact h

end Submission.Helpers
