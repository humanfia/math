import Submission.Obl.Root.GaussianH1Duality

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators ContDiff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.GaussianH1Duality

open Submission.Obl.Entropy__gaussian_chaos_resolvent
open Submission.Obl.Entropy__gaussian_covariance_variational

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E

/-- The coordinate Gaussian integration-by-parts definition of weak gradient. -/
def HasWeakGradient (f : E → ℝ) (D : Fin m → E → ℝ) : Prop :=
  ∀ r z, ContDiff ℝ ∞ z → HasCompactSupport z →
    (∫ x, D r x * z x ∂γ) =
      ∫ x, f x * (x r * z x - fderiv ℝ z x (PiLp.single 2 r (1 : ℝ))) ∂γ

/-- The Gaussian adjoint raises the one-dimensional Hermite index. -/
theorem hermiteFunction_adjoint (n : ℕ) (x : ℝ) :
    x * hermiteFunction n x - Real.sqrt (n : ℝ) * hermiteFunction (n - 1) x =
      Real.sqrt (n + 1 : ℝ) * hermiteFunction (n + 1) x := by
  have hd := (hasDerivAt_hermiteFunction n x).deriv
  have hd' := (((hermitePoly n).hasDerivAt x).div_const
    (Real.sqrt (n.factorial : ℝ))).deriv
  change deriv (hermiteFunction n) x = _ at hd'
  rw [hd] at hd'
  rw [hd']
  simp only [hermiteFunction]
  rw [sqrt_factorial_succ, hermitePoly_succ]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
  have hs : Real.sqrt (n + 1 : ℝ) ≠ 0 := by positivity
  have hf : Real.sqrt (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- The coordinate Gaussian adjoint raises the multivariate Hermite index. -/
theorem hermiteEuclidean_adjoint (a : Fin m → ℕ) (r : Fin m) (x : E) :
    x r * hermiteEuclidean a x - fderiv ℝ (hermiteEuclidean a) x (PiLp.single 2 r (1 : ℝ)) =
      Real.sqrt (a r + 1 : ℝ) * hermiteEuclidean (raiseIndex a r) x := by
  classical
  rw [fderiv_hermiteEuclidean]
  have hp (a : Fin m → ℕ) : hermiteEuclidean a x =
      hermiteFunction (a r) (x r) * ∏ s ∈ Finset.univ.erase r, hermiteFunction (a s) (x s) := by
    unfold hermiteEuclidean hermiteTensor
    exact (Finset.mul_prod_erase _ _ (Finset.mem_univ r)).symm
  have hl : (∏ s ∈ Finset.univ.erase r, hermiteFunction (lowerIndex a r s) (x s)) =
      ∏ s ∈ Finset.univ.erase r, hermiteFunction (a s) (x s) := by
    apply Finset.prod_congr rfl
    intro s hs
    simp only [lowerIndex, Function.update_of_ne (Finset.ne_of_mem_erase hs)]
  have hr : (∏ s ∈ Finset.univ.erase r, hermiteFunction (raiseIndex a r s) (x s)) =
      ∏ s ∈ Finset.univ.erase r, hermiteFunction (a s) (x s) := by
    apply Finset.prod_congr rfl
    intro s hs
    simp only [raiseIndex, Function.update_of_ne (Finset.ne_of_mem_erase hs)]
  rw [hp a, hp (lowerIndex a r), hp (raiseIndex a r), hl, hr]
  simp only [lowerIndex, Function.update_self, raiseIndex_self]
  have hh := congrArg (fun t : ℝ => t * ∏ s ∈ Finset.univ.erase r,
    hermiteFunction (a s) (x s)) (hermiteFunction_adjoint (a r) (x r))
  linarith

/-- A compact distributional gradient has the usual raising relation on all
Hermite coefficients. Coordinate products are L2, as holds for bounded fields. -/
theorem gradient_coefficients {f : E → ℝ} {D : Fin m → E → ℝ}
    (hf : MemLp f 2 γ) (hD : ∀ r, MemLp (D r) 2 γ)
    (hxf : ∀ r, MemLp (fun x => x r * f x) 2 γ) (hw : HasWeakGradient f D)
    (r : Fin m) (a : Fin m → ℕ) :
    gaussianCoeff ((hD r).toLp (D r)) a =
      Real.sqrt (a r + 1 : ℝ) * gaussianCoeff (hf.toLp f) (raiseIndex a r) := by
  classical
  let v : Fin m → E → ℝ := fun j x => if j = r then f x else 0
  have hv (j : Fin m) : MemLp (v j) 2 γ := by
    by_cases hj : j = r
    · simpa only [v, if_pos hj] using hf
    · simpa only [v, if_neg hj] using (memLp_const (0 : ℝ) (p := 2) (μ := γ))
  have hweak : ∀ z : E → ℝ, ContDiff ℝ ∞ z → HasCompactSupport z →
      (∫ x, (x r * f x - D r x) * z x ∂γ) =
        ∑ j, ∫ x, v j x * fderiv ℝ z x (PiLp.single 2 j (1 : ℝ)) ∂γ := by
    intro z hz hzc
    have hzL := hz.continuous.memLp_of_hasCompactSupport hzc (p := 2) (μ := γ)
    have hdzL : MemLp (fun x => fderiv ℝ z x (PiLp.single 2 r (1 : ℝ))) 2 γ :=
      ((hz.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hzc.fderiv_apply ℝ _) (p := 2)
    have he := hw r z hz hzc
    have hre : (fun x => f x * (x r * z x - fderiv ℝ z x (PiLp.single 2 r (1 : ℝ)))) =
        fun x => (x r * f x) * z x - f x * fderiv ℝ z x (PiLp.single 2 r (1 : ℝ)) := by
      funext x
      ring
    rw [hre] at he
    erw [integral_sub ((hxf r).integrable_mul hzL) (hf.integrable_mul hdzL)] at he
    have hvint (j : Fin m) : (∫ x, v j x * fderiv ℝ z x (PiLp.single 2 j (1 : ℝ)) ∂γ) =
        if j = r then (∫ x, f x * fderiv ℝ z x (PiLp.single 2 j (1 : ℝ)) ∂γ) else 0 := by
      by_cases hj : j = r <;> simp [v, hj]
    simp only [hvint, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [show (fun x => (x r * f x - D r x) * z x) =
      (fun x => (x r * f x) * z x - D r x * z x) by funext x; ring,
      ]
    erw [integral_sub ((hxf r).integrable_mul hzL) ((hD r).integrable_mul hzL)]
    simp only [Pi.mul_apply] at he ⊢
    linarith
  have he := weak_h1_testing ((hxf r).sub (hD r)) hv hweak (hermiteEuclidean a)
    (contDiff_hermiteEuclidean a) (memLp_hermiteEuclidean a) (memLp_hermiteEuclidean_deriv a)
  have hvint (j : Fin m) :
      (∫ x, v j x * fderiv ℝ (hermiteEuclidean a) x (PiLp.single 2 j (1 : ℝ)) ∂γ) =
        if j = r then (∫ x, f x * fderiv ℝ (hermiteEuclidean a) x (PiLp.single 2 j (1 : ℝ)) ∂γ) else 0 := by
    by_cases hj : j = r <;> simp [v, hj]
  simp only [hvint, Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.sub_apply] at he
  have htest := memLp_hermiteEuclidean (m := m) a
  have htestD := memLp_hermiteEuclidean_deriv (m := m) a r
  have hleft : (∫ x, (x r * f x - D r x) * hermiteEuclidean a x ∂γ) =
      (∫ x, x r * f x * hermiteEuclidean a x ∂γ) - ∫ x, D r x * hermiteEuclidean a x ∂γ := by
    simp_rw [sub_mul]
    exact integral_sub ((hxf r).integrable_mul htest) ((hD r).integrable_mul htest)
  rw [hleft] at he
  have hright : (∫ x, f x * (x r * hermiteEuclidean a x -
        fderiv ℝ (hermiteEuclidean a) x (PiLp.single 2 r (1 : ℝ))) ∂γ) =
      (∫ x, x r * f x * hermiteEuclidean a x ∂γ) -
        ∫ x, f x * fderiv ℝ (hermiteEuclidean a) x (PiLp.single 2 r (1 : ℝ)) ∂γ := by
    rw [show (fun x => f x * (x r * hermiteEuclidean a x -
        fderiv ℝ (hermiteEuclidean a) x (PiLp.single 2 r (1 : ℝ)))) =
        (fun x => x r * f x * hermiteEuclidean a x -
          f x * fderiv ℝ (hermiteEuclidean a) x (PiLp.single 2 r (1 : ℝ))) by
      funext x; ring]
    exact integral_sub ((hxf r).integrable_mul htest) (hf.integrable_mul htestD)
  simp_rw [hermiteEuclidean_adjoint, mul_left_comm (f _) (Real.sqrt _), integral_const_mul] at hright
  simp only [gaussianCoeff_toLp]
  linarith

/-- Full Gaussian H1 testing follows directly from distributional weak gradients. -/
theorem weak_h1_testing {H k : E → ℝ} {v K : Fin m → E → ℝ}
    (hH : MemLp H 2 γ) (hv : ∀ r, MemLp (v r) 2 γ)
    (hk : MemLp k 2 γ) (hK : ∀ r, MemLp (K r) 2 γ)
    (hxk : ∀ r, MemLp (fun x => x r * k x) 2 γ)
    (hw : ∀ z : E → ℝ, ContDiff ℝ ∞ z → HasCompactSupport z →
      (∫ x, H x * z x ∂γ) = ∑ r, ∫ x, v r x *
        fderiv ℝ z x (PiLp.single 2 r (1 : ℝ)) ∂γ)
    (hkweak : HasWeakGradient k K) :
    (∫ x, H x * k x ∂γ) = ∑ r, ∫ x, v r x * K r x ∂γ :=
  weak_testing_of_coefficients hH hv hk hK hw (gradient_coefficients hk hK hxk hkweak)

/-- Bounded Gaussian H1 fields automatically satisfy the coordinate-product
condition in the full weak-testing theorem. -/
theorem coordinate_mul_memLp {k : E → ℝ} (hk : MemLp k ⊤ γ) (r : Fin m) :
    MemLp (fun x => x r * k x) 2 γ := by
  have hx : MemLp (fun x : E => x r) 2 γ := by
    have he : hermiteEuclidean (raiseIndex (0 : Fin m → ℕ) r) = fun x : E => x r :=
      funext (hermiteEuclidean_raise_zero r)
    rw [← he]
    exact memLp_hermiteEuclidean _
  exact hk.mul hx

/-- A bounded weakly differentiable field is an admissible divergence test. -/
theorem weak_h1_testing_bounded {H k : E → ℝ} {v K : Fin m → E → ℝ}
    (hH : MemLp H 2 γ) (hv : ∀ r, MemLp (v r) 2 γ)
    (hk : MemLp k ⊤ γ) (hK : ∀ r, MemLp (K r) 2 γ)
    (hw : ∀ z : E → ℝ, ContDiff ℝ ∞ z → HasCompactSupport z →
      (∫ x, H x * z x ∂γ) = ∑ r, ∫ x, v r x *
        fderiv ℝ z x (PiLp.single 2 r (1 : ℝ)) ∂γ)
    (hkweak : HasWeakGradient k K) :
    (∫ x, H x * k x ∂γ) = ∑ r, ∫ x, v r x * K r x ∂γ :=
  weak_h1_testing hH hv (hk.mono_exponent le_top) hK (coordinate_mul_memLp hk) hw hkweak

end Submission.Obl.Root.GaussianH1Duality
