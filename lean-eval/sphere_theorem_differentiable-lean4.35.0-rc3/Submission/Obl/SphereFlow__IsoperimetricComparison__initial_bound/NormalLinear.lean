import Submission.Obl.SphereFlow__PoissonSurface__green_identity.LinAlg
import Submission.Obl.SphereFlow__PoissonSurface__weak_solution.Ellipticity

open Set

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A positive definite form on a plane admits Euclidean coordinates. -/
theorem exists_plane_normalizing_equiv (hdim : Module.finrank ℝ E = 2)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hsym : ∀ x y, B x y = B y x)
    (hpos : ∀ x, x ≠ 0 → 0 < B x x) :
    ∃ L : (ℝ × ℝ) ≃L[ℝ] E, ∀ a b : ℝ × ℝ,
      B (L a) (L b) = a.1 * b.1 + a.2 * b.2 := by
  obtain ⟨u, v, huv⟩ :=
    Submission.Obl.SphereFlow__PoissonSurface__green_identity.exists_isON hdim hsym hpos
  let A : (ℝ × ℝ) →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v
  have hA (a : ℝ × ℝ) : A a = a.1 • u + a.2 • v := rfl
  have he (a b : ℝ × ℝ) : B (A a) (A b) = a.1 * b.1 + a.2 * b.2 := by
    simp only [hA, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      huv.1, huv.2.1, huv.2.2, hsym v u]
    ring
  have hi : Function.Injective A := by
    intro a b hab
    have hz : A (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hzero := he (a - b) (a - b)
    simp only [hz, map_zero] at hzero
    change 0 = (a.1-b.1)*(a.1-b.1)+(a.2-b.2)*(a.2-b.2) at hzero
    have hf : a.1 = b.1 := by
      nlinarith [sq_nonneg (a.1-b.1), sq_nonneg (a.2-b.2)]
    have hs : a.2 = b.2 := by
      simp only [hf, sub_self, zero_mul, zero_add] at hzero
      nlinarith
    exact Prod.ext hf hs
  have hd : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ E := by simpa using hdim.symm
  let L : (ℝ × ℝ) ≃L[ℝ] E := (LinearEquiv.ofBijective A.toLinearMap
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩).toContinuousLinearEquiv
  exact ⟨L, he⟩

/-- Coercivity controls every choice of orthonormal coordinates uniformly. -/
theorem normalizing_equiv_norm_le (B : E →L[ℝ] E →L[ℝ] ℝ)
    (L : (ℝ × ℝ) ≃L[ℝ] E) (hL : ∀ a b, B (L a) (L b) = a.1 * b.1 + a.2 * b.2)
    {c : ℝ} (hc : 0 < c) (hcoer : ∀ v, c * ‖v‖ ^ 2 ≤ B v v) :
    ‖(L : (ℝ × ℝ) →L[ℝ] E)‖ ≤ 2 / Real.sqrt c := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  change ‖L a‖ ≤ _
  have hq := hcoer (L a)
  rw [hL] at hq
  have hfst : a.1 ^ 2 ≤ ‖a‖ ^ 2 := by
    exact (sq_le_sq).mpr (by simpa only [Real.norm_eq_abs, abs_norm] using norm_fst_le a)
  have hsnd : a.2 ^ 2 ≤ ‖a‖ ^ 2 := by
    exact (sq_le_sq).mpr (by simpa only [Real.norm_eq_abs, abs_norm] using norm_snd_le a)
  have hs : (‖L a‖ * Real.sqrt c) ^ 2 ≤ (2 * ‖a‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc.le]
    nlinarith
  have hb : ‖L a‖ * Real.sqrt c ≤ 2 * ‖a‖ :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp hs
  have hdiv := (le_div_iff₀ (Real.sqrt_pos.mpr hc)).mpr hb
  convert hdiv using 1 <;> (first | rfl | ring)

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
