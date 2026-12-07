import Submission.Obl.Root.GaussianWeakCurlTest

open MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.GaussianH1Duality

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E
local notation "e" => fun r : Fin m => (PiLp.single 2 r (1 : ℝ) : E)

lemma memLp_partial_test {z : E → ℝ} (hz : ContDiff ℝ ∞ z)
    (hzc : HasCompactSupport z) (r : Fin m) :
    MemLp (fun x => fderiv ℝ z x (e r)) ⊤ γ :=
  ((hz.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hzc.fderiv_apply ℝ _)

/-- Localization of a weak derivative by a compact smooth function. -/
lemma weak_gradient_mul_smooth {f : E → ℝ} {D : Fin m → E → ℝ}
    (hf : MemLp f 2 γ) (hD : ∀ r, MemLp (D r) 2 γ) (hw : HasWeakGradient f D)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    HasWeakGradient (fun x => f x*χ x)
      (fun r x => D r x*χ x+f x*fderiv ℝ χ x (e r)) := by
  intro r z hz hzc
  have hχL : MemLp χ ⊤ γ := hχ.continuous.memLp_of_hasCompactSupport hχc
  have hzL : MemLp z 2 γ := hz.continuous.memLp_of_hasCompactSupport hzc
  have hdzL : MemLp (adjointTest r z) 2 γ :=
    (contDiff_adjointTest hz r).continuous.memLp_of_hasCompactSupport (hasCompactSupport_adjointTest hzc r)
  have h1 : MemLp (fun x => D r x*χ x) 2 γ := hχL.mul (hD r)
  have h2 : MemLp (fun x => f x*fderiv ℝ χ x (e r)) 2 γ := (memLp_partial_test hχ hχc r).mul hf
  have h3 : MemLp (fun x => f x*χ x) 2 γ := hχL.mul hf
  have hh := hw r (fun x => z x*χ x) (hz.mul hχ) hzc.mul_right
  change (∫ x, D r x*(z x*χ x) ∂γ) = ∫ x, f x*adjointTest r (fun y => z y*χ y) x ∂γ at hh
  simp_rw [adjointTest_mul (hz.differentiable (by simp)) (hχ.differentiable (by simp))] at hh
  have he : (fun x => f x*(adjointTest r z x*χ x-z x*fderiv ℝ χ x (e r))) =
      fun x => (f x*χ x)*adjointTest r z x-(f x*fderiv ℝ χ x (e r))*z x := by funext x; ring
  rw [he] at hh
  erw [integral_sub (h3.integrable_mul hdzL) (h2.integrable_mul hzL)] at hh
  change (∫ x, (D r x*χ x+f x*fderiv ℝ χ x (e r))*z x ∂γ) =
    ∫ x, (f x*χ x)*adjointTest r z x ∂γ
  simp_rw [add_mul]
  erw [integral_add (h1.integrable_mul hzL) (h2.integrable_mul hzL)]
  have he' : (fun x => D r x*(z x*χ x)) = fun x => (D r x*χ x)*z x := by funext x; ring
  rw [he'] at hh
  simp only [Pi.mul_apply] at hh ⊢
  linarith

/-- The adjoint identity for a bounded H1 field can be tested by any H1 field
whose coordinate products belong to L2. -/
lemma gradient_h1_testing {f k : E → ℝ} {D K : Fin m → E → ℝ}
    (hf : MemLp f ⊤ γ) (hD : ∀ r, MemLp (D r) 2 γ) (hwf : HasWeakGradient f D)
    (hk : MemLp k 2 γ) (hK : ∀ r, MemLp (K r) 2 γ)
    (hxk : ∀ r, MemLp (fun x => x r*k x) 2 γ) (hwk : HasWeakGradient k K) (r : Fin m) :
    (∫ x, D r x*k x ∂γ) = ∫ x, f x*(x r*k x-K r x) ∂γ := by
  classical
  let v : Fin m → E → ℝ := fun j x => if j=r then f x else 0
  have hf2 : MemLp f 2 γ := hf.mono_exponent le_top
  have hxf := coordinate_mul_memLp hf r
  have hv (j : Fin m) : MemLp (v j) 2 γ := by
    by_cases hj : j=r
    · simpa [v,hj] using hf2
    · simpa [v,hj] using (memLp_const (0 : ℝ) (p := 2) (μ := γ))
  have hsum (Z : Fin m → E → ℝ) : (∑ j, ∫ x, v j x*Z j x ∂γ) = ∫ x, f x*Z r x ∂γ := by
    have he (j : Fin m) : (∫ x, v j x*Z j x ∂γ) = if j=r then ∫ x, f x*Z j x ∂γ else 0 := by
      by_cases hj : j=r <;> simp [v,hj]
    simp_rw [he]
    simp
  have hweak : ∀ z : E → ℝ, ContDiff ℝ ∞ z → HasCompactSupport z →
      (∫ x, (x r*f x-D r x)*z x ∂γ) = ∑ j, ∫ x, v j x*fderiv ℝ z x (e j) ∂γ := by
    intro z hz hzc
    have hzL : MemLp z 2 γ := hz.continuous.memLp_of_hasCompactSupport hzc
    have hdzL := (memLp_partial_test hz hzc r).mono_exponent (p := 2) le_top
    have hh := hwf r z hz hzc
    have he : (fun x => f x*(x r*z x-fderiv ℝ z x (e r))) =
        fun x => (x r*f x)*z x-f x*fderiv ℝ z x (e r) := by funext x; ring
    rw [he] at hh
    erw [integral_sub (hxf.integrable_mul hzL) (hf2.integrable_mul hdzL)] at hh
    rw [hsum]
    simp_rw [sub_mul]
    erw [integral_sub (hxf.integrable_mul hzL) ((hD r).integrable_mul hzL)]
    simp only [Pi.mul_apply] at hh ⊢
    linarith
  have hh := weak_h1_testing (hxf.sub (hD r)) hv hk hK hxk hweak hwk
  rw [hsum] at hh
  change (∫ x, (x r*f x-D r x)*k x ∂γ) = _ at hh
  simp_rw [sub_mul] at hh
  erw [integral_sub (hxf.integrable_mul hk) ((hD r).integrable_mul hk)] at hh
  simp_rw [mul_sub]
  erw [integral_sub (hf2.integrable_mul (hxk r)) (hf2.integrable_mul (hK r))]
  have he : (fun x => f x*(x r*k x)) = fun x => (x r*f x)*k x := by funext x; ring
  simp only [Pi.mul_apply] at hh ⊢
  rw [he]
  linarith

/-- The product rule for a bounded H1 field and an arbitrary L2 H1 field.
The resulting derivative is integrable; it need not belong to L2. -/
theorem weak_gradient_mul {f g : E → ℝ} {D G : Fin m → E → ℝ}
    (hf : MemLp f ⊤ γ) (hD : ∀ r, MemLp (D r) 2 γ) (hwf : HasWeakGradient f D)
    (hg : MemLp g 2 γ) (hG : ∀ r, MemLp (G r) 2 γ) (hwg : HasWeakGradient g G) :
    HasWeakGradient (fun x => f x*g x) (fun r x => D r x*g x+f x*G r x) := by
  intro r z hz hzc
  have hzL : MemLp z ⊤ γ := hz.continuous.memLp_of_hasCompactSupport hzc
  have hk : MemLp (fun x => g x*z x) 2 γ := hzL.mul hg
  have hK (s : Fin m) : MemLp (fun x => G s x*z x+g x*fderiv ℝ z x (e s)) 2 γ :=
    (hzL.mul (hG s)).add ((memLp_partial_test hz hzc s).mul hg)
  have hxk (s : Fin m) : MemLp (fun x => x s*(g x*z x)) 2 γ := by
    have hxs : MemLp (fun x : E => x s*z x) ⊤ γ :=
      ((EuclideanSpace.proj s).continuous.mul hz.continuous).memLp_of_hasCompactSupport hzc.mul_left
    have hprod : MemLp (fun x => g x*(x s*z x)) 2 γ := hxs.mul hg
    convert! hprod using 1
    funext x
    ring
  have hh := gradient_h1_testing hf hD hwf hk hK hxk (weak_gradient_mul_smooth hg hG hwg hz hzc) r
  have hf2 := hf.mono_exponent (p := 2) le_top
  have hfg : MemLp (fun x => f x*g x) 2 γ := hg.mul hf
  have hDz : MemLp (fun x => D r x*z x) 2 γ := hzL.mul (hD r)
  have hfG : MemLp (fun x => f x*G r x) 2 γ := (hG r).mul hf
  have hz2 := hzL.mono_exponent (p := 2) le_top
  have hAdj : MemLp (adjointTest r z) 2 γ :=
    (contDiff_adjointTest hz r).continuous.memLp_of_hasCompactSupport (hasCompactSupport_adjointTest hzc r)
  have he : (fun x => f x*(x r*(g x*z x)-(G r x*z x+g x*fderiv ℝ z x (e r)))) =
      fun x => (f x*g x)*adjointTest r z x-(f x*G r x)*z x := by
    funext x
    dsimp [adjointTest]
    ring
  rw [he] at hh
  erw [integral_sub (hfg.integrable_mul hAdj) (hfG.integrable_mul hz2)] at hh
  change (∫ x, (D r x*g x+f x*G r x)*z x ∂γ) = ∫ x, (f x*g x)*adjointTest r z x ∂γ
  have he' : (fun x => (D r x*g x+f x*G r x)*z x) =
      fun x => D r x*(g x*z x)+(f x*G r x)*z x := by funext x; ring
  rw [he']
  erw [integral_add ((hD r).integrable_mul hk) (hfG.integrable_mul hz2)]
  simp only [Pi.mul_apply] at hh ⊢
  linarith

end Submission.Obl.Root.GaussianH1Duality
