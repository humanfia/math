import Submission.Obl.Root.GaussianWeakCurl

open MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.GaussianH1Duality

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E
local notation "e" => fun r : Fin m => (PiLp.single 2 r (1 : ℝ) : E)

lemma adjointTest_mul {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (r : Fin m) (x : E) :
    adjointTest r (fun y => f y*g y) x =
      adjointTest r f x*g x-f x*fderiv ℝ g x (e r) := by
  unfold adjointTest
  erw [fderiv_mul (hf x) (hg x)]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,adjointTest]
  ring

/-- Distributional curl identities may be tested against a compact smooth
factor times an arbitrary bounded Gaussian H1 function. -/
theorem curl_h1_testing {A B : E → ℝ} (hA : MemLp A 2 γ) (hB : MemLp B 2 γ)
    (a b : Fin m)
    (hcurl : ∀ z : E → ℝ, ContDiff ℝ ∞ z → HasCompactSupport z →
      (∫ x, A x*adjointTest b z x ∂γ) = ∫ x, B x*adjointTest a z x ∂γ)
    {k : E → ℝ} {K : Fin m → E → ℝ} (hk : MemLp k ⊤ γ)
    (hK : ∀ r, MemLp (K r) 2 γ) (hwk : HasWeakGradient k K)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    (∫ x, (A x*adjointTest b χ x-B x*adjointTest a χ x)*k x ∂γ) =
      (∫ x, χ x*A x*K b x ∂γ) - ∫ x, χ x*B x*K a x ∂γ := by
  classical
  let H : E → ℝ := fun x => A x*adjointTest b χ x-B x*adjointTest a χ x
  let v : Fin m → E → ℝ := fun r x =>
    (if r=b then χ x*A x else 0)-(if r=a then χ x*B x else 0)
  have hχtop : MemLp χ ⊤ γ := hχ.continuous.memLp_of_hasCompactSupport hχc
  have hAdj (r : Fin m) : MemLp (adjointTest r χ) ⊤ γ :=
    (contDiff_adjointTest hχ r).continuous.memLp_of_hasCompactSupport (hasCompactSupport_adjointTest hχc r)
  have hHA : MemLp (fun x => A x*adjointTest b χ x) 2 γ := (hAdj b).mul hA
  have hHB : MemLp (fun x => B x*adjointTest a χ x) 2 γ := (hAdj a).mul hB
  have hH : MemLp H 2 γ := hHA.sub hHB
  have hVA : MemLp (fun x => χ x*A x) 2 γ := hA.mul hχtop
  have hVB : MemLp (fun x => χ x*B x) 2 γ := hB.mul hχtop
  have hv (r : Fin m) : MemLp (v r) 2 γ := by
    by_cases hb : r=b
    · by_cases ha : r=a
      · simpa only [v,if_pos hb,if_pos ha,Pi.sub_def] using hVA.sub hVB
      · simpa only [v,if_pos hb,if_neg ha,sub_zero] using hVA
    · by_cases ha : r=a
      · simpa only [v,if_neg hb,if_pos ha,zero_sub,Pi.neg_def] using hVB.neg
      · simp only [v,if_neg hb,if_neg ha,sub_self]
        exact memLp_const 0
  have hsum {Z : Fin m → E → ℝ} (hZ : ∀ r, MemLp (Z r) 2 γ) :
      (∑ r, ∫ x, v r x*Z r x ∂γ) =
        (∫ x, χ x*A x*Z b x ∂γ)-(∫ x, χ x*B x*Z a x ∂γ) := by
    have he (r : Fin m) : (∫ x, v r x*Z r x ∂γ) =
        (if r=b then ∫ x, χ x*A x*Z r x ∂γ else 0) -
        (if r=a then ∫ x, χ x*B x*Z r x ∂γ else 0) := by
      by_cases hb : r=b
      · by_cases ha : r=a
        · simp only [v,if_pos hb,if_pos ha,sub_mul]
          exact integral_sub (hVA.integrable_mul (hZ r)) (hVB.integrable_mul (hZ r))
        · simp only [v,if_pos hb,if_neg ha,sub_zero]
      · by_cases ha : r=a
        · simp only [v,if_neg hb,if_pos ha,zero_sub,neg_mul,integral_neg]
        · simp only [v,if_neg hb,if_neg ha,sub_self,zero_mul,integral_zero]
    simp_rw [he]
    rw [Finset.sum_sub_distrib]
    simp
  have hweak : ∀ z : E → ℝ, ContDiff ℝ ∞ z → HasCompactSupport z →
      (∫ x, H x*z x ∂γ) = ∑ r, ∫ x, v r x*fderiv ℝ z x (e r) ∂γ := by
    intro z hz hzc
    have hzL : MemLp z 2 γ := hz.continuous.memLp_of_hasCompactSupport hzc
    have hdzL (r : Fin m) : MemLp (fun x => fderiv ℝ z x (e r)) 2 γ :=
      ((hz.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hzc.fderiv_apply ℝ _) (p := 2)
    have hh := hcurl (fun x => χ x*z x) (hχ.mul hz) hχc.mul_right
    simp_rw [adjointTest_mul (hχ.differentiable (by simp)) (hz.differentiable (by simp))] at hh
    have haeq : (fun x => A x*(adjointTest b χ x*z x-χ x*fderiv ℝ z x (e b))) =
        fun x => (A x*adjointTest b χ x)*z x-(χ x*A x)*fderiv ℝ z x (e b) := by funext x; ring
    have hbeq : (fun x => B x*(adjointTest a χ x*z x-χ x*fderiv ℝ z x (e a))) =
        fun x => (B x*adjointTest a χ x)*z x-(χ x*B x)*fderiv ℝ z x (e a) := by funext x; ring
    rw [haeq,hbeq] at hh
    erw [integral_sub (hHA.integrable_mul hzL) (hVA.integrable_mul (hdzL b)),
      integral_sub (hHB.integrable_mul hzL) (hVB.integrable_mul (hdzL a))] at hh
    rw [hsum hdzL]
    change (∫ x, (A x*adjointTest b χ x-B x*adjointTest a χ x)*z x ∂γ) = _
    simp_rw [sub_mul]
    erw [integral_sub (hHA.integrable_mul hzL) (hHB.integrable_mul hzL)]
    simp only [Pi.mul_apply] at hh ⊢
    linarith
  have hh := weak_h1_testing_bounded hH hv hk hK hweak hwk
  simpa only [hsum hK] using hh

end Submission.Obl.Root.GaussianH1Duality
