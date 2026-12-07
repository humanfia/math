import Mathlib

open Set Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound

lemma second_deriv_mul {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hg : ContDiffAt ℝ 2 g 0) :
    deriv (deriv (fun r => f r * g r)) 0 =
      deriv (deriv f) 0 * g 0 + 2 * deriv f 0 * deriv g 0 + f 0 * deriv (deriv g) 0 := by
  have h := iteratedDeriv_fun_mul hf hg
  norm_num [Finset.sum_range_succ, iteratedDeriv_succ, iteratedDeriv_zero] at h
  convert h using 1
  ring

lemma second_deriv_sub {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hg : ContDiffAt ℝ 2 g 0) :
    deriv (deriv (fun r => f r - g r)) 0 = deriv (deriv f) 0 - deriv (deriv g) 0 := by
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using iteratedDeriv_fun_sub hf hg

lemma second_deriv_add {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hg : ContDiffAt ℝ 2 g 0) :
    deriv (deriv (fun r => f r + g r)) 0 = deriv (deriv f) 0 + deriv (deriv g) 0 := by
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using iteratedDeriv_fun_add hf hg

lemma second_deriv_const_mul {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (c : ℝ) :
    deriv (deriv (fun r => c * f r)) 0 = c * deriv (deriv f) 0 := by
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using iteratedDeriv_const_mul c hf

lemma second_deriv_sqrt {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hf₀ : f 0 = 1) (hf₁ : deriv f 0 = 0) :
    deriv (deriv (fun r => Real.sqrt (f r))) 0 = deriv (deriv f) 0 / 2 := by
  have hs : ContDiffAt ℝ 2 Real.sqrt (f 0) := Real.contDiffAt_sqrt (by rw [hf₀]; norm_num)
  have hds : deriv Real.sqrt 1 = 1 / 2 := by
    simpa using (Real.hasDerivAt_sqrt (by norm_num : (1 : ℝ) ≠ 0)).deriv
  have h := iteratedDeriv_comp_two hs hf
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, hf₁, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_add, hf₀, hds] at h
  simpa only [Function.comp_def, div_eq_mul_inv, mul_comm, one_mul] using h

lemma determinant_density_jets {f g h : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) (hh : ContDiffAt ℝ 2 h 0)
    (hf₀ : f 0 = 1) (hg₀ : g 0 = 1) (hh₀ : h 0 = 0)
    (hf₁ : deriv f 0 = 0) (hg₁ : deriv g 0 = 0) (hh₁ : deriv h 0 = 0) :
    deriv (fun r => Real.sqrt (f r * g r - h r ^ 2)) 0 = 0 ∧
      deriv (deriv (fun r => Real.sqrt (f r * g r - h r ^ 2))) 0 =
        (deriv (deriv f) 0 + deriv (deriv g) 0) / 2 := by
  let q := fun r => f r * g r - h r * h r
  have hq : ContDiffAt ℝ 2 q 0 := (hf.mul hg).sub (hh.mul hh)
  have hq₀ : q 0 = 1 := by simp [q, hf₀, hg₀, hh₀]
  have hq₁ : deriv q 0 = 0 := by
    have hd := ((hf.differentiableAt (by norm_num)).hasDerivAt.mul
      (hg.differentiableAt (by norm_num)).hasDerivAt).sub
        ((hh.differentiableAt (by norm_num)).hasDerivAt.mul
          (hh.differentiableAt (by norm_num)).hasDerivAt)
    simpa only [q, Pi.mul_def, Pi.sub_def, hf₁, hg₁, hh₁, zero_mul, mul_zero,
      add_zero, sub_zero] using hd.deriv
  have hd : deriv (fun r => Real.sqrt (q r)) 0 = 0 := by
    rw [deriv_sqrt (hq.differentiableAt (by norm_num)) (by rw [hq₀]; norm_num), hq₁]
    simp
  have hd₂ := second_deriv_sqrt hq hq₀ hq₁
  have hq₂ : deriv (deriv q) 0 = deriv (deriv f) 0 + deriv (deriv g) 0 := by
    rw [second_deriv_sub (hf.mul hg) (hh.mul hh), second_deriv_mul hf hg, second_deriv_mul hh hh]
    simp only [hf₀, hg₀, hh₀, hf₁, hg₁, hh₁]
    ring
  rw [hq₂] at hd₂
  simpa only [q, pow_two] using And.intro hd hd₂

lemma length_density_jets {f g h : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) (hh : ContDiffAt ℝ 2 h 0)
    (hf₀ : f 0 = 1) (hg₀ : g 0 = 0) (hh₀ : h 0 = 1)
    (hf₁ : deriv f 0 = 0) (hg₁ : deriv g 0 = 0) (hh₁ : deriv h 0 = 0)
    {a b c : ℝ} (hac : a + c = 1) :
    deriv (fun r => Real.sqrt (a * f r + b * g r + c * h r)) 0 = 0 ∧
      deriv (deriv (fun r => Real.sqrt (a * f r + b * g r + c * h r))) 0 =
        (a * deriv (deriv f) 0 + b * deriv (deriv g) 0 + c * deriv (deriv h) 0) / 2 := by
  let q := fun r => a * f r + b * g r + c * h r
  have ha := (contDiffAt_const (c := a)).mul hf
  have hb := (contDiffAt_const (c := b)).mul hg
  have hc := (contDiffAt_const (c := c)).mul hh
  have hq : ContDiffAt ℝ 2 q 0 := (ha.add hb).add hc
  have hq₀ : q 0 = 1 := by simpa [q, hf₀, hg₀, hh₀] using hac
  have hq₁ : deriv q 0 = 0 := by
    have hd := (((hf.differentiableAt (by norm_num)).hasDerivAt.const_mul a).add
      ((hg.differentiableAt (by norm_num)).hasDerivAt.const_mul b)).add
        ((hh.differentiableAt (by norm_num)).hasDerivAt.const_mul c)
    simpa only [q, Pi.add_def, hf₁, hg₁, hh₁, mul_zero, add_zero] using hd.deriv
  have hd : deriv (fun r => Real.sqrt (q r)) 0 = 0 := by
    rw [deriv_sqrt (hq.differentiableAt (by norm_num)) (by rw [hq₀]; norm_num), hq₁]
    simp
  have hd₂ := second_deriv_sqrt hq hq₀ hq₁
  have hq₂ : deriv (deriv q) 0 =
      a * deriv (deriv f) 0 + b * deriv (deriv g) 0 + c * deriv (deriv h) 0 := by
    rw [second_deriv_add (ha.add hb) hc,
      second_deriv_add ha hb, second_deriv_const_mul hf,
      second_deriv_const_mul hg, second_deriv_const_mul hh]
  exact ⟨hd, hd₂.trans (congrArg (fun x : ℝ => x / 2) hq₂)⟩

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

lemma deriv_line {f : P → ℝ} {r : ℝ} (v : P) (hf : DifferentiableAt ℝ f (r • v)) :
    deriv (fun s : ℝ => f (s • v)) r = fderiv ℝ f (r • v) v := by
  have h := hf.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).smul_const v)
  simpa only [Function.comp_def, one_smul, id_eq] using h.deriv

lemma second_deriv_line {f : P → ℝ} (hf : ContDiffAt ℝ 2 f 0) (v : P) :
    deriv (deriv (fun r : ℝ => f (r • v))) 0 = fderiv ℝ (fderiv ℝ f) 0 v v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) 0 :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hl : HasDerivAt (fun r : ℝ => r • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hd' : HasFDerivAt (fun y => fderiv ℝ f y v)
      ((fderiv ℝ (fderiv ℝ f) 0).flip v) ((0 : ℝ) • v) := by
    simpa using hd.hasFDerivAt.clm_apply (hasFDerivAt_const v (0 : P))
  have hh := hd'.comp_hasDerivAt 0 hl
  have he : deriv (fun r : ℝ => f (r • v)) =ᶠ[𝓝 (0 : ℝ)]
      (fun r => fderiv ℝ f (r • v) v) := by
    have hline : Tendsto (fun r : ℝ => r • v) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ => r • v) := continuous_id.smul continuous_const
      simpa only [ContinuousAt, zero_smul] using
        hc.continuousAt (x := (0 : ℝ))
    filter_upwards [hline.eventually (hf.eventually (by norm_num))] with r hr
    exact deriv_line v (hr.differentiableAt (by norm_num))
  rw [he.deriv_eq]
  simpa only [Function.comp_def, one_smul, zero_smul, id_eq, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add] using hh.deriv

end Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound
