import Submission.Lib.IHarmCalculus

open Set Filter
open scoped Topology

namespace Submission.Obl.iharm_contact_initial_slopes

open Submission.Lib.IHarmCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A smooth temporal test lifted with the quadratic envelope's spatial cost. -/
noncomputable def parabolicTest (ψ : ℝ → ℝ) (x : E) (t : ℝ) (w : E × ℝ) : ℝ :=
  ψ (w.2 - t) + ‖w.1 - x‖ ^ 2 / (2 * (w.2 - t))

theorem parabolicTest_contDiffAt {ψ : ℝ → ℝ} {x : E} {t : ℝ} {z : E × ℝ}
    (ht : z.2 - t ≠ 0) (hψ : ContDiffAt ℝ 2 ψ (z.2 - t)) :
    ContDiffAt ℝ 2 (parabolicTest ψ x t) z := by
  apply (hψ.comp z (contDiffAt_snd.sub contDiffAt_const)).add
  exact ((contDiffAt_fst.sub contDiffAt_const).norm_sq ℝ).div
    (contDiffAt_const.mul (contDiffAt_snd.sub contDiffAt_const)) (mul_ne_zero two_ne_zero ht)

theorem parabolicTest_horizontal_deriv {ψ : ℝ → ℝ} {x : E} {t : ℝ} {z : E × ℝ}
    (ht : z.2 - t ≠ 0) (hψ : ContDiffAt ℝ 2 ψ (z.2 - t)) :
    (fderiv ℝ (parabolicTest ψ x t) z).comp (ContinuousLinearMap.inl ℝ E ℝ) =
      innerSL ℝ ((z.2 - t)⁻¹ • (z.1 - x)) := by
  have hp := parabolicTest_contDiffAt (x := x) ht hψ
  have hcomp := fderiv_affine_comp (φ := parabolicTest ψ x t)
    (ContinuousLinearMap.inl ℝ E ℝ) (0, z.2) z.1
    (show DifferentiableAt ℝ (parabolicTest ψ x t)
      ((ContinuousLinearMap.inl ℝ E ℝ) z.1 + (0, z.2)) by
        simpa using hp.differentiableAt (by norm_num))
  have hh := ((hasFDerivAt_id z.1).sub_const x).norm_sq
  have hh' := (hasFDerivAt_const (ψ (z.2 - t)) z.1).add
    (hh.const_mul (2 * (z.2 - t))⁻¹)
  have hh'' : fderiv ℝ (fun y : E => parabolicTest ψ x t (y, z.2)) z.1 =
      (2 * (z.2 - t))⁻¹ • (2 • innerSL ℝ (z.1 - x)) := by
    convert hh'.fderiv using 1
    · congr 1
      funext y
      simp [parabolicTest, div_eq_mul_inv, mul_comm]
    · ext h
      simp
  have hcomp' : fderiv ℝ (fun y : E => parabolicTest ψ x t (y, z.2)) z.1 =
      (fderiv ℝ (parabolicTest ψ x t) z).comp (ContinuousLinearMap.inl ℝ E ℝ) := by
    simpa using hcomp
  rw [← hcomp', hh'']
  ext h
  simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, real_inner_smul_left,
    smul_eq_mul]
  field_simp
  simp [two_smul, two_mul]

private theorem deriv2_add_linear {g : ℝ → ℝ} {s : ℝ}
    (hg : ContDiffAt ℝ 2 g s) (C : ℝ) :
    deriv (deriv (fun h => g (s + h) + (s + h) * C)) 0 = deriv (deriv g) s := by
  have heq : deriv (fun h => g (s + h) + (s + h) * C) =ᶠ[𝓝 0]
      fun h => deriv g (s + h) + C := by
    have ht : Tendsto (fun h : ℝ => s + h) (𝓝 0) (𝓝 s) := by
      simpa only [Pi.add_def, add_zero] using (continuousAt_const.add continuousAt_id :
        ContinuousAt (fun h : ℝ => s + h) 0).tendsto
    filter_upwards [ht.eventually (hg.eventually (by norm_num))] with h hh
    have hg' : DifferentiableAt ℝ (fun u : ℝ => g (s + u)) h :=
      (hh.differentiableAt (by norm_num)).comp h (by fun_prop)
    rw [deriv_fun_add hg' (by fun_prop), deriv_comp_const_add]
    have hd := (((hasDerivAt_id h).const_add s).mul_const C).deriv
    simpa using hd
  rw [heq.deriv_eq, deriv_add_const, deriv_comp_const_add]
  simp

/-- The spatial cost has zero second variation in the direction `(∇ₓφ,1)`. -/
theorem parabolicTest_hessian {ψ : ℝ → ℝ} {x : E} {t : ℝ} {z : E × ℝ}
    (ht : z.2 - t ≠ 0) (hψ : ContDiffAt ℝ 2 ψ (z.2 - t)) :
    fderiv ℝ (fderiv ℝ (parabolicTest ψ x t)) z
      ((z.2 - t)⁻¹ • (z.1 - x), 1) ((z.2 - t)⁻¹ • (z.1 - x), 1) =
      deriv (deriv ψ) (z.2 - t) := by
  let s := z.2 - t
  let q : E := s⁻¹ • (z.1 - x)
  have hs : s ≠ 0 := ht
  have hqs : s • q = z.1 - x := by simp [q, hs]
  rw [← deriv2_affine_line z (q, 1) (parabolicTest_contDiffAt ht hψ)]
  have heq : (fun h : ℝ => parabolicTest ψ x t (z + h • (q, 1))) =ᶠ[𝓝 0]
      fun h => ψ (s + h) + (s + h) * (‖q‖ ^ 2 / 2) := by
    have ht' : ∀ᶠ h : ℝ in 𝓝 0, s + h ≠ 0 := by
      have hcont : ContinuousAt (fun h : ℝ => s + h) 0 :=
        continuousAt_const.add continuousAt_id
      have h0 : (fun h : ℝ => s + h) 0 ≠ 0 := by
        show s + 0 ≠ 0
        rw [add_zero]
        exact hs
      exact hcont.eventually_ne h0
    filter_upwards [ht'] with h hh
    have hzq : z.1 + h • q - x = (s + h) • q := by
      rw [add_smul, hqs]
      abel
    simp only [parabolicTest, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, mul_one]
    rw [show z.2 + h - t = s + h by dsimp [s]; ring, hzq]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
    <;> ring
  rw [heq.deriv.deriv_eq]
  exact deriv2_add_linear hψ _

end Submission.Obl.iharm_contact_initial_slopes
