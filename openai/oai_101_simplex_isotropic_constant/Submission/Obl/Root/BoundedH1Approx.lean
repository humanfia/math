import Submission.Obl.Root.GaussianH1Polynomial

/-! Uniformly bounded smooth approximation of bounded Gaussian H1 functions. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators ContDiff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.GaussianH1Duality

open Submission.Obl.Entropy__gaussian_chaos_resolvent
open Submission.Obl.Entropy__gaussian_covariance_variational

lemma exists_smooth_clipping {C : ℝ} (hC : 0 ≤ C) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, |t| ≤ C → ψ t = t) ∧
      ∃ B R : ℝ, 0 ≤ B ∧ 0 ≤ R ∧ (∀ t, |ψ t| ≤ B) ∧ (∀ t, |deriv ψ t| ≤ R) := by
  let b : ContDiffBump (0 : ℝ) :=
    ⟨C+1,C+2,by linarith,by linarith⟩
  let ψ : ℝ → ℝ := fun t => b t*t
  have hs : ContDiff ℝ ∞ ψ := b.contDiff.mul contDiff_id
  have hk : HasCompactSupport ψ := b.hasCompactSupport.mul_right
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hs.continuous
  have hd : Continuous (deriv ψ) := ((contDiff_infty_iff_deriv.mp hs).2).continuous
  obtain ⟨R,hR⟩ := hk.deriv.exists_bound_of_continuous hd
  refine ⟨ψ,hs,?_,max B 0,max R 0,le_max_right _ _,le_max_right _ _,?_,?_⟩
  · intro t ht
    dsimp only [ψ]
    rw [b.one_of_mem_closedBall ?_,one_mul]
    simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using ht.trans (by dsimp [b]; linarith)
  · intro t
    exact (hB t).trans (le_max_left _ _)
  · intro t
    exact (hR t).trans (le_max_left _ _)

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E
local notation "Idx" => Fin m → ℕ

/-- Bounded weak H1 functions have smooth approximants with a common value
bound, almost-everywhere convergence and a common L2 gradient bound. -/
theorem exists_bounded_smooth_h1_approx {f : E → ℝ} {D : Fin m → E → ℝ}
    (hfm : AEStronglyMeasurable f γ) {C : ℝ} (hC : 0 ≤ C)
    (hfb : ∀ᵐ x ∂γ, |f x| ≤ C) (hD : ∀ r, MemLp (D r) 2 γ)
    (hw : HasWeakGradient f D) :
    ∃ p : ℕ → E → ℝ, (∀ n, ContDiff ℝ ∞ (p n)) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ n x, |p n x| ≤ B) ∧
      (∀ᵐ x ∂γ, Tendsto (fun n => p n x) atTop (𝓝 (f x))) ∧
      ∀ r, ∃ M : ℝ, 0 ≤ M ∧ ∀ n,
        MemLp (fun x => fderiv ℝ (p n) x (PiLp.single 2 r (1 : ℝ))) 2 γ ∧
        (∫ x, (fderiv ℝ (p n) x (PiLp.single 2 r (1 : ℝ)))^2 ∂γ) ≤ M := by
  classical
  have hftop : MemLp f ⊤ γ := memLp_top_of_bound hfm C hfb
  have hf : MemLp f 2 γ := hftop.mono_exponent le_top
  have hxf := coordinate_mul_memLp hftop
  have htm : TendstoInMeasure γ (fun s : Finset Idx => hermitePartial (hf.toLp f) s) atTop f :=
    (tendstoInMeasure_of_tendsto_Lp (tendsto_hermitePartial_Lp (hf.toLp f))).congr
      (fun s => (memLp_hermitePartial (hf.toLp f) s).coeFn_toLp) hf.coeFn_toLp
  obtain ⟨ns,_,hns⟩ := htm.exists_seq_tendsto_ae'
  obtain ⟨ψ,hψ,hψid,B,R,hB,hR,hψB,hψR⟩ := exists_smooth_clipping hC
  let q (n : ℕ) := hermitePartial (hf.toLp f) (ns n)
  let p (n : ℕ) (x : E) := ψ (q n x)
  have hq (n : ℕ) : ContDiff ℝ ∞ (q n) := contDiff_hermitePartial _ _
  have hp (n : ℕ) : ContDiff ℝ ∞ (p n) := hψ.comp (hq n)
  have hderiv (n : ℕ) (r : Fin m) (x : E) :
      fderiv ℝ (p n) x (PiLp.single 2 r (1 : ℝ)) =
        deriv ψ (q n x)*fderiv ℝ (q n) x (PiLp.single 2 r (1 : ℝ)) := by
    have hh := ((hψ.differentiable (by simp) (q n x)).hasDerivAt).comp_hasFDerivAt x
      ((hq n).differentiable (by simp) x).hasFDerivAt
    exact congrArg (fun D : E →L[ℝ] ℝ => D (PiLp.single 2 r (1 : ℝ))) hh.fderiv
  have hdL (n : ℕ) (r : Fin m) :
      MemLp (fun x => fderiv ℝ (p n) x (PiLp.single 2 r (1 : ℝ))) 2 γ := by
    have ha : MemLp (fun x => deriv ψ (q n x)) ⊤ γ := memLp_top_of_bound
      (((contDiff_infty_iff_deriv.mp hψ).2.continuous.comp (hq n).continuous).aestronglyMeasurable)
      R (Eventually.of_forall fun x => hψR (q n x))
    simp_rw [hderiv]
    exact ha.mul (memLp_hermitePartial_deriv (hf.toLp f) (ns n) r)
  refine ⟨p,hp,⟨B,hB,fun n x => hψB (q n x)⟩,?_,?_⟩
  · filter_upwards [hns,hfb] with x hx hfx
    simpa only [hψid (f x) hfx,p,q,Function.comp_def] using (hψ.continuous.tendsto (f x)).comp hx
  · intro r
    refine ⟨R^2*(∫ x, (D r x)^2 ∂γ),mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _),fun n => ⟨hdL n r,?_⟩⟩
    have hi := (memLp_hermitePartial_deriv (hf.toLp f) (ns n) r).integrable_sq
    calc
      _ ≤ ∫ x, R^2*(fderiv ℝ (q n) x (PiLp.single 2 r (1 : ℝ)))^2 ∂γ := by
        apply integral_mono (hdL n r).integrable_sq (hi.const_mul _) fun x => ?_
        rw [hderiv,mul_pow]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        nlinarith [hψR (q n x),sq_abs (deriv ψ (q n x)),abs_nonneg (deriv ψ (q n x))]
      _ = R^2*(∫ x, (fderiv ℝ (q n) x (PiLp.single 2 r (1 : ℝ)))^2 ∂γ) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (integral_hermitePartial_deriv_sq_le hf hD hxf hw (ns n) r) (sq_nonneg _)

end Submission.Obl.Root.GaussianH1Duality
