import Submission.Lib.CliffordStationary.Symmetry

/-! # Variation by a multiple of the profile -/
open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordJacobi Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordStationary
open CliffordPolynomial (jacobi)
open CliffordSamples (commute_dot)
variable {H V : Profile} {p : Point} {a : ℝ}

variable {F : Profile}

theorem dir_mul (hf : DifferentiableAt ℝ F p) (hh : DifferentiableAt ℝ H p) (v : Point) :
    dir v (F*H) p = F p * dir v H p + H p * dir v F p := by
  rw [dir,fderiv_mul hf hh,add_apply,smul_apply,smul_apply]
  rfl

theorem dir_mul_zero (hf : ContDiffAt ℝ ∞ F p) (hh : ContDiffAt ℝ ∞ H p)
    (hz : H p = 0) (v : Point) : dir v (F*H) p = F p * dir v H p := by
  rw [dir_mul (hf.differentiableAt (by simp)) (hh.differentiableAt (by simp)),hz,zero_mul,add_zero]

theorem dir2_mul_zero (hf : ContDiffAt ℝ ∞ F p) (hh : ContDiffAt ℝ ∞ H p)
    (hz : H p = 0) (v : Point) (ht : dir v H p = 0) :
    dir v (dir v (F*H)) p = F p * dir v (dir v H) p := by
  have he : dir v (F*H) =ᶠ[𝓝 p] F * dir v H + H * dir v F := by
    filter_upwards [near_diff hf,near_diff hh] with q h₁ h₂ using dir_mul h₁ h₂ v
  have dh := hh.differentiableAt (by simp)
  have df := hf.differentiableAt (by simp)
  have dvh := (dir_smooth hh v).differentiableAt (by simp)
  have dvf := (dir_smooth hf v).differentiableAt (by simp)
  rw [dir,he.fderiv_eq,fderiv_add (df.mul dvh) (dh.mul dvf),add_apply]
  change dir v (F * dir v H) p + dir v (H * dir v F) p = _
  rw [dir_mul df dvh,dir_mul dh dvf,hz,ht]
  ring

/-- At a zero, multiplying the defining function produces exactly three
times the frozen residual, with no derivatives of the multiplier left. -/
theorem linear_mul_zero (hf : ContDiffAt ℝ ∞ F p) (hh : ContDiffAt ℝ ∞ H p)
    (hz : H p = 0) : linear H (F*H) p = 3 * F p * equation 0 H p := by
  have hg : gx (F*H) p = F p • gx H p := funext fun i => dir_mul_zero hf hh hz (space i)
  have hs : ds (F*H) p = F p * ds H p := dir_mul_zero hf hh hz timeDir
  have ht : 2 * trilinear H H (F*H) p = F p * (2 * trilinear H H H p) := by
    rw [trilinear_trace H (show ContDiffAt ℝ ∞ (F*H) p from hf.mul hh),trilinear_trace H hh,hs,mul_add]
    simp only [dir2_mul_zero hf hh hz _ (tanVec_zero H p _ _), Finset.mul_sum]
    ring
  rw [linear_normal hg,equation_eq hh]
  linear_combination ht/2

/-- The multiplier changes the moving-zero equation by an explicit zeroth
order term. This vanishes identically along solutions. -/
theorem jacobi_adjust (hf : ContDiffAt ℝ ∞ F p) (hh : ContDiffAt ℝ ∞ H p)
    (hv : ContDiffAt ℝ ∞ V p) (hz : H p = 0) :
    jacobi H (V + F*H) p = jacobi H V p + 3 * F p * (Q H p * equation 0 H p) := by
  have ha := linear_add_smul H hv (show ContDiffAt ℝ ∞ (F*H) p from hf.mul hh) 1
  rw [one_smul,one_mul,linear_mul_zero hf hh hz] at ha
  delta jacobi
  rw [ha,Pi.add_apply,Pi.mul_apply,hz]
  ring

theorem jacobi_vanish (H : Profile) (hv : V =ᶠ[𝓝 p] 0) : jacobi H V p = 0 := by
  have hd (v : Point) : dir v V =ᶠ[𝓝 p] 0 := by
    filter_upwards [hv.fderiv (𝕜 := ℝ)] with q hq
    rw [dir,hq]
    simp
  have hg : gx V p = (0 : ℝ) • gx H p := by
    rw [zero_smul]
    exact funext fun i => (hd (space i)).eq_of_nhds
  have hs : ds V p = 0 := (hd timeDir).eq_of_nhds
  have hx (i j : Idx) : dxx V p i j = 0 := by
    rw [dxx,dir,(hd _).fderiv_eq]
    simp
  delta jacobi
  rw [linear_normal hg,hv.eq_of_nhds]
  delta trilinear contraction
  simp [hx,hs]

theorem gx_smooth (hh : ContDiffAt ℝ ∞ H p) : ContDiffAt ℝ ∞ (gx H) p :=
  contDiffAt_pi.mpr fun i => dir_smooth hh (space i)

theorem Q_smooth (hh : ContDiffAt ℝ ∞ H p) : ContDiffAt ℝ ∞ (Q H) p := by
  delta Q dot
  exact ContDiffAt.sum fun i _ => (dir_smooth hh (space i)).mul (dir_smooth hh (space i))

theorem R_smooth (hh : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ H q) : ContDiffAt ℝ ∞ (R H) p :=
  (deriv_smooth (smooth_eqn hh)).clm_apply ((gx_smooth hh.self_of_nhds).prodMk contDiffAt_const)

theorem trilinear_smooth (hh : ContDiffAt ℝ ∞ H p) (hv : ContDiffAt ℝ ∞ V p)
    (hf : ContDiffAt ℝ ∞ F p) : ContDiffAt ℝ ∞ (trilinear H V F) p := by
  have hs (i : Idx) : ContDiffAt ℝ ∞ (fun q => gx H q i) p := dir_smooth hh (space i)
  have ht (i : Idx) : ContDiffAt ℝ ∞ (fun q => gx V q i) p := dir_smooth hv (space i)
  have hd (i j : Idx) : ContDiffAt ℝ ∞ (fun q => dxx F q i j) p :=
    dir_smooth (dir_smooth hf _) _
  delta trilinear contraction dot
  apply ContDiffAt.add
  · apply ContDiffAt.sum
    intro i _
    apply ContDiffAt.sum
    intro j _
    exact (hs i).mul (((ht i).mul (hd j j)).sub ((ht j).mul (hd j i)))
  · exact (contDiffAt_const.mul (ContDiffAt.sum fun i _ => (hs i).mul (ht i))).mul
      (dir_smooth hf timeDir)

theorem jacobi_smooth (hh : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ H q) (hv : ContDiffAt ℝ ∞ V p) :
    ContDiffAt ℝ ∞ (jacobi H V) p := by
  have h := hh.self_of_nhds
  have hL : ContDiffAt ℝ ∞ (linear H V) p :=
    ((trilinear_smooth hv h h).add (trilinear_smooth h hv h)).add (trilinear_smooth h h hv)
  exact ((Q_smooth h).mul hL).sub (hv.mul (R_smooth hh))
