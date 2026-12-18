import Submission.Lib.CliffordGraph

/-! # Multiplying the profile by a smooth function on its zero set -/
open CliffordGaussianReturn Submission.Lib.CliffordProfile
open Submission.Lib.CliffordJacobi Submission.Lib.CliffordStationary
open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__angularPerturbation.Transfer

variable {M H F : Profile} {p : Point}

theorem dgx_mul (hm : ContDiffAt ℝ ∞ M p) (hh : ContDiffAt ℝ ∞ H p)
    (hz : H p = 0) (v : Point) :
    fderiv ℝ (gx (M * H)) p v = M p • fderiv ℝ (gx H) p v +
      fderiv ℝ M p v • gx H p + fderiv ℝ H p v • gx M p := by
  have he : gx (M * H) =ᶠ[𝓝 p] M • gx H + H • gx M := by
    filter_upwards [near_diff hm,near_diff hh] with q h₁ h₂
    exact funext fun i => dir_mul h₁ h₂ (space i)
  have d₁ := hm.differentiableAt (by simp)
  have d₂ := hh.differentiableAt (by simp)
  have d₃ := (gx_smooth hm).differentiableAt (by simp)
  have d₄ := (gx_smooth hh).differentiableAt (by simp)
  rw [he.fderiv_eq, fderiv_add (d₁.smul d₄) (d₂.smul d₃), fderiv_smul d₁ d₄,
    fderiv_smul d₂ d₃,hz,zero_smul,zero_add]
  rfl

theorem dds_mul (hm : ContDiffAt ℝ ∞ M p) (hh : ContDiffAt ℝ ∞ H p)
    (hz : H p = 0) (v : Point) :
    fderiv ℝ (ds (M * H)) p v = M p * fderiv ℝ (ds H) p v +
      fderiv ℝ M p v * ds H p + fderiv ℝ H p v * ds M p := by
  have he : ds (M * H) =ᶠ[𝓝 p] M * ds H + H * ds M := by
    filter_upwards [near_diff hm,near_diff hh] with q h₁ h₂ using dir_mul h₁ h₂ timeDir
  have d₁ := hm.differentiableAt (by simp)
  have d₂ := hh.differentiableAt (by simp)
  have d₃ : DifferentiableAt ℝ (ds M) p := (dir_smooth hm timeDir).differentiableAt (by simp)
  have d₄ : DifferentiableAt ℝ (ds H) p := (dir_smooth hh timeDir).differentiableAt (by simp)
  rw [he.fderiv_eq, fderiv_add (d₁.mul d₄) (d₂.mul d₃), fderiv_mul d₁ d₄,
    fderiv_mul d₂ d₃,hz,zero_smul,zero_add]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

theorem vel_apply (l : ℝ) (H M : Profile) (p : Point) :
    fderiv ℝ M p (velocity l H p) =
      dot (gx H p) (gx M p) + 4*l*p.2*ds H p*ds M p := by
  have hv : velocity l H p = (gx H p,(0 : ℝ)) + (4*l*p.2*ds H p) • timeDir := by
    simp [velocity,timeDir,Prod.smul_mk]
  rw [hv,map_add,map_smul,fderiv_dot]
  rfl

theorem trace_mul (l : ℝ) (hm : ContDiffAt ℝ ∞ M p) (hh : ContDiffAt ℝ ∞ H p)
    (hz : H p = 0) :
    traceTerm l (M * H) p =
      M p * traceTerm l H p + 2 * fderiv ℝ M p (velocity l H p) := by
  have hd : ds (M * H) p = M p * ds H p := dir_mul_zero hm hh hz timeDir
  have hs : (∑ i, fderiv ℝ (gx (M * H)) p (axis i, 0) i) =
      M p * (∑ i, fderiv ℝ (gx H) p (axis i, 0) i) + 2 * dot (gx H p) (gx M p) := by
    rw [dot_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dgx_mul hm hh hz]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    delta gx
    ring
  rw [traceTerm, hs, hd, dds_mul hm hh hz, vel_apply, traceTerm]
  change _ + (_ + _ * (_ + fderiv ℝ M p _ * _ + fderiv ℝ H p _ * _)) = _
  delta ds
  ring

theorem normal_mul (l : ℝ) (hm : ContDiffAt ℝ ∞ M p) (hh : ContDiffAt ℝ ∞ H p)
    (hz : H p = 0) :
    normalTerm l (M * H) p = M p ^ 3 * normalTerm l H p +
      2 * M p ^ 2 * normalSq l H p * fderiv ℝ M p (velocity l H p) := by
  have hd : ds (M * H) p = M p * ds H p := dir_mul_zero hm hh hz timeDir
  have hg : gx (M * H) p = M p • gx H p := funext fun i => dir_mul_zero hm hh hz (space i)
  have hv : velocity l (M * H) p = M p • velocity l H p := by
    rw [velocity,hg,hd,velocity,Prod.smul_mk,smul_eq_mul,mul_left_comm]
  rw [normalTerm,hd,hg,hv,map_smul,map_smul,dgx_mul hm hh hz,dds_mul hm hh hz,
    dot_left,dot_right,dot_add_right,dot_add_right,dot_right,dot_right,dot_right,
    smul_eq_mul,vel_apply,vel_apply,normalTerm,normalSq]
  ring

/-- On a zero the second derivatives of the factor drop out. The mixed
terms in the two summands agree, including for nonzero scale. -/
theorem equation_mul (l : ℝ) (hm : ContDiffAt ℝ ∞ M p) (hh : ContDiffAt ℝ ∞ H p)
    (hz : H p = 0) :
    equation l (M * H) p = M p ^ 3 * equation l H p := by
  have hd : ds (M * H) p = M p * ds H p := dir_mul_zero hm hh hz timeDir
  have hg : gx (M * H) p = M p • gx H p := funext fun i => dir_mul_zero hm hh hz (space i)
  have hn : normalSq l (M * H) p = M p ^ 2 * normalSq l H p := by
    rw [normalSq,hd,hg,dot_left,dot_right,normalSq]
    ring
  rw [equation,hn,trace_mul l hm hh hz,normal_mul l hm hh hz,equation]
  ring

open Submission.Lib.CliffordGraph (at_closed_face)

/-- Equality on the open half-space determines all the derivatives used
in the operator on its closed face. -/
theorem equation_closed (l : ℝ) (hh : ContDiffAt ℝ ∞ H p) (hf : ContDiffAt ℝ ∞ F p)
    (hs : 0 ≤ p.2) (he : ∀ y : Point, 0 < y.2 → H y = F y) :
    equation l H p = equation l F p := by
  have h₁ (y : Point) (hy : 0 < y.2) : fderiv ℝ H y = fderiv ℝ F y := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [continuousAt_snd.eventually (lt_mem_nhds hy)] with q hq using he q hq
  have h₂ (y : Point) (hy : 0 < y.2) : gx H y = gx F y := by
    delta gx
    rw [h₁ y hy]
  have h₃ (y : Point) (hy : 0 < y.2) : ds H y = ds F y := by
    delta ds
    rw [h₁ y hy]
  have hd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : Point → E}
      (hu : ContDiffAt ℝ ∞ f p) (hv : ContDiffAt ℝ ∞ g p)
      (heq : ∀ y : Point, 0 < y.2 → f y = g y) :
      fderiv ℝ f p = fderiv ℝ g p := by
    apply at_closed_face (hu.fderiv_right (m := ∞) (by simp)).continuousAt
      (hv.fderiv_right (m := ∞) (by simp)).continuousAt hs
    intro y hy
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [continuousAt_snd.eventually (lt_mem_nhds hy)] with q hq using heq q hq
  have hx := gx_smooth hh
  have hx' := gx_smooth hf
  have ht : ContDiffAt ℝ ∞ (ds H) p := dir_smooth hh timeDir
  have ht' : ContDiffAt ℝ ∞ (ds F) p := dir_smooth hf timeDir
  delta equation normalSq traceTerm normalTerm velocity
  rw [at_closed_face hx.continuousAt hx'.continuousAt hs h₂,
    at_closed_face ht.continuousAt ht'.continuousAt hs h₃,hd hx hx' h₂,hd ht ht' h₃]

end Submission.Obl.Clifford__angularPerturbation.Transfer
