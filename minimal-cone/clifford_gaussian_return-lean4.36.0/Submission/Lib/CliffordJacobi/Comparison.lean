import Submission.Lib.CliffordJacobi.Linear

/-! # Contact comparison for the linearized operator -/

open CliffordGaussianReturn Submission.Lib.CliffordProfile Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordJacobi

variable {p : Point} {H V F : Profile}

def tanVec (u : X) (i j : Idx) := u i • space j - u j • space i

theorem tanVec_zero (H : Profile) (p : Point) (i j : Idx) :
    dir (tanVec (gx H p) i j) H p = 0 := by
  rw [dir, tanVec, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  change gx H p i * gx H p j - gx H p j * gx H p i = 0
  ring

theorem pair_trace (hf : ContDiffAt ℝ ∞ F p) (u : X) :
    (∑ i, ∑ j, dir (tanVec u i j) (dir (tanVec u i j) F) p) =
      2 * (∑ i, ∑ j, u i * (u i * dxx F p j j - u j * dxx F p j i)) := by
  let B (i j : Idx) := u i * (u i * dxx F p j j - u j * dxx F p j i)
  have h (i j : Idx) :
      dir (tanVec u i j) (dir (tanVec u i j) F) p = B i j + B j i := by
    simp only [B, dxx, dir_dir hf, tanVec, map_sub, map_smul,
      sub_apply, smul_apply, smul_eq_mul]
    ring
  simp only [h, Finset.sum_add_distrib]
  change _ + (∑ i, ∑ j, B j i) = 2 * (∑ i, ∑ j, B i j)
  rw [Finset.sum_comm (f := fun i j => B j i), two_mul]

theorem trilinear_trace (H : Profile) (hf : ContDiffAt ℝ ∞ F p) :
    2 * trilinear H H F p =
    (∑ i, ∑ j, dir (tanVec (gx H p) i j) (dir (tanVec (gx H p) i j) F) p)
      + 4 * dot (gx H p) (gx H p) * ds F p := by
  rw [pair_trace hf]
  delta trilinear contraction
  ring

theorem linear_normal {a : ℝ} (hg : gx F p = a • gx H p) :
    linear H F p = 2 * a * trilinear H H H p + trilinear H H F p := by
  have h₁ : trilinear F H H p = a * trilinear H H H p := by
    delta trilinear contraction
    rw [hg, dot_left]
    simp only [Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc]
    ring
  have h₂ : trilinear H F H p = a * trilinear H H H p := by
    delta trilinear contraction
    rw [hg, dot_right]
    simp only [Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_sub, mul_assoc, mul_left_comm]
  rw [linear, h₁, h₂]
  ring

/-- On a regular solution, the linearization at fixed points is nonpositive
at *any* constrained local maximum of the test function. -/
theorem linear_nonpos (hh : ContDiffAt ℝ ∞ H p) (hz : H p = 0)
    (hr : 0 < dot (gx H p) (gx H p)) (he : equation 0 H p = 0)
    (hf : ContDiffAt ℝ ∞ F p) (hm : ∀ᶠ q in 𝓝 p, H q = 0 → F q ≤ F p) :
    linear H F p ≤ 0 := by
  have hn : dir ((dot (gx H p) (gx H p))⁻¹ • (gx H p, (0 : ℝ))) H p = 1 := by
    rw [dir, map_smul, smul_eq_mul, fderiv_dot, inv_mul_cancel₀ hr.ne']
  obtain ⟨a, hd, ht⟩ := contact hh hz hn hf hm
  have hg : gx F p = a • gx H p := funext fun i => hd (space i)
  have hs : ds F p = a * ds H p := hd timeDir
  have hi : 2 * trilinear H H F p ≤ a * (2 * trilinear H H H p) := by
    rw [trilinear_trace H hf, trilinear_trace H hh, hs, mul_add]
    apply add_le_add
    · simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        ht _ (tanVec_zero H p i j)
    · exact le_of_eq (by ring)
  rw [equation_eq hh] at he
  rw [linear_normal hg, he]
  rw [he] at hi
  linarith

theorem linear_add_smul (H : Profile) (hf : ContDiffAt ℝ ∞ F p)
    (hv : ContDiffAt ℝ ∞ V p) (a : ℝ) :
    linear H (F + a • V) p = linear H F p + a * linear H V p := by
  have d (w : Point) := dir_add_smul (v := w) (hf.differentiableAt (by simp))
    (hv.differentiableAt (by simp)) a
  have hg (i : Idx) : gx (F + a • V) p i = gx F p i + a * gx V p i := d (space i)
  have hs : ds (F + a • V) p = ds F p + a * ds V p := d timeDir
  have h₂ (i j : Idx) : dxx (F + a • V) p i j = dxx F p i j + a * dxx V p i j :=
    dir2_add_smul hf hv a
  delta linear trilinear contraction dot
  simp only [hg, hs, h₂, add_mul, mul_add, mul_sub, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
  ring

def timed (φ : ℝ → ℝ) (V : Profile) : Profile := fun q => φ q.2 * V q

theorem timed_dir {φ : ℝ → ℝ} {b : ℝ} (hv : DifferentiableAt ℝ V p)
    (hφ : HasDerivAt φ b p.2) (w : Point) :
    dir w (timed φ V) p = φ p.2 * dir w V p + V p * (b * w.2) := by
  have h := (hφ.comp_hasFDerivAt p hasFDerivAt_snd).fun_mul hv.hasFDerivAt
  delta dir timed
  exact DFunLike.congr_fun h.fderiv w

theorem timed_space {φ : ℝ → ℝ} (hv : DifferentiableAt ℝ V p)
    (hφ : DifferentiableAt ℝ φ p.2) (i : Idx) :
    dir (space i) (timed φ V) p = φ p.2 * dir (space i) V p := by
  rw [timed_dir hv hφ.hasDerivAt]
  rw [show (space i).2 = 0 from rfl, mul_zero, mul_zero, add_zero]

theorem linear_timed (H : Profile) {φ : ℝ → ℝ} {b : ℝ}
    (hv : ContDiffAt ℝ ∞ V p) (hφ : ContDiffAt ℝ ∞ φ p.2) (hd : HasDerivAt φ b p.2) :
    linear H (timed φ V) p = φ p.2 * linear H V p + 2 * dot (gx H p) (gx H p) * V p * b := by
  have hg (i : Idx) : gx (timed φ V) p i = φ p.2 * gx V p i :=
    timed_space (hv.differentiableAt (by simp)) hd.differentiableAt i
  have hs : ds (timed φ V) p = φ p.2 * ds V p + V p * b := by
    change dir timeDir _ _ = _
    rw [timed_dir (hv.differentiableAt (by simp)) hd]
    simp only [timeDir, mul_one]
    rfl
  have h₂ (i j : Idx) : dxx (timed φ V) p i j = φ p.2 * dxx V p i j := by
    have he : dir (space j) (timed φ V) =ᶠ[𝓝 p] timed φ (dir (space j) V) := by
      filter_upwards [near_diff hv, continuousAt_snd.eventually (near_diff hφ)] with q hq hq'
      exact timed_space hq hq' j
    exact (DFunLike.congr_fun he.fderiv_eq (space i)).trans
      (timed_space ((dir_smooth hv _).differentiableAt (by simp)) hd.differentiableAt i)
  delta linear trilinear contraction dot
  simp only [hg, hs, h₂, Finset.sum_add_distrib, add_mul, mul_add, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum,
    mul_assoc, mul_left_comm, mul_comm]
  ring

theorem ratio_contact {V F : Profile} (hf : ContinuousAt F p)
    (hs : 0 < p.2) (hfp : F p ≠ 0) (hvp : V p ≠ 0)
    (hm : ∀ᶠ q in 𝓝 p, H q = 0 → |Real.sqrt q.2 * V q / F q| ≤
      |Real.sqrt p.2 * V p / F p|) :
    let r := Real.sqrt p.2 * V p / F p
    let W := timed (fun s => V p * Real.sqrt s) V + (-(V p * r)) • F
    ∀ᶠ q in 𝓝 p, H q = 0 → W q ≤ W p := by
  intro r W
  have hwp : W p = 0 := by
    change V p * Real.sqrt p.2 * V p + -(V p * r) * F p = 0
    dsimp [r]
    field_simp
    ring
  have hpos : 0 < V p * F p * r := by
    rw [show V p * F p * r = Real.sqrt p.2 * V p ^ 2 by dsimp [r]; field_simp]
    exact mul_pos (Real.sqrt_pos.mpr hs) (sq_pos_of_ne_zero hvp)
  have ht : ContinuousAt (fun q => V p * F q * r) p :=
    (continuousAt_const.mul hf).mul continuousAt_const
  filter_upwards [ht.eventually (lt_mem_nhds hpos), hf.eventually_ne hfp, hm]
    with q hq hq' hmax
  intro hzero
  rw [hwp]
  let y := Real.sqrt q.2 * V q / F q
  have hle : y * r ≤ r * r := by
    calc y * r ≤ |y * r| := le_abs_self _
         _ = |y| * |r| := abs_mul _ _
         _ ≤ |r| * |r| := mul_le_mul_of_nonneg_right (hmax hzero) (abs_nonneg _)
         _ = r * r := abs_mul_abs_self _
  have h₁ : 0 < V p * F q * r := hq
  have h₂ := mul_nonpos_of_nonneg_of_nonpos h₁.le (sub_nonpos.mpr hle)
  apply nonpos_of_mul_nonpos_left _ (sq_pos_of_ne_zero (right_ne_zero_of_mul h₁.ne'))
  convert h₂ using 1
  change (V p * Real.sqrt q.2 * V q + -(V p * r) * F q) * r ^ 2 = _
  dsimp [y]
  field_simp
  ring

/-- Quantitative comparison at an absolute maximum of a ratio. The extra
positive term comes from differentiating the square-root time factor. -/
theorem compare_at_max (hh : ContDiffAt ℝ ∞ H p) (hz : H p = 0)
    (hr : 0 < dot (gx H p) (gx H p)) (he : equation 0 H p = 0)
    (hf : ContDiffAt ℝ ∞ F p) (hv : ContDiffAt ℝ ∞ V p)
    (hs : 0 < p.2) (hfp : F p ≠ 0)
    (hm : ∀ᶠ q in 𝓝 p, H q = 0 → |Real.sqrt q.2 * V q / F q| ≤
      |Real.sqrt p.2 * V p / F p|) :
    dot (gx H p) (gx H p) * V p ^ 2 +
      p.2 * V p * (linear H V p - V p / F p * linear H F p) ≤ 0 := by
  by_cases hvp : V p = 0
  · simp [hvp]
  let φ : ℝ → ℝ := fun s => V p * Real.sqrt s
  have hφ : ContDiffAt ℝ ∞ φ p.2 := contDiffAt_const.mul (contDiffAt_id.sqrt hs.ne')
  have dφ := (Real.hasDerivAt_sqrt hs.ne').const_mul (V p)
  have ht : ContDiffAt ℝ ∞ (timed φ V) p := (hφ.comp p contDiffAt_snd).mul hv
  have hc := ratio_contact hf.continuousAt hs hfp hvp hm
  let r := Real.sqrt p.2 * V p / F p
  have hW := linear_nonpos hh hz hr he (ht.add (hf.const_smul (-(V p * r)))) hc
  change linear H (timed φ V + (-(V p * r)) • F) p ≤ 0 at hW
  rw [linear_add_smul _ ht hf, linear_timed H hv hφ dφ] at hW
  have hp := Real.sqrt_pos.mpr hs
  apply le_trans (le_of_eq _) (mul_nonpos_of_nonneg_of_nonpos hp.le hW)
  dsimp [φ,r]
  field_simp
  linear_combination -( F p * linear H V p - V p * linear H F p ) *
    Real.sq_sqrt hs.le

end Submission.Lib.CliffordJacobi
