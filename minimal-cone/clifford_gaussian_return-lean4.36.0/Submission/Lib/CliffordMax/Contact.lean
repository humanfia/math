import Submission.Lib.CliffordJets

/-!
# Maximum principle with residual, including the cap

Restrict a constrained maximum to future times by pulling both functions back
by (x,t) ↦ (x,s+t²). The second variation in t gives the required one-sided
time inequality even at s=0. The normal derivative correction handles nonzero
residual at the contact point.
-/

open CliffordGaussianReturn Submission.Lib.CliffordProfile Filter Set
open Submission.Lib.CliffordJacobi Submission.Lib.CliffordJets
open Submission.Lib.CliffordPolynomial
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section

namespace Submission.Lib.CliffordMax

variable {p : Point} {H V F : Profile}

def future (s : ℝ) (q : Point) : Point := (q.1, s + q.2 ^ 2)

theorem future_smooth (s : ℝ) : ContDiff ℝ ∞ (future s) := by delta future; fun_prop

theorem dir_future {s : ℝ} (hf : DifferentiableAt ℝ F (future s p)) (w : Point) :
    dir w (F ∘ future s) p = dir (w.1, 2 * p.2 * w.2) F (future s p) := by
  have d := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
    (((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2).const_add s)
  delta dir
  rw [(hf.hasFDerivAt.comp p d).fderiv]
  simp

theorem space_future {s : ℝ} (hf : ContDiffAt ℝ ∞ F (future s p)) (v : X) :
    dir (v,0) (F ∘ future s) p = dir (v,0) F (future s p) := by
  rw [dir_future (hf.differentiableAt (by simp)), mul_zero]

theorem space2_future {s : ℝ} (hf : ContDiffAt ℝ ∞ F (future s p)) (v : X) :
    dir (v,0) (dir (v,0) (F ∘ future s)) p =
      dir (v,0) (dir (v,0) F) (future s p) := by
  have e : dir (v,0) (F ∘ future s) =ᶠ[𝓝 p] dir (v,0) F ∘ future s := by
    filter_upwards [((future_smooth s).continuous.tendsto p).eventually (near_diff hf)]
      with q hq
    rw [dir_future hq, mul_zero]
    rfl
  exact (DFunLike.congr_fun e.fderiv_eq _).trans (space_future (dir_smooth hf _) _)

theorem time_future {s : ℝ} (hf : ContDiffAt ℝ ∞ F (future s p)) (hp : p.2 = 0) :
    dir timeDir (F ∘ future s) p = 0 ∧
    dir timeDir (dir timeDir (F ∘ future s)) p = 2 * ds F (future s p) := by
  have e : dir timeDir (F ∘ future s) =ᶠ[𝓝 p]
      fun q => (2 * q.2) * (dir timeDir F ∘ future s) q := by
    filter_upwards [((future_smooth s).continuous.tendsto p).eventually (near_diff hf)]
      with q hq
    rw [dir_future hq, show (timeDir.1, 2 * q.2 * timeDir.2) = (2*q.2) • timeDir by
      simp [timeDir, Prod.smul_mk], dir, map_smul]
    rfl
  have hd := ((dir_smooth hf timeDir).differentiableAt (by simp)).hasFDerivAt.comp p
    ((future_smooth s).differentiable (by simp) p).hasFDerivAt
  constructor
  · rw [e.eq_of_nhds, hp, mul_zero, zero_mul]
  · rw [dir, e.fderiv_eq, (((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul 2).fun_mul hd).fderiv]
    delta ds
    simp [hp, timeDir, dir, mul_comm]

/-- Corrected moving-level Jacobi operator, independent on the level of
how a test is extended in the normal direction. -/
def corrected (H V : Profile) (q : Point) : ℝ :=
  jacobi H V q - 3 * dir (gx H q,0) V q * equation 0 H q

theorem corrected_add_smul (H : Profile) (hf : ContDiffAt ℝ ∞ F p)
    (hv : ContDiffAt ℝ ∞ V p) (a : ℝ) :
    corrected H (F + a • V) p = corrected H F p + a * corrected H V p := by
  delta corrected jacobi
  rw [linear_add_smul H hf hv, dir_add_smul (hf.differentiableAt (by simp))
    (hv.differentiableAt (by simp)), Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring


theorem corrected_nonpos (hh : ContDiffAt ℝ ∞ H p) (hz : H p = 0)
    (hr : 0 < Q H p) (hf : ContDiffAt ℝ ∞ F p) (hfz : F p = 0)
    (hm : ∀ᶠ q in 𝓝 p, p.2 ≤ q.2 → H q = 0 → F q ≤ 0) :
    corrected H F p ≤ 0 := by
  let q := (p.1,(0 : ℝ))
  have eq : future p.2 q = p := by simp [future,q]
  have hc := (future_smooth p.2).contDiffAt (x := q)
  have hh' : ContDiffAt ℝ ∞ H (future p.2 q) := by rwa [eq]
  have hf' : ContDiffAt ℝ ∞ F (future p.2 q) := by rwa [eq]
  have hmax : ∀ᶠ r in 𝓝 q, (H ∘ future p.2) r = 0 →
      (F ∘ future p.2) r ≤ (F ∘ future p.2) q := by
    have ht : Tendsto (future p.2) (𝓝 q) (𝓝 p) := by simpa only [eq] using hc.continuousAt.tendsto
    filter_upwards [ht.eventually hm] with r h
    simp only [Function.comp_apply,eq,hfz]
    exact h (le_add_of_nonneg_right (sq_nonneg _))
  have hn : dir ((Q H p)⁻¹ • (gx H p),(0 : ℝ)) (H ∘ future p.2) q = 1 := by
    rw [space_future hh', eq, dir, fderiv_dot, dot_left]
    exact inv_mul_cancel₀ hr.ne'
  obtain ⟨a, hd, ht⟩ := contact (hh'.comp q hc) (by simpa only [Function.comp_apply,eq] using hz)
    hn (hf'.comp q hc) hmax
  have hg : gx F p = a • gx H p := by
    funext i
    have h := hd (axis i,0)
    rw [space_future hf', space_future hh', eq] at h
    exact h
  have hs : ds F p ≤ a * ds H p := by
    have h := ht _ (time_future hh' rfl).1
    rw [(time_future hf' rfl).2, (time_future hh' rfl).2,eq] at h
    linarith
  have hhess (i j : Idx) :
      dir (tanVec (gx H p) i j) (dir (tanVec (gx H p) i j) F) p ≤
        a * dir (tanVec (gx H p) i j) (dir (tanVec (gx H p) i j) H) p := by
    let v := tanVec (gx H p) i j
    have he : (v.1, (0 : ℝ)) = v := by
      refine Prod.ext rfl ?_
      change (0 : ℝ) = gx H p i * 0 - gx H p j * 0
      ring
    have ht' := ht (v.1,0) (by rw [space_future hh',eq,he]; exact tanVec_zero _ _ _ _)
    rw [space2_future hf', space2_future hh', eq, he] at ht'
    exact ht'
  have hi : 2 * trilinear H H F p ≤ a * (2 * trilinear H H H p) := by
    rw [trilinear_trace H hf, trilinear_trace H hh, mul_add]
    apply add_le_add
    · simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hhess i j
    · have hn := mul_le_mul_of_nonneg_left hs
        (show 0 ≤ 4 * dot (gx H p) (gx H p) from mul_nonneg (by norm_num) hr.le)
      linarith
  have hdg : dir (gx H p,0) F p = a * Q H p := by
    rw [dir,fderiv_dot,hg,dot_right]; rfl
  delta corrected jacobi
  rw [hfz, hdg, equation_eq hh, linear_normal hg]
  linarith only [mul_le_mul_of_nonneg_left hi hr.le]

/-- If |V|/B has a positive maximum at a zero of H, a negative
corrected operator on B forces a pointwise bound by the residual of V. -/
theorem ratio_bound {B : Profile} {m : ℝ} (hh : ContDiffAt ℝ ∞ H p) (hz : H p = 0)
    (hr : 0 < Q H p) (hv : ContDiffAt ℝ ∞ V p) (hb : ContDiffAt ℝ ∞ B p)
    (hmax : ∀ᶠ q in 𝓝 p, p.2 ≤ q.2 → H q = 0 → |V q| ≤ m * B q)
    (he : |V p| = m * B p) :
    m * -corrected H B p ≤ |corrected H V p| := by
  rcases le_total 0 (V p) with h | h
  · rw [abs_of_nonneg h] at he
    have hz' : (V + (-m) • B) p = 0 := by
      change V p + -m * B p = 0
      rw [he, neg_mul, add_neg_cancel]
    have h' := corrected_nonpos (F := V + (-m) • B) hh hz hr (hv.add (hb.const_smul (-m))) hz' (by
      filter_upwards [hmax] with q hq
      intro hs hqz
      change V q + -m * B q ≤ 0
      linarith only [(le_abs_self _).trans (hq hs hqz)])
    rw [corrected_add_smul _ hv hb] at h'
    linarith only [h', neg_le_abs (corrected H V p)]
  · rw [abs_of_nonpos h] at he
    have hz' : ((0 : Profile) + (-m) • B + (-1 : ℝ) • V) p = 0 := by
      change 0 + -m * B p + -1 * V p = 0
      linarith only [he]
    have h0 : ContDiffAt ℝ ∞ (0 : Profile) p := contDiffAt_const
    have h' := corrected_nonpos (F := (0 : Profile) + (-m) • B + (-1 : ℝ) • V) hh hz hr ((h0.add (hb.const_smul (-m))).add
      (hv.const_smul (-1 : ℝ))) hz' (by
      filter_upwards [hmax] with q hq
      intro hs hqz
      change 0 + -m * B q + -1 * V q ≤ 0
      linarith only [(neg_le_abs _).trans (hq hs hqz)])
    have he0 := corrected_add_smul H hv h0 1
    rw [one_smul, add_zero, one_mul] at he0
    rw [corrected_add_smul (F := (0 : Profile) + (-m) • B) _ (h0.add (hb.const_smul (-m))) hv, corrected_add_smul _ h0 hb] at h'
    linarith only [h', he0, le_abs_self (corrected H V p)]

end Submission.Lib.CliffordMax
