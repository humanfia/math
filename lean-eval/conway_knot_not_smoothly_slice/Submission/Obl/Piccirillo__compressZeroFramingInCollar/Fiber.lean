import Submission.Obl.Piccirillo__existsCollaredSliceDisk.Polar

namespace Submission.Obl.Piccirillo__compressZeroFramingInCollar

open Set Function Filter Submission.Lib.KnotTrace
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open scoped ContDiff Topology

noncomputable section

/-- A smooth family of changes to the normal plane, indexed by floor height. -/
structure FiberChange (k : ℝ) where
  f : ℝ × Plane → Plane
  g : ℝ × Plane → Plane
  smooth_f : ContDiff ℝ ∞ f
  smooth_g : ContDiff ℝ ∞ g
  left_inv : ∀ h v, g (h, f (h, v)) = v
  right_inv : ∀ h v, f (h, g (h, v)) = v
  far : ∀ h v, 3 / 2 ≤ radius v → f (h, v) = v
  deep : ∀ h v, h ≤ -2 → f (h, v) = v
  inner : ∀ h v, -1 ≤ h → radius v ≤ 1 → f (h, v) = k • v

/-- The scale is constant on the unit disk, increases to one as squared radius
runs from one to two, and turns off at depth two. -/
private def factor (k : ℝ) (p : Plane) : ℝ :=
  1 - (1-k) * step (-2) (-1) p.1 * (1 - step 1 2 p.2)

private theorem factor_smooth (k : ℝ) : ContDiff ℝ ∞ (factor k) := by
  unfold factor
  exact contDiff_const.sub (((contDiff_const.mul ((step_smooth _ _).comp contDiff_fst))).mul
    (contDiff_const.sub ((step_smooth _ _).comp contDiff_snd)))

private theorem factor_pos {k : ℝ} (hk : k ∈ Ioc 0 1) (h s : ℝ) :
    0 < factor k (h,s) := by
  have a := step_range (-2) (-1) h
  have b := step_range 1 2 s
  have ha : (1-k) * step (-2) (-1) h ≤ 1-k :=
    mul_le_of_le_one_right (sub_nonneg.mpr hk.2) a.2
  have hb := mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr hk.2) a.1)
    (show 1 - step 1 2 s ≤ 1 by linarith [b.1])
  unfold factor
  dsimp only
  linarith [hk.1]

private theorem factor_large (k h : ℝ) {s : ℝ} (hs : 2 ≤ s) : factor k (h,s) = 1 := by
  simp [factor, step_one (by norm_num : (1:ℝ) < 2) hs]

private theorem factor_small (k h : ℝ) {s : ℝ} (hs : s ≤ 1) :
    factor k (h,s) = factor k (h,0) := by
  simp only [factor, step_zero (by norm_num : (1:ℝ) < 2) hs,
    step_zero (by norm_num : (1:ℝ) < 2) (by norm_num : (0:ℝ) ≤ 1)]

/-- Reparametrization of the squared radius. Extending to negative arguments
lets the inverse function theorem apply also at the center of the disk. -/
private def sqProfile (k : ℝ) (p : Plane) := p.2 * factor k p ^ 2

private theorem profile_smooth (k : ℝ) : ContDiff ℝ ∞ (sqProfile k) :=
  contDiff_snd.mul ((factor_smooth k).pow 2)

private theorem profile_deriv_pos {k : ℝ} (hk : k ∈ Ioc 0 1) (h s : ℝ) :
    0 < deriv (fun r => sqProfile k (h,r)) s := by
  have hp := factor_pos hk h
  by_cases hs : 0 ≤ s
  · have mono : Monotone (fun r => factor k (h,r) ^ 2) := by
      intro x y hxy
      apply pow_le_pow_left₀ (hp x).le
      unfold factor
      dsimp only
      have ha := mul_nonneg (sub_nonneg.mpr hk.2) (step_range (-2) (-1) h).1
      apply sub_le_sub_left
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left (step_mono (by norm_num) hxy) 1) ha
    have ds : DifferentiableAt ℝ (fun r => factor k (h,r)^2) s :=
      (((factor_smooth k).comp (contDiff_const.prodMk contDiff_id)).pow 2).contDiffAt.differentiableAt (by decide)
    change 0 < deriv (fun r => id r * factor k (h,r)^2) s
    rw [deriv_fun_mul (differentiableAt_id) ds, deriv_id, one_mul, id_eq]
    have hd := mono.deriv_nonneg (x := s)
    nlinarith [mul_nonneg hs hd, sq_pos_of_pos (hp s)]
  · have eq : (fun r => sqProfile k (h,r)) =ᶠ[𝓝 s] fun r => r * factor k (h,0)^2 := by
      filter_upwards [eventually_lt_nhds (show s < 1 by linarith)] with r hr
      simp only [sqProfile, factor_small k h hr.le]
    rw [eq.deriv_eq]
    simpa using sq_pos_of_pos (hp 0)

private theorem profile_surjective {k : ℝ} (hk : k ∈ Ioc 0 1) (h : ℝ) :
    Surjective fun s => sqProfile k (h,s) := by
  intro y
  rcases le_total y 0 with hy | hy
  · let r := y / factor k (h,0)^2
    have hr : r ≤ 0 := div_nonpos_of_nonpos_of_nonneg hy (sq_nonneg _)
    exact ⟨r, by simp [sqProfile, factor_small k h (hr.trans zero_le_one), r,
      (factor_pos hk h 0).ne']⟩
  · let R := max 2 y
    have hR : 2 ≤ R := le_max_left ..
    have target : y ∈ Icc (sqProfile k (h,0)) (sqProfile k (h,R)) := by
      simpa [sqProfile, factor_large k h hR] using And.intro hy (show y ≤ R from le_max_right 2 y)
    obtain ⟨s, _, e⟩ := intermediate_value_Icc (show 0 ≤ R by linarith)
      (((profile_smooth k).comp (contDiff_const.prodMk contDiff_id)).continuous.continuousOn) target
    exact ⟨s,e⟩

/-- Invert the height-parametrized scalar profile, retaining smooth dependence on height. -/
private theorem profile_inverse {k : ℝ} (hk : k ∈ Ioc 0 1) :
    ∃ I : Plane → ℝ, ContDiff ℝ ∞ I ∧
      (∀ h s, I (h, sqProfile k (h,s)) = s) ∧ (∀ h r, sqProfile k (h, I (h,r)) = r) := by
  let P (z : Plane) : Plane := (z.1, sqProfile k z)
  have reg (z : Plane) : RegularAt P z :=
    triangular_snd (profile_smooth k).contDiffAt (profile_deriv_pos hk z.1 z.2).ne'
  have bij : Bijective P := by
    constructor
    · rintro ⟨h,x⟩ ⟨j,y⟩ e
      obtain ⟨rfl,e'⟩ := Prod.mk.inj e
      exact Prod.ext rfl ((strictMono_of_deriv_pos (profile_deriv_pos hk h)).injective e')
    · rintro ⟨h,y⟩
      obtain ⟨x,hx⟩ := profile_surjective hk h y
      exact ⟨(h,x),Prod.ext rfl hx⟩
  let Q := invFunOn P univ
  have allmem (p : Plane) : p ∈ P '' univ := by simp [bij.surjective.range_eq]
  have QP (p : Plane) : Q (P p) = p := bij.injective.injOn.leftInvOn_invFunOn (mem_univ p)
  have PQ (p : Plane) : P (Q p) = p := invFunOn_eq (allmem p)
  have smooth : ContDiff ℝ ∞ Q := contDiff_iff_contDiffAt.mpr fun p =>
    ((inverse_chart isOpen_univ bij.injective.injOn (fun x _ => reg x)).2 p (allmem p)).smooth
  refine ⟨fun z => (Q z).2, contDiff_snd.comp smooth, fun h s => congrArg Prod.snd (QP (h,s)), ?_⟩
  intro h r
  have he := PQ (h,r)
  have e1 : (Q (h,r)).1 = h := congrArg Prod.fst he
  have ep : (h,(Q (h,r)).2) = Q (h,r) := Prod.ext e1.symm rfl
  rw [ep]
  exact congrArg Prod.snd he

private def sqRadius (v : Plane) : ℝ := v.1 ^ 2 + v.2 ^ 2

private theorem sqRadius_smul (a : ℝ) (v : Plane) :
    sqRadius (a • v) = sqRadius v * a^2 := by
  change (a*v.1)^2 + (a*v.2)^2 = (v.1^2+v.2^2)*a^2
  ring

theorem fiberChange_exists {k : ℝ} (hk : k ∈ Ioc 0 1) : Nonempty (FiberChange k) := by
  obtain ⟨I, hI, left, right⟩ := profile_inverse hk
  let f (p : ℝ × Plane) := factor k (p.1, sqRadius p.2) • p.2
  let g (p : ℝ × Plane) := (factor k (p.1, I (p.1, sqRadius p.2)))⁻¹ • p.2
  have sc : ContDiff ℝ ∞ sqRadius := by unfold sqRadius; fun_prop
  have coord : ContDiff ℝ ∞ (fun p : ℝ × Plane => (p.1,sqRadius p.2)) :=
    contDiff_fst.prodMk (sc.comp contDiff_snd)
  have newSq (h : ℝ) (v : Plane) :
      sqRadius (f (h,v)) = sqProfile k (h, sqRadius v) := sqRadius_smul ..
  have oldSq (h : ℝ) (w : Plane) :
      sqRadius (g (h,w)) = I (h,sqRadius w) := by
    let s := I (h,sqRadius w)
    have e : s * factor k (h,s)^2 = sqRadius w := right h _
    change sqRadius ((factor k (h,s))⁻¹ • w) = s
    rw [sqRadius_smul, ← e, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (factor_pos hk h s).ne'), mul_one]
  refine ⟨⟨f, g, ((factor_smooth k).comp coord).smul contDiff_snd,
    (((factor_smooth k).comp (contDiff_fst.prodMk (hI.comp coord))).inv
      (fun p => (factor_pos hk _ _).ne')).smul contDiff_snd, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro h v
    change (factor k (h, I (h,sqRadius (f (h,v)))))⁻¹ • f (h,v) = v
    rw [newSq,left]
    exact inv_smul_smul₀ (factor_pos hk _ _).ne' v
  · intro h w
    change factor k (h, sqRadius (g (h,w))) • g (h,w) = w
    rw [oldSq]
    exact smul_inv_smul₀ (factor_pos hk _ _).ne' w
  · intro h v hv
    have e : 2 ≤ sqRadius v := by change 2 ≤ v.1^2+v.2^2; nlinarith [radius_sq v]
    change factor k (h,sqRadius v) • v = v
    rw [factor_large _ _ e, one_smul]
  · intro h v hh
    simp [f,factor,step_zero (by norm_num : (-2:ℝ) < -1) hh]
  · intro h v hh hv
    have e : sqRadius v ≤ 1 := by
      change v.1^2+v.2^2 ≤ 1
      nlinarith [radius_sq v, radius_nonneg v, sq_nonneg (radius v - 1)]
    simp [f,factor,step_one (by norm_num : (-2:ℝ) < -1) hh,
      step_zero (by norm_num : (1:ℝ) < 2) e]

end
end Submission.Obl.Piccirillo__compressZeroFramingInCollar
