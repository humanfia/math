import Submission.Obl.Piccirillo__traceOfKirbyReductions.RoundMeridian

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function Metric LeanEval.KnotTheory
open scoped Topology ContDiff

noncomputable section

/-- Radial multiplier obtained by multiplying the signed radial coordinate
r - 1/r by a. The rationalized formula is smooth also at the origin. -/
def diskRadialGain (a R : ℝ) :=
  let c := a*(R-1)
  2 / (Real.sqrt (c^2+4*R) - c)

private theorem diskRadialGain_data {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    0 < (a*(R-1))^2+4*R ∧ 0 < Real.sqrt ((a*(R-1))^2+4*R) - a*(R-1) := by
  rcases hR.eq_or_lt with h | h
  · subst R
    rw [show a*(0-1) = -a by ring]
    simp [ha]
    positivity
  · have pos : 0 < (a*(R-1))^2+4*R := by positivity
    have sqr := Real.sq_sqrt pos.le
    have dx := Real.sqrt_pos.mpr pos
    exact ⟨pos,by nlinarith [sq_nonneg (a*(R-1)),sq_nonneg (Real.sqrt ((a*(R-1))^2+4*R)+a*(R-1))]⟩

theorem diskRadialGain_pos {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    0 < diskRadialGain a R := div_pos two_pos (diskRadialGain_data ha hR).2

private theorem gain_eqn {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    R*(diskRadialGain a R)^2 = a*(R-1)*diskRadialGain a R + 1 := by
  let c := a*(R-1)
  let v := Real.sqrt (c^2+4*R)
  have den : v-c ≠ 0 := (diskRadialGain_data ha hR).2.ne'
  have sqr : v^2 = c^2+4*R := Real.sq_sqrt (diskRadialGain_data ha hR).1.le
  change R*(2/(v-c))^2 = c*(2/(v-c)) + 1
  field_simp
  nlinarith only [sqr]

private theorem gain_unique {a R x : ℝ} (ha : 0 < a) (hR : 0 ≤ R) (hx : 0 < x)
    (eq : R*x^2 = a*(R-1)*x+1) : diskRadialGain a R = x := by
  let b := diskRadialGain a R
  have hb := diskRadialGain_pos ha hR
  have eb := gain_eqn ha hR
  change R*b^2 = a*(R-1)*b+1 at eb
  have fac : (b-x)*(R*(b+x)-a*(R-1)) = 0 := by linarith only [eb,eq]
  apply sub_eq_zero.mp ((mul_eq_zero.mp fac).resolve_right ?_)
  intro zero
  have pos := mul_nonneg (mul_nonneg hR hb.le) hx.le
  nlinarith only [zero,eq,pos,congrArg (fun z : ℝ => z*x) zero]

theorem diskRadialGain_one {R : ℝ} (hR : 0 ≤ R) : diskRadialGain 1 R = 1 :=
  gain_unique zero_lt_one hR zero_lt_one (by ring)

theorem diskRadialGain_rim {a : ℝ} (ha : 0 < a) : diskRadialGain a 1 = 1 :=
  gain_unique ha zero_le_one zero_lt_one (by ring)

theorem diskRadialGain_inv {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    diskRadialGain a⁻¹ ((diskRadialGain a R)^2*R) * diskRadialGain a R = 1 := by
  let b := diskRadialGain a R
  have hb : 0 < b := diskRadialGain_pos ha hR
  have eb : R*b^2 = a*(R-1)*b+1 := gain_eqn ha hR
  have eq : diskRadialGain a⁻¹ (b^2*R) = b⁻¹ := by
    apply gain_unique (inv_pos.mpr ha) (by positivity) (inv_pos.mpr hb)
    rw [mul_right_comm (b^2) R,inv_pow,mul_inv_cancel₀ (pow_ne_zero 2 hb.ne'),one_mul]
    rw [mul_comm (b^2) R,eb,add_sub_cancel_right]
    field_simp
    ring
  exact eq ▸ inv_mul_cancel₀ hb.ne'

theorem diskRadialGain_smooth {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => diskRadialGain p.1 p.2) (a,R) := by
  obtain ⟨rad,den⟩ := diskRadialGain_data ha hR
  dsimp only [diskRadialGain]
  fun_prop (disch := first | exact rad.ne' | exact den.ne')

/-- Smooth radial changes of plane coordinates crossed with a dilation in
the transverse direction. They fix the unit circle, and inversion replaces a
by its reciprocal. -/
def capScale (a : ℝ) (x : ℂ × ℝ) : ℂ × ℝ := (diskRadialGain a (Complex.normSq x.1) • x.1,a*x.2)

theorem capScale_inv {a : ℝ} (ha : 0 < a) (x : ℂ × ℝ) : capScale a⁻¹ (capScale a x) = x := by
  let R := Complex.normSq x.1
  let b := diskRadialGain a R
  have sqr : Complex.normSq (b • x.1) = b^2*R := by
    rw [← Complex.sq_norm,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Complex.sq_norm]
  apply Prod.ext
  · change diskRadialGain a⁻¹ (Complex.normSq (b • x.1)) • (b • x.1) = x.1
    rw [sqr,smul_smul,diskRadialGain_inv ha (Complex.normSq_nonneg _),one_smul]
  · change a⁻¹*(a*x.2) = x.2
    simp [ha.ne']

theorem capScale_one (x : ℂ × ℝ) : capScale 1 x = x := by
  simp [capScale,diskRadialGain_one (Complex.normSq_nonneg _)]

theorem capScale_smooth {a : ℝ} (ha : 0 < a) (x : ℂ × ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (ℂ × ℝ) => capScale p.1 p.2) (a,x) := by
  have sqr : ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℝ) => Complex.normSq p.2.1) := by
    change ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℝ) =>
      Complex.reCLM p.2.1 * Complex.reCLM p.2.1 + Complex.imCLM p.2.1 * Complex.imCLM p.2.1)
    fun_prop
  have gain := (diskRadialGain_smooth ha (Complex.normSq_nonneg x.1)).comp (a,x)
    (contDiffAt_fst.prodMk sqr.contDiffAt)
  exact (gain.smul (contDiffAt_fst.comp _ contDiffAt_snd)).prodMk (by fun_prop)

def capWeight (x : ℂ × ℝ) := max |x.2| ((Complex.normSq x.1 - 1)/(‖x.1‖+1))

theorem capWeight_continuous : Continuous capWeight := by
  unfold capWeight
  exact continuous_snd.abs.max (((Complex.continuous_normSq.comp continuous_fst).sub
    continuous_const).div (continuous_fst.norm.add continuous_const)
      (fun x => ne_of_gt (by positivity)))

theorem capScale_bound {a : ℝ} (ha : 0 < a) (x : ℂ × ℝ) :
    a * capWeight x ≤ ‖capScale a x‖ := by
  let R := Complex.normSq x.1
  let b := diskRadialGain a R
  have hb : 0 < b := diskRadialGain_pos ha (Complex.normSq_nonneg _)
  have eq : R*b^2 = a*(R-1)*b+1 := gain_eqn ha (Complex.normSq_nonneg _)
  have lower : a*(R-1) ≤ R*b := by
    apply (mul_le_mul_iff_left₀ hb).mp
    linarith only [eq]
  rw [capWeight,mul_max_of_nonneg _ _ ha.le,Prod.norm_def,max_le_iff]
  constructor
  · apply le_trans _ (le_max_right ..)
    change a*|x.2| ≤ |a*x.2|
    rw [abs_mul,abs_of_pos ha]
  · apply le_trans _ (le_max_left ..)
    change a*((R-1)/(‖x.1‖+1)) ≤ ‖b • x.1‖
    rw [norm_smul,Real.norm_of_nonneg hb.le,← mul_div_assoc,div_le_iff₀ (by positivity)]
    have sqr : ‖x.1‖^2=R := Complex.sq_norm _
    nlinarith only [lower,mul_nonneg hb.le (norm_nonneg x.1),congrArg (fun z => b*z) sqr]

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
