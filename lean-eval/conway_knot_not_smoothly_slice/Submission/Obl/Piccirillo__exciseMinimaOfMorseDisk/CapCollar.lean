import Submission.Obl.Piccirillo__existsCollaredSliceDisk.Polar

-- Adapted from o011, x0019 at 59cdbca, Piccirillo__commonFusionOfSliceBraid/CapCollar.lean.
namespace Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk

open Submission.Lib.KnotTrace
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open Filter Set
open scoped Topology

/-- A smooth height multiplier with a regular zero at the inner rim and
constant value one outside the collar. -/
theorem exists_cap_weight {a b : ℝ} (hab : a < b) :
    ∃ w : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) w ∧ w a = 0 ∧ 0 < deriv w a ∧
      (∀ s, a < s → 0 < w s) ∧ (∀ s, 0 ≤ deriv w s) ∧ ∀ s, b ≤ s → w s = 1 := by
  let c := (a + b) / 2
  have hac : a < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  have hden := sub_pos.mpr hab
  let u := step c b
  let w := fun s => 1 - (b - s) / (b - a) * (1 - u s)
  have hu := step_smooth c b
  have hr (s : ℝ) : u s ∈ Icc 0 1 := step_range c b s
  have hm : Monotone u := step_mono hcb
  have outside (s : ℝ) (hs : b ≤ s) : w s = 1 := by simp [w, u, step_one hcb hs]
  have mono : Monotone w := by
    intro x y hxy
    by_cases hy : y ≤ b
    · apply sub_le_sub_left
      apply mul_le_mul
      · exact div_le_div_of_nonneg_right (sub_le_sub_left hxy b) hden.le
      · exact sub_le_sub_left (hm hxy) 1
      · exact sub_nonneg.mpr (hr y).2
      · exact div_nonneg (sub_nonneg.mpr (hxy.trans hy)) hden.le
    rw [outside y (le_of_not_ge hy)]
    by_cases hx : x ≤ b
    · exact sub_le_self _ (mul_nonneg (div_nonneg (sub_nonneg.mpr hx) hden.le)
        (sub_nonneg.mpr (hr x).2))
    · exact (outside x (le_of_not_ge hx)).le
  have eqnear : w =ᶠ[𝓝 a] fun s => 1 - (b - s) / (b - a) := by
    filter_upwards [gt_mem_nhds hac] with s hs
    simp [w, u, step_zero hcb hs.le]
  have da := (hasDerivAt_const a (1 : ℝ)).sub
    (((hasDerivAt_const a b).sub (hasDerivAt_id a)).div_const (b-a))
  change HasDerivAt (fun s : ℝ => 1 - (b - s)/(b - a)) _ a at da
  refine ⟨w, ?_, ?_, ?_, ?_, fun s => mono.deriv_nonneg, outside⟩
  · dsimp only [w, u]; fun_prop
  · rw [eqnear.eq_of_nhds]; simp [hden.ne']
  · rw [eqnear.deriv_eq, da.deriv]
    exact sub_pos.mpr (div_neg_of_neg_of_pos (by norm_num) hden)
  intro s hs
  by_cases hsb : b ≤ s
  · rw [outside _ hsb]; norm_num
  have hs' : (b-s)/(b-a) < 1 := (div_lt_one hden).2 (by linarith)
  have hq : 0 ≤ (b-s)/(b-a) := div_nonneg (sub_nonneg.mpr (le_of_not_ge hsb)) hden.le
  have hp := mul_le_mul_of_nonneg_left (show 1-u s ≤ 1 by linarith [(hr s).1]) hq
  dsimp only [w]
  linarith

/-- Squared ordinary Euclidean distance, in the product coordinates of the disk. -/
def capSquaredDist (p x : Plane) : ℝ := (x.1-p.1)^2 + (x.2-p.2)^2

theorem capSquaredDist_smooth (p : Plane) : ContDiff ℝ (⊤ : ℕ∞) (capSquaredDist p) := by
  unfold capSquaredDist
  fun_prop

theorem capSquaredDist_radial (p x : Plane) :
    fderiv ℝ (capSquaredDist p) x (x-p) = 2 * capSquaredDist p x := by
  have dx := (hasFDerivAt_fst (p := x) (𝕜 := ℝ)).sub_const p.1
  have dy := (hasFDerivAt_snd (p := x) (𝕜 := ℝ)).sub_const p.2
  have d := (dx.mul dx).add (dy.mul dy)
  have he : capSquaredDist p = ((fun y : Plane => y.1-p.1) * (fun y => y.1-p.1) +
      (fun y : Plane => y.2-p.2) * (fun y => y.2-p.2)) := by
    funext y
    simp [capSquaredDist, sq]
  rw [he, d.fderiv]
  change ((x.1-p.1)*(x.1-p.1) + (x.1-p.1)*(x.1-p.1)) +
    ((x.2-p.2)*(x.2-p.2) + (x.2-p.2)*(x.2-p.2)) = 2 * ((x.1-p.1)*(x.1-p.1) + (x.2-p.2)*(x.2-p.2))
  ring

/-- Lower a regular circular rim to the floor. Along the retained collar
the new height still has strictly positive outward derivative, including
at the new boundary itself. -/
theorem exists_lowered_cap_height {p : Plane} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {h : Plane → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hp : ∀ x, capSquaredDist p x ∈ Icc a b → 0 < h x)
    (hd : ∀ x, capSquaredDist p x ∈ Icc a b → 0 < fderiv ℝ h x (x-p)) :
    ∃ k : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) k ∧
      (∀ x, b ≤ capSquaredDist p x → k x = h x) ∧
      (∀ x, capSquaredDist p x = a → k x = 0) ∧
      (∀ x, capSquaredDist p x ∈ Ioc a b → 0 < k x) ∧
      ∀ x, capSquaredDist p x ∈ Icc a b → 0 < fderiv ℝ k x (x-p) := by
  obtain ⟨w, hw, wa, dwa, wp, dw, wout⟩ := exists_cap_weight hab
  let s := capSquaredDist p
  have hs := capSquaredDist_smooth p
  let k := fun x => w (s x) * h x
  refine ⟨k, (hw.comp hs).mul hh, ?_, ?_, ?_, ?_⟩
  · intro x hx; simp [k, s, wout _ hx]
  · intro x hx; simp [k, s, hx, wa]
  · intro x hx; exact mul_pos (wp _ hx.1) (hp _ ⟨hx.1.le, hx.2⟩)
  intro x hx
  have ds := (hs.differentiable (by decide) x).hasFDerivAt
  have dh := (hh.differentiable (by decide) x).hasFDerivAt
  have d := (((hw.differentiable (by decide) (s x)).hasDerivAt.comp_hasFDerivAt x ds).mul dh).fderiv
  rw [show fderiv ℝ k x = _ from d]
  simp only [add_apply, smul_apply, smul_eq_mul, capSquaredDist_radial, s, Function.comp_apply]
  by_cases he : capSquaredDist p x = a
  · rw [he, wa]; nlinarith only [mul_pos (hp x hx) (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) ha) dwa)]
  · have h1 := mul_pos (wp _ (lt_of_le_of_ne hx.1 (Ne.symm he))) (hd x hx)
    have h2 := mul_nonneg (hp x hx).le (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (ha.le.trans hx.1)) (dw (capSquaredDist p x)))
    nlinarith only [h1, h2]

end Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk
