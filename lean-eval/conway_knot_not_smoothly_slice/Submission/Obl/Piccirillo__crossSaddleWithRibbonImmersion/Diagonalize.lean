-- Adapted from o046/x0230, commit db86b9a, Submission/Obl/Piccirillo__braidRibbonSurface/Diagonalize.lean.
import Submission.Lib.RibbonSurface

namespace Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion

open Submission.Lib.RibbonSurface Function Filter
open scoped ContDiff Topology

/-- A triangular map with variable coefficients and nonzero diagonal at zero
has invertible derivative there. -/
private theorem regular_triangular {u v w : Plane → ℝ} (hu : ContDiffAt ℝ ∞ u 0)
    (hv : ContDiffAt ℝ ∞ v 0) (hw : ContDiffAt ℝ ∞ w 0) (h₁ : u 0 ≠ 0) (h₂ : w 0 ≠ 0) :
    Bijective (fderiv ℝ (fun z : Plane => (u z*z.1 + v z*z.2, w z*z.2)) 0) := by
  let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
  let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
  have first (g : Plane → ℝ) (hg : ContDiffAt ℝ ∞ g 0) :
      HasFDerivAt (fun z : Plane => g z * z.1) (g 0 • fst) 0 := by
    simpa [fst] using (hg.differentiableAt (by decide)).hasFDerivAt.fun_mul
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (0:Plane)))
  have second (g : Plane → ℝ) (hg : ContDiffAt ℝ ∞ g 0) :
      HasFDerivAt (fun z : Plane => g z * z.2) (g 0 • snd) 0 := by
    simpa [snd] using (hg.differentiableAt (by decide)).hasFDerivAt.fun_mul
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (0:Plane)))
  rw [(((first u hu).fun_add (second v hv)).prodMk (second w hw)).fderiv]
  have hi : Injective (((u 0 • fst + v 0 • snd).prod (w 0 • snd)) : Plane →L[ℝ] Plane) := by
    intro x y eq
    have f := congrArg Prod.fst eq
    have s := congrArg Prod.snd eq
    change w 0 * x.2 = w 0 * y.2 at s
    change u 0 * x.1 + v 0 * x.2 = u 0 * y.1 + v 0 * y.2 at f
    have e₂ := mul_left_cancel₀ h₂ s
    rw [e₂] at f
    exact Prod.ext (mul_left_cancel₀ h₁ (add_right_cancel f)) e₂
  exact ⟨hi, LinearMap.surjective_of_injective (f := (ContinuousLinearMap.toLinearMap _)) hi⟩

/-- Smooth completion of the square for a family of binary quadratic forms
near a nonsingular form with negative leading coefficient. -/
theorem diagonalize_near_zero_germ {A B C : Plane → ℝ}
    (ha : ContDiffAt ℝ ∞ A 0) (hb : ContDiffAt ℝ ∞ B 0) (hc : ContDiffAt ℝ ∞ C 0)
    (hneg : A 0 < 0) (hdet : C 0 - (B 0)^2 / A 0 ≠ 0) :
    ∃ (φ : Plane → Plane) (s : ℝ), (s = 1 ∨ s = -1) ∧ φ 0 = 0 ∧ ContDiffAt ℝ ∞ φ 0 ∧
      Bijective (fderiv ℝ φ 0) ∧
      (∀ᶠ z in 𝓝 (0 : Plane), ContDiffAt ℝ ∞ A z → ContDiffAt ℝ ∞ B z →
        ContDiffAt ℝ ∞ C z → ContDiffAt ℝ ∞ φ z) ∧ ∀ᶠ z in 𝓝 (0 : Plane),
        A z*z.1^2 + 2*B z*z.1*z.2 + C z*z.2^2 = -(φ z).1^2 + s*(φ z).2^2 := by
  let K (z : Plane) := C z - (B z)^2 / A z
  obtain ⟨s, hsign, hpos⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * K 0 := by
    rcases lt_or_gt_of_ne hdet with h | h
    · exact ⟨-1, Or.inr rfl, by change 0 < -1 * (C 0 - _); linarith⟩
    · exact ⟨1, Or.inl rfl, by simpa [K] using h⟩
  let m (z : Plane) := B z / A z
  let u (z : Plane) := Real.sqrt (-A z)
  let v (z : Plane) := u z * m z
  let w (z : Plane) := Real.sqrt (s * K z)
  let φ (z : Plane) := (u z*z.1 + v z*z.2, w z*z.2)
  have hm : ContDiffAt ℝ ∞ m 0 := hb.div ha hneg.ne
  have hk : ContDiffAt ℝ ∞ K 0 := hc.sub ((hb.pow 2).div ha hneg.ne)
  have hu : ContDiffAt ℝ ∞ u 0 := ha.neg.sqrt (neg_ne_zero.mpr hneg.ne)
  have hv : ContDiffAt ℝ ∞ v 0 := hu.mul hm
  have hsk : ContDiffAt ℝ ∞ (fun z => s * K z) 0 := contDiffAt_const.mul hk
  have hw : ContDiffAt ℝ ∞ w 0 := hsk.sqrt hpos.ne'
  refine ⟨φ, s, hsign, by simp [φ], ((hu.mul contDiffAt_fst).add (hv.mul contDiffAt_snd)).prodMk
    (hw.mul contDiffAt_snd), regular_triangular hu hv hw
      (Real.sqrt_pos.mpr (neg_pos.mpr hneg)).ne' (Real.sqrt_pos.mpr hpos).ne', ?_, ?_⟩
  · filter_upwards [ha.continuousAt.eventually_lt continuousAt_const hneg,
      continuousAt_const.eventually_lt hsk.continuousAt hpos] with z hn hp
    intro sa sb sc
    have su : ContDiffAt ℝ ∞ u z := sa.neg.sqrt (neg_ne_zero.mpr hn.ne)
    have sv : ContDiffAt ℝ ∞ v z := su.mul (sb.div sa hn.ne)
    have sw : ContDiffAt ℝ ∞ w z :=
      (contDiffAt_const.mul (sc.sub ((sb.pow 2).div sa hn.ne))).sqrt hp.ne'
    exact ((su.mul contDiffAt_fst).add (sv.mul contDiffAt_snd)).prodMk (sw.mul contDiffAt_snd)
  filter_upwards [ha.continuousAt.eventually_lt continuousAt_const hneg,
    continuousAt_const.eventually_lt hsk.continuousAt hpos] with z hA hK
  have hsquare : s*s = 1 := by rcases hsign with rfl | rfl <;> norm_num
  have mr : A z * m z = B z := by dsimp [m]; field_simp [ne_of_lt hA]
  have kr : K z = C z - m z * B z := by dsimp [K,m]; ring
  have ur : u z ^ 2 = -A z := Real.sq_sqrt (neg_nonneg.mpr hA.le)
  have wr : w z ^ 2 = s*K z := Real.sq_sqrt hK.le
  change _ = -(u z*z.1 + u z*m z*z.2)^2 + s*(w z*z.2)^2
  linear_combination (z.1 + m z*z.2)^2 * ur - s*z.2^2 * wr -
    s*s*z.2^2 * kr - (C z - m z * B z)*z.2^2 * hsquare -
    (2*z.1*z.2 + m z*z.2^2) * mr

theorem diagonalize_near_zero {A B C : Plane → ℝ}
    (ha : ContDiffAt ℝ ∞ A 0) (hb : ContDiffAt ℝ ∞ B 0) (hc : ContDiffAt ℝ ∞ C 0)
    (hneg : A 0 < 0) (hdet : C 0 - (B 0)^2 / A 0 ≠ 0) :
    ∃ (φ : Plane → Plane) (s : ℝ), (s = 1 ∨ s = -1) ∧ φ 0 = 0 ∧ ContDiffAt ℝ ∞ φ 0 ∧
      Bijective (fderiv ℝ φ 0) ∧ ∀ᶠ z in 𝓝 (0 : Plane),
        A z*z.1^2 + 2*B z*z.1*z.2 + C z*z.2^2 = -(φ z).1^2 + s*(φ z).2^2 := by
  obtain ⟨φ,s,sign,zero,smooth,regular,_,form⟩ := diagonalize_near_zero_germ ha hb hc hneg hdet
  exact ⟨φ,s,sign,zero,smooth,regular,form⟩

end Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion
