import Submission.Lib.CliffordThinTrial

/-! # Retain the zeroth order estimate after cutting off the prescription -/
open Filter Set
open scoped Topology ContDiff
open Submission.Lib.CliffordAngular.Angular (Function2)
open Submission.Lib.CliffordTriangle.Triangle (chart inverse_chart chart_surjective)
open Submission.Lib.CliffordStripTrial (JBound)
open Submission.Lib.CliffordStripSeed (Seed raw mirror raw_odd)
open Submission.Lib.CliffordThinTrial (Sharp collar inside thin_mask)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Drive

/-- Use the cutoff and change-of-chart estimate of CliffordThinTrial.Sharp.prepare,
keeping the pointwise bound on the whole plane for the comparison. -/
theorem small_seed {a : Function2} (ha : Sharp a) :
    ∃ f, Seed a f ∧ (∀ p, |f p| ≤ 1/10^37) ∧ ∀ p, |f p| ≤ 2/10^30 * |p.2| := by
  obtain ⟨χ,hχ,hsym,hon,hoff,hcost⟩ := thin_mask
  obtain ⟨b,hb,eq,hb₀⟩ := ha.global
  obtain ⟨Y,hY,hleft⟩ := inverse_chart hb
  let w : Function2 := fun p => χ p * raw a (0,p)
  have hz (p) (hp : p ∉ collar) : w =ᶠ[𝓝 p] fun _ => 0 :=
    (hoff p hp).mono fun q hq => mul_eq_zero_of_left hq _
  have hw : ContDiff ℝ ∞ w := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p ∈ collar
    · exact hχ.contDiffAt.mul (ha.smooth _ hp)
    exact contDiffAt_const.congr_of_eventuallyEq (hz _ hp)
  have hj (p) (hp : p ∈ collar) : JBound 8 (1/10^37) 5000000 w p := by
    simpa only [one_mul,show (4000000:ℝ)+1000000 = 5000000 by norm_num] using
      JBound.mul hχ.contDiffAt (ha.smooth _ hp) (hcost p) (ha.curvature _ hp)
  let f := w ∘ Y
  have he (p) : f (chart b p) = w p := congrArg w (hleft p)
  refine ⟨f,⟨ha.amplitude,hw.comp hY,?_,?_,?_,ha.room⟩,?_,?_⟩
  · intro r y
    obtain ⟨p,hp⟩ := chart_surjective hb (r,y)
    have hflip : (r,-y) = chart b (mirror p) := by
      change mirror (r,y) = _
      rw [← hp]
      change (p.1,-(p.2*b (p.1,p.2))) = (p.1,-p.2*b (p.1,-p.2))
      rw [hb.even,neg_mul]
    rw [hflip,← hp,he,he]
    simp only [w,hsym,raw_odd ha.amplitude,mul_neg]
  · intro j hj' x _
    obtain ⟨p,rfl⟩ := chart_surjective hb x
    by_cases hp : p ∈ collar
    · exact ha.change hb eq hY hleft hp hw (hj p hp) j hj'
    have h0 : f =ᶠ[𝓝 (chart b p)] fun _ => 0 :=
      (hz _ hp).comp_tendsto (show Tendsto Y (𝓝 (chart b p)) (𝓝 p) by
        simpa only [hleft p] using hY.continuous.tendsto (chart b p))
    rw [(h0.iteratedFDeriv ℝ j).self_of_nhds]
    cases j with
    | zero => rw [norm_iteratedFDeriv_zero,norm_zero]; positivity
    | succ j => rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]; positivity
  · intro p hp
    have h : chart a p = chart b p := by
      simp only [chart,Submission.Lib.CliffordTriangle.Triangle.time,eq (inside hp)]
    rw [h,he]
    simp only [w,hon p hp,one_mul]
  · intro x
    obtain ⟨p,rfl⟩ := chart_surjective hb x
    rw [he]
    by_cases hp : p ∈ collar
    · simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero,mul_one] using
        hj p hp 0 (by decide)
    rw [(hz p hp).self_of_nhds,abs_zero]
    positivity

  · have hd (x) (_ : x ∈ (univ : Set (ℝ × ℝ))) : ‖fderiv ℝ w x‖ ≤ 5/10^31 := by
      by_cases hx : x ∈ collar
      · have hh := hj x hx 1 (by decide)
        rw [norm_iteratedFDeriv_one] at hh
        exact hh.trans (by norm_num)
      rw [(hz x hx).fderiv_eq,fderiv_const_apply,norm_zero]
      positivity
    intro x
    obtain ⟨p,rfl⟩ := chart_surjective hb x
    have h0 : w (p.1,0) = 0 := by
      have ho := raw_odd ha.amplitude 0 (p.1,0)
      change raw a (0,(p.1,-0)) = -raw a (0,(p.1,0)) at ho
      rw [neg_zero] at ho
      unfold w
      apply mul_eq_zero_of_right; linarith only [ho]
    have hl := (convex_univ (𝕜 := ℝ) (E := ℝ × ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hw.differentiable (by simp) x) hd (mem_univ (p.1,0)) (mem_univ p)
    rw [h0,sub_zero,Real.norm_eq_abs,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
      sub_self,sub_zero,norm_zero,max_eq_right (norm_nonneg _),Real.norm_eq_abs] at hl
    rw [he]
    change |w p| ≤ 2/10^30 * |p.2*b p|
    rw [abs_mul p.2 (b p)]
    change |w p| ≤ 5/10^31 * |p.2| at hl
    linarith only [hl,mul_le_mul_of_nonneg_left ((hb₀ p).trans (le_abs_self _)) (abs_nonneg p.2)]

end Submission.Obl.Clifford__gaussianProfile.Drive
