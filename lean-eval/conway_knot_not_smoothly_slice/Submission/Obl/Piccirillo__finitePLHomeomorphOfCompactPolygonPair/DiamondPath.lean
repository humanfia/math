import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskCircle
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.FamilySampling

open Set Function LeanEval.KnotTheory Metric Filter
open scoped Topology ContDiff

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

noncomputable section

/-- Change each coordinate on a circular rim through strictly increasing
functions. At the endpoint arcsine converts each quadrant to a straight side. -/
def angularCoordinate (t : unitInterval) (x : ℝ) : ℝ :=
  (1-(t:ℝ))*x + (t:ℝ)*(Real.arcsin x / (Real.pi/2))

def diamondPoint (t : unitInterval) (z : ℂ) : ℂ :=
  ⟨angularCoordinate t z.re,angularCoordinate t z.im⟩

theorem angularCoordinate_mono (t : unitInterval) : StrictMonoOn (angularCoordinate t) (Icc (-1) 1) := by
  intro x hx y hy lt
  by_cases zero : (t:ℝ) = 0
  · simpa [angularCoordinate,zero] using lt
  · apply add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left lt.le (sub_nonneg.mpr t.2.2))
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (Real.strictMonoOn_arcsin hx hy lt) (by positivity))
      (lt_of_le_of_ne t.2.1 (Ne.symm zero))

theorem angularCoordinate_neg (t : unitInterval) (x : ℝ) : angularCoordinate t (-x) = -angularCoordinate t x := by
  rw [angularCoordinate,Real.arcsin_neg,angularCoordinate]
  ring

theorem angularCoordinate_one (t : unitInterval) : angularCoordinate t 1 = 1 := by
  simp [angularCoordinate,Real.pi_ne_zero]

theorem angularCoordinate_bound (t : unitInterval) {x : ℝ} (h : |x| ≤ 1) : |angularCoordinate t x| ≤ 1 := by
  have hx : x ∈ Icc (-1:ℝ) 1 := abs_le.mp h
  apply abs_le.mpr
  constructor
  · simpa only [angularCoordinate_neg,angularCoordinate_one] using
      (angularCoordinate_mono t).monotoneOn (show -1 ∈ Icc (-1:ℝ) 1 by norm_num) hx hx.1
  · simpa only [angularCoordinate_one] using
      (angularCoordinate_mono t).monotoneOn hx (show 1 ∈ Icc (-1:ℝ) 1 by norm_num) hx.2

theorem diamondPoint_continuous : Continuous (uncurry diamondPoint) := by
  have cc : Continuous (uncurry angularCoordinate) :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).mul ((Real.continuous_arcsin.comp continuous_snd).div_const _))
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((cc.comp (continuous_fst.prodMk (Complex.continuous_re.comp continuous_snd))).prodMk
      (cc.comp (continuous_fst.prodMk (Complex.continuous_im.comp continuous_snd))))

theorem diamondPoint_norm (t : unitInterval) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖diamondPoint t z‖ ≤ 2 := by
  calc
    _ ≤ |angularCoordinate t z.re|+|angularCoordinate t z.im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 1+1 := add_le_add (angularCoordinate_bound _ ((Complex.abs_re_le_norm z).trans hz))
      (angularCoordinate_bound _ ((Complex.abs_im_le_norm z).trans hz))
    _ = _ := by norm_num

theorem diamondPoint_zero (z : ℂ) : diamondPoint 0 z = z := by
  apply Complex.ext <;> simp [diamondPoint,angularCoordinate]

private theorem increasing_coordinate {w : ℂ} (ne : w ≠ 0) :
    ∃ L : ℂ →L[ℝ] ℝ, 0 < L w ∧ (∀ z, |L z| ≤ ‖z‖) ∧
      ∀ t z, L (diamondPoint t z) = angularCoordinate t (L z) := by
  have sign (D : ℂ →L[ℝ] ℝ) (nz : D w ≠ 0) (b : ∀ z, |D z| ≤ ‖z‖)
      (comm : ∀ t z, D (diamondPoint t z) = angularCoordinate t (D z)) :
      ∃ L : ℂ →L[ℝ] ℝ, 0 < L w ∧ (∀ z, |L z| ≤ ‖z‖) ∧
        ∀ t z, L (diamondPoint t z) = angularCoordinate t (L z) := by
    rcases lt_or_gt_of_ne nz with h|h
    · refine ⟨-D,neg_pos.mpr h,fun z => ?_,fun t z => ?_⟩
      · simpa only [neg_apply,abs_neg] using b z
      · simp only [neg_apply,comm,angularCoordinate_neg]
    · exact ⟨D,h,b,comm⟩
  by_cases re : w.re = 0
  · exact sign Complex.imCLM (fun im => ne (Complex.ext re im)) Complex.abs_im_le_norm (fun _ _ => rfl)
  · exact sign Complex.reCLM re Complex.abs_re_le_norm (fun _ _ => rfl)

/-- Rounding a diamond into its circumcircle, in either direction, is a
projected family in every injective affine image of its plane. -/
theorem affine_diamond_projected (a : R3) (A : ℂ →L[ℝ] R3) (inj : Injective A) :
    ProjectedFamily (fun t s => a + A (diamondPoint t (diskCircle s))) := by
  obtain ⟨B,left⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional (f := A) inj
  have bound (s : ℝ) (L : ℂ →L[ℝ] ℝ) (h : ∀ z, |L z| ≤ ‖z‖) :
      L (diskCircle s) ∈ Icc (-1:ℝ) 1 := abs_le.mp ((h _).trans (diskCircle_norm s).le)
  let F (t : unitInterval) (s : ℝ) := a + A (diamondPoint t (diskCircle s))
  let q (p : unitInterval × ℝ) : unitInterval × ℂ := (p.1,diskCircle p.2)
  have cq : Continuous q := continuous_fst.prodMk (diskCircle_smooth.continuous.comp continuous_snd)
  have cd : Continuous ((uncurry diamondPoint) ∘ q) := diamondPoint_continuous.comp cq
  have cF : Continuous (uncurry F) := (continuous_const (y := a)).add (A.continuous.comp cd)
  have per (t : unitInterval) : Periodic (F t) Submission.Obl.Piccirillo__inscribedPolygonRoundings.period :=
    fun s => congrArg (fun z => a+A (diamondPoint t z)) (diskCircle_periodic s)
  refine ⟨cF,per,?_,?_⟩
  · intro t s hs u hu eq
    have d := inj (add_left_cancel eq)
    apply diskCircle_injective hs hu
    exact Complex.ext ((angularCoordinate_mono t).injOn (bound s Complex.reCLM Complex.abs_re_le_norm)
      (bound u Complex.reCLM Complex.abs_re_le_norm) (congrArg Complex.re d))
      ((angularCoordinate_mono t).injOn (bound s Complex.imCLM Complex.abs_im_le_norm)
      (bound u Complex.imCLM Complex.abs_im_le_norm) (congrArg Complex.im d))
  · intro t s
    have ne : diskCircle s ≠ 0 := norm_ne_zero_iff.mp (by rw [diskCircle_norm]; norm_num)
    obtain ⟨L,pos,bnd,comm⟩ := increasing_coordinate (mul_ne_zero ne Complex.I_ne_zero)
    have near : ∀ᶠ z in 𝓝 s, 0 < L (diskCircle z*Complex.I) :=
      continuousAt_const.eventually_lt (L.continuous.comp (diskCircle_smooth.continuous.mul continuous_const)).continuousAt pos
    obtain ⟨r,hr,positive⟩ := Metric.mem_nhds_iff.mp near
    have mono : StrictMonoOn (fun z => L (diskCircle z)) (ball s r) := by
      apply strictMonoOn_of_deriv_pos (convex_ball ..) ((L.continuous.comp diskCircle_smooth.continuous).continuousOn)
      intro z hz
      rw [(L.hasFDerivAt.comp_hasDerivAt z (diskCircle_deriv z)).deriv]
      exact positive (interior_subset hz)
    refine ⟨L.comp B,r,hr,Eventually.of_forall (fun u z hz y hy hzy => ?_)⟩
    change L (B (a+A (diamondPoint u (diskCircle z)))) < L (B (a+A (diamondPoint u (diskCircle y))))
    have cancel (z : ℂ) : B (A z) = z := left z
    simp only [map_add,cancel,comm,add_lt_add_iff_left]
    exact angularCoordinate_mono u (bound z L bnd) (bound y L bnd) (mono hz hy hzy)

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
