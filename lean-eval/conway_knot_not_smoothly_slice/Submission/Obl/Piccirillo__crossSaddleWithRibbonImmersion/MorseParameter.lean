-- Adapted from o046/x0230, commit db86b9a, Submission/Obl/Piccirillo__braidRibbonSurface/MorseParameter.lean.
import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.MorseChart

namespace Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion

open Function Set Filter Metric Submission.Lib.RibbonSurface
open scoped ContDiff Topology

/-- Extend a map that is smooth on a neighborhood of its center, preserving its germ. -/
private theorem extend_smooth_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} {a : Plane} (hs : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ f x) :
    ∃ g : Plane → E, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 a] f := by
  obtain ⟨r,hr,inside⟩ := Metric.mem_nhds_iff.mp hs
  let β : ContDiffBump a := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  let k (x : Plane) := a + β x • (x-a)
  have sk : ContDiff ℝ ∞ k := contDiff_const.add (β.contDiff.smul (contDiff_id.sub contDiff_const))
  have maps (x : Plane) : k x ∈ ball a r := by
    by_cases hx : x ∈ ball a r
    · rw [mem_ball_iff_norm] at hx ⊢
      simp only [k, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg β.nonneg]
      exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_right β.le_one (norm_nonneg _)).trans_eq (one_mul _)) hx
    · have hz := β.zero_of_le_dist (le_of_not_gt hx)
      simp [k,hz,hr]
  refine ⟨f ∘ k,contDiff_iff_contDiffAt.mpr (fun x => (inside (maps x)).comp x sk.contDiffAt),?_⟩
  filter_upwards [β.eventuallyEq_one] with x hx
  change β x = 1 at hx
  simp [k,hx]

/-- Mutually inverse smooth map germs put a plane Morse function in signed-square form.
Both maps are defined and smooth on the whole plane. -/
structure MorseParameter (h : Plane → ℝ) (a : Plane) where
  coord : Plane → Plane
  point : Plane → Plane
  sign : ℝ
  sign_eq : sign = 1 ∨ sign = -1
  smooth_coord : ContDiff ℝ ∞ coord
  smooth_point : ContDiff ℝ ∞ point
  coord_center : coord a = 0
  point_origin : point 0 = a
  left : ∀ᶠ x in 𝓝 a, point (coord x) = x
  right : ∀ᶠ y in 𝓝 (0 : Plane), coord (point y) = y
  height : ∀ᶠ y in 𝓝 (0 : Plane), h (point y) = h a - y.1^2 + sign*y.2^2

theorem morse_parameter {h : Plane → ℝ} (hs : ContDiff ℝ ∞ h) {a : Plane}
    (ha : fderiv ℝ h a = 0) (hi : Injective (fderiv ℝ (fderiv ℝ h) a))
    (hn : ∃ v : Plane, fderiv ℝ (fderiv ℝ h) a v v < 0) : Nonempty (MorseParameter h a) := by
  obtain ⟨φ,s,sign,zero,smooth,reg,form⟩ := morse_chart_germ hs ha hi hn
  obtain ⟨f,sf,ef⟩ := extend_smooth_germ smooth
  have f0 : f a = 0 := ef.eq_of_nhds.trans zero
  have df : Bijective (fderiv ℝ f a) := by rwa [ef.fderiv_eq]
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ f a) (LinearMap.ker_eq_bot.mpr df.1)
    (LinearMap.range_eq_top.mpr df.2)
  have dL : HasFDerivAt f (L : Plane →L[ℝ] Plane) a := (sf.differentiable (by decide) a).hasFDerivAt
  let e := (sf.contDiffAt (x := a)).toOpenPartialHomeomorph f dL (by decide)
  have ea : a ∈ e.source := sf.contDiffAt.mem_toOpenPartialHomeomorph_source dL (by decide)
  have et : (0 : Plane) ∈ e.target := f0 ▸ e.map_source ea
  have ep : e.symm 0 = a := f0 ▸ e.left_inv ea
  have ct : Tendsto e.symm (𝓝 0) (𝓝 a) := ep ▸ e.continuousAt_symm et
  have o : IsOpen {x | Injective (fderiv ℝ f x)} :=
    ContinuousLinearMap.isOpen_injective.preimage (sf.continuous_fderiv (by decide))
  have si : ∀ᶠ y in 𝓝 (0 : Plane), ContDiffAt ℝ ∞ e.symm y := by
    filter_upwards [ct (o.mem_nhds df.1), e.open_target.mem_nhds et] with y dy hy
    let A := fderiv ℝ f (e.symm y)
    let T := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr dy)
      (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp dy))
    have dT : HasFDerivAt e (T : Plane →L[ℝ] Plane) (e.symm y) :=
      (sf.differentiable (by decide) _).hasFDerivAt
    exact e.contDiffAt_symm hy dT sf.contDiffAt
  obtain ⟨g,sg,eg⟩ := extend_smooth_germ si
  have cf : Tendsto f (𝓝 a) (𝓝 0) := f0 ▸ sf.continuous.continuousAt
  refine ⟨⟨f,g,s,sign,sf,sg,f0,eg.eq_of_nhds.trans ep,?_,?_,?_⟩⟩
  · filter_upwards [cf.eventually eg,e.open_source.mem_nhds ea] with x ex hx
    exact ex.trans (e.left_inv hx)
  · filter_upwards [eg,e.open_target.mem_nhds et] with y ey hy
    exact (congrArg f ey).trans (e.right_inv hy)
  · filter_upwards [eg,ct.eventually form,ct.eventually ef,e.open_target.mem_nhds et] with y ey hy eφ yt
    rw [ey,hy,← eφ,show f (e.symm y) = y from e.right_inv yt]

end Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion
