-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/LengthCharts.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CurveLength
import ChallengeDeps

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CurveLength

open Set Function Filter Metric LeanEval.KnotTheory
open scoped ContDiff Topology NNReal

/-- A regular chart for a continuous parametrized curve. The original time
coordinate can change by any continuous increasing function. -/
def RegularImageAt (c : ℝ → R3) (t : ℝ) : Prop :=
  ∃ l r : ℝ, t ∈ Ioo l r ∧ ∃ (θ : ℝ → ℝ) (g : ℝ → R3),
    ContinuousOn θ (Icc l r) ∧ StrictMonoOn θ (Icc l r) ∧ ContDiff ℝ ∞ g ∧
    deriv g (θ t) ≠ 0 ∧ EqOn c (g ∘ θ) (Icc l r)

private theorem variation_of_charts {c : ℝ → R3} (charts : ∀ t, RegularImageAt c t) :
    LocallyBoundedVariationOn c univ := by
  apply locally_bounded_of_neighbors
  intro t
  obtain ⟨l,r,inside,θ,g,ct,mt,sg,_,agree⟩ := charts t
  have le := (inside.1.trans inside.2).le
  have bθ := mt.monotoneOn.locallyBoundedVariationOn l r (left_mem_Icc.mpr le) (right_mem_Icc.mpr le)
  rw [inter_self] at bθ
  obtain ⟨L,hL⟩ := sg.contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_Icc (θ l) (θ r)) isCompact_Icc
  have b := hL.comp_boundedVariationOn mt.monotoneOn.mapsTo_Icc bθ
  refine ⟨Ioo l r,isOpen_Ioo,inside,BoundedVariationOn.mono (s := Icc l r) ?_ Ioo_subset_Icc_self⟩
  change eVariationOn c _ ≠ ⊤
  rwa [eVariationOn.congr agree]

private theorem length_in_chart {c : ℝ → R3} {θ : ℝ → ℝ} {g : ℝ → R3} {l r u v : ℝ}
    (ct : ContinuousOn θ (Icc l r)) (mt : MonotoneOn θ (Icc l r)) (eq : EqOn c (g ∘ θ) (Icc l r))
    (hu : u ∈ Icc l r) (hv : v ∈ Icc l r) :
    lengthFrom c u v = lengthFrom g (θ u) (θ v) := by
  wlog le : u ≤ v
  · rw [show lengthFrom c u v = -lengthFrom c v u from variationOnFromTo.eq_neg_swap ..,
      show lengthFrom g (θ u) (θ v) = -lengthFrom g (θ v) (θ u) from variationOnFromTo.eq_neg_swap ..]
    rw [this ct mt eq hv hu (le_of_not_ge le)]
  have sub : Icc u v ⊆ Icc l r := Icc_subset_Icc hu.1 hv.2
  rw [length_eq le,length_eq (mt hu hv le),eVariationOn.congr (eq.mono sub),
    eVariationOn.comp_eq_of_monotoneOn g θ (mt.mono sub),
    (ct.mono sub).image_Icc_of_monotoneOn le (mt.mono sub)]

private theorem cumulative_in_chart {c : ℝ → R3} (bv : LocallyBoundedVariationOn c univ)
    {θ : ℝ → ℝ} {g : ℝ → R3} {l r t : ℝ} (inside : t ∈ Ioo l r)
    (ct : ContinuousOn θ (Icc l r)) (mt : MonotoneOn θ (Icc l r)) (eq : EqOn c (g ∘ θ) (Icc l r)) :
    lengthFrom c 0 =ᶠ[𝓝 t] (fun y => lengthFrom c 0 t + lengthFrom g (θ t) (θ y)) := by
  filter_upwards [Ioo_mem_nhds inside.1 inside.2] with y hy
  have E := (sub_length bv 0 t y).trans (length_in_chart ct mt eq
    (Ioo_subset_Icc_self inside) (Ioo_subset_Icc_self hy))
  linarith

private theorem continuous_length {c : ℝ → R3} (charts : ∀ t, RegularImageAt c t)
    (bv : LocallyBoundedVariationOn c univ) : Continuous (lengthFrom c 0) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨l,r,inside,θ,g,ct,mt,sg,reg,eq⟩ := charts t
  have th : ContinuousAt θ t := ct.continuousAt (Icc_mem_nhds inside.1 inside.2)
  exact (continuousAt_const.add (((hasDerivAt_length sg _ _).continuousAt).comp th)).congr
    (cumulative_in_chart bv inside ct mt.monotoneOn eq).symm

private theorem strictly_increasing_length {c : ℝ → R3} (bv : LocallyBoundedVariationOn c univ)
    (loc : ∀ t, ∃ U ∈ 𝓝 t, InjOn c U) : StrictMono (lengthFrom c 0) := by
  have mon := variationOnFromTo.monotoneOn bv (mem_univ (0:ℝ))
  intro a b ab
  apply lt_of_le_of_ne (mon (mem_univ a) (mem_univ b) ab.le)
  intro eq
  have zero := (variationOnFromTo.eq_left_iff bv (mem_univ 0) (mem_univ a) (mem_univ b)).mp eq
  have constant := (variationOnFromTo.eq_zero_iff_of_le bv (mem_univ a) (mem_univ b) ab.le).mp zero
  obtain ⟨U,hU,inj⟩ := loc a
  obtain ⟨r,hr,inside⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨z,az,zb⟩ := exists_between (lt_min ab (show a < a+r by linarith))
  have zU := inside (show z ∈ ball a r by rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr az)]; linarith [zb.trans_le (min_le_right ..)])
  exact az.ne (inj (mem_of_mem_nhds hU) zU (edist_eq_zero.mp (constant
    (show a ∈ univ ∩ Icc a b from ⟨trivial,le_rfl,ab.le⟩)
    (show z ∈ univ ∩ Icc a b from ⟨trivial,az.le,(zb.trans_le (min_le_left ..)).le⟩))))

private theorem length_shift {c : ℝ → R3} {P : ℝ} (period : Periodic c P) (a b : ℝ) :
    lengthFrom c (a+P) (b+P) = lengthFrom c a b := by
  let s (x : ℝ) := x+P
  have onto : Surjective s := fun y => ⟨y-P,sub_add_cancel y P⟩
  have e := variationOnFromTo.comp_eq_of_monotoneOn c (t := univ) s
    (show MonotoneOn s univ from fun _ _ _ _ h => by dsimp [s]; linarith) (mem_univ a) (mem_univ b)
  have compose : c ∘ s = c := funext period
  simpa only [compose,image_univ,onto.range_eq,s,lengthFrom] using e.symm

private theorem surjective_shift {F : ℝ → ℝ} (continuous : Continuous F) {P d : ℝ}
    (pos : 0 < d) (zero : F 0 = 0) (shift : ∀ x, F (x+P) = F x + d) :
    Surjective F := by
  have natStep (n : ℕ) : F (n*P) = n*d ∧ F (-(n*P)) = -(n*d) := by
    induction n with
    | zero => simp [zero]
    | succ n ih =>
      have down := shift (-((n+1:ℝ)*P))
      rw [show -((n+1:ℝ)*P)+P = -(n*P) by ring,ih.2] at down
      constructor
      · push_cast
        rw [add_mul,one_mul,shift,ih.1,add_mul,one_mul]
      · push_cast
        linarith
  intro y
  obtain ⟨n,hn⟩ := exists_nat_gt (|y|/d)
  have bound := (div_lt_iff₀ pos).mp hn
  have hval := natStep n
  have mem : y ∈ uIcc (F (-(n*P))) (F (n*P)) := by
    rw [hval.1,hval.2,uIcc_of_le (neg_le_self (by positivity : 0 ≤ (n:ℝ)*d))]
    exact ⟨by linarith [(abs_le.mp bound.le).1],(abs_le.mp bound.le).2⟩
  obtain ⟨x,_,eq⟩ := intermediate_value_uIcc (f := F) (a := -(n*P)) (b := n*P) continuous.continuousOn mem
  exact ⟨x,eq⟩

/-- The cumulative length of a parametrized circle with regular smooth image
charts has a continuous, strictly increasing inverse on the universal cover. -/
theorem length_clock {c : ℝ → R3} {P : ℝ} (pos : 0 < P) (per : Periodic c P)
    (charts : ∀ t, RegularImageAt c t) (loc : ∀ t, ∃ U ∈ 𝓝 t, InjOn c U) :
    ∃ (clock : ℝ ≃o ℝ) (d : ℝ), 0 < d ∧ (∀ t, clock t = lengthFrom c 0 t) ∧
      (∀ t, clock (t+P) = clock t + d) := by
  have bv := variation_of_charts charts
  let F := lengthFrom c 0
  have zero : F 0 = 0 := variationOnFromTo.self ..
  have inc := strictly_increasing_length bv loc
  have dpos : 0 < F P := zero ▸ inc pos
  have step (x : ℝ) : F (x+P) = F x + F P := by
    have e := length_shift per 0 x
    simp only [zero_add] at e
    linarith [sub_length bv 0 P (x+P)]
  have surj := surjective_shift (continuous_length charts bv) dpos zero step
  exact ⟨inc.orderIsoOfSurjective F surj,F P,dpos,fun _ => rfl,step⟩

/-- In cumulative length the chart changes are smooth and the velocity has
unit norm, including across the seams of the original topological time
parametrization. -/
theorem regular_clock_inverse {c : ℝ → R3} (charts : ∀ t, RegularImageAt c t)
    (clock : ℝ ≃o ℝ) (clockVal : ∀ t, clock t = lengthFrom c 0 t) (z : ℝ) :
    ContDiffAt ℝ ∞ (c ∘ clock.symm) z ∧ ‖deriv (c ∘ clock.symm) z‖ = 1 := by
  let x := clock.symm z
  obtain ⟨l,r,inside,θ,g,ct,mt,sg,reg,eq⟩ := charts x
  let u := θ x
  let k := ‖deriv g u‖
  have hk : k ≠ 0 := norm_ne_zero_iff.mpr reg
  let q (s : ℝ) := lengthFrom c 0 x + lengthFrom g u s
  have sq : ContDiffAt ℝ ∞ q u := contDiffAt_const.add (smooth_length_at sg u u reg)
  have dq : HasDerivAt q k u := by simpa [q,k] using (hasDerivAt_length sg u u).const_add (lengthFrom c 0 x)
  have d := sq.hasStrictDerivAt dq (by decide)
  let j := d.localInverse q k u hk
  have sj : ContDiffAt ℝ ∞ j (q u) := sq.to_localInverse (dq.hasFDerivAt_equiv hk) (by decide)
  have dj : HasDerivAt j k⁻¹ (q u) := (d.to_localInverse hk).hasDerivAt
  have val : q u = z := by
    change lengthFrom c 0 x + variationOnFromTo g univ u u = z
    rw [variationOnFromTo.self,add_zero,← clockVal,clock.apply_symm_apply]
  have ju : j (q u) = u := (d.eventually_left_inverse hk).self_of_nhds
  have th : ContinuousAt θ x := ct.continuousAt (Icc_mem_nhds inside.1 inside.2)
  have earlier : ∀ᶠ y in 𝓝 x, c y = g (j (clock y)) := by
    filter_upwards [Icc_mem_nhds inside.1 inside.2,
      cumulative_in_chart (variation_of_charts charts) inside ct mt.monotoneOn eq,
      th.tendsto.eventually (d.eventually_left_inverse hk)] with y hy hyq hji
    rw [clockVal,hyq]
    exact (eq hy).trans (congrArg g hji.symm)
  have near : (c ∘ clock.symm) =ᶠ[𝓝 z] (g ∘ j) := by
    filter_upwards [clock.symm.continuous.continuousAt.tendsto.eventually earlier] with t ht
    simpa only [Function.comp_apply,clock.apply_symm_apply] using ht
  have der := (sg.differentiable (by decide) (j (q u))).hasDerivAt.scomp (q u) dj
  rw [ju] at der
  rw [val] at sj der
  refine ⟨(sg.contDiffAt.comp _ sj).congr_of_eventuallyEq near,?_⟩
  rw [near.deriv_eq,der.deriv,norm_smul]
  simpa only [Real.norm_eq_abs,abs_inv,abs_of_nonneg (show 0 ≤ k from norm_nonneg _)] using inv_mul_cancel₀ hk

/-- Choose an ordinary smooth knot with precisely the image of a continuous
embedded parametrized circle covered by smooth regular image charts. -/
theorem smooth_knot_of_regular_image {c : ℝ → R3} (per : Periodic c (2*Real.pi))
    (inj : InjOn c (Ico 0 (2*Real.pi))) (charts : ∀ t, RegularImageAt c t)
    (loc : ∀ t, ∃ U ∈ 𝓝 t, InjOn c U) : ∃ K : Knot, range K.curve = range c := by
  let P := 2*Real.pi
  have hp : 0 < P := by dsimp [P]; positivity
  obtain ⟨clock,d,hd,cv,step⟩ := length_clock hp per charts loc
  let v := c ∘ clock.symm
  let r := d/P
  have rp : 0 < r := div_pos hd hp
  have turn : r*P = d := div_mul_cancel₀ _ hp.ne'
  have reg := regular_clock_inverse charts clock cv
  have vSmooth : ContDiff ℝ ∞ v := contDiff_iff_contDiffAt.mpr fun t => (reg t).1
  let Kcurve (t : ℝ) := v (r*t)
  have z : clock 0 = 0 := (cv 0).trans (variationOnFromTo.self ..)
  have one : clock P = d := by simpa [z] using step 0
  have back (t : ℝ) : clock.symm (t+d) = clock.symm t+P := by
    apply clock.injective
    rw [clock.apply_symm_apply,step,clock.apply_symm_apply]
  have image (x) (hx : x ∈ Ico 0 P) : clock.symm (r*x) ∈ Ico 0 P := by
    constructor
    · apply clock.le_iff_le.mp
      rw [z,clock.apply_symm_apply]
      exact mul_nonneg rp.le hx.1
    · apply clock.lt_iff_lt.mp
      rw [one,clock.apply_symm_apply,← turn]
      exact mul_lt_mul_of_pos_left hx.2 rp
  have curveSmooth : ContDiff ℝ ∞ Kcurve := vSmooth.comp (contDiff_const.mul contDiff_id)
  refine ⟨⟨Kcurve,curveSmooth,fun t => ?_,fun a ha b hb e => ?_,fun t => ?_⟩,?_⟩
  · change c (clock.symm (r*(t+P))) = c (clock.symm (r*t))
    rw [mul_add,turn,back,per]
  · exact mul_left_cancel₀ rp.ne' (clock.symm.injective (inj (image a ha) (image b hb) e))
  · have der := (vSmooth.differentiable (by decide) (r*t)).hasDerivAt.scomp t ((hasDerivAt_id t).const_mul r)
    have stepDer : deriv Kcurve t = r • deriv v (r*t) := by simpa [Kcurve,Function.comp_def] using der.deriv
    rw [stepDer]
    apply smul_ne_zero rp.ne'
    intro zero
    have e := (reg (r*t)).2
    change ‖deriv v (r*t)‖ = 1 at e
    simp [zero] at e
  · apply le_antisymm
    · rintro _ ⟨t,rfl⟩
      exact mem_range_self (clock.symm (r*t))
    · rintro _ ⟨s,rfl⟩
      refine ⟨clock s/r,?_⟩
      change c (clock.symm (r*(clock s/r))) = c s
      rw [mul_comm r,div_mul_cancel₀ _ rp.ne',clock.symm_apply_apply]

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CurveLength
