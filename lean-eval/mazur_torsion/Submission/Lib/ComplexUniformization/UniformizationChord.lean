import Submission.Lib.ComplexUniformization.UniformizationAnalysis
/-! # Weierstrass functions and the chord law
Adapted from: here:root
Original proof by x0001, commit e207ae3, Submission/Obl/Root/UniformizationChord.lean.
-/
namespace Submission.Lib.ComplexUniformization
open Filter Set
open scoped Topology
noncomputable section
private def slopeDiff (L : PeriodPair) (w z : ℂ) :=
  (ycoord L (z+w)+ycoord L z)/(xcoord L (z+w)-xcoord L z)
private def diffX (L : PeriodPair) (w z : ℂ) :=
  (slopeDiff L w z)^2-xcoord L (z+w)-xcoord L z
private def diffY (L : PeriodPair) (w z : ℂ) :=
  slopeDiff L w z*(xcoord L (z+w)-diffX L w z)-ycoord L (z+w)
private theorem slope_times (L : PeriodPair) {z w : ℂ} (hn : xcoord L (z+w) ≠ xcoord L z) :
    slopeDiff L w z*(xcoord L (z+w)-xcoord L z) = ycoord L (z+w)+ycoord L z :=
  div_mul_cancel₀ _ (sub_ne_zero.mpr hn)
private theorem slope_diff_deriv (L : PeriodPair) {w z : ℂ} (hz : z ∉ L.lattice)
    (hzw : z+w ∉ L.lattice) (hn : xcoord L (z+w) ≠ xcoord L z) :
    HasDerivAt (slopeDiff L w) (xcoord L (z+w)-xcoord L z) z := by
  let dx := xcoord L (z+w)-xcoord L z
  have hdx : dx ≠ 0 := sub_ne_zero.mpr hn
  have hconj : (ycoord L (z+w)+ycoord L z)*(ycoord L (z+w)-ycoord L z) =
      dx*((xcoord L (z+w))^2+xcoord L (z+w)*xcoord L z+(xcoord L z)^2+coeffA L) := by
    dsimp only [dx]; linear_combination on_cubic L hzw - on_cubic L hz
  have hy₁ := (yderiv L hzw).comp z ((hasDerivAt_id z).add_const w)
  have hx₁ := (xderiv L hzw).comp z ((hasDerivAt_id z).add_const w)
  have hd := (hy₁.add (yderiv L hz)).div (hx₁.sub (xderiv L hz)) hdx
  convert hd using 1
  · rfl
  dsimp only [Function.comp_apply,id_eq,Pi.sub_apply,Pi.add_apply]
  apply (eq_div_iff (pow_ne_zero 2 hdx)).mpr
  dsimp only [dx] at hconj ⊢
  linear_combination 2*hconj
private theorem diffX_deriv (L : PeriodPair) {w z : ℂ} (hz : z ∉ L.lattice)
    (hzw : z+w ∉ L.lattice) (hn : xcoord L (z+w) ≠ xcoord L z) :
    HasDerivAt (diffX L w) 0 z := by
  have hs := (slope_diff_deriv L hz hzw hn).fun_pow 2
  have hx := (xderiv L hzw).comp z ((hasDerivAt_id z).add_const w)
  convert (hs.sub hx).sub (xderiv L hz) using 1
  · rfl
  linear_combination -2*slope_times L hn
private theorem diffX_rational (L : PeriodPair) {w z : ℂ} (hz : z ∉ L.lattice)
    (hzw : z+w ∉ L.lattice) (hn : xcoord L (z+w) ≠ xcoord L z) :
    diffX L w z =
      (xcoord L (z+w)*xcoord L z*(xcoord L (z+w)+xcoord L z) +
        coeffA L*(xcoord L (z+w)+xcoord L z)+2*coeffB L +
        2*ycoord L (z+w)*ycoord L z)/(xcoord L (z+w)-xcoord L z)^2 := by
  rw [diffX,slopeDiff,div_pow]
  apply (eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr hn))).mpr
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr hn))]
  linear_combination on_cubic L hzw + on_cubic L hz
private def regularDen (L : PeriodPair) (w z : ℂ) := z^2*xcoord L (z+w)-regularX L z
private def regularDiff (L : PeriodPair) (w z : ℂ) :=
  (xcoord L (z+w)*regularX L z*(z^2*xcoord L (z+w)+regularX L z) +
    coeffA L*z^2*(z^2*xcoord L (z+w)+regularX L z)+2*coeffB L*z^4 +
    2*ycoord L (z+w)*z*regularY L z)/(regularDen L w z)^2
private def regularSlope (L : PeriodPair) (w z : ℂ) :=
  (z^3*ycoord L (z+w)+regularY L z)/regularDen L w z
private theorem regularDen_zero (L : PeriodPair) (w : ℂ) : regularDen L w 0 = -1 := by simp [regularDen]
private theorem regularDiff_zero (L : PeriodPair) (w : ℂ) : regularDiff L w 0 = xcoord L w := by
  simp [regularDiff,regularDen_zero]
private theorem regularSlope_zero (L : PeriodPair) (w : ℂ) : regularSlope L w 0 = 1 := by
  simp [regularSlope,regularDen_zero]
private theorem regular_analytic (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    AnalyticAt ℂ (regularDen L w) 0 ∧ AnalyticAt ℂ (regularDiff L w) 0 ∧
      AnalyticAt ℂ (regularSlope L w) 0 := by
  have hx : AnalyticAt ℂ (fun z => xcoord L (z+w)) 0 :=
    (analytic_x L hw).comp_of_eq (by fun_prop) (zero_add w)
  have hy : AnalyticAt ℂ (fun z => ycoord L (z+w)) 0 :=
    (analytic_y L hw).comp_of_eq (by fun_prop) (zero_add w)
  have hu := analytic_regularX L
  have hv := analytic_regularY L
  have hd : AnalyticAt ℂ (regularDen L w) 0 := by unfold regularDen; fun_prop
  have hn : regularDen L w 0 ≠ 0 := by simp [regularDen_zero]
  refine ⟨hd,?_,?_⟩
  · unfold regularDiff
    have hnum : AnalyticAt ℂ (fun z => xcoord L (z+w)*regularX L z*(z^2*xcoord L (z+w)+regularX L z) +
        coeffA L*z^2*(z^2*xcoord L (z+w)+regularX L z)+2*coeffB L*z^4 +
        2*ycoord L (z+w)*z*regularY L z) 0 := by fun_prop
    exact hnum.div (hd.pow 2) (pow_ne_zero 2 hn)
  · unfold regularSlope
    have hnum : AnalyticAt ℂ (fun z => z^3*ycoord L (z+w)+regularY L z) 0 := by fun_prop
    exact hnum.div hd hn
private theorem regularDen_eq (L : PeriodPair) (w : ℂ) {z : ℂ} (hz : z ≠ 0) :
    regularDen L w z = z^2*(xcoord L (z+w)-xcoord L z) := by
  rw [regularDen,regularX_eq L hz]; ring
private theorem regularSlope_eq (L : PeriodPair) (w : ℂ) {z : ℂ} (hz : z ≠ 0)
    (hn : xcoord L (z+w) ≠ xcoord L z) : regularSlope L w z = z*slopeDiff L w z := by
  rw [regularSlope,regularDen_eq L w hz,regularY_eq L hz,slopeDiff]
  rw [mul_div_assoc',div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hz) (sub_ne_zero.mpr hn))
    (sub_ne_zero.mpr hn)]
  ring
private theorem regularDiff_eq (L : PeriodPair) {w z : ℂ} (hz : z ≠ 0) (hl : z ∉ L.lattice)
    (hlw : z+w ∉ L.lattice) (hn : xcoord L (z+w) ≠ xcoord L z) :
    regularDiff L w z = diffX L w z := by
  rw [regularDiff,diffX_rational L hl hlw hn,regularX_eq L hz,regularY_eq L hz,regularDen_eq L w hz]
  apply (div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero 2 hz) (sub_ne_zero.mpr hn)))
    (pow_ne_zero 2 (sub_ne_zero.mpr hn))).mpr
  ring
private def good (L : PeriodPair) (w z : ℂ) :=
  z ∉ L.lattice ∧ z+w ∉ L.lattice ∧ xcoord L (z+w) ≠ xcoord L z
private theorem eventually_good (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), good L w z := by
  have hden := (regular_analytic L hw).1.continuousAt.eventually_ne (by simp [regularDen_zero] :
    regularDen L w 0 ≠ 0)
  have hzn : ∀ᶠ z in 𝓝 (0:ℂ), z+w ∉ L.lattice :=
    (continuous_add_const w).continuousAt.preimage_mem_nhds
      (L.isClosed_lattice.isOpen_compl.mem_nhds (show 0+w ∉ L.lattice by rwa [zero_add]))
  filter_upwards [off_lattice_near_zero L,mem_nhdsWithin_of_mem_nhds hzn,
    mem_nhdsWithin_of_mem_nhds hden,self_mem_nhdsWithin] with z hz hzw hn h0
  rw [regularDen_eq L w h0] at hn
  exact ⟨hz,hzw,sub_ne_zero.mp (right_ne_zero_of_mul hn)⟩
private theorem good_open (L : PeriodPair) {w z : ℂ} (h : good L w z) :
    ∀ᶠ v in 𝓝 z, good L w v := by
  obtain ⟨hz,hzw,hn⟩ := h
  have hx := (analytic_x L hz).continuousAt
  have hw := (analytic_x L hzw).continuousAt.comp (x := z) (continuous_add_const w).continuousAt
  filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz,
    (continuous_add_const w).continuousAt.preimage_mem_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds hzw),
    (hw.sub hx).eventually_ne (sub_ne_zero.mpr hn)] with v hv hvw hd
  exact ⟨hv,hvw,sub_ne_zero.mp hd⟩
private theorem nearby_diffX (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), diffX L w z = xcoord L w := by
  have hD : ∀ᶠ z in 𝓝[≠] (0:ℂ), deriv (regularDiff L w) z = 0 := by
    filter_upwards [eventually_good L hw,self_mem_nhdsWithin] with z hz hn
    have he : regularDiff L w =ᶠ[𝓝 z] diffX L w := by
      filter_upwards [good_open L hz,isOpen_compl_singleton.mem_nhds hn] with v hv hvn
      exact regularDiff_eq L hvn hv.1 hv.2.1 hv.2.2
    rw [he.deriv_eq,(diffX_deriv L hz.1 hz.2.1 hz.2.2).deriv]
  have he := locally_const_of_deriv (regular_analytic L hw).2.1 hD
  filter_upwards [eventually_good L hw,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds he] with z hz hn hk
  rwa [regularDiff_eq L hn hz.1 hz.2.1 hz.2.2,regularDiff_zero] at hk
private theorem chord_on_cubic {X Y U V A B s : ℂ} (h : X ≠ U)
    (h₁ : Y^2 = X^3+A*X+B) (h₀ : V^2 = U^3+A*U+B) (hl : s*(X-U)=Y+V) :
    let D := s^2-X-U
    (s*(X-D)-Y)^2 = D^3+A*D+B := by
  have hh : s*(Y-V) = X^2+X*U+U^2+A := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    linear_combination (Y-V)*hl + h₁ - h₀
  dsimp only
  linear_combination h₁ + (X-(s^2-X-U))*(s*hl-hh)
private theorem nearby_diffY (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), diffY L w z = ycoord L w := by
  have hsq : ∀ᶠ z in 𝓝[≠] (0:ℂ), (diffY L w z)^2 = (ycoord L w)^2 := by
    filter_upwards [eventually_good L hw,nearby_diffX L hw] with z hz hx
    have he := chord_on_cubic hz.2.2 (on_cubic L hz.2.1) (on_cubic L hz.1) (slope_times L hz.2.2)
    change (diffY L w z)^2 = (diffX L w z)^3+coeffA L*(diffX L w z)+coeffB L at he
    rwa [hx,← on_cubic L hw] at he
  by_cases hh : ycoord L w = 0
  · rw [hh] at hsq ⊢
    exact hsq.mono (fun z h => by simpa using h)
  have hR : Tendsto (regularSlope L w) (𝓝[≠] (0:ℂ)) (𝓝 1) := by
    simpa only [ContinuousWithinAt,regularSlope_zero] using (regular_analytic L hw).2.2.continuousAt.continuousWithinAt
      (s := ({0}ᶜ : Set ℂ))
  have hq : Tendsto (fun z => (xcoord L (z+w)-xcoord L w)/z)
      (𝓝[≠] (0:ℂ)) (𝓝 (2*ycoord L w)) := by
    simpa only [smul_eq_mul,div_eq_inv_mul,add_comm w] using (xderiv L hw).tendsto_slope_zero
  have hy : ContinuousAt (fun z => ycoord L (z+w)) 0 :=
    ((analytic_y L hw).comp_of_eq (by fun_prop : AnalyticAt ℂ (fun z : ℂ => z+w) 0)
      (zero_add w)).continuousAt
  have hY : Tendsto (diffY L w) (𝓝[≠] (0:ℂ)) (𝓝 (ycoord L w)) := by
    have hh := (hR.mul hq).sub (hy.tendsto.mono_left nhdsWithin_le_nhds)
    simp only [zero_add,one_mul,show 2*ycoord L w-ycoord L w = ycoord L w by ring] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin,eventually_good L hw,nearby_diffX L hw] with z hn hz hx
    rw [regularSlope_eq L w hn hz.2.2,diffY,hx]
    have hn0 : z ≠ 0 := hn
    field_simp
  have hne : ycoord L w ≠ -ycoord L w := by intro h; apply hh; linear_combination h/2
  filter_upwards [hsq,hY.eventually_ne hne] with z hz hn
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hz).resolve_right hn
private def regularDomain (L : PeriodPair) (w : ℂ) := {z : ℂ | z ∉ L.lattice ∧ z+w ∉ L.lattice}
private theorem regularDomain_countable (L : PeriodPair) (w : ℂ) : (regularDomain L w)ᶜ.Countable := by
  apply ((lattice_countable L).union ((lattice_countable L).preimage
    (add_left_injective w : Function.Injective (fun z : ℂ => z+w)))).mono
  intro z hz
  by_contra hh
  exact hz ⟨fun hl => hh (Or.inl hl),fun hl => hh (Or.inr hl)⟩
/-- Adding the parameter w in the complex plane gives the chord law: the
difference of the points at z+w and z has coordinates (℘(w),℘'(w)/2). -/
theorem chord_difference (L : PeriodPair) {w z : ℂ} (hw : w ∉ L.lattice)
    (hz : z ∉ L.lattice) (hzw : z+w ∉ L.lattice) (hne : xcoord L (z+w) ≠ xcoord L z) :
    let s := (ycoord L (z+w)+ycoord L z)/(xcoord L (z+w)-xcoord L z)
    s^2-xcoord L (z+w)-xcoord L z = xcoord L w ∧
      s*(xcoord L (z+w)-xcoord L w)-ycoord L (z+w) = ycoord L w := by
  let U := regularDomain L w
  have hshift (v : ℂ) : AnalyticAt ℂ (fun z : ℂ => z+w) v := by fun_prop
  have hu (v) (hv : v ∈ U) :
      AnalyticAt ℂ (xcoord L) v ∧ AnalyticAt ℂ (ycoord L) v ∧
      AnalyticAt ℂ (fun z => xcoord L (z+w)) v ∧ AnalyticAt ℂ (fun z => ycoord L (z+w)) v :=
    ⟨analytic_x L hv.1,analytic_y L hv.1,(analytic_x L hv.2).comp_of_eq (hshift v) rfl,
      (analytic_y L hv.2).comp_of_eq (hshift v) rfl⟩
  have hx : EqOn (fun v => (ycoord L (v+w)+ycoord L v)^2)
      (fun v => (xcoord L w+xcoord L (v+w)+xcoord L v)*(xcoord L (v+w)-xcoord L v)^2) U := by
    apply analytic_eq_off_countable 0 (regularDomain_countable L w)
    · intro v hv; obtain ⟨_,h₂,_,h₄⟩ := hu v hv; exact (h₄.add h₂).pow 2
    · intro v hv; obtain ⟨h₁,_,h₃,_⟩ := hu v hv
      exact (((analyticAt_const (v := xcoord L w)).add h₃).add h₁).mul ((h₃.sub h₁).pow 2)
    · filter_upwards [eventually_good L hw,nearby_diffX L hw] with v hv he
      refine ⟨⟨hv.1,hv.2.1⟩,?_⟩
      unfold diffX slopeDiff at he
      rw [div_pow] at he
      have hc : (ycoord L (v+w)+ycoord L v)^2 / (xcoord L (v+w)-xcoord L v)^2 = xcoord L w+xcoord L (v+w)+xcoord L v := by
        linear_combination he
      exact (div_eq_iff (pow_ne_zero 2 (sub_ne_zero.mpr hv.2.2))).mp hc
  have hy : EqOn (fun v => (ycoord L (v+w)+ycoord L v)*(xcoord L (v+w)-xcoord L w))
      (fun v => (ycoord L w+ycoord L (v+w))*(xcoord L (v+w)-xcoord L v)) U := by
    apply analytic_eq_off_countable 0 (regularDomain_countable L w)
    · intro v hv; obtain ⟨_,h₂,h₃,h₄⟩ := hu v hv
      exact (h₄.add h₂).mul (h₃.sub (analyticAt_const (v := xcoord L w)))
    · intro v hv; obtain ⟨h₁,_,h₃,h₄⟩ := hu v hv
      exact ((analyticAt_const (v := ycoord L w)).add h₄).mul (h₃.sub h₁)
    · filter_upwards [eventually_good L hw,nearby_diffX L hw,nearby_diffY L hw] with v hv hX hY
      refine ⟨⟨hv.1,hv.2.1⟩,?_⟩
      rw [diffY,hX] at hY
      linear_combination (xcoord L (v+w)-xcoord L v)*hY -
        (xcoord L (v+w)-xcoord L w)*slope_times L hv.2.2
  have hreg : z ∈ U := ⟨hz,hzw⟩
  have hX := hx hreg
  have hY := hy hreg
  dsimp only at hX hY ⊢
  constructor
  · rw [div_pow,(div_eq_iff (pow_ne_zero 2 (sub_ne_zero.mpr hne))).mpr hX]; ring
  · rw [div_mul_eq_mul_div,(div_eq_iff (sub_ne_zero.mpr hne)).mpr hY]; ring
/-- For a fixed nonperiod w the hypotheses of the chord formula hold
throughout a punctured neighborhood of every point of the complex plane. -/
theorem eventually_chord_domain (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) (a : ℂ) :
    ∀ᶠ z in 𝓝[≠] a, z ∉ L.lattice ∧ z+w ∉ L.lattice ∧ xcoord L (z+w) ≠ xcoord L z := by
  have hlat (p : ℂ) : ∀ᶠ z in 𝓝[≠] p, z ∉ L.lattice := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (L.compl_lattice_sdiff_singleton_mem_nhds p)] with z hz hn
    exact fun hl => hn ⟨hl,hz⟩
  have htrans : Tendsto (fun z : ℂ => z+w) (𝓝[≠] a) (𝓝[≠] (a+w)) := by
    simp [Tendsto]
  have hu := (hlat a).and (htrans.eventually (hlat (a+w)))
  have hne : ∀ᶠ z in 𝓝[≠] a, xcoord L (z+w) ≠ xcoord L z := by
    by_contra! hn
    have h₁ : MeromorphicAt (fun z => xcoord L (z+w)) a :=
      meromorphicAt_fun_comp_add_const_iff_meromorphicAt.mpr (L.meromorphic_weierstrassP _)
    have he := (h₁.frequently_eq_iff_eventuallyEq (L.meromorphic_weierstrassP a)).mp hn
    have hfull : EqOn (fun z => xcoord L (z+w)) (xcoord L) (regularDomain L w) :=
      analytic_eq_off_countable a (regularDomain_countable L w)
        (fun z hz => (analytic_x L hz.2).comp_of_eq (by fun_prop : AnalyticAt ℂ (fun z : ℂ => z+w) z) rfl)
        (fun z hz => analytic_x L hz.1) (hu.and he)
    obtain ⟨z,hz⟩ := (eventually_good L hw).exists
    exact hz.2.2 (hfull ⟨hz.1,hz.2.1⟩)
  filter_upwards [hu,hne] with z hz hn using ⟨hz.1,hz.2,hn⟩
end
end Submission.Lib.ComplexUniformization
