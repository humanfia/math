import Submission.Lib.LatticeTrace
/-! # Weierstrass functions and the chord law
Adapted from: here:root
Original proof by x0001, commit e207ae3, Submission/Obl/Root/UniformizationAnalysis.lean.
-/
namespace Submission.Lib.ComplexUniformization
open Filter Set WeierstrassCurve WeierstrassCurve.Affine
open scoped Topology
noncomputable section
abbrev xcoord (L : PeriodPair) := L.weierstrassP
def ycoord (L : PeriodPair) (z : ℂ) := L.derivWeierstrassP z / 2
def coeffA (L : PeriodPair) := -L.g₂/4
def coeffB (L : PeriodPair) := -L.g₃/4
theorem on_cubic (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    (ycoord L z)^2 = (xcoord L z)^3+coeffA L*xcoord L z+coeffB L := by
  unfold ycoord xcoord coeffA coeffB
  linear_combination (L.derivWeierstrassP_sq z hz)/4
theorem analytic_x (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) : AnalyticAt ℂ (xcoord L) z :=
  L.analyticOnNhd_weierstrassP z hz
theorem analytic_y (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) : AnalyticAt ℂ (ycoord L) z :=
  (L.analyticOnNhd_derivWeierstrassP z hz).div analyticAt_const (by norm_num)
theorem xderiv (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (xcoord L) (2*ycoord L z) z := by
  convert (analytic_x L hz).differentiableAt.hasDerivAt using 1
  rw [xcoord,L.deriv_weierstrassP]
  unfold ycoord; ring
def regularX (L : PeriodPair) (z : ℂ) := 1+z^2*L.weierstrassPExcept 0 z
def regularY (L : PeriodPair) (z : ℂ) := -1+z^3*L.derivWeierstrassPExcept 0 z/2
theorem analytic_regularX (L : PeriodPair) : AnalyticAt ℂ (regularX L) 0 := by
  have h := L.analyticOnNhd_weierstrassPExcept 0 0 (by simp)
  unfold regularX; fun_prop
theorem analytic_regularY (L : PeriodPair) : AnalyticAt ℂ (regularY L) 0 := by
  have h := L.analyticAt_derivWeierstrassPExcept 0
  unfold regularY; fun_prop
@[simp] theorem regularX_zero (L : PeriodPair) : regularX L 0 = 1 := by simp [regularX]
@[simp] theorem regularY_zero (L : PeriodPair) : regularY L 0 = -1 := by simp [regularY]
theorem regularX_eq (L : PeriodPair) {z : ℂ} (hz : z ≠ 0) : regularX L z = z^2*xcoord L z := by
  have h := L.weierstrassPExcept_add (0 : L.lattice) z
  simp only [ZeroMemClass.coe_zero,sub_zero,zero_pow (by decide : 2 ≠ 0),div_zero] at h
  rw [xcoord,← h]
  unfold regularX; field_simp; ring
theorem regularY_eq (L : PeriodPair) {z : ℂ} (hz : z ≠ 0) : regularY L z = z^3*ycoord L z := by
  have h := L.derivWeierstrassPExcept_sub (0 : L.lattice) z
  simp only [ZeroMemClass.coe_zero,sub_zero] at h
  rw [ycoord,← h]
  unfold regularY; field_simp; ring
theorem off_lattice_near_zero (L : PeriodPair) : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∉ L.lattice := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (L.compl_lattice_sdiff_singleton_mem_nhds 0)] with z hn h
  exact fun hl => h ⟨hl,hn⟩
theorem lattice_countable (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  have : Countable L.lattice := countable_of_Lindelof_of_discrete
  exact to_countable _
theorem complex_rank_gt_one : 1 < Module.rank ℝ ℂ := by
  rw [← Module.finrank_eq_rank,Complex.finrank_real_complex]
  norm_num
/-- An identity of analytic functions away from finitely many translates of
a lattice extends from any punctured disc where it holds. -/
theorem analytic_eq_off_countable (a : ℂ) {s : Set ℂ} (hs : sᶜ.Countable)
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f s) (hg : AnalyticOnNhd ℂ g s)
    (hnear : ∀ᶠ z in 𝓝[≠] a, z ∈ s ∧ f z = g z) : EqOn f g s := by
  have hc : IsPreconnected s := by
    simpa only [compl_compl] using (hs.isConnected_compl_of_one_lt_rank complex_rank_gt_one).isPreconnected
  obtain ⟨v,hv,hvo,hm⟩ := mem_nhdsWithin.mp hnear
  obtain ⟨z,hz,hn⟩ : (v ∩ ({a}ᶜ : Set ℂ)).Nonempty :=
    Filter.nonempty_of_mem (mem_nhdsWithin.mpr ⟨v,hv,hvo,Subset.rfl⟩ :
      v ∩ ({a}ᶜ : Set ℂ) ∈ 𝓝[≠] a)
  have hmem := hm ⟨hz,hn⟩
  apply hf.eqOn_of_preconnected_of_eventuallyEq hg hc hmem.1
  filter_upwards [(hv.inter isClosed_singleton.isOpen_compl).mem_nhds (x := z) ⟨hz,hn⟩] with w hw
  exact (hm hw).2
theorem yderiv (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    HasDerivAt (ycoord L) (3*(xcoord L w)^2+coeffA L) w := by
  have h := (L.analyticOnNhd_derivWeierstrassP w hw).differentiableAt.hasDerivAt
  rw [Lib.LatticeTrace.weierstrassP_second L hw] at h
  convert h.div_const (2:ℂ) using 1
  · rfl
  unfold coeffA xcoord; ring
/-- Each complex value occurs as an abscissa away from the lattice.
The reciprocal of an omitted value would extend to a bounded entire
function vanishing at every lattice point. -/
theorem xcoord_surjective (L : PeriodPair) (a : ℂ) : ∃ z ∉ L.lattice, xcoord L z = a := by
  classical
  by_contra! h
  let f (z : ℂ) : ℂ := if z ∈ L.lattice then 0 else (xcoord L z-a)⁻¹
  have hf₀ : f 0 = 0 := ite_eq_left (zero_mem _)
  have hperiod (z l : ℂ) (hl : l ∈ L.lattice) : f (z+l) = f z := by
    dsimp only [f]
    rw [add_mem_cancel_right hl,show xcoord L (z+l) = xcoord L z from L.weierstrassP_add_coe z ⟨l,hl⟩]
  have h₀ : AnalyticAt ℂ f 0 := by
    have hreg : AnalyticAt ℂ (fun z => z^2/(regularX L z-a*z^2)) 0 := by
      have hpow : AnalyticAt ℂ (fun z : ℂ => z^2) 0 := by fun_prop
      have hsub : AnalyticAt ℂ (fun z => regularX L z-a*z^2) 0 :=
        (analytic_regularX L).sub ((analyticAt_const (𝕜 := ℂ) (v := a)).mul hpow)
      exact hpow.div hsub (by simp)
    apply hreg.congr
    filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0] with z hz
    by_cases he : z = 0
    · subst z; simp [hf₀]
    have hn : z ∉ L.lattice := fun hl => hz ⟨hl,he⟩
    dsimp only [f]; rw [ite_eq_right hn,regularX_eq L he]
    have hne := sub_ne_zero.mpr (h z hn)
    rw [show z^2*xcoord L z-a*z^2=z^2*(xcoord L z-a) by ring]
    field_simp
  have hf : Differentiable ℂ f := by
    intro z
    by_cases hz : z ∈ L.lattice
    · have hc : AnalyticAt ℂ (fun w => f (w-z)) z := by
        apply h₀.comp_of_eq (by fun_prop); simp
      have he : (fun w => f (w-z)) = f := by
        ext w; simpa only [sub_add_cancel] using (hperiod (w-z) z hz).symm
      rw [he] at hc
      exact hc.differentiableAt
    · apply AnalyticAt.differentiableAt
      apply ((analytic_x L hz).sub analyticAt_const |>.inv (sub_ne_zero.mpr (h z hz))).congr
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
      exact (ite_eq_right hw).symm
  have hb := (IsZLattice.isCompact_range_of_periodic L.lattice f hf.continuous hperiod).isBounded
  have hv := hf.apply_eq_apply_of_bounded hb (L.ω₁/2) 0
  rw [hf₀] at hv
  have ha := L.ω₁_div_two_notMem_lattice
  exact inv_ne_zero (sub_ne_zero.mpr (h _ ha)) ((ite_eq_right ha).symm.trans hv)
/-- A regular function with vanishing derivative on a punctured neighborhood
is locally constant across the puncture. -/
theorem locally_const_of_deriv {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hd : ∀ᶠ z in 𝓝[≠] (0:ℂ), deriv f z = 0) :
    ∀ᶠ z in 𝓝 (0:ℂ), f z = f 0 := by
  have hzero : deriv f 0 = 0 := tendsto_nhds_unique hf.deriv.continuousAt.continuousWithinAt
    (tendsto_const_nhds.congr' (hd.mono fun _ hz => hz.symm))
  have hall : ∀ᶠ z in 𝓝 (0:ℂ), deriv f z = 0 := by
    rw [eventually_nhdsWithin_iff] at hd
    filter_upwards [hd] with z hz
    by_cases he : z = 0
    · rwa [he]
    · exact hz he
  obtain ⟨r,hr,hm⟩ := Metric.mem_nhds_iff.mp (hf.eventually_analyticAt.and hall)
  have hball := Metric.isOpen_ball (x := (0:ℂ)) (ε := r)
  filter_upwards [hball.mem_nhds (Metric.mem_ball_self hr)] with z hz
  apply hball.is_const_of_deriv_eq_zero (𝕜 := ℂ) Metric.isPreconnected_ball _ _ hz (Metric.mem_ball_self hr)
  · intro w hw; exact (hm hw).1.differentiableAt.differentiableWithinAt
  · intro w hw; exact (hm hw).2
end
end Submission.Lib.ComplexUniformization
