import Submission.Obl.Clifford__collarJetBounds.Collar.Flow

/-! # Localization of the support of a ball variation -/

open Submission.Lib
open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Filter Set Metric
open scoped Topology ContDiff

set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__collarJetBounds.Collar

open Submission.Lib.CliffordJets Submission.Lib.CliffordReturn

variable {H V : Profile} {p : Point} {δ r a : ℝ}

theorem scale_one (p : Point) : scalePoint 1 p = p := by simp [scalePoint]

theorem cont_radius : Continuous radius := by delta radius dot; fun_prop

theorem cont_scale : Continuous (fun z : ℝ × Point => scalePoint z.1 z.2) := by
  delta scalePoint
  fun_prop

theorem scale_concentrate {y : Point} {U : Set (Point × ℝ)}
    (hp : p ∈ unitSection) (hy : y ∈ unitSection) (hu : U ∈ 𝓝 (p,0))
    {b : (Point × ℝ) × Point → Point} (hb : ContinuousAt b ((p,0),y))
    (hbw : b ((p,0),y) = y) :
    ∀ᶠ v in 𝓝 ((p,(0:ℝ)),y), ∀ a : ℝ, 0 < a →
      v.1.1 = scalePoint a (b v) → (scalePoint a v.2,v.1.2) ∈ U := by
  let w : (Point × ℝ) × Point := ((p,0),y)
  let A (v : (Point × ℝ) × Point) := radius v.1.1 / radius (b v)
  change b w = y at hbw
  change ContinuousAt b w at hb
  have h₁ : radius (b w) = 1 := by rw [hbw,section_radius hy]
  have hd := cont_radius.continuousAt.comp hb
  have h₂ : ContinuousAt A w :=
    (cont_radius.continuousAt.comp continuousAt_fst.fst).div hd (by change radius (b w) ≠ 0; rw [h₁]; exact one_ne_zero)
  have hA : A w = 1 := by change radius p / radius (b w) = 1; rw [h₁,section_radius hp,div_one]
  suffices he : ∀ᶠ v in 𝓝 w, v.1.1 = scalePoint (A v) (b v) →
      (scalePoint (A v) v.2,v.1.2) ∈ U by
    filter_upwards [he,hd.eventually_ne (show radius (b w) ≠ 0 by rw [h₁]; norm_num)]
      with v hv hv' a ha he
    have he' : A v = a := by
      change radius v.1.1 / radius (b v) = a
      rw [he,radius_scale ha,mul_div_cancel_right₀ _ (show radius (b v) ≠ 0 from hv')]
    rw [he'] at hv; exact hv he
  by_cases e : y = p
  · have hc : ContinuousAt (fun v => (scalePoint (A v) v.2,v.1.2)) w :=
      (cont_scale.continuousAt.comp (h₂.prodMk_nhds continuousAt_snd)).prodMk_nhds
        continuousAt_fst.snd
    have ht := hc.tendsto
    change Tendsto _ _ (𝓝 (scalePoint (A w) y,(0:ℝ))) at ht
    rw [hA,scale_one,e] at ht
    exact (ht.eventually hu).mono fun _ h _ => h
  have hc : ContinuousAt (fun v => v.1.1 - scalePoint (A v) (b v)) w :=
    continuousAt_fst.fst.sub (cont_scale.continuousAt.comp (h₂.prodMk_nhds hb))
  have hne : w.1.1 - scalePoint (A w) (b w) ≠ 0 := by
    rw [hA,hbw,scale_one]; exact sub_ne_zero.mpr (Ne.symm e)
  exact (hc.eventually_ne hne).mono fun _ h h' => (h (sub_eq_zero.mpr h')).elim

/-- If a point close to the section belongs to the tube, its representing
base point after dilation is close to that point too, uniformly over the section. -/
theorem localize (hh : Admissible H) (hp : p ∈ unitSection)
    {U : Set (Point × ℝ)} (hu : U ∈ 𝓝 (p,0)) :
    ∀ᶠ z in 𝓝 (p,(0:ℝ)), ∀ y ∈ unitSection, ∀ a : ℝ, 0 < a →
      z.1 = scalePoint a (tube H y z.2) → (scalePoint a y,z.2) ∈ U := by
  let b (w : (Point × ℝ) × Point) := tube H w.2 w.1.2
  let P (w : (Point × ℝ) × Point) :=
    ∀ a : ℝ, 0 < a → w.1.1 = scalePoint a (b w) → (scalePoint a w.2,w.1.2) ∈ U
  have he : ∀ᶠ w in 𝓝ˢ ({(p,(0:ℝ))} ×ˢ unitSection), P w := by
    rw [eventually_nhdsSet_iff_forall]
    rintro ⟨z,y⟩ ⟨hz,hy⟩
    obtain rfl : z = (p,0) := hz
    let w : (Point × ℝ) × Point := ((p,0),y)
    have hw : Tendsto (fun v : (Point × ℝ) × Point => (v.2,v.1.2)) (𝓝 w) (𝓝 (y,0)) :=
      (continuous_snd.tendsto w).prodMk_nhds ((continuous_snd.comp continuous_fst).tendsto w)
    have hb : ContinuousAt b w := by
      let B := fun t : Point × ℝ => tube H t.1 t.2
      let d := fun v : (Point × ℝ) × Point => (v.2,v.1.2)
      have hc : ContinuousAt B (d w) := (tube_smooth hh hy).self_of_nhds.continuousAt
      change ContinuousAt (B ∘ d) w
      exact hc.comp (show ContinuousAt d w from hw)
    have hbw : b w = y := tube_zero H y
    exact scale_concentrate hp hy hu hb hbw
  rw [isCompact_singleton.nhdsSet_prod_eq section_compact, nhdsSet_singleton] at he
  obtain ⟨s,hs,t,ht,h⟩ := mem_prod_iff.mp he
  filter_upwards [hs] with z hz
  exact fun y hy => h (a := (z,y)) ⟨hz,subset_of_mem_nhdsSet ht hy⟩

theorem support (hh : Admissible H) (hp : p ∈ unitSection)
    {U : Set (Point × ℝ)} (hu : U ∈ 𝓝 (p,0)) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p), ∀ V : Profile, InBall H z.1 V → z.2 ∈ half → V z.2 ≠ 0 →
      ∃ w ∈ U, straight H w = (z.2,0) ∧ |w.2| < z.1 := by
  obtain ⟨ε,he,hb⟩ := nhds_basis_closedBall.eventually_iff.mp (localize hh hp hu)
  filter_upwards [prod_mem_nhds (gt_mem_nhds he) (closedBall_mem_nhds p he)]
    with z hz V hv hs hne
  obtain ⟨y,hy,hy',r,hr,a,ha,hz'⟩ := hv.2.2.1 z.2 hs hne
  have hmem : (z.2,r) ∈ closedBall (p,(0:ℝ)) ε := by
    rw [mem_closedBall, Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_le hz.2 (hr.trans hz.1).le
  refine ⟨_, hb hmem y hy a ha hz',Prod.ext ?_ ?_,hr⟩
  · exact (scale_flow H hy ha r).trans hz'.symm
  · change H (a • y.1,a^2*y.2) = 0
    rw [hh.homog _ _ hy.1 _ ha,hy',mul_zero]

def cut (δ r : ℝ) := 1 - Real.smoothTransition (4 * (r / δ)^2 - 1)

theorem cut_smooth (δ : ℝ) : ContDiff ℝ ∞ (cut δ) := by
  have h := transition_smooth
  delta cut
  fun_prop

theorem cut_outer (hd : 0 < δ) (hr : δ ≤ |r|) : cut δ r = 0 := by
  have hsq : 1 ≤ (r / δ)^2 := by
    have h : 1 ≤ |r / δ| := by
      rw [abs_div,abs_of_pos hd,le_div_iff₀ hd,one_mul]
      exact hr
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h 2
  rw [cut,Real.smoothTransition.one_of_one_le (by linarith),sub_self]

theorem project_value {F : Profile} (hf : Weighted F) (hp : p ∈ half) (hr : 0 < radius p) :
    radius p * F (project p) = F p := by
  rw [project,hf _ _ hp _ (inv_pos.mpr hr),← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]

theorem flow_value (hh : Admissible H) (hv : InBall H δ V)
    (hp : p ∈ half) (hpr : 0 < radius p) (hz : H p = 0) (hr : |r| < δ) :
    V (flow H p r) = cut δ r * V p := by
  have hz' : H (project p) = 0 := by
    have h := project_value hh.homog hp hpr
    rw [hz] at h
    exact (mul_eq_zero.mp h).resolve_left hpr.ne'
  have hq := project_mem hp hpr
  have he : flow H p r = scalePoint (radius p) (tube H (project p) r) := by
    refine Prod.ext rfl ?_
    change p.2 = radius p ^ 2 * ((radius p)⁻¹ ^ 2 * p.2)
    rw [inv_pow,← mul_assoc,mul_inv_cancel₀ (sq_pos_of_pos hpr).ne',one_mul]
  rw [he,scalePoint,hv.1.2.1 (tube H (project p) r).1 (tube H (project p) r).2 hq.1 _ hpr,Prod.mk.eta,hv.2.1 _ hq hz' _ hr,
    mul_left_comm,project_value hv.1.2.1 hp hpr]
  rfl

end Submission.Obl.Clifford__collarJetBounds.Collar
