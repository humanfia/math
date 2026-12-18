import Submission.Obl.Clifford__gaussianProfile.Tangent
import Submission.Obl.Clifford__gaussianProfile.Transfer

/-! # Fixed-radius charts near a given center -/
open Filter Set Metric CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordGraph Submission.Lib.CliffordElliptic
open Submission.Lib.CliffordStationary (mass)
open Submission.Lib.CliffordTransport (Guard)
open Submission.Lib.CliffordDisplacement (cylinder)
open Submission.Obl.Clifford__uniformDisplacementCharts
open Submission.Obl.Clifford__stripUniformJets.Sol (annulus)
open Submission.Obl.Clifford__continueProfile (uniform)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Tilt

open Regularity.Normal
variable {o p : Point} {δ B : ℝ} {j : First} {e : X} {g : Scalar}

theorem exclude_bad (ho : o ∈ annulus) (h : ¬ Safe δ o j) :
    ∀ᶠ x : Point × First in 𝓝 (o,j), ¬ Safe δ x.1 x.2 := by
  have hc : ContinuousAt (fun x : Point × First => coord x.1) (o,j) :=
    (coord_smooth (annulus_ne ho)).continuousAt.comp (x := (o,j)) (f := (Prod.fst : Point × First → Point)) continuousAt_fst
  by_cases h₀ : graph (o,j.1) = 0
  · by_cases hy : δ * |(coord o).2| ≤ (coord o).1
    · obtain ⟨σ,hσ,hv⟩ : ∃ σ : ℝ, |σ| = 1 ∧
          |j.1 - σ*(coord o).1| + |j.2 (-2*(coord o).2,1) + 2*σ*(coord o).2| < δ := by
        by_contra! ha
        exact h ⟨h₀,hy,ha⟩
      have hc' : ContinuousAt (fun x : Point × First =>
          |x.2.1 - σ*(coord x.1).1| +
          |x.2.2 (-2*(coord x.1).2,1) + 2*σ*(coord x.1).2|) (o,j) :=
        (continuousAt_snd.fst.sub (continuousAt_const.mul hc.fst)).abs.add
          ((continuousAt_snd.snd.clm_apply ((continuousAt_const.mul hc.snd).prodMk
            continuousAt_const)).add (continuousAt_const.mul hc.snd)).abs
      filter_upwards [hc'.eventually (gt_mem_nhds hv)] with x hx using
        fun h' => not_lt.mpr (h'.2.2 σ hσ) hx
    · filter_upwards [hc.fst.eventually_lt (continuousAt_const.mul hc.snd.abs)
        (lt_of_not_ge hy)] with x hx using fun h' => not_lt.mpr h'.2.1 hx
  · have hh : ContinuousAt (fun x : Point × First => graph (x.1,x.2.1)) (o,j) :=
      (graph_sm (v := (o,j.1)) (annulus_ne ho)).continuousAt.comp (x := (o,j)) (f := fun x : Point × First => (x.1,x.2.1)) (continuousAt_fst.prodMk continuousAt_snd.fst)
    filter_upwards [hh.eventually_ne h₀] with x hx using fun h' => hx h'.1

theorem neighborhood (hd : 0 < δ) (hs : 0 ≤ o.2) (hm : mass o = 1)
    (h₁ : o.1 1 = 0) (h₃ : o.1 3 = 0) (B : ℝ) :
    ∃ e : X, Direction e ∧ ∃ d ρ : ℝ, 0 < d ∧ 0 < ρ ∧
      ∀ p : Point, ‖p-o‖ ≤ ρ → ∀ j ∈ closedBall (0:First) B, Safe δ p j →
        2*d ≤ component (p,j,(e,0)) := by
  obtain ⟨v,hv,hv'⟩ := select hd hs hm h₁ h₃
  let w : Point := (v,0)
  have hw : w ∈ closedBall (0:Point) 1 := mem_closedBall_zero_iff.mpr
    (by simp [w,Prod.norm_def,hv.bound])
  have ho := unit_mem hs hm
  have ht : ∀ᶠ a : ℝ × Point in 𝓝 (0,o), ∀ j ∈ closedBall (0:First) B, Safe δ a.2 j →
      2*a.1 ≤ component (a.2,j,w) := by
    apply uniform (isCompact_closedBall ..)
    intro j hj
    have hh : ContinuousAt (fun x : (ℝ × Point) × First => (x.1.2,x.2)) ((0,o),j) :=
      continuousAt_fst.snd.prodMk continuousAt_snd
    by_cases hy : Safe δ o j
    · have hc : ContinuousAt (fun x : (ℝ × Point) × First => component (x.1.2,x.2,w)) ((0,o),j) :=
        (((normal_cont (x := (o,j,w)) (B := B) ⟨ho,hj,hw⟩).comp (x := ((0,o),j)) (f := fun x : (ℝ × Point) × First => (x.1.2,x.2,w))
          (continuousAt_fst.snd.prodMk (continuousAt_snd.prodMk continuousAt_const))).clm_apply
             (continuousAt_const (y := w))).abs
      have ha : 2*0 < component (o,j,w) := by rw [mul_zero]; exact abs_pos.mpr (hv' j hy)
      filter_upwards [((continuousAt_const (y := (2:ℝ))).mul continuousAt_fst.fst).eventually_lt
        hc ha] with x hx using fun _ => hx.le
    · filter_upwards [hh.eventually (exclude_bad ho hy)] with x hx using fun hy => (hx hy).elim
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨v,hv,r/2,r/2,half_pos hr,half_pos hr,fun p hp => hr' (a := (r/2,p)) ?_⟩
  rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_of_pos (half_pos hr),dist_eq_norm]
  exact ⟨half_lt_self hr,hp.trans_lt (half_lt_self hr)⟩

theorem around (hd : 0 < δ) (hs : 0 ≤ o.2) (hm : mass o = 1)
    (h₁ : o.1 1 = 0) (h₃ : o.1 3 = 0) (B : ℝ) :
    ∃ (e : X) (R A : ℝ), Direction e ∧ 0 < R ∧ R ≤ 1 ∧ 0 < A ∧
      ∀ᶠ q in 𝓝 o, ∀ g : Scalar, SmoothOdd g → Guard g δ →
      (∀ z ∈ domain g, ‖oneJet g z‖ ≤ B) → ∀ z ∈ domain g, chart g z = q →
      ∃ U, Graph g U e q R A := by
  obtain ⟨v,hv,d,ρ,hD,hρ,hd'⟩ := neighborhood hd hs hm h₁ h₃ B
  obtain ⟨A,hA,ha⟩ := control B hD
  obtain ⟨s,hs',ha'⟩ := ha 1 zero_lt_one
  let w : Point := (v,0)
  have hw : ‖w‖ ≤ 1 := by simp [w,Prod.norm_def,hv.bound]
  obtain ⟨b,hb,hb'⟩ := near_unit
  let R := min 1 (min b (ρ/2) / (1+A))
  have hR : 0 < R := by unfold R; positivity
  have hR' : R ≤ 1 := min_le_left ..
  have hr : (1+A)*R ≤ min b (ρ/2) := (le_div_iff₀' (by positivity)).mp (min_le_right ..)
  refine ⟨v,R,A,hv,hR,hR',hA,?_⟩
  filter_upwards [closedBall_mem_nhds o (half_pos hρ)] with q hq
  intro g hg hg' hj z hz he
  subst q
  let c := chart g z
  let H := profile g
  have hh (x : Point) (hx : x ∈ annulus) (hx' : H x = 0) (hx'' : ‖x-c‖ ≤ ρ/2) :
      d ≤ |fderiv ℝ H x w| ∧ ‖solve (fderiv ℝ H x,w)‖ < A := by
    have hp : ‖x-o‖ ≤ ρ := by
      rw [← dist_eq_norm] at hx'' ⊢
      exact (dist_triangle x c o).trans ((add_le_add hx'' (mem_closedBall.mp hq)).trans_eq
        (add_halves _))
    have hz' := (represent hx.2 (annulus_ne hx) hx').1
    have hy := mem_closedBall_zero_iff.mpr (hj _ hz')
    have hu : data g w x ∈ locus B := ⟨hx,hy,mem_closedBall_zero_iff.mpr hw⟩
    have hv' := hd' x hp _ hy ⟨hx',hg' _ hz'⟩
    have hy' := ha' _ hu _ hu (by rwa [dist_self]) hv'
    rw [component,speed,normal_eq hg hx] at hy'
    exact ⟨hy'.1,hy'.2.1⟩
  let K := region H w d ∩ closedBall c (ρ/2)
  have hy (x) (hx : x ∈ annulus) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ H y := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (annulus_ne hx)] with y hy'
    exact profile_smooth hy' hg.1
  have hk : IsCompact K :=
    (region_compact (fun x hx => (hy x hx).self_of_nhds) w d).inter_right isClosed_closedBall
  have hc : 0 ≤ c.2 := chart_nonneg hz
  have hn (y : Point) (hy : 0 ≤ y.2) (hy' : ‖y-c‖ ≤ (1+A)*R) (hyz : H y = 0) :
      y ∈ K := by
    have hm := hb' c hc (chart_mass hz) y hy (hy'.trans (le_min_iff.mp hr).1)
    have hu := hy'.trans (le_min_iff.mp hr).2
    exact ⟨⟨⟨hm,hyz⟩,(hh y hm hyz hu).1⟩,by rwa [mem_closedBall,dist_eq_norm]⟩
  have ho := hn c hc (by rw [sub_self,norm_zero]; positivity) (chart_zero hz)
  have hl (x : Point) (hx : x ∈ K) := (hh x hx.1.1.1 hx.1.1.2
    (show ‖x-c‖ ≤ ρ/2 from (dist_eq_norm x c) ▸ mem_closedBall.mp hx.2)).2
  obtain ⟨U,hU,hU0,hu⟩ := Regularity.follow hA hR hk (fun x hx => hy _ hx.1.1.1)
    (fun _ h => h.1.1.2) (fun _ h => abs_pos.mp (hD.trans_le h.1.2)) hl ho hc hw rfl hn
  refine ⟨U,hv.unit,hv.bound,hU0,fun p hp => ?_,fun p hp => (hu _ hp).2.1.1.1.1,
    fun p hp => (hu p hp).1.trans (mul_le_of_le_one_right hA.le hR'),fun p hp => ?_⟩
  · have hy' := (hu p hp).2.1.1
    exact ⟨hU,(hy _ hy'.1.1).self_of_nhds,abs_pos.mp (hD.trans_le hy'.2),(hu p hp).2.2.2⟩
  · rw [(hu _ hp).2.2.1]
    exact (hl _ (hu _ hp).2.1).le

end Submission.Obl.Clifford__gaussianProfile.Tilt
