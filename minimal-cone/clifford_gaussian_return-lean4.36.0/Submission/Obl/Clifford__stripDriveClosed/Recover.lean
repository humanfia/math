import Submission.Obl.Clifford__stripDriveClosed.Cone
import Submission.Obl.Clifford__stripRegularity.Pullback
import Submission.Obl.Clifford__stripRegularity.Sheet

/-! # Smooth representatives of twice differentiable driven solutions

Adapted from: here:o048 (`Submission/Obl/Clifford__stripRegularity/Pullback.lean`,
`Pullback.recovery`, and `smooth_triples`, `smooth_replacement` of
`Submission/Obl/Clifford__stripRegularity.lean`), for an amplitude with two
derivatives that solves the driven equation.
-/
open Filter Set
open CliffordGaussianReturn hiding chart
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle Submission.Lib.CliffordTriangle.Triangle
open Submission.Lib.CliffordStripTrials
open Submission.Lib.CliffordPolynomial Submission.Lib.CliffordAngular.BlockGraph
open Submission.Lib.CliffordJets hiding radius
open Submission.Lib.CliffordStripDrive (Solves)
open Submission.Obl.Clifford__stripRegularity
open Submission.Obl.Clifford__stripRegularity.Descent (Triple pull)
open Submission.Obl.Clifford__stripRegularity.Pullback (base base_cont test_deriv)
open Submission.Obl.Clifford__stripRegularity.Sheet (j sheet)
noncomputable section
namespace Submission.Obl.Clifford__stripDriveClosed
namespace Recover

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {G A : Function2} {u F : V → ℝ} {v : V}

theorem recovery (ha : ContDiff ℝ 2 A) {p : Triple} (hp : 0 < S p)
    (hs : 0 < dt (time A) (base p)) (hr : 0 ≤ (base p).1)
    (h : Chart.Patch A G (base p))
    {P : Triple × ℝ → V}
    (hP : ∀ᶠ z in 𝓝 (p,pull A p), ContDiffAt ℝ ∞ P z)
    (hF : ContDiffAt ℝ 2 F (P (p,pull A p)))
    (hu : ∀ᶠ y in 𝓝 (P (p,pull A p)), ContDiffAt ℝ ∞ u y ∧
      (F y = 0 → u y = 0 ∧ fderiv ℝ F y = (-fderiv ℝ F y v) • fderiv ℝ u y))
    (he : ∀ᶠ z in 𝓝 (p,pull A p), F (P z) =
      G ((base z.1).1, (base z.1).2*z.2) - (base z.1).2*(1-(base z.1).1*z.2^2)) :
    ContDiffAt ℝ ∞ (pull A) p := by
  let a := pull A
  let W := fun t => P (t,a t)
  let C := fun t => S t * (-fderiv ℝ F (W t) v)
  let D := fun t => dt G (chart A (base t)) + 2*(base t).1*a t
  have hS : Continuous S := by unfold S; fun_prop
  have hpos : ∀ᶠ x in 𝓝 p, 0 < S x := (hS.tendsto p).eventually (lt_mem_nhds hp)
  have hac : ∀ᶠ x in 𝓝 p, ContinuousAt a x :=
    hpos.mono fun x hx => ha.continuous.continuousAt.comp (base_cont hx)
  have ht : ContinuousAt (fun t => (t,a t)) p :=
    continuousAt_id.prodMk_nhds hac.self_of_nhds
  have hW : ContinuousAt W p := hP.self_of_nhds.continuousAt.comp (f := fun t => (t,a t)) ht
  have hch : ContinuousAt (fun t => chart A (base t)) p :=
    (Chart.chart_cd ha).continuous.continuousAt.comp (base_cont hp)
  have hC : ContinuousAt C p := hS.continuousAt.mul
    ((((hF.fderiv_right (m := 0) (by decide)).continuousAt.clm_apply
      (g := fun _ => v) continuousAt_const).comp (f := W) hW).neg)
  have hD : ContinuousAt D p :=
    (((h.sm.fderiv_right (m := 0) (by decide)).continuousAt.clm_apply
      (g := fun _ => (0,1)) continuousAt_const).comp (f := fun t => chart A (base t)) hch).add
      ((continuousAt_const.mul (base_cont hp).fst).mul hac.self_of_nhds)
  have hsol : ∀ᶠ t in 𝓝 p, F (W t) = 0 := by
    filter_upwards [ht.eventually he,(base_cont hp).eventually h.eq] with t ht' he'
    exact ht'.trans (sub_eq_zero.mpr he')
  apply implicit_divide (a := a) (f := u ∘ P) hac hC hD (h.positive ha hs hr).ne'
  · filter_upwards [hP,hP.self_of_nhds.continuousAt.eventually hu] with z hz hu'
    exact hu'.1.comp z hz
  · have hi : Tendsto Prod.fst (𝓝 (p,a p)) (𝓝 p) := continuousAt_fst
    filter_upwards [hP.self_of_nhds.continuousAt.eventually hu,he,hi.eventually hsol,
        hi.eventually (ht.eventually he)] with ⟨t,b⟩ hu' he' hsol' hv
    intro hz
    apply (hu'.2 _).1
    have hq : (base t).2 = 0 := by
      change t.1^2 - t.2.1^2 = 0 at hz
      simp [base,hz]
    rw [he']
    rw [← show F (P (t,a t)) = 0 from hsol',hv]
    simp only [hq,zero_mul]
  · filter_upwards [hW.eventually hu,hsol] with t hu' he' using (hu'.2 he').1
  · filter_upwards [ht.eventually hP,ht.eventually he.eventually_nhds,hsol,
        hW.eventually hu,hW.eventually (hF.eventually (by decide)),
        hch.eventually (h.sm.eventually (by decide)),hpos] with t hP' he' hs hu' hf hg hpos'
    have hder : DifferentiableAt ℝ (fun b => P (t,b)) (a t) :=
      (hP'.differentiableAt (by simp)).comp _ (g := P) (f := fun b => (t,b)) (by fun_prop)
    have e := test_deriv (r := (base t).1) (q := (base t).2) hder
      (hu'.1.differentiableAt (by simp)) (hf.differentiableAt (by decide))
      (hg.differentiableAt (by decide)) (hu'.2 hs).2
      ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he')
    change S t * (-fderiv ℝ F (P (t,a t)) v) * deriv (fun b => u (P (t,b))) (a t) = _
    rw [mul_assoc,e,← mul_assoc]
    have hq : S t * (base t).2 = t.1^2 - t.2.1^2 := mul_div_cancel₀ _ hpos'.ne'
    rw [hq]
    rfl

end Recover

variable {k : ℕ} {A f : Function2} {c t : ℝ}

theorem smooth_triples (hk : 2 ≤ k) (ha : ContDiff ℝ 2 A) (hf : ContDiff ℝ ∞ f)
    (hodd : ∀ r y, f (r,-y) = -f (r,y)) (hs : Solves k f t A) (hc : 0 < c)
    (hslope : ∀ p ∈ domain, c ≤ dt (time A) p)
    (hupper : ∀ p ∈ domain, |p.2| * A p ^ 2 ≤ 1 - c)
    (p : Triple) (hp : S p = 1) : ContDiffAt ℝ ∞ (pull A) p := by
  have hp' : 0 < S p := by rw [hp]; exact zero_lt_one
  have hb : base p ∈ domain := by
    change |(base p).2| ≤ (base p).1 ∧ (base p).1 ≤ 1
    simp only [base,hp,div_one,abs_le]
    unfold S at hp
    constructor
    · constructor <;> nlinarith [sq_nonneg p.1,sq_nonneg p.2.1]
    · nlinarith [sq_nonneg p.2.2]
  have hm : |Sheet.Q p| * pull A p ^ 2 < 1 :=
    (hupper _ hb).trans_lt (by linarith)
  obtain ⟨_,hw,hx,hy⟩ := sheet hk hp' hm
  obtain ⟨G,v,u,h,hu⟩ := Lift.section_graph (r := Sheet.R p) (q := Sheet.Q p)
    hk ha hf hodd hs hc hslope hupper hb hw hx hy
  have hF : ContDiffAt ℝ 2 (Cone.H k G) (j k (p,pull A p)) := by
    apply Lift.regular hw
    rw [hx]
    exact h.sm
  have he : ∀ᶠ z in 𝓝 (p,pull A p), ContDiffAt ℝ ∞ (j k) z ∧
      Cone.H k G (j k z) =
        G ((base z.1).1, (base z.1).2*z.2) - (base z.1).2*(1-(base z.1).1*z.2^2) := by
    have hs : Continuous S := by unfold S; fun_prop
    have hQ : ContinuousAt Sheet.Q p := (base_cont hp').snd
    have hQt : ContinuousAt (fun z : Triple × ℝ => Sheet.Q z.1) (p,pull A p) :=
      hQ.comp (f := Prod.fst) (x := (p,pull A p)) continuousAt_fst
    have hz : ContinuousAt (fun z : Triple × ℝ => |Sheet.Q z.1| * z.2^2) (p,pull A p) :=
      hQt.abs.mul
        (continuousAt_snd.pow 2)
    have ht : Tendsto Prod.fst (𝓝 (p,pull A p)) (𝓝 p) := continuousAt_fst
    filter_upwards [hz.eventually (gt_mem_nhds hm),
        ht.eventually ((hs.tendsto p).eventually (lt_mem_nhds hp'))] with ⟨t,a⟩ hq ht'
    obtain ⟨hj,hw',hx',hy'⟩ := sheet hk (t := t) (a := a) ht' hq
    refine ⟨hj,?_⟩
    rw [Cone.eval hw',hx',hy']
    rfl
  exact Recover.recovery ha hp' (hc.trans_le (hslope _ hb)) ((abs_nonneg _).trans hb.1) h
    (P := j k) (he.mono fun _ hh => hh.1) hF hu (he.mono fun _ hh => hh.2)

/-- A twice differentiable even solution of the driven equation with margins
agrees on the triangle with a smooth even function. -/
theorem smooth_even (hk : 2 ≤ k) (ha : ContDiff ℝ 2 A) (heven : ∀ r q, A (r,-q) = A (r,q))
    (hf : ContDiff ℝ ∞ f) (hodd : ∀ r y, f (r,-y) = -f (r,y)) (hs : Solves k f t A)
    (hc : 0 < c) (hslope : ∀ p ∈ domain, c ≤ dt (time A) p)
    (hupper : ∀ p ∈ domain, |p.2| * A p ^ 2 ≤ 1 - c) :
    ∃ B : Function2, ContDiff ℝ ∞ B ∧ (∀ r q, B (r,-q) = B (r,q)) ∧ EqOn B A domain := by
  obtain ⟨U,hu,he⟩ := Descent.extension (A := A)
    (smooth_triples hk ha hf hodd hs hc hslope hupper)
  let B (p : ℝ × ℝ) := (U p + U (p.1,-p.2))/2
  have hb : ContDiff ℝ ∞ B :=
    (hu.add (hu.comp (contDiff_fst.prodMk contDiff_snd.neg))).div_const 2
  refine ⟨B,hb,fun r q => by simp [B,add_comm],?_⟩
  rintro ⟨r,q⟩ hp
  have hm : (r,-q) ∈ domain := ⟨by simpa using hp.1,hp.2⟩
  dsimp only [B]
  rw [he hp,he hm,heven]
  ring

end Submission.Obl.Clifford__stripDriveClosed
