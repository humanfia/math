import Submission.Obl.Clifford__stripRegularity.Cone
import Submission.Obl.Clifford__stripRegularity.Division
import Submission.Obl.Clifford__stripRegularity.Descent

/-! The implicit equation on normalized triples. We first compute the
derivative with respect to the unknown amplitude before dividing the
smooth equation by the difference of squares. -/
open Filter Set
open CliffordGaussianReturn hiding chart
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle Submission.Lib.CliffordTriangle.Triangle
open Submission.Lib.CliffordStripTrials
open Submission.Lib.CliffordPolynomial Submission.Lib.CliffordAngular.BlockGraph
open Submission.Lib.CliffordAngular.Mode (bX_smooth)
open Submission.Lib.CliffordJets hiding radius
noncomputable section
namespace Submission.Obl.Clifford__stripRegularity


namespace Pullback
open Descent (Triple pull)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G A : Function2} {u F : E → ℝ} {v : E}

theorem test_deriv {P : ℝ → E} {a r q : ℝ} (hp : DifferentiableAt ℝ P a)
    (hu : DifferentiableAt ℝ u (P a)) (hf : DifferentiableAt ℝ F (P a))
    (hg : DifferentiableAt ℝ G (r,q*a))
    (hd : fderiv ℝ F (P a) = (-fderiv ℝ F (P a) v) • fderiv ℝ u (P a))
    (he : ∀ᶠ b in 𝓝 a, F (P b) = G (r,q*b) - q*(1-r*b^2)) :
    (-fderiv ℝ F (P a) v) * deriv (fun b => u (P b)) a =
      q * (dt G (r,q*a) + 2*r*a) := by
  have h1 := hf.hasFDerivAt.comp_hasDerivAt a hp.hasDerivAt
  have h2 := hu.hasFDerivAt.comp_hasDerivAt a hp.hasDerivAt
  have ht : HasDerivAt (fun b => G (r,q*b)) (q * dt G (r,q*a)) a := by
    have he := hg.hasFDerivAt.comp_hasDerivAt (f := fun b => (r,q*b)) a
      ((hasDerivAt_const a r).prodMk ((hasDerivAt_id' a).const_mul q))
    rw [show ((0:ℝ),q*1) = q • ((0:ℝ),(1:ℝ)) by simp, map_smul] at he
    exact he
  have hs := ht.sub (((((hasDerivAt_id' a).pow 2).const_mul r).const_sub 1).const_mul q)
  have he' := h1.unique (hs.congr_of_eventuallyEq he)
  change _ * deriv (u ∘ P) a = _
  rw [h2.deriv]
  rw [hd,smul_apply,smul_eq_mul] at he'
  rw [he']
  norm_num
  ring

def base (t : Triple) : ℝ × ℝ :=
  ((t.1^2+t.2.1^2)/S t, (t.1^2-t.2.1^2)/S t)

theorem base_cont {p : Triple} (hp : 0 < S p) : ContinuousAt base p := by
  have h : S p ≠ 0 := hp.ne'
  unfold base
  have hs : Continuous S := by unfold S; fun_prop
  fun_prop (disch := assumption)

theorem recovery {c M l : ℝ} (ha : Low c M l A) (hc : 0 < c)
    {p : Triple} (hp : 0 < S p) (hb : base p ∈ domain)
    (h : Angular.Patch A G (base p))
    {P : Triple × ℝ → E}
    (hP : ∀ᶠ z in 𝓝 (p,pull A p), ContDiffAt ℝ ∞ P z)
    (hF : ContDiffAt ℝ 3 F (P (p,pull A p)))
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
    hpos.mono fun x hx => ha.regular.continuous.continuousAt.comp (base_cont hx)
  have ht : ContinuousAt (fun t => (t,a t)) p :=
    continuousAt_id.prodMk_nhds hac.self_of_nhds
  have hW : ContinuousAt W p := hP.self_of_nhds.continuousAt.comp (f := fun t => (t,a t)) ht
  have hch : ContinuousAt (fun t => chart A (base t)) p :=
    (Angular.chart_cd ha.regular).continuous.continuousAt.comp (base_cont hp)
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
  apply implicit_divide (a := a) (f := u ∘ P) hac hC hD (h.positive ha hc hb).ne'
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

end Pullback
end Submission.Obl.Clifford__stripRegularity
