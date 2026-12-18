import Mathlib
import Submission.Lib.CliffordStripModel
import Submission.Lib.CliffordStripTrials
import Submission.Lib.CliffordAngularCenter

/-! Pulling the angular equation back by a parametrized graph.
The cubic Jacobian factor works also when the projection has a critical point. -/

open Set Filter
open scoped Topology ContDiff
open Submission.Lib
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordTriangle.Triangle (chart time target)
open Submission.Lib.CliffordAngularCenter (defect)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__triangleFirstBound

open CliffordStripModel
open CliffordTriangle.Cylinder (composite lin quad rAxis jet_fst jet_comp)

theorem unique_triangle : UniqueDiffOn ℝ domain := by
  apply uniqueDiffOn_convex
  · rintro ⟨r,q⟩ ⟨hq,hr⟩ ⟨s,t⟩ ⟨ht,hs⟩ a b ha hb hab
    change |q| ≤ r at hq
    change |t| ≤ s at ht
    change r ≤ 1 at hr
    change s ≤ 1 at hs
    change |a*q+b*t| ≤ a*r+b*s ∧ a*r+b*s ≤ 1
    constructor
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left hq ha) (mul_le_mul_of_nonneg_left ht hb)
    · nlinarith
  · have h : IsOpen {p : Pair | |p.2| < p.1 ∧ p.1 < 1} :=
      (isOpen_lt continuous_snd.abs continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
    refine ⟨(1/2,0), mem_interior_iff_mem_nhds.mpr ?_⟩
    exact mem_of_superset (h.mem_nhds (by norm_num)) (fun p hp => ⟨hp.1.le,hp.2.le⟩)

variable {A G : Shape} {p : Pair}

theorem eq_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Pair → E} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (he : EqOn f g domain) : EqOn (fderiv ℝ f) (fderiv ℝ g) domain := by
  intro x hx
  exact (unique_triangle x hx).eq (hf x).hasFDerivAt.hasFDerivWithinAt
    ((hg x).hasFDerivAt.hasFDerivWithinAt.congr he (he hx))

theorem eq_jet (ha : ContDiff ℝ ∞ A) (hg : ContDiff ℝ ∞ G)
    (he : EqOn A G domain) (hp : p ∈ domain) : jet A p = jet G p := by
  have h := eq_derivative (ha.differentiable (by simp)) (hg.differentiable (by simp)) he
  have hr : EqOn (dr A) (dr G) domain := fun z hz => by unfold dr; rw [h hz]
  have ht : EqOn (dt A) (dt G) domain := fun z hz => by unfold dt; rw [h hz]
  have hr' := eq_derivative ((dr_smooth ha).differentiable (by simp))
    ((dr_smooth hg).differentiable (by simp)) hr hp
  have ht' := eq_derivative ((dt_smooth ha).differentiable (by simp))
    ((dt_smooth hg).differentiable (by simp)) ht hp
  unfold jet
  rw [he hp,hr hp,ht hp]
  unfold dt dr at *
  rw [hr',ht']

set_option maxHeartbeats 3500000 in
theorem graph_composite (l r : ℝ) (U P : Jet) :
    graph l r U (composite P (rAxis r) U) =
      U.b^3 * value l P r U.y P.y := by
  have he : detN U (composite P (rAxis r) U) = scaleN U.b ⟨P.a,P.b,-1⟩ := by
    simp only [detN,composite,lin,rAxis,scaleN,Coeff.mk.injEq]
    exact ⟨by ring,by ring,by ring⟩
  simp only [graph,he,contract,zeroth_scale]
  simp only [composite,rAxis,lin,quad,scaleN,radialForm,bend,adj,zeroth,action,bias,
    CliffordSupport.Quadratic.drift,extra,Coeff.shift,Coeff.ax,Coeff.pair,Coeff.diff,
    value,speed,CliffordAngular.Angular.drift,square,difference,axial,quadratic,laplace]
  ring

theorem graph_pullback (l : ℝ) (ha : ContDiff ℝ ∞ A) (hg : ContDiff ℝ ∞ G) (z : Pair) :
    graph l z.1 (jet (T A) z) (jet (G ∘ chart A) z) =
      dt (T A) z ^ 3 * defect l G (chart A z) := by
  have ht : ContDiff ℝ ∞ (T A) := contDiff_snd.mul ha
  change graph l z.1 (jet (T A) z) (jet (fun x => G (x.1,T A x)) z) = _
  rw [jet_comp hg.contDiffAt contDiffAt_fst ht.contDiffAt,jet_fst]
  exact graph_composite l z.1 _ _

theorem closed_graph_scalar (l : ℝ) (ha : ContDiff ℝ ∞ A) (hp : p ∈ domain) :
    graph l p.1 (jet (T A) p) (jet (D A) p) = (1+p.1*A p^2)^3 * scalar l A p := by
  rcases lt_or_eq_of_le ((abs_nonneg p.2).trans hp.1) with hr | hr
  · exact Scalar.graph_scalar l hr ha _
  obtain ⟨hu,hv⟩ := Scalar.derivative ha p
  have hn : detN (jet (T A) p) (jet (D A) p) = scaleN (1+p.1*A p^2) (normal A p) := by
    simp only [detN,jet,hu,hv,scaleN,normal,project,Coeff.mk.injEq,← hr]
    simp
    ring
  have hc : cross (detN (jet (T A) p) (jet (D A) p)) (project A p) =
      ⟨1, dr (T A) p, dr (D A) p⟩ := by
    simp only [detN,jet,hu,hv,project,cross,Coeff.mk.injEq,← hr]
    simp
  rw [graph_eq _ _ _ _ _ _ _ hn hc,← Scalar.bend_eq ha]
  rfl


theorem chart_mem (ha : Good A) (hp : p ∈ domain) : |D A p| ≤ p.1 - T A p ^ 2 := by
  have h := ha.bound p.1 p.2 hp.1 hp.2
  change |p.2| * A p^2 < 1 at h
  have h₁ := mul_nonneg (sub_nonneg.mpr hp.1) (show 0 ≤ 1+|p.2| *A p^2 by positivity)
  have h₂ := mul_nonneg (add_nonneg ((abs_nonneg _).trans hp.1) (abs_nonneg p.2))
    (sub_nonneg.mpr h.le)
  rw [D,T,abs_mul,mul_pow,← sq_abs p.2]
  rw [← abs_of_nonneg (abs_nonneg p.2),← abs_mul,abs_of_nonneg (abs_nonneg p.2)]
  apply abs_le.mpr
  constructor <;> nlinarith only [h₁,h₂]

theorem triangle_of_graph {l : ℝ} (ha : Good A) (hg : ContDiff ℝ ∞ G)
    (he : ∀ z ∈ domain, G (chart A z) = D A z)
    (hs : ∀ r t, r ≤ 1 → |G (r,t)| ≤ r-t^2 → defect l G (r,t) = 0) :
    Triangle l A := by
  intro r q hr hr' hq
  have hp : (r,q) ∈ domain := ⟨hq,hr'⟩
  have ht : ContDiff ℝ ∞ (G ∘ chart A) := hg.comp
    (contDiff_fst.prodMk (contDiff_snd.mul ha.smooth))
  have hd : ContDiff ℝ ∞ (D A) := contDiff_snd.mul
    (contDiff_const.sub (contDiff_fst.mul (ha.smooth.pow 2)))
  have hz : defect l G (chart A (r,q)) = 0 := by
    apply hs _ _ hr'
    change |G (chart A (r,q))| ≤ _
    rw [he _ hp]
    exact chart_mem ha hp
  have hh := graph_pullback l ha.smooth hg (r,q)
  rw [eq_jet ht hd (fun z h => he z h) hp,closed_graph_scalar l ha.smooth hp,hz,mul_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by dsimp; positivity)

end Submission.Obl.Clifford__triangleFirstBound
