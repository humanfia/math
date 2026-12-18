import Submission.Obl.Clifford__stripDrivenStep.Tube
import Submission.Obl.Clifford__triangleFirstBound.Graph
import Submission.Obl.Clifford__stripRegularity.Angular
import Submission.Obl.Clifford__angularPerturbation.Transfer

/-! Angular graph transfer, including the squared conormal and the collapsed tip. -/
open Filter Set
open CliffordGaussianReturn hiding chart
open scoped Topology ContDiff
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordAngular.Angular hiding drift
open Submission.Lib.CliffordAngular
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordStripDrive (speedSq)
open Submission.Lib.CliffordPolynomial (lift embed)
open Submission.Lib.CliffordProfile (normalSq equation)
open Submission.Lib.CliffordTriangle.Triangle (chart time)
open Submission.Lib.CliffordTriangle
open Submission.Lib.CliffordStripModel
open Submission.Obl.Clifford__triangleFirstBound (graph_pullback closed_graph_scalar)
open Submission.Obl.Clifford__radialParametrizations (openAt invertible)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__stripDrivenStep

def invs (x : X) : Triple := (dot x x,x 4,BlockGraph.bX x)

theorem invs_sm : ContDiff ℝ ∞ invs :=
  Mode.radius_smooth.prodMk ((contDiff_apply ℝ (fun _ => ℝ) 4).prodMk Mode.bX_smooth)

namespace Graph
variable {A G : Shape} {p : Pair} {x : X}

theorem patch (ha : ContDiff ℝ ∞ A) (hs : 0 < dt (T A) p) :
    ∃ G : Shape, ContDiff ℝ ∞ G ∧ (G ∘ chart A =ᶠ[𝓝 p] D A) ∧
      map (chart A) (𝓝 p) = 𝓝 (chart A p) := by
  have ht : ContDiff ℝ ∞ (T A) := contDiff_snd.mul ha
  have hc : ContDiff ℝ ∞ (chart A) := contDiff_fst.prodMk ht
  have hi : Function.Injective (fderiv ℝ (chart A) p) := by
    rw [show fderiv ℝ (chart A) p = _ from
      (hasFDerivAt_fst.prodMk ((ht.differentiable (by simp) p).hasFDerivAt)).fderiv]
    intro a b he
    have hr := congrArg Prod.fst he
    change a.1 = b.1 at hr
    have hv : Cylinder.D (T A) a p = Cylinder.D (T A) b p := congrArg Prod.snd he
    rw [Cylinder.D_split,Cylinder.D_split,hr,add_right_inj] at hv
    exact Prod.ext hr (mul_right_cancel₀ hs.ne' hv)
  obtain ⟨Y,hy,he⟩ := inverse_on (isCompact_singleton (x := p)) hc (injOn_singleton _ _)
    (by simpa using hi)
  have hd : ContDiff ℝ ∞ (D A) :=
    contDiff_snd.mul (contDiff_const.sub (contDiff_fst.mul (ha.pow 2)))
  refine ⟨D A ∘ Y,hd.comp hy,?_,openAt hc.contDiffAt (invertible hi)⟩
  filter_upwards [he p rfl] with y hy
  exact congrArg (D A) hy

def ratio (A : Shape) (p : Pair) := dt (T A) p / (1+p.1*A p^2)

theorem slopes (ha : ContDiff ℝ ∞ A) (hg : ContDiff ℝ ∞ G)
    (he : G ∘ chart A =ᶠ[𝓝 p] D A) (hp : p ∈ domain) :
    (dt G (chart A p) + 2*p.1*A p) * ratio A p = 1 ∧
    normal A p = ⟨ratio A p * dr G (chart A p),ratio A p * dt G (chart A p),-ratio A p⟩ := by
  have hr := (abs_nonneg _).trans hp.1
  have hn : 1+p.1*A p^2 ≠ 0 := by positivity
  have h₁ : (dt G (chart A p)+2*p.1*A p) * dt (T A) p = 1+p.1*A p^2 :=
    Submission.Obl.Clifford__stripRegularity.Angular.Patch.slope ⟨(hg.of_le (by simp)).contDiffAt,he⟩ (ha.of_le (by simp))
  have h₂ : dr G (chart A p) + dr (T A) p * dt G (chart A p) =
      -p.2*A p^2 - 2*p.1*A p*dr (T A) p := by
    have ht : ContDiff ℝ ∞ (T A) := contDiff_snd.mul ha
    have hd := Cylinder.D_comp (f := G) (g := Prod.fst) (h := T A) (z := p)
      (hg.differentiable (by simp) _) differentiableAt_fst (ht.differentiable (by simp) _) (1,0)
    rw [Cylinder.D_split G] at hd
    have eq : Cylinder.D (G ∘ chart A) (1,0) p = dr (D A) p :=
      DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) _
    rw [← (Scalar.derivative ha p).1,← eq]
    apply Eq.trans _ hd.symm
    simp [chart,Cylinder.D,dr,time,T,fderiv_fst]
  simp only [ratio,normal,project,Coeff.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩
  · rw [← mul_div_assoc,h₁,div_self hn]
  · field_simp
    linear_combination dr (T A) p * h₁ - dt (T A) p * h₂
  · field_simp
    linear_combination -h₁
  · ring

theorem speed (ha : ContDiff ℝ ∞ A) (hg : ContDiff ℝ ∞ G)
    (he : G ∘ chart A =ᶠ[𝓝 p] D A) (hp : p ∈ domain)
    (hx : invs x = data A p) (l : ℝ) :
    speedSq l A p = ratio A p ^ 2 * normalSq l (lift (surface G)) (embed x) := by
  have hz : coordinates x = chart A p := congrArg basePt hx
  have hr : Mode.radius x = p.1 := congrArg Prod.fst hx
  have ht : x 4 = T A p := congrArg (fun z => z.2.1) hx
  have hq : BlockGraph.bX x = D A p := congrArg (fun z => z.2.2) hx
  have hv : G (chart A p) = D A p := he.eq_of_nhds
  have hs : (embed x).2 = 1-p.1 := congrArg (1 - ·) hr
  rw [normalSq,(fields hg x).1,(SectionPDE.section_fields (smooth hg) x).2,drift_eq hg,
    hs,hz,hr,ht,hq,speedSq,(slopes ha hg he hp).2]
  simp only [jet,hv,Submission.Lib.CliffordAngular.Angular.speed,
    Submission.Lib.CliffordAngular.Angular.drift,square,data,Coeff.pair,Coeff.ax,bias]
  ring

theorem scalar_eq (ha : ContDiff ℝ ∞ A) (hg : ContDiff ℝ ∞ G)
    (he : G ∘ chart A =ᶠ[𝓝 p] D A) (hp : p ∈ domain)
    (hx : invs x = data A p) (l : ℝ) :
    scalar l A p = ratio A p ^ 3 * equation l (lift (surface G)) (embed x) := by
  have hz : coordinates x = chart A p := congrArg basePt hx
  have hr : Mode.radius x = p.1 := congrArg Prod.fst hx
  have ht : x 4 = T A p := congrArg (fun z => z.2.1) hx
  have hq : BlockGraph.bX x = G (chart A p) :=
    (show BlockGraph.bX x = D A p from congrArg (fun z => z.2.2) hx).trans he.eq_of_nhds.symm
  have h₀ := (abs_nonneg _).trans hp.1
  have hn : 1+p.1*A p^2 ≠ 0 := by positivity
  have h := graph_pullback l ha hg p
  rw [Cylinder.jet_congr he,closed_graph_scalar l ha hp] at h
  rw [formula hg,hz,hr,ht,hq,ratio,div_pow,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ hn),mul_comm]
  exact h

end Graph
end Submission.Obl.Clifford__stripDrivenStep
