import Submission.Lib.CliffordCenterDrive
import Submission.Obl.Clifford__stripDrivenStep.Graph
import Submission.Obl.Clifford__prescribedLocalStep.Differences
import Submission.Obl.Clifford__triangleFirstBound.Slope

/-! Transport of the prescribed Gaussian equation on the closed domains. -/
open Set Filter
open scoped Topology ContDiff
open Submission.Lib
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordTriangle.Triangle (chart target)
open Submission.Lib.CliffordStrip (Signed Regular strip)
open Submission.Lib.CliffordAngularProfile (change total change_angular change_domain)
open Submission.Lib.CliffordCenterDrive (normSq operator)
open Submission.Obl.Clifford__stripDrivenStep.Graph (ratio slopes)
open Submission.Obl.Clifford__triangleFirstBound (graph_pullback closed_graph_scalar)
open Submission.Obl.Clifford__prescribedLocalStep.Differences (squared)
set_option autoImplicit false
noncomputable section

namespace Submission.Obl.Clifford__gaussianDriveStep

variable {A G f : Shape} {z p : Pair} {t : ℝ}

/-- The chart speed identity on the whole closed graph, including time zero. -/
theorem graph_norm (hg : ContDiff ℝ ∞ G) (hz : z ∈ CliffordGraph.domain (change G)) :
    CliffordJacobi.Q (CliffordGraph.profile (change G)) (CliffordGraph.chart (change G) z) =
      normSq G (total z) := by
  rw [squared (CliffordAngularProfile.smooth_change hg) hz 0]
  unfold Submission.Obl.Clifford__prescribedLocalStep.Differences.state
  rw [change_angular,change,neg_neg]
  rfl

theorem graph_operator (hg : ContDiff ℝ ∞ G) (hz : z ∈ CliffordGraph.domain (change G))
    (f : Shape) (t : ℝ) :
    CliffordGraph.defect (change f) t (change G) z = -operator f t G (total z) := by
  rw [CliffordGraph.defect,graph_norm hg hz,CliffordGraph.residual,change_angular]
  simp only [change,neg_neg,operator,CliffordAngularCenter.defect,total]
  ring

theorem prescribed_iff (hg : ContDiff ℝ ∞ G) :
    CliffordGraph.Prescribed (change f) t (change G) ↔ ∀ w ∈ strip G, operator f t G w = 0 := by
  constructor
  · intro h w hw
    let z : Pair := (w.1-w.2^2,w.2)
    have he : total z = w := Prod.ext (sub_add_cancel _ _) rfl
    have hz := (change_domain G z).mpr (he.symm ▸ hw)
    have hd := h z hz
    rwa [graph_operator hg hz,he,neg_eq_zero] at hd
  · intro h z hz
    rw [graph_operator hg hz,h _ ((change_domain G z).mp hz),neg_zero]

theorem positive_norm (hg : Regular G) (hp : p ∈ strip G) : 0 < normSq G p := by
  let z : Pair := (p.1-p.2^2,p.2)
  have he : total z = p := Prod.ext (sub_add_cancel _ _) rfl
  have hz := (change_domain G z).mpr (he.symm ▸ hp)
  rw [← he,← graph_norm hg.smooth hz]
  exact CliffordGraph.regular (CliffordAngularProfile.shape hg) _ (CliffordGraph.chart_nonneg hz)
    (CliffordGraph.chart_ne hz) (CliffordGraph.chart_zero hz)

theorem positive_ratio (hp : p ∈ domain) (ht : 0 < dt (T A) p) : 0 < ratio A p := by
  have := (abs_nonneg _).trans hp.1
  exact div_pos ht (by positivity)

theorem speed_eq (ha : ContDiff ℝ ∞ A) (hg : ContDiff ℝ ∞ G)
    (he : G ∘ chart A =ᶠ[𝓝 p] D A) (hp : p ∈ domain) :
    speedSq 0 A p = ratio A p ^ 2 * normSq G (chart A p) := by
  have h : G (chart A p) = D A p := he.eq_of_nhds
  rw [speedSq,(slopes ha hg he hp).2]
  simp only [normSq,speed,CliffordAngular.Angular.drift,jet,h,square,data,Coeff.pair,Coeff.ax,
    bias,show (chart A p).1 = p.1 from rfl,show (chart A p).2 = T A p from rfl]
  ring

theorem pull (ha : ContDiff ℝ ∞ A) (hg : ContDiff ℝ ∞ G)
    (he : G ∘ chart A =ᶠ[𝓝 p] D A) (hp : p ∈ domain) (ht : 0 < dt (T A) p)
    (f : Shape) (t : ℝ) :
    defect 1 f t A p = ratio A p ^ 3 * operator f t G (chart A p) := by
  have hr := (abs_nonneg _).trans hp.1
  have hc : scalar 0 A p = ratio A p ^ 3 * CliffordAngularCenter.defect 0 G (chart A p) := by
    have h := graph_pullback 0 ha hg p
    rw [CliffordTriangle.Cylinder.jet_congr he,closed_graph_scalar 0 ha hp] at h
    rw [ratio,div_pow,div_mul_eq_mul_div,eq_div_iff (by positivity),mul_comm]
    exact h
  rw [defect,show CliffordProfile.scale 1 = 0 by simp [CliffordProfile.scale],
    hc,speed_eq ha hg he hp,Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (positive_ratio hp ht).le,
    operator,show (p.1,T A p) = chart A p from rfl]
  ring

structure Chart (A G : Shape) : Prop where
  data : CliffordTriangle.Triangle.Data A
  reg : Regular G
  eq : ∀ p, G (chart A p) = target A p

theorem chart_exists (h : CliffordTriangle.Triangle.Data A) : ∃ G, Chart A G := by
  obtain ⟨G,hg,he⟩ := CliffordTriangle.Triangle.exists_G h
  exact ⟨G,h,⟨⟨hg,CliffordTriangle.Triangle.odd h he⟩,
    CliffordTriangle.Triangle.positive_center h he hg,
    fun z hz hr => CliffordTriangle.Triangle.regular h he hg z.1 z.2 hr hz.1 hz.2⟩,he⟩

theorem Chart.mem (h : Chart A G) (p : Pair) : chart A p ∈ strip G ↔ p ∈ domain := by
  exact ⟨fun hp => ⟨(CliffordTriangle.Triangle.domain h.data h.eq p.1 p.2 hp.1).mp hp.2,hp.1⟩,
    fun hp => ⟨hp.2,(CliffordTriangle.Triangle.domain h.data h.eq p.1 p.2 hp.2).mpr hp.1⟩⟩

theorem Chart.prescribed (h : Chart A G) (hs : Solves 1 f t A) :
    ∀ w ∈ strip G, operator f t G w = 0 := by
  intro w hw
  obtain ⟨x,rfl⟩ := CliffordTriangle.Triangle.chart_surjective h.data w
  have hx := (h.mem x).mp hw
  have hp := hs x hx
  rw [pull h.data.smooth h.reg.smooth (.of_forall h.eq) hx (h.data.slope x)] at hp
  exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ (positive_ratio hx (h.data.slope x)).ne')

end Submission.Obl.Clifford__gaussianDriveStep
