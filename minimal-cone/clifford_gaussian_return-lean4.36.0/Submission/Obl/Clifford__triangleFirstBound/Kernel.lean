import Submission.Obl.Clifford__triangleFirstBound.Variation
import Submission.Obl.Clifford__triangleFirstBound.Slope

/-! Transferring nondegeneracy and recovering a solution from a small
fixed point. Both changes of coordinates use the same forcing function. -/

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

open CliffordStrip (Signed strip)

def TrivialKernel (A : Shape) : Prop :=
  ∀ V : Shape, (ContDiff ℝ ∞ V ∧ ∀ r q, V (r,-q) = V (r,q)) →
    (∀ z ∈ domain, deriv (fun s : ℝ => scalar 0 (A + s • V) z) 0 = 0) →
    ∀ z ∈ domain, V z = 0

def AngularKernel (G : Shape) : Prop :=
  ∀ U : Shape, Signed U →
    (∀ w ∈ strip G, deriv (fun s : ℝ => defect 0 (G + s • U) w) 0 = 0) →
    ∀ w ∈ strip G, U w = 0

variable {A G U : Shape} {m : Triple → ℝ} {p : Pair}

theorem base_relation (hu : Signed U) (hm : Reciprocal A G m) (hp : p ∈ domain) :
    ∀ᶠ z in 𝓝 p, U (chart A z) = -(dt G (chart A z) + 2*z.1*A z) *
      T (fun z => -forcing A U m (atHeight z 0)) z := by
  filter_upwards [smooth_height.continuous.continuousAt.eventually (hm.inverse p hp)]
    with z hz
  have he := forcing_mul hu hz
  have hs : sample A (atHeight z 0) = chart A z := by simp [sample,atHeight,plane,level,chart,time]
  rw [hs,slope_base] at he
  rw [← he,T]
  ring

theorem angular_kernel (ha : CliffordTriangle.Triangle.Data A)
    (hg : Signed G) (hc : ∀ z, G (chart A z) = target A z)
    (he : ∀ w ∈ strip G, defect 0 G w = 0)
    (hm : Reciprocal A G m) (hk : TrivialKernel A) : AngularKernel G := by
  have hmem (z : Pair) (hz : z ∈ domain) : chart A z ∈ strip G :=
    ⟨hz.2,(CliffordTriangle.Triangle.domain ha hc z.1 z.2 hz.2).mpr hz.1⟩
  intro U hu hz w hw
  let V : Shape := fun z => -forcing A U m (atHeight z 0)
  have hv : ContDiff ℝ ∞ V := ((forcing_smooth ha hu.smooth hm).comp smooth_height).neg
  have ho : ∀ r q, V (r,-q) = V (r,q) :=
    fun r q => congrArg Neg.neg (forcing_even ha hu hm r q 0)
  have htest : ∀ z ∈ domain, deriv (fun s : ℝ => scalar 0 (A + s • V) z) 0 = 0 :=
    fun z h => derivative_transfer ha hg.smooth hu.smooth hv hc
      (fun x hx => he _ (hmem x hx)) h (hz _ (hmem _ h)) (base_relation hu hm h)
  obtain ⟨z,rfl⟩ := CliffordTriangle.Triangle.chart_surjective ha w
  have h : z ∈ domain :=
    ⟨(CliffordTriangle.Triangle.domain ha hc z.1 z.2 hw.1).mp hw.2, hw.1⟩
  have hvel : U (chart A z) = -(dt G (chart A z) + 2*z.1*A z) * T V z :=
    (base_relation hu hm h).self_of_nhds
  rw [hvel,T,hk V ⟨hv,ho⟩ htest z h,mul_zero,mul_zero]

theorem equation_of_fixed {H d : Shape} {e l : ℝ}
    (hg : Signed G) (hc : ∀ z, G (chart A z) = target A z) (hu : Signed U)
    (hh : Signed H) (he : ∀ z, H z = G z - e * U z)
    (hs : ∀ w ∈ strip H, defect l H w = 0)
    (hb : Good (A+d))
    (hi : ∀ p ∈ domain, m (atHeight p (d p)) * slope A G (atHeight p (d p)) = 1)
    (hd : ∀ p, d p = e * forcing A U m (atHeight p (d p))) :
    Triangle l (A+d) := by
  refine triangle_of_graph hb hh.smooth ?_ (fun r t hr ht => hs (r,t) ⟨hr,ht⟩)
  intro p hp
  let x := atHeight p (d p)
  have eq : p.2 * d p * slope A G x = e * U (sample A x) := by
    have h : p.2 * forcing A U m x * slope A G x = U (sample A x) :=
      forcing_mul hu (hi p hp)
    rw [← h]
    exact (congrArg (fun y => p.2*y*slope A G x) (hd p)).trans (by ring)
  rw [he]
  change G (sample A x) - e * U (sample A x) = p.2 * (1-p.1*(A p+d p)^2)
  rw [← eq]
  rw [show p.2 * d p * slope A G x = _ from slope_mul hg hc p (d p),sub_sub_cancel]

end Submission.Obl.Clifford__triangleFirstBound
