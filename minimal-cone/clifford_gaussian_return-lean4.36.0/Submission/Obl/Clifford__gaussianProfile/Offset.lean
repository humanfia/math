import Submission.Obl.Clifford__gaussianProfile.Orbit
import Submission.Lib.CliffordDisplacement

/-! # Recovering the original physical graph on the unit section -/

open Set Filter Metric
open CliffordGaussianReturn hiding chart
open scoped Topology ContDiff
open Submission.Lib.CliffordGraph Submission.Lib.CliffordProfile
open Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordStationary (mass mass_smooth)
open Submission.Lib.CliffordDisplacement (Chart shift cylinder)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Orbit

def offset (y : ℝ) (p : Triple) : Param :=
  (p, -(p.1+p.2.1+2*y*p.2.2+p.2.2^2))

theorem offset_sm (y : ℝ) : ContDiff ℝ ∞ (offset y) := by unfold offset; fun_prop
theorem offset_zero (y : ℝ) : offset y 0 = 0 := by ext <;> simp [offset]

variable {g : Scalar} {z : Base} {i : X} {w : Param → ℝ}

theorem zero_offset (hz : z ∈ domain g) (i : X) (x : Base) (t : ℝ) :
    equation g (chart g z) i (offset z.2 (split (x,t)),0) = g (z+x)-g z-t := by
  let P := split (x,t)
  let o := chart g z
  let v := (offset z.2 P,(0:ℝ))
  have hq : q (move o i v).1 = z.1 := by
    rw [← (chart_q hz).1]
    simp [q,A,B,move,v,axis,o]
  have hL : L (move o i v).1 = -g z := by
    rw [← (chart_q hz).2]
    simp [L,A,B,move,v,axis,o]
  have hy : (move o i v).1 4 = z.2 + x.2 := by
    simp [move,v,offset,P,split,axis]
    rfl
  have he : adjustedMass o i v = 1 := by
    rw [adjustedMass,mass,dot_q,hq,hy]
    change z.1 + (z.2+x.2)^2 + ((1-(z.1+z.2^2)) + (offset z.2 P).2) + (P.1+P.2.1) = 1
    simp only [offset,P,split]
    ring
  change equation g o i v = _
  have ha : v.1.1.1 + v.1.1.2.1 = x.1 := by simp only [v,offset,P,split]; ring
  have hb : v.1.1.1 - v.1.1.2.1 = -t := by simp only [v,offset,P,split]; ring
  simp only [equation,he,Real.sqrt_one,hq,hL,hy,ha,hb,one_pow,div_one,one_mul]
  rw [show (z.1+x.1,z.2+x.2) = z+x from rfl]
  ring

theorem offset_axis (hg : ContDiff ℝ ∞ g) (hz : z ∈ domain g)
    (hw : Root (equation g (chart g z) i) w) :
    dir (i,0) (profile g) (chart g z) * dir (0,1) ((w ∘ offset z.2) ∘ split) 0 = 1 := by
  rw [← eq_vertical hg hz]
  apply hw.axis (P := offset z.2 ∘ split) (eq_smooth hg (chart_mass hz) i).self_of_nhds
    ((offset_sm z.2).comp split_sm).contDiffAt
  · simp [split_zero,offset_zero]
  · intro t
    simp [zero_offset hz]

def increment (g : Scalar) (z : Base) (x : Base) : ℝ := g (z+x)-g z

theorem offset_graph (hg : ContDiff ℝ ∞ g) (hz : z ∈ domain g)
    (hw : Root (equation g (chart g z) i) w) :
    ∀ᶠ x in 𝓝 0, w (offset z.2 (split (x,increment g z x))) = 0 := by
  have ht : Tendsto (fun x => (offset z.2 (split (x,increment g z x)),(0:ℝ))) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun x => (offset z.2 (split (x,increment g z x)),(0:ℝ))) :=
      ((offset_sm _).continuous.comp (split_sm.continuous.comp
        (continuous_id.prodMk (show Continuous (increment g z) from (hg.continuous.comp (continuous_const.add continuous_id)).sub continuous_const)))).prodMk continuous_const
    simpa only [increment,add_zero,sub_self,Prod.mk_zero_zero,split_zero,offset_zero] using hc.tendsto 0
  filter_upwards [ht.eventually hw.unique] with x hx
  apply hx.mp
  rw [zero_offset hz]
  exact sub_self _

end Submission.Obl.Clifford__gaussianProfile.Orbit
