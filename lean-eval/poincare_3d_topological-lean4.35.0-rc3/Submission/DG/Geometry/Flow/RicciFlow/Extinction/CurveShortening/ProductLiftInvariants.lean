-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Periodic/CircleLift.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductLiftInvariants.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.Deriv.Comp
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Product

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Periodic/CircleLift.lean ======
section


section

open Filter
open scoped Topology

namespace DifferentialGeometry.Topology

theorem deriv_eq_of_addCircle_coe_eventuallyEq {period : ℝ} {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (heq : (fun y => (f y : AddCircle period)) =ᶠ[𝓝 x]
      (fun y => (g y : AddCircle period))) :
    deriv f x = deriv g x := by
  obtain ⟨U, hU, hxU, hinj⟩ :=
    (AddCircle.isLocalHomeomorph_coe period).isLocallyInjective (f x - g x)
  have hpoint : (f x : AddCircle period) = (g x : AddCircle period) := heq.self_of_nhds
  have hzero : ((f x - g x : ℝ) : AddCircle period) = 0 := by
    rw [AddCircle.coe_sub, hpoint, sub_self]
  have hfun : f =ᶠ[𝓝 x] (fun y => g y + (f x - g x)) := by
    filter_upwards [(hf.sub hg).eventually (hU.mem_nhds hxU), heq] with y hy heqy
    have hyzero : ((f y - g y : ℝ) : AddCircle period) = 0 := by
      rw [AddCircle.coe_sub, heqy, sub_self]
    have hconst : f y - g y = f x - g x := hinj hy hxU (hyzero.trans hzero.symm)
    exact (sub_eq_iff_eq_add.mp hconst).trans (add_comm _ _)
  rw [hfun.deriv_eq, deriv_add_const]

end DifferentialGeometry.Topology

end

section

open scoped Topology

namespace DifferentialGeometry.Analysis

theorem deriv_eq_im_div_circleExp {y : ℝ → ℝ} {x : ℝ}
    (hy : DifferentiableAt ℝ y x) :
    deriv y x =
      (deriv (fun z => Complex.exp ((2 * Real.pi * y z : ℝ) * Complex.I)) x /
        Complex.exp ((2 * Real.pi * y x : ℝ) * Complex.I)).im / (2 * Real.pi) := by
  have harg := ((hy.hasDerivAt.const_mul (2 * Real.pi)).ofReal_comp).mul_const Complex.I
  have hder := harg.cexp.deriv
  have hquot : deriv (fun z => Complex.exp ((2 * Real.pi * y z : ℝ) * Complex.I)) x /
        Complex.exp ((2 * Real.pi * y x : ℝ) * Complex.I) =
      (2 * Real.pi * deriv y x : ℝ) * Complex.I := by
    rw [hder]
    exact mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)
  rw [hquot, Complex.mul_I_im, Complex.ofReal_re]
  field_simp

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Periodic/CircleLift.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductLiftInvariants.lean ======
section


section

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve

variable {M : Type*}

theorem deriv_y_eq_of_snd_map_eq
    (c d : ProductCurve M) {s t : ℝ}
    (hmap : ∀ z, (c.map z s).2 = (d.map z t).2) (x : ℝ)
    (hc : ContinuousAt (fun z => c.y z s) x)
    (hd : ContinuousAt (fun z => d.y z t) x) :
    deriv (fun z => c.y z s) x = deriv (fun z => d.y z t) x := by
  exact DifferentialGeometry.Topology.deriv_eq_of_addCircle_coe_eventuallyEq
    (period := 1) hc hd (Filter.Eventually.of_forall
      (fun z => by
        change (c.y z s : AddCircle (1 : ℝ)) = (d.y z t : AddCircle (1 : ℝ))
        rw [c.lift_eq z s, d.lift_eq z t, hmap]))

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve

end

section

open Set

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve

theorem degree_eq_of_snd_map_eq {M N : Type*} (c : ProductCurve M) (d : ProductCurve N)
    {s t : ℝ} (hc : ContinuousOn (fun x => c.y x s) (Icc (0 : ℝ) 1))
    (hd : ContinuousOn (fun x => d.y x t) (Icc (0 : ℝ) 1))
    (hmap : ∀ z, (c.map z s).2 = (d.map z t).2) : c.degree = d.degree := by
  have hzero (x : ℝ) : ((c.y x s - d.y x t : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, c.lift_eq x s, d.lift_eq x t, hmap, sub_self]
  have hconst : c.y 1 s - d.y 1 t = c.y 0 s - d.y 0 t :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).constOn_of_comp
      (g := fun x => c.y x s - d.y x t) isPreconnected_Icc (hc.sub hd)
      (fun x _ y _ => by rw [hzero x, hzero y]) (by norm_num) (by norm_num)
  have hcinc := c.increment 0 s
  have hdinc := d.increment 0 t
  simp only [zero_add] at hcinc hdinc
  have hcast : (c.degree : ℝ) = (d.degree : ℝ) := by linarith
  exact_mod_cast hcast

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductLiftInvariants.lean ======
