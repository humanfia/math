import Mathlib
import Submission.Obl.hs304_acyclic_simply_connected_map_fiber_torsion.FiberFundamental
import Submission.Obl.hs304_acyclic_simply_connected_map_fiber_torsion.ScalarHomology
import Submission.Obl.hs304_acyclic_simply_connected_map_fiber_torsion.FirstHurewicz

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

-- Reused from this obligation's branch x0244, commit bc545f0, together with
-- Fiber, SourceLift, LoopGroups, FiberFundamental, ScalarHomology and FirstHurewicz.
namespace Submission.Obl.hs304_acyclic_simply_connected_map_fiber_torsion

noncomputable section

/-- For an abelian fundamental group, rational first homology detects
whether each loop class has finite order. -/
theorem pi_one_finite_order_of_h1_zero
    (Z : Type) [TopologicalSpace Z] [PathConnectedSpace Z]
    (hc : ∀ (z : Z) (a b : HomotopyGroup.Pi 1 Z z), a * b = b * a)
    (h : Subsingleton
      (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) 1).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of Z)))
    (z : Z) (a : HomotopyGroup.Pi 1 Z z) : IsOfFinOrder a := by
  letI : CommGroup (HomotopyGroup.Pi 1 Z z) :=
    { toGroup := (inferInstance : Group (HomotopyGroup.Pi 1 Z z))
      mul_comm := hc z }
  let e := (HomotopyGroup.pi1MulEquivFundamentalGroup (X := Z) (x := z)).symm.trans
    (MulEquiv.multiplicativeAdditive (HomotopyGroup.Pi 1 Z z)).symm
  let E := firstHurewiczEquivOfPi1 z e
  have ht := integral_homology_finite_add_order Z 1 h (E.symm (Additive.ofMul a))
  have ha : IsOfFinAddOrder (Additive.ofMul a) := by
    have hb := E.toAddMonoidHom.isOfFinAddOrder ht
    change IsOfFinAddOrder (E (E.symm (Additive.ofMul a))) at hb
    rwa [E.apply_symm_apply] at hb
  exact isOfFinAddOrder_ofMul_iff.mp ha

/-- Degree one of rational Serre acyclicity for the concrete homotopy
fiber; only vanishing of first rational homology is needed. -/
theorem fiber_pi_one_finite_order
    (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y] (f : C(X, Y)) (x : X)
    (h : Subsingleton
      (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) 1).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of (Fiber f (f x)))))
    (z : Fiber f (f x)) (a : HomotopyGroup.Pi 1 (Fiber f (f x)) z) : IsOfFinOrder a :=
  pi_one_finite_order_of_h1_zero (Fiber f (f x)) (fiber_pi_one_comm f x) h z a

end
end Submission.Obl.hs304_acyclic_simply_connected_map_fiber_torsion
