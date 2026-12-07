-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/FundamentalGroup/Product.lean, DifferentialGeometry/Topology/FundamentalGroup/Circle.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.ZMultiples
import Submission.DG.Topology.FundamentalGroup.HomotopyEquiv

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/FundamentalGroup/Product.lean ======
section


set_option autoImplicit false

universe u v

namespace DifferentialGeometry.Topology

noncomputable def fundamentalGroupProdEquiv
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) :
    FundamentalGroup (X × Y) (x, y) ≃*
      FundamentalGroup X x × FundamentalGroup Y y :=
  MulEquiv.ofBijective
    ((FundamentalGroup.map ContinuousMap.fst (x, y)).prod
      (FundamentalGroup.map ContinuousMap.snd (x, y))) <| by
    constructor
    · intro p q hpq
      have hleft : Path.Homotopic.projLeft p = Path.Homotopic.projLeft q :=
        congrArg Prod.fst hpq
      have hright : Path.Homotopic.projRight p = Path.Homotopic.projRight q :=
        congrArg Prod.snd hpq
      rw [← Path.Homotopic.prod_projLeft_projRight p,
        ← Path.Homotopic.prod_projLeft_projRight q]
      exact congrArg₂ Path.Homotopic.prod hleft hright
    · rintro ⟨p, q⟩
      refine ⟨Path.Homotopic.prod p q, ?_⟩
      exact Prod.ext (Path.Homotopic.projLeft_prod p q)
        (Path.Homotopic.projRight_prod p q)

theorem fundamentalGroupProdEquiv_apply
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) (p : FundamentalGroup (X × Y) (x, y)) :
    fundamentalGroupProdEquiv x y p =
      (Path.Homotopic.projLeft p, Path.Homotopic.projRight p) := by
  rfl

theorem fundamentalGroupProdEquiv_symm_apply
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) (p : FundamentalGroup X x) (q : FundamentalGroup Y y) :
    (fundamentalGroupProdEquiv x y).symm (p, q) = Path.Homotopic.prod p q := by
  apply (fundamentalGroupProdEquiv x y).injective
  rw [MulEquiv.apply_symm_apply]
  exact Prod.ext (Path.Homotopic.projLeft_prod p q).symm
    (Path.Homotopic.projRight_prod p q).symm

noncomputable def fundamentalGroupProdRightEquivOfSimplyConnected
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] (x : X) (y : Y) :
    FundamentalGroup (X × Y) (x, y) ≃* FundamentalGroup Y y :=
  MulEquiv.ofBijective (FundamentalGroup.map ContinuousMap.snd (x, y)) <| by
    constructor
    · intro p q hpq
      rw [← Path.Homotopic.prod_projLeft_projRight p,
        ← Path.Homotopic.prod_projLeft_projRight q]
      exact congrArg₂ Path.Homotopic.prod (Subsingleton.elim _ _) hpq
    · intro q
      refine ⟨Path.Homotopic.prod (1 : FundamentalGroup X x) q, ?_⟩
      exact Path.Homotopic.projRight_prod (1 : FundamentalGroup X x) q

theorem fundamentalGroupProdRightEquivOfSimplyConnected_toMonoidHom
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] (x : X) (y : Y) :
    (↑(fundamentalGroupProdRightEquivOfSimplyConnected x y) :
      FundamentalGroup (X × Y) (x, y) →* FundamentalGroup Y y) =
        FundamentalGroup.map ContinuousMap.snd (x, y) := by
  rfl

theorem fundamentalGroupProdRightEquivOfSimplyConnected_symm_apply
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] (x : X) (y : Y) (q : FundamentalGroup Y y) :
    (fundamentalGroupProdRightEquivOfSimplyConnected x y).symm q =
      Path.Homotopic.prod (1 : FundamentalGroup X x) q := by
  apply (fundamentalGroupProdRightEquivOfSimplyConnected x y).injective
  rw [MulEquiv.apply_symm_apply]
  exact (Path.Homotopic.projRight_prod (1 : FundamentalGroup X x) q).symm

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/FundamentalGroup/Product.lean ======

-- ====== begin DifferentialGeometry/Topology/FundamentalGroup/Circle.lean ======
section


set_option autoImplicit false

open AddSubgroup

universe u

namespace DifferentialGeometry.Topology

noncomputable def intEquivZMultiplesOne : ℤ ≃+ zmultiples (1 : ℝ) :=
  AddEquiv.ofBijective
    ((Int.castAddHom ℝ).codRestrict (zmultiples (1 : ℝ))
      (fun n ↦ intCast_mem_zmultiples_one (R := ℝ) n)) <| by
    constructor
    · intro m n h
      have hr : (m : ℝ) = (n : ℝ) := congrArg Subtype.val h
      exact Int.cast_injective hr
    · rintro ⟨x, hx⟩
      rw [mem_zmultiples_iff] at hx
      obtain ⟨n, hn⟩ := hx
      refine ⟨n, Subtype.ext ?_⟩
      change (n : ℝ) = x
      simpa using hn

noncomputable def fundamentalGroupUnitAddCircleEquivInt :
    FundamentalGroup (AddCircle (1 : ℝ)) 0 ≃* Multiplicative ℤ :=
  ((AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).fundamentalGroupEquiv
      (⟨0, rfl⟩ : ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {0})).trans
    (MulOpposite.opMulEquiv.symm.trans intEquivZMultiplesOne.toMultiplicative.symm)

noncomputable def fundamentalGroupCircleEquivInt :
    FundamentalGroup Circle (1 : Circle) ≃* Multiplicative ℤ :=
  (fundamentalGroupMulEquivOfHomotopyEquiv
      (AddCircle.homeomorphCircle one_ne_zero).toHomotopyEquiv
      (0 : AddCircle (1 : ℝ)) (1 : Circle) (by
        change AddCircle.homeomorphCircle one_ne_zero 0 = 1
        rw [AddCircle.homeomorphCircle_apply]
        exact AddCircle.toCircle_zero)).symm.trans
    fundamentalGroupUnitAddCircleEquivInt

noncomputable def fundamentalGroupProdCircleEquivIntOfSimplyConnected
    {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X] (x : X) :
    FundamentalGroup (X × Circle) (x, 1) ≃* Multiplicative ℤ :=
  (fundamentalGroupProdRightEquivOfSimplyConnected x (1 : Circle)).trans
    fundamentalGroupCircleEquivInt

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/FundamentalGroup/Circle.lean ======
