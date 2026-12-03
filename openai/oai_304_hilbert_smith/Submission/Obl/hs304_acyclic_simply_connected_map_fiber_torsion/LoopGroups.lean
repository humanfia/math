import Submission.Obl.hs304_acyclic_simply_connected_map_fiber_torsion.Fiber

namespace Submission.Obl.hs304_acyclic_simply_connected_map_fiber_torsion

open scoped Topology

noncomputable section

universe u

variable {X : Type u} [TopologicalSpace X] (x : X)

/-- The equivalence obtained by separating one cube coordinate respects
the canonical group law on homotopy groups. -/
def homotopyGroupMulEquivFundamentalGroup {N : Type*} [DecidableEq N] [Nonempty N]
    (i : N) :
    HomotopyGroup N X x ≃*
      FundamentalGroup (GenLoop {j // j ≠ i} X x) GenLoop.const where
  toEquiv := homotopyGroupEquivFundamentalGroup i
  map_mul' a b := by
    refine Quotient.inductionOn₂ a b fun p q => ?_
    refine (congrArg (homotopyGroupEquivFundamentalGroup i)
      (HomotopyGroup.mul_spec (i := i) (p := p) (q := q))).trans ?_
    change (⟦GenLoop.toLoop i (GenLoop.transAt i q p)⟧ :
      FundamentalGroup (GenLoop {j // j ≠ i} X x) GenLoop.const) =
        ⟦(GenLoop.toLoop i q).trans (GenLoop.toLoop i p)⟧
    rw [← GenLoop.fromLoop_trans_toLoop, GenLoop.to_from]

local instance remainingCoordinateUnique : Unique {j : Fin 2 // j ≠ 0} where
  default := ⟨1, by decide⟩
  uniq j := by
    apply Subtype.ext
    apply Fin.ext
    have hj : j.1.val ≠ 0 := fun h => j.2 (Fin.ext h)
    have hlt := j.1.isLt
    change j.1.val = 1
    omega

/-- A generalized loop indexed by a singleton is homeomorphic to a path. -/
def genLoopHomeomorphPath (N : Type*) [Unique N] :
    GenLoop N X x ≃ₜ Path x x where
  toEquiv := genLoopEquivOfUnique N
  continuous_toFun := Path.continuous_uncurry_iff.mp (by
    change Continuous (fun p : GenLoop N X x × unitInterval => p.1 (fun _ => p.2))
    fun_prop)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : Path x x × (N → unitInterval) => p.1 (p.2 default))
    fun_prop

/-- The fundamental group of a loop space is abelian, since it is a second
homotopy group. -/
theorem loopSpace_fundamentalGroup_comm (a b : FundamentalGroup (Path x x) (Path.refl x)) :
    a * b = b * a := by
  let e := genLoopHomeomorphPath x {j : Fin 2 // j ≠ 0}
  let h := Submission.Lib.HS304HomotopyMaps.piMulEquivOfHomeomorph e 0 GenLoop.const
  let e₁ := HomotopyGroup.pi1MulEquivFundamentalGroup
    (X := GenLoop {j : Fin 2 // j ≠ 0} X x) (x := GenLoop.const)
  let e₂ := HomotopyGroup.pi1MulEquivFundamentalGroup
    (X := Path x x) (x := Path.refl x)
  let e₀ := homotopyGroupMulEquivFundamentalGroup x (0 : Fin 2)
  let k : HomotopyGroup.Pi 2 X x ≃* FundamentalGroup (Path x x) (Path.refl x) :=
    e₀.trans (e₁.symm.trans (h.trans e₂))
  obtain ⟨a, rfl⟩ := k.surjective a
  obtain ⟨b, rfl⟩ := k.surjective b
  rw [← k.map_mul, ← k.map_mul, mul_comm]

end
end Submission.Obl.hs304_acyclic_simply_connected_map_fiber_torsion
