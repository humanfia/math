-- Adapted from LOT o068/x0161, 64994e8, Submission/Obl/Surgery__framedTorusMomentProduct/SwitchSupport.lean.
-- Adapted from LOT o003/x0008, 11ad1df, Submission/Obl/Disk__nontrivialFundamentalGroup/SwitchSupport.lean.
import Submission.Lib.TetrahedronTorus
import Submission.Lib.TetrahedronLocalization.Chambers

/-! # Cancellation away from the four surgery regions -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.SwitchSupport

open Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronTorus Submission.Lib.TetrahedronLocalization
open Submission.Lib.DiskGraphForms
open Set MeasureTheory

noncomputable section

private theorem wedge_zero_at_slot {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    (A : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ) (v : Fin k × Fin 3 → P) (s : Fin k × Fin 3)
    (h : ∀ e w j, w j = v s → A e w = 0) : edgeWedge A v = 0 := by
  rw [edgeWedge_apply]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro σ _
  apply smul_eq_zero_of_right
  let u := σ.symm s
  apply Finset.prod_eq_zero (Finset.mem_univ u.1)
  exact h u.1 _ u.2 (congrArg v <| σ.apply_symm_apply s)

private def baseIndex (i : Fin 2) : Fin 18 := ⟨i.val,by omega⟩
private def basisTime (i : Fin 2) := EuclideanSpace.basisFun (Fin 18) ℝ (baseIndex i)

def pairAxis (i : Fin 2) : PairChart := (if i = 0 then (1,0) else (0,1),0,0)

private theorem vertex_basisTime (i : Fin 2) (k : Fin 4) : vertex (basisTime i) k = 0 := by
  apply PiLp.ext
  intro j
  have hn : (⟨2 + 4*k.val + j.val,by omega⟩ : Fin 18) ≠ baseIndex i := by
    intro h
    have he := congrArg Fin.val h
    change 2 + 4*k.val + j.val = i.val at he
    omega
  simp [vertex,basisTime,EuclideanSpace.basisFun_apply,hn]

private def projection (e : Fin 6) : Total →L[ℝ] PairChart :=
  LinearMap.toContinuousLinearMap { toFun := edgeProjection e, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private theorem projection_time (e : Fin 6) (z : Total) (i : Fin 2) :
    fderiv ℝ (edgeProjection e) z (basisTime i) = pairAxis i := by
  change fderiv ℝ (projection e) z (basisTime i) = _
  rw [(projection e).fderiv]
  change (parameter (basisTime i),vertex (basisTime i) _,vertex (basisTime i) _) = _
  rw [vertex_basisTime,vertex_basisTime]
  fin_cases i <;> simp [parameter,basisTime,baseIndex,pairAxis,EuclideanSpace.basisFun_apply]

/-- A pair form without a component in the indicated base direction. -/
def horizontal (A : ThreeForm PolarChart) (i : Fin 2) (z : PairChart) : Prop :=
  ∀ (v : Fin 3 → PairChart) (j : Fin 3), v j = pairAxis i → interior A z v = 0

theorem density_zero_of_horizontal (A : ThreeForm PolarChart) (i : Fin 2) {z : Total}
    (h : ∀ e, horizontal A i (edgeProjection e z)) : density A z = 0 := by
  unfold density
  let s : Fin 6 × Fin 3 := finProdFinEquiv.symm (baseIndex i)
  apply wedge_zero_at_slot _ _ s
  intro e w j he
  apply h e _ j
  change fderiv ℝ (edgeProjection e) z (w j) = pairAxis i
  rw [he,show finProdFinEquiv s = baseIndex i from finProdFinEquiv.apply_symm_apply _]
  exact projection_time e z i

def avoids (S : Set (Base × E)) (z : PairChart) : Prop := (z.1,z.2.1) ∉ S ∧ (z.1,z.2.2) ∉ S


end
end Submission.Obl.Surgery__localizedTetrahedronTori.SwitchSupport
