import Mathlib

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem fiber_pair_eq (e : OpenPartialHomeomorph (E × E) (E × E))
    (he : ∀ p, (e p).1 = p.1) (q v : E) : (q, (e (q, v)).2) = e (q, v) :=
  Prod.ext (he (q, v)).symm rfl

private theorem inverse_fiber_pair_eq (e : OpenPartialHomeomorph (E × E) (E × E))
    (he : ∀ p, (e p).1 = p.1) {q y : E} (hy : (q, y) ∈ e.target) :
    (q, (e.symm (q, y)).2) = e.symm (q, y) := by
  have h := congrArg Prod.fst (e.right_inv hy)
  rw [he] at h
  exact Prod.ext h.symm rfl

/-- A partial homeomorphism preserving the base coordinate restricts to a partial
homeomorphism on every fiber. -/
noncomputable def fiberChart (e : OpenPartialHomeomorph (E × E) (E × E))
    (he : ∀ p, (e p).1 = p.1) (q : E) : OpenPartialHomeomorph E E where
  toFun v := (e (q, v)).2
  invFun y := (e.symm (q, y)).2
  source := {v | (q, v) ∈ e.source}
  target := {y | (q, y) ∈ e.target}
  map_source' v hv := by
    change (q, (e (q, v)).2) ∈ e.target
    rw [fiber_pair_eq e he]
    exact e.map_source hv
  map_target' y hy := by
    change (q, (e.symm (q, y)).2) ∈ e.source
    rw [inverse_fiber_pair_eq e he hy]
    exact e.map_target hy
  left_inv' v hv := by
    change (e.symm (q, (e (q, v)).2)).2 = v
    rw [fiber_pair_eq e he, e.left_inv hv]
  right_inv' y hy := by
    change (e (q, (e.symm (q, y)).2)).2 = y
    rw [inverse_fiber_pair_eq e he hy, e.right_inv hy]
  open_source := e.open_source.preimage (continuous_const.prodMk continuous_id)
  open_target := e.open_target.preimage (continuous_const.prodMk continuous_id)
  continuousOn_toFun :=
    (e.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hv => hv)).snd
  continuousOn_invFun :=
    (e.continuousOn_symm.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy => hy)).snd

theorem fiberChart_inverse_smooth (e : OpenPartialHomeomorph (E × E) (E × E))
    (he : ∀ p, (e p).1 = p.1) (hi : ContDiffOn ℝ ∞ e.symm e.target) (q : E) :
    ContDiffOn ℝ ∞ (fiberChart e he q).symm (fiberChart e he q).target :=
  (hi.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy => hy)).snd

/-- Translate the target of a partial homeomorphism, keeping its source unchanged. -/
noncomputable def addTargetChart (e : OpenPartialHomeomorph E E) (q : E) :
    OpenPartialHomeomorph E E where
  toFun v := e v + q
  invFun y := e.symm (y - q)
  source := e.source
  target := {y | y - q ∈ e.target}
  map_source' v hv := by
    change e v + q - q ∈ e.target
    simpa only [add_sub_cancel_right] using e.map_source hv
  map_target' _ hy := e.map_target hy
  left_inv' v hv := by simpa only [add_sub_cancel_right] using e.left_inv hv
  right_inv' y hy := by rw [e.right_inv hy, sub_add_cancel]
  open_source := e.open_source
  open_target := e.open_target.preimage (continuous_id.sub continuous_const)
  continuousOn_toFun := e.continuousOn.add continuousOn_const
  continuousOn_invFun := e.continuousOn_symm.comp
    (continuous_id.sub continuous_const).continuousOn (fun _ hy => hy)

theorem addTargetChart_inverse_smooth (e : OpenPartialHomeomorph E E)
    (hi : ContDiffOn ℝ ∞ e.symm e.target) (q : E) :
    ContDiffOn ℝ ∞ (addTargetChart e q).symm (addTargetChart e q).target :=
  hi.comp (contDiffOn_id.sub contDiffOn_const) (fun _ hy => hy)

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
