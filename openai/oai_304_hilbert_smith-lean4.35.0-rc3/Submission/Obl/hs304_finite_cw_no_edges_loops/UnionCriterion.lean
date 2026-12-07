import Submission.Obl.hs304_finite_cw_no_edges_loops.PathReplace
import Submission.Obl.hs304_finite_cw_no_edges_loops.LoopsAtPoint

namespace Submission.Obl.hs304_finite_cw_no_edges_loops

open Set

variable {X : Type*} [TopologicalSpace X]

/-- The union of two open simply connected sets with path-connected intersection is simply connected. -/
theorem simplyConnected_union (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcov : U ∪ V = univ) [SimplyConnectedSpace U] [SimplyConnectedSpace V]
    [PathConnectedSpace (U ∩ V : Set X)] : SimplyConnectedSpace X := by
  classical
  have paths_in (S : Set X) [SimplyConnectedSpace S] (y z : X) (p q : Path y z)
      (hp : ∀ t, p t ∈ S) (hq : ∀ t, q t ∈ S) : p.Homotopic q := by
    have hy : y ∈ S := by simpa using hp 0
    have hz : z ∈ S := by simpa using hp 1
    let pS : Path (⟨y, hy⟩ : S) ⟨z, hz⟩ :=
      { toFun t := ⟨p t, hp t⟩
        continuous_toFun := p.continuous.subtype_mk _
        source' := Subtype.ext p.source
        target' := Subtype.ext p.target }
    let qS : Path (⟨y, hy⟩ : S) ⟨z, hz⟩ :=
      { toFun t := ⟨q t, hq t⟩
        continuous_toFun := q.continuous.subtype_mk _
        source' := Subtype.ext q.source
        target' := Subtype.ext q.target }
    have hm := (SimplyConnectedSpace.paths_homotopic pS qS).map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X))
    have hpmap : pS.map continuous_subtype_val = p := by ext t; rfl
    have hqmap : qS.map continuous_subtype_val = q := by ext t; rfl
    simpa only [hpmap, hqmap] using hm
  have hInt : IsPathConnected (U ∩ V) :=
    isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  obtain ⟨a, ha⟩ := hInt.nonempty
  haveI : PathConnectedSpace X := pathConnectedSpace_iff_univ.mpr (by
    rw [← hcov]
    exact (isPathConnected_iff_pathConnectedSpace.mpr
      (inferInstance : PathConnectedSpace U)).union
        (isPathConnected_iff_pathConnectedSpace.mpr (inferInstance : PathConnectedSpace V))
        ⟨a, ha⟩)
  apply simplyConnected_of_loops_at a
  intro p
  obtain ⟨q, hq, hqp⟩ := path_replace (U := V) (W := U) p ha.1 ha.1
    (hV.preimage p.continuous) (hU.preimage p.continuous)
    (fun t => by rw [union_comm, hcov]; trivial)
    (fun y hy z hz => by
      have hj := hInt.joinedIn y ⟨hy.2, hy.1⟩ z ⟨hz.2, hz.1⟩
      exact ⟨hj.somePath, fun t => ⟨(hj.somePath_mem t).2, (hj.somePath_mem t).1⟩⟩)
    (paths_in V)
  exact hqp.symm.trans (paths_in U a a q (Path.refl a) hq (fun _ => ha.1))

end Submission.Obl.hs304_finite_cw_no_edges_loops
