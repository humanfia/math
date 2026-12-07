import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

namespace Submission.Obl.hs304_finite_cw_no_edges_loops

variable {X : Type*} [TopologicalSpace X]

/-- Nullhomotopy of loops can be tested at one point of a path-connected space. -/
theorem simplyConnected_of_loops_at [PathConnectedSpace X] (a : X)
    (h : ∀ p : Path a a, p.Homotopic (Path.refl a)) : SimplyConnectedSpace X := by
  classical
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance, fun x p => ?_⟩
  let q : Path a x := PathConnectedSpace.somePath a x
  have hp := h ((q.trans p).trans q.symm)
  apply Path.Homotopic.Quotient.eq.mp
  open Path.Homotopic.Quotient in
    have hh : trans (trans (mk q) (mk p)) (symm (mk q)) = refl a := by
      simpa only [mk_trans, mk_symm, mk_refl] using (Path.Homotopic.Quotient.eq.mpr hp)
    have hh' := congrArg (fun k => trans (trans (symm (mk q)) k) (mk q)) hh
    simp only [trans_assoc, trans_symm, symm_trans, refl_trans, trans_refl] at hh'
    simpa only [← trans_assoc, symm_trans, refl_trans, mk_refl] using hh'

end Submission.Obl.hs304_finite_cw_no_edges_loops
