import Submission.P2M.Sol_99dc66641987423a8f7f84d91ac6e9f2
import Submission.Definitions.Def_Geometry_Equichordal_AffineCovering
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homeomorph.Defs

open Geometry.Equichordal Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.affine_root_cover_homeomorph (b : ℂ) :
    AnalyticOnNhd ℂ (affineRootCoordinate b) Set.univ ∧
    AnalyticOnNhd ℂ (affineRootReconstruction b) {z | z.2 ≠ 0} ∧
    ∃ e : {w : affineCartesianSet b // affineDiscriminant b w.val.1 ≠ 0} ≃ₜ
        {z : affineRootSet b // affineDiscriminant b z.val.1 ≠ 0},
      (∀ w, (e w).val.val = affineRootCoordinate b w.val.val) ∧
      (∀ z, (e.symm z).val.val = affineRootReconstruction b z.val.val) := by
  first
    | (revert b; exact @_root_.P2M_Sol_99dc66641987423a8f7f84d91ac6e9f2.solution)
    | (revert b; exact no_implicit_lambda% _root_.P2M_Sol_99dc66641987423a8f7f84d91ac6e9f2.solution)
    | (revert b; exact _root_.P2M_Sol_99dc66641987423a8f7f84d91ac6e9f2.solution)
    | (apply _root_.P2M_Sol_99dc66641987423a8f7f84d91ac6e9f2.solution <;> assumption)
    | exact _root_.P2M_Sol_99dc66641987423a8f7f84d91ac6e9f2.solution
    | (intros; apply _root_.P2M_Sol_99dc66641987423a8f7f84d91ac6e9f2.solution <;> assumption)
