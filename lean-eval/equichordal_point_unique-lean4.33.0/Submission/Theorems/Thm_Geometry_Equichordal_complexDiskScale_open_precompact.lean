import Submission.P2M.Sol_726ebf2c51524aab9e50acfa4fe834a3
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryAnchoredHistories

open Geometry.Equichordal Metric Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complexDiskScale_open_precompact (r μ : ℝ) (hr : 0 < r) (hμ : μ ∈ Ioo (0 : ℝ) 1) :
    let s := complexDiskScale r μ ⟨hμ.1.le, hμ.2.le⟩
    IsOpenEmbedding s ∧
      range s = {z : ball (0 : ℂ) r | ‖z.val‖ < μ * r} ∧
      IsCompact (closure (range s)) := by
  first
    | (revert r μ hr hμ; exact @_root_.P2M_Sol_726ebf2c51524aab9e50acfa4fe834a3.solution)
    | (revert r μ hr hμ; exact no_implicit_lambda% _root_.P2M_Sol_726ebf2c51524aab9e50acfa4fe834a3.solution)
    | (revert r μ hr hμ; exact _root_.P2M_Sol_726ebf2c51524aab9e50acfa4fe834a3.solution)
    | (apply _root_.P2M_Sol_726ebf2c51524aab9e50acfa4fe834a3.solution <;> assumption)
    | exact _root_.P2M_Sol_726ebf2c51524aab9e50acfa4fe834a3.solution
    | (intros; apply _root_.P2M_Sol_726ebf2c51524aab9e50acfa4fe834a3.solution <;> assumption)
