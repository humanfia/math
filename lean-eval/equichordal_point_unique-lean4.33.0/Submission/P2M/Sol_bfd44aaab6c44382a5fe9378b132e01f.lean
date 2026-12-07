import Submission.P2M.Context_43086fa0d6fc42df9edf4cea115f76fb
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_homogeneous_coordinates
import Mathlib.Topology.Bases
import Mathlib.Topology.Algebra.Module.FiniteDimension
                                                                          
                                                                                  
                             
                                                      

open Geometry.Equichordal Set Topology

theorem _root_.P2M_Sol_bfd44aaab6c44382a5fe9378b132e01f.solution : DenseRange affineToCP2 := by
  let V := {v : Fin 3 → ℂ // v ≠ 0}
  have hvopen : IsOpen {v : Fin 3 → ℂ | v ≠ 0} := isOpen_ne
  have hd : Dense {v : V | v.val 2 ≠ 0} := by
    exact (dense_compl_singleton (0 : ℂ) : Dense ({0}ᶜ : Set ℂ)).preimage
      ((isOpenMap_eval (2 : Fin 3)).comp hvopen.isOpenEmbedding_subtypeVal.isOpenMap)
  obtain ⟨hc, hs, -⟩ := complexProjective_homogeneous_coordinates 2
  intro p
  obtain ⟨v, rfl⟩ := hs p
  apply closure_mono (t := range affineToCP2) ?_ (mem_closure_image hc.continuousAt (hd v))
  rintro q ⟨w, hw, rfl⟩
  change projectivizeVector 2 w.val w.property ∈ range affineToCP2
  rw [(cartesian_projective_affine_chart 0).2.1 w.val w.property hw]
  exact mem_range_self _

