-- Adapted from: here:o028
import Submission.Lib.HS304SimplicialLocalProducts

/-! Reindexing finite abstract complexes preserves their actual realization. -/

namespace Submission.Lib.HS304SimplicialFibreGeometry

open Convexity
open Submission.Lib.HS304SimplicialLocalProducts

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Relabel the vertices of an actual coefficient realization. -/
def reindexHomeomorph (e : I ≃ J) (K : PreAbstractSimplicialComplex I) :
    realization K ≃ₜ realization (K.map e) where
  toFun x := ⟨x.val.map e, map_mem_realization e K (K.map e)
    (fun s hs => ⟨s, hs, rfl⟩) x.property⟩
  invFun y := ⟨y.val.map e.symm, map_mem_realization e.symm (K.map e) K
    (by
      rintro s ⟨a, ha, rfl⟩
      simpa only [Finset.image_image, Equiv.symm_comp_self, Finset.image_id] using ha)
    y.property⟩
  left_inv x := by
    apply Subtype.ext
    simp only [StdSimplex.map_map, Equiv.symm_apply_apply]
    exact StdSimplex.map_id x.val
  right_inv y := by
    apply Subtype.ext
    simp only [StdSimplex.map_map, Equiv.apply_symm_apply]
    exact StdSimplex.map_id y.val
  continuous_toFun := ((StdSimplex.continuous_map ℝ e).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((StdSimplex.continuous_map ℝ e.symm).comp continuous_subtype_val).subtype_mk _

end

end Submission.Lib.HS304SimplicialFibreGeometry
