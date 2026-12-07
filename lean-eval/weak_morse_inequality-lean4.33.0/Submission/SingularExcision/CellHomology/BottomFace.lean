import Submission.SingularExcision.CellHomology.Sphere

/-!
# Parametrizing the bottom face of a simplex

The deformation retractions in `BrouwerFixedPoint.HomologyOfSpheres` use the canonical bottom-face
subtypes in one dimension higher.  The relative-boundary comparison instead uses the standard
parametrizations `includeSimplexAsBottomFace` and `includeSimplexBoundaryAsBottomFace`.  This file
identifies their sources with the canonical bottom faces and transfers the existing homotopy
equivalences.
-/

noncomputable section

open Set
open scoped Topology

namespace Submission.SingularExcision
namespace CellHomology

/-- Adding a zero first coordinate identifies an `n`-simplex with the bottom face of the
`(n + 1)`-simplex. -/
def simplexHomeomorphBottomFace (n : ℕ) :
    topologicalSimplex n ≃ₜ topologicalSimplexBottomFace (n + 1) where
  toFun p := ⟨Fin.cons (0 : ℝ) p.1, by
    constructor
    · constructor
      · intro i
        cases i using Fin.cases with
        | zero => simp
        | succ i => exact p.property.1 i
      · rw [Fin.sum_univ_succ]
        simpa using p.property.2
    · simp⟩
  invFun p := ⟨Fin.tail p.1, by
    constructor
    · intro i
      exact p.property.1.1 i.succ
    · have hsum := p.property.1.2
      rw [Fin.sum_univ_succ] at hsum
      rw [p.property.2, zero_add] at hsum
      exact hsum⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    rfl
  right_inv p := by
    apply Subtype.ext
    exact
      (congrArg (fun x ↦ Fin.cons x (Fin.tail p.1)) p.property.2.symm).trans
        (Fin.cons_self_tail p.1)
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    cases i using Fin.cases with
    | zero => exact continuous_const
    | succ i =>
        exact (continuous_apply i).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    exact (continuous_apply i.succ).comp continuous_subtype_val

/-- Adding a zero first coordinate identifies the boundary of an `n`-simplex with the canonical
bottom-face boundary in the `(n + 1)`-simplex. -/
def simplexBoundaryHomeomorphBottomFaceBoundary (n : ℕ) :
    topologicalSimplexBoundary n ≃ₜ topologicalSimplexBottomFaceBoundary (n + 1) where
  toFun p :=
    ⟨(includeSimplexBoundaryAsBottomFace n p).1,
      ⟨(includeSimplexBoundaryAsBottomFace n p).property, by
        simp [includeSimplexBoundaryAsBottomFace]⟩⟩
  invFun p := ⟨Fin.tail p.1, by
    constructor
    · constructor
      · intro i
        exact p.property.1.1.1.1.1 i.succ
      · have hsum := p.property.1.1.1.1.2
        rw [Fin.sum_univ_succ] at hsum
        rw [p.property.2, zero_add] at hsum
        exact hsum
    · rcases p.property.1.1.2 with ⟨i, hi0, hi⟩
      refine ⟨i.pred hi0, ?_⟩
      change p.1 (i.pred hi0).succ = 0
      rw [Fin.succ_pred i hi0]
      exact hi⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    rfl
  right_inv p := by
    apply Subtype.ext
    exact
      (congrArg (fun x ↦ Fin.cons x (Fin.tail p.1)) p.property.2.symm).trans
        (Fin.cons_self_tail p.1)
  continuous_toFun := by
    exact Continuous.subtype_mk
      (continuous_subtype_val.comp
        (includeSimplexBoundaryAsBottomFace n).continuous) _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    exact (continuous_apply i.succ).comp continuous_subtype_val

lemma bottomFaceInclusion_comp_simplexHomeomorphBottomFace (n : ℕ) :
    (bottomFaceToBoundaryMinusTop (n + 1)).comp
        (simplexHomeomorphBottomFace n).toHomotopyEquiv.toFun =
      includeSimplexAsBottomFace n := by
  ext p i
  rfl

lemma bottomFaceBoundaryInclusion_comp_simplexBoundaryHomeomorph (n : ℕ) :
    (bottomFaceBoundaryToBoundaryMinusInteriorBottomFaceMinusTop (n + 1)).comp
        (simplexBoundaryHomeomorphBottomFaceBoundary n).toHomotopyEquiv.toFun =
      includeSimplexBoundaryAsBottomFace n := by
  ext p i
  rfl

end CellHomology
end Submission.SingularExcision
