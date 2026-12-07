-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Simplex/TriangleSphere.lean, DifferentialGeometry/Topology/Simplex/TriangleContraction.lean, DifferentialGeometry/Topology/Homology/ConeSphereHomotopy.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Homotopy.Basic
import Submission.DG.Topology.Simplex.Coordinates
import Submission.DG.Topology.Simplex.BoundaryGluing
import Submission.DG.Topology.Simplex.CubeParametrization
import Submission.DG.Topology.Simplex.VertexContraction
import Submission.DG.Topology.Homology.TwoCycleRealization
import Submission.DG.Topology.Homology.ConeEdgeHomotopy
import Submission.DG.Topology.Simplex.BoundaryHomotopy
import Submission.DG.Topology.Homotopy.SphereNaturality

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Simplex/TriangleSphere.lean ======
section


noncomputable section

open ContinuousMap

open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex

variable {X : Type*} [TopologicalSpace X]

def triangleSphereFaces (g : C(coordinateSet ℝ (Fin 3), X)) (x : X) :
    Fin 4 → C(coordinateSet ℝ (Fin 3), X) :=
  Fin.cons g (fun _ => ContinuousMap.const _ x)

theorem triangleSphereFaces_compatible (g : C(coordinateSet ℝ (Fin 3), X)) (x : X)
    (hg : ∀ p ∈ boundary (Fin 3), g p = x)
    (i : Fin 4) (j : Fin 3) (p : coordinateSet ℝ (Fin 2)) :
    triangleSphereFaces g x i (coordinateMap j.succAbove p) =
      triangleSphereFaces g x (i.succAbove j)
        (coordinateMap (j.predAbove i).succAbove p) := by
  have h (k : Fin 3) : g (coordinateMap k.succAbove p) = x :=
    hg _ ⟨k, map_succAbove_apply_pivot k p⟩
  fin_cases i <;> fin_cases j <;> first
    | exact h _
    | exact (h _).symm
    | rfl

def triangleSphereMap (g : C(coordinateSet ℝ (Fin 3), X)) (x : X)
    (hg : ∀ p ∈ boundary (Fin 3), g p = x) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X) :=
  boundarySphereDesc (triangleSphereFaces g x) (triangleSphereFaces_compatible g x hg)

end DifferentialGeometry.Simplex
end
end
-- ====== end DifferentialGeometry/Topology/Simplex/TriangleSphere.lean ======

-- ====== begin DifferentialGeometry/Topology/Simplex/TriangleContraction.lean ======
section


noncomputable section

open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex

theorem vertexContraction_zero_face_zero (t : unitInterval)
    (p : coordinateSet ℝ (Fin 2)) :
    vertexContraction (0 : Fin 3) (t, coordinateMap (0 : Fin 3).succAbove p) =
      triangleJoin (unitInterval.symm t, coordinateHomeomorphI p) := by
  apply Subtype.ext
  funext i
  rw [vertexContraction_apply]
  fin_cases i
  · have h := map_succAbove_apply_pivot (0 : Fin 3) p
    change (1 - (t : ℝ)) * (coordinateMap (0 : Fin 3).succAbove p).val 0 +
      (t : ℝ) * 1 = 1 - (1 - (t : ℝ))
    rw [h]
    ring
  · have h := map_succAbove_apply_image (0 : Fin 3) p (0 : Fin 2)
    change (coordinateMap (0 : Fin 3).succAbove p).val 1 = p.val 0 at h
    change (1 - (t : ℝ)) * (coordinateMap (0 : Fin 3).succAbove p).val 1 +
      (t : ℝ) * 0 = (1 - (t : ℝ)) * (1 - p.val 1)
    rw [h]
    have hp := coordinate_add_eq_one p
    change p.val 0 + p.val 1 = 1 at hp
    have hp0 : p.val 0 = 1 - p.val 1 := by linarith
    rw [hp0]
    ring
  · have h := map_succAbove_apply_image (0 : Fin 3) p (1 : Fin 2)
    change (coordinateMap (0 : Fin 3).succAbove p).val 2 = p.val 1 at h
    change (1 - (t : ℝ)) * (coordinateMap (0 : Fin 3).succAbove p).val 2 +
      (t : ℝ) * 0 = (1 - (t : ℝ)) * p.val 1
    rw [h]
    ring

theorem vertexContraction_zero_face_one (t : unitInterval)
    (p : coordinateSet ℝ (Fin 2)) :
    vertexContraction (0 : Fin 3) (t, coordinateMap (1 : Fin 3).succAbove p) =
      coordinateMap (1 : Fin 3).succAbove (vertexContraction (0 : Fin 2) (t, p)) := by
  simpa using vertexContraction_map (1 : Fin 3).succAbove (0 : Fin 2) t p

theorem vertexContraction_zero_face_two (t : unitInterval)
    (p : coordinateSet ℝ (Fin 2)) :
    vertexContraction (0 : Fin 3) (t, coordinateMap (2 : Fin 3).succAbove p) =
      coordinateMap (2 : Fin 3).succAbove (vertexContraction (0 : Fin 2) (t, p)) := by
  simpa using vertexContraction_map (2 : Fin 3).succAbove (0 : Fin 2) t p

end DifferentialGeometry.Simplex
end
end
-- ====== end DifferentialGeometry/Topology/Simplex/TriangleContraction.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/ConeSphereHomotopy.lean ======
section


noncomputable section

open ContinuousMap

namespace DifferentialGeometry.Topology

open CategoryTheory AlgebraicTopology
open Convexity.StdSimplex (coordinateSet coordinateMap coordinateHomeomorph
  coordinateHomeomorphI coordinateEquiv coordinateEquiv_map)
open scoped Simplicial
universe u
variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

private def coneFaceHomotopy (x : X) (sigma : integralSingularSimplex 1 X) :
    ((integralSingularSimplexEquiv 2 X (integralSingularConeTriangle x sigma)).comp
      ⟨(coordinateHomeomorph ℝ (Fin 3)).symm,
        (coordinateHomeomorph ℝ (Fin 3)).symm.continuous⟩).Homotopy
      (ContinuousMap.const _ x) where
  toContinuousMap := (integralSingularSimplexEquiv 2 X
    (integralSingularConeTriangle x sigma)).comp
      ((⟨(coordinateHomeomorph ℝ (Fin 3)).symm,
        (coordinateHomeomorph ℝ (Fin 3)).symm.continuous⟩ :
        C(coordinateSet ℝ (Fin 3), Convexity.StdSimplex ℝ (Fin 3))).comp
          (Simplex.vertexContraction (0 : Fin 3)))
  map_zero_left p := by simp
  map_one_left p := by
    change integralSingularSimplexEquiv 2 X (integralSingularConeTriangle x sigma)
      ((coordinateHomeomorph ℝ (Fin 3)).symm
        (Simplex.vertexContraction (0 : Fin 3) (1, p))) = x
    rw [Simplex.vertexContraction_one]
    have h := integralSingularConeEdgeHomotopy_one x sigma 0
    simpa only [integralSingularConeEdgeHomotopy, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, unitInterval.symm_one, Simplex.triangleJoin_zero] using h

private theorem coneFaceHomotopy_face_zero (x : X) (sigma : integralSingularSimplex 1 X)
    (t : unitInterval) (p : coordinateSet ℝ (Fin 2)) :
    coneFaceHomotopy x sigma (t, coordinateMap (0 : Fin 3).succAbove p) =
      integralSingularConeEdgeHomotopy x sigma (t, coordinateHomeomorphI p) := by
  change integralSingularSimplexEquiv 2 X (integralSingularConeTriangle x sigma)
    ((coordinateHomeomorph ℝ (Fin 3)).symm
      (Simplex.vertexContraction (0 : Fin 3) (t, coordinateMap (0 : Fin 3).succAbove p))) = _
  rw [Simplex.vertexContraction_zero_face_zero]
  rfl

private theorem coneFaceHomotopy_face_one (x : X) (sigma : integralSingularSimplex 1 X)
    (t : unitInterval) (p : coordinateSet ℝ (Fin 2)) :
    coneFaceHomotopy x sigma (t, coordinateMap (1 : Fin 3).succAbove p) =
      integralSingularSimplexEquiv 2 X (integralSingularConeTriangle x sigma)
        ((coordinateHomeomorph ℝ (Fin 3)).symm
          (coordinateMap (1 : Fin 3).succAbove
            (Simplex.vertexContraction (0 : Fin 2) (t, p)))) := by
  change integralSingularSimplexEquiv 2 X (integralSingularConeTriangle x sigma)
    ((coordinateHomeomorph ℝ (Fin 3)).symm
      (Simplex.vertexContraction (0 : Fin 3) (t, coordinateMap (1 : Fin 3).succAbove p))) = _
  rw [Simplex.vertexContraction_zero_face_one]

private theorem coneFaceHomotopy_face_two (x : X) (sigma : integralSingularSimplex 1 X)
    (t : unitInterval) (p : coordinateSet ℝ (Fin 2)) :
    coneFaceHomotopy x sigma (t, coordinateMap (2 : Fin 3).succAbove p) =
      integralSingularSimplexEquiv 2 X (integralSingularConeTriangle x sigma)
        ((coordinateHomeomorph ℝ (Fin 3)).symm
          (coordinateMap (2 : Fin 3).succAbove
            (Simplex.vertexContraction (0 : Fin 2) (t, p)))) := by
  change integralSingularSimplexEquiv 2 X (integralSingularConeTriangle x sigma)
    ((coordinateHomeomorph ℝ (Fin 3)).symm
      (Simplex.vertexContraction (0 : Fin 3) (t, coordinateMap (2 : Fin 3).succAbove p))) = _
  rw [Simplex.vertexContraction_zero_face_two]

theorem integralSingularConeSphereMap_homotopic_triangleSphereMap
    (x : X) (sigma : integralSingularSimplex 2 X)
    (g : C(coordinateSet ℝ (Fin 3), X))
    (hg : ∀ p ∈ Simplex.boundary (Fin 3), g p = x)
    (F : ((integralSingularSimplexEquiv 2 X sigma).comp
      ⟨(coordinateHomeomorph ℝ (Fin 3)).symm,
        (coordinateHomeomorph ℝ (Fin 3)).symm.continuous⟩).Homotopy g)
    (hF : ∀ (t : unitInterval) (i : Fin 3) (p : coordinateSet ℝ (Fin 2)),
      F (t, coordinateMap i.succAbove p) =
        integralSingularConeEdgeHomotopy x
          ((TopCat.toSSet.obj (TopCat.of X)).δ i sigma)
          (t, coordinateHomeomorphI p)) :
    (integralSingularConeSphereMap x sigma).Homotopic
      (Simplex.triangleSphereMap g x hg) := by
  let f : Fin 4 → C(coordinateSet ℝ (Fin 3), X) := fun i =>
    (integralSingularSimplexEquiv 2 X (integralSingularConeFaces x sigma i)).comp
      ⟨(coordinateHomeomorph ℝ (Fin 3)).symm,
        (coordinateHomeomorph ℝ (Fin 3)).symm.continuous⟩
  have hf : ∀ (i : Fin 4) (j : Fin 3) (p : coordinateSet ℝ (Fin 2)),
      f i (coordinateMap j.succAbove p) =
        f (i.succAbove j) (coordinateMap (j.predAbove i).succAbove p) := by
    intro i j p
    obtain ⟨p, rfl⟩ := (coordinateEquiv ℝ (Fin 2)).surjective p
    have h := congrArg (fun a => integralSingularSimplexEquiv 1 X a p)
      (integralSingularConeFaces_compatible x sigma i j)
    change (TopCat.of X).toSSetObjEquiv _
      ((TopCat.toSSet.obj (TopCat.of X)).δ j (integralSingularConeFaces x sigma i)) p =
      (TopCat.of X).toSSetObjEquiv _
        ((TopCat.toSSet.obj (TopCat.of X)).δ (j.predAbove i)
          (integralSingularConeFaces x sigma (i.succAbove j))) p at h
    rw [TopCat.toSSetObjEquiv_δ_apply, TopCat.toSSetObjEquiv_δ_apply] at h
    change integralSingularSimplexEquiv 2 X (integralSingularConeFaces x sigma i)
        ((coordinateEquiv ℝ _).symm (coordinateMap j.succAbove (coordinateEquiv ℝ _ p))) =
      integralSingularSimplexEquiv 2 X (integralSingularConeFaces x sigma (i.succAbove j))
        ((coordinateEquiv ℝ _).symm
          (coordinateMap (j.predAbove i).succAbove (coordinateEquiv ℝ _ p)))
    rw [← coordinateEquiv_map, Equiv.symm_apply_apply,
      ← coordinateEquiv_map, Equiv.symm_apply_apply]
    exact h
  let H : ∀ i : Fin 4, (f i).Homotopy (Simplex.triangleSphereFaces g x i) :=
    Fin.cases F (fun i => coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ i sigma))
  have hH : ∀ (i : Fin 4) (j : Fin 3) (t : unitInterval)
      (p : coordinateSet ℝ (Fin 2)), H i (t, coordinateMap j.succAbove p) =
        H (i.succAbove j) (t, coordinateMap (j.predAbove i).succAbove p) := by
    intro i j t p
    fin_cases i <;> fin_cases j
    · change F (t, coordinateMap (0 : Fin 3).succAbove p) =
        coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 sigma)
          (t, coordinateMap (0 : Fin 3).succAbove p)
      rw [coneFaceHomotopy_face_zero]
      exact hF t 0 p
    · change F (t, coordinateMap (1 : Fin 3).succAbove p) =
        coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 sigma)
          (t, coordinateMap (0 : Fin 3).succAbove p)
      rw [coneFaceHomotopy_face_zero]
      exact hF t 1 p
    · change F (t, coordinateMap (2 : Fin 3).succAbove p) =
        coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 sigma)
          (t, coordinateMap (0 : Fin 3).succAbove p)
      rw [coneFaceHomotopy_face_zero]
      exact hF t 2 p
    · change coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 sigma)
        (t, coordinateMap (0 : Fin 3).succAbove p) =
          F (t, coordinateMap (0 : Fin 3).succAbove p)
      rw [coneFaceHomotopy_face_zero]
      exact (hF t 0 p).symm
    · change coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 sigma)
        (t, coordinateMap (1 : Fin 3).succAbove p) =
          coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 sigma)
            (t, coordinateMap (1 : Fin 3).succAbove p)
      rw [coneFaceHomotopy_face_one, coneFaceHomotopy_face_one]
      exact hf 1 1 (Simplex.vertexContraction (0 : Fin 2) (t, p))
    · change coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 sigma)
        (t, coordinateMap (2 : Fin 3).succAbove p) =
          coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 sigma)
            (t, coordinateMap (1 : Fin 3).succAbove p)
      rw [coneFaceHomotopy_face_two, coneFaceHomotopy_face_one]
      exact hf 1 2 (Simplex.vertexContraction (0 : Fin 2) (t, p))
    · change coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 sigma)
        (t, coordinateMap (0 : Fin 3).succAbove p) =
          F (t, coordinateMap (1 : Fin 3).succAbove p)
      rw [coneFaceHomotopy_face_zero]
      exact (hF t 1 p).symm
    · change coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 sigma)
        (t, coordinateMap (1 : Fin 3).succAbove p) =
          coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 sigma)
            (t, coordinateMap (1 : Fin 3).succAbove p)
      rw [coneFaceHomotopy_face_one, coneFaceHomotopy_face_one]
      exact hf 2 1 (Simplex.vertexContraction (0 : Fin 2) (t, p))
    · change coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 sigma)
        (t, coordinateMap (2 : Fin 3).succAbove p) =
          coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 sigma)
            (t, coordinateMap (2 : Fin 3).succAbove p)
      rw [coneFaceHomotopy_face_two, coneFaceHomotopy_face_two]
      exact hf 2 2 (Simplex.vertexContraction (0 : Fin 2) (t, p))
    · change coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 sigma)
        (t, coordinateMap (0 : Fin 3).succAbove p) =
          F (t, coordinateMap (2 : Fin 3).succAbove p)
      rw [coneFaceHomotopy_face_zero]
      exact (hF t 2 p).symm
    · change coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 sigma)
        (t, coordinateMap (1 : Fin 3).succAbove p) =
          coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 0 sigma)
            (t, coordinateMap (2 : Fin 3).succAbove p)
      rw [coneFaceHomotopy_face_one, coneFaceHomotopy_face_two]
      exact hf 3 1 (Simplex.vertexContraction (0 : Fin 2) (t, p))
    · change coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 2 sigma)
        (t, coordinateMap (2 : Fin 3).succAbove p) =
          coneFaceHomotopy x ((TopCat.toSSet.obj (TopCat.of X)).δ 1 sigma)
            (t, coordinateMap (2 : Fin 3).succAbove p)
      rw [coneFaceHomotopy_face_two, coneFaceHomotopy_face_two]
      exact hf 3 2 (Simplex.vertexContraction (0 : Fin 2) (t, p))
  let B := Simplex.boundaryHomotopy hf (Simplex.triangleSphereFaces_compatible g x hg) H hH
  exact ⟨B.comp (ContinuousMap.Homotopy.refl
    ⟨(Simplex.stdSimplexNormedBoundarySphereHomeomorph
      (EuclideanSpace.equiv (Fin 3) ℝ).symm).symm,
      (Simplex.stdSimplexNormedBoundarySphereHomeomorph
        (EuclideanSpace.equiv (Fin 3) ℝ).symm).symm.continuous⟩)⟩

theorem integralSingularConeSphereMap_free_class_eq_triangleSphereMap
    (x : X) (sigma : integralSingularSimplex 2 X)
    (g : C(coordinateSet ℝ (Fin 3), X))
    (hg : ∀ p ∈ Simplex.boundary (Fin 3), g p = x)
    (F : ((integralSingularSimplexEquiv 2 X sigma).comp
      ⟨(coordinateHomeomorph ℝ (Fin 3)).symm,
        (coordinateHomeomorph ℝ (Fin 3)).symm.continuous⟩).Homotopy g)
    (hF : ∀ (t : unitInterval) (i : Fin 3) (p : coordinateSet ℝ (Fin 2)),
      F (t, coordinateMap i.succAbove p) =
        integralSingularConeEdgeHomotopy x
          ((TopCat.toSSet.obj (TopCat.of X)).δ i sigma)
          (t, coordinateHomeomorphI p)) :
    (homotopyGroupFreeSphereEquiv 1 x).symm
      (ZerothHomotopy.mk (integralSingularConeSphereMap x sigma)) =
      (homotopyGroupFreeSphereEquiv 1 x).symm
        (ZerothHomotopy.mk (Simplex.triangleSphereMap g x hg)) := by
  apply congrArg (homotopyGroupFreeSphereEquiv 1 x).symm
  exact Quotient.sound ((homotopic_iff_joined _ _).mp
    (integralSingularConeSphereMap_homotopic_triangleSphereMap x sigma g hg F hF))

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homology/ConeSphereHomotopy.lean ======
