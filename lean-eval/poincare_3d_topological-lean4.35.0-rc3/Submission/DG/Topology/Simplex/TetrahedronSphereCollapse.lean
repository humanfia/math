-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Simplex/TetrahedronConeHomotopy.lean, DifferentialGeometry/Topology/Simplex/TetrahedronGenLoop.lean, DifferentialGeometry/Topology/Simplex/TetrahedronJoinBoundary.lean, DifferentialGeometry/Topology/Simplex/TetrahedronCubeSphere.lean, DifferentialGeometry/Topology/Simplex/InactiveFaceContraction.lean, DifferentialGeometry/Topology/Simplex/SphereCollapse.lean, DifferentialGeometry/Topology/Simplex/TetrahedronSphereCollapse.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Simplex.Coordinates
import Submission.DG.Topology.Simplex.FourSimplexJoin
import Submission.DG.Topology.Simplex.BoundaryRetraction
import Submission.DG.Topology.Simplex.TriangleGenLoop
import Submission.DG.Topology.Simplex.CubeParametrization
import Submission.DG.Topology.Homotopy.CoordinateSwap
import Mathlib.Topology.Homotopy.HomotopyGroup
import Submission.DG.Topology.Simplex.TetrahedronJoinQuotient
import Submission.DG.Topology.Homotopy.CubeSphereLocalHomeomorph
import Submission.DG.Topology.Simplex.VertexContraction
import Submission.DG.Topology.Simplex.HomotopyExtension
import Mathlib.Topology.Homotopy.Equiv
import Submission.DG.Topology.Simplex.Sphere
import Submission.DG.Topology.Simplex.TetrahedronSphere
import Submission.DG.Topology.Homotopy.SpherePrecomposition

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Simplex/TetrahedronConeHomotopy.lean ======
section


noncomputable section

open scoped unitInterval

open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex

private def coneJoinLine {X : Type*} [TopologicalSpace X]
    (f : C(coordinateSet ℝ (Fin 4), X)) :
    C(unitInterval × (unitInterval × unitInterval × unitInterval), X) where
  toFun p :=
    f ⟨(1 - (p.1 : ℝ)) • (tetrahedronCone p.2 : Fin 4 → ℝ) +
      (p.1 : ℝ) • (tetrahedronJoin (p.2.2.1, p.2.1, p.2.2.2) : Fin 4 → ℝ),
      (convex_coordinateSet ℝ _) (tetrahedronCone p.2).property
        (tetrahedronJoin (p.2.2.1, p.2.1, p.2.2.2)).property
        (sub_nonneg.mpr p.1.2.2) p.1.2.1 (by ring)⟩
  continuous_toFun := by fun_prop

private theorem coneJoinLine_boundary {X : Type*} [TopologicalSpace X]
    (f : C(coordinateSet ℝ (Fin 4), X)) {x : X}
    (hf : ∀ y ∈ boundary (Fin 4), f y = x)
    {p : unitInterval × unitInterval × unitInterval × unitInterval}
    (hp : p.2.1 = 0 ∨ p.2.1 = 1 ∨ p.2.2.1 = 0 ∨ p.2.2.1 = 1 ∨
      p.2.2.2 = 0 ∨ p.2.2.2 = 1) :
    coneJoinLine f p = x := by
  apply hf
  rcases hp with h | h | h | h | h | h
  · refine ⟨1, ?_⟩
    change (1 - (p.1 : ℝ)) * ((p.2.1 : ℝ) * (1 - (p.2.2.1 : ℝ))) +
      (p.1 : ℝ) * ((1 - (p.2.2.1 : ℝ)) * (p.2.1 : ℝ)) = 0
    simp [h]
  · refine ⟨0, ?_⟩
    change (1 - (p.1 : ℝ)) * (1 - (p.2.1 : ℝ)) +
      (p.1 : ℝ) * ((1 - (p.2.2.1 : ℝ)) * (1 - (p.2.1 : ℝ))) = 0
    simp [h]
  · refine ⟨2, ?_⟩
    change (1 - (p.1 : ℝ)) * ((p.2.1 : ℝ) * (p.2.2.1 : ℝ) * (1 - (p.2.2.2 : ℝ))) +
      (p.1 : ℝ) * ((p.2.2.1 : ℝ) * (1 - (p.2.2.2 : ℝ))) = 0
    simp [h]
  · refine ⟨1, ?_⟩
    change (1 - (p.1 : ℝ)) * ((p.2.1 : ℝ) * (1 - (p.2.2.1 : ℝ))) +
      (p.1 : ℝ) * ((1 - (p.2.2.1 : ℝ)) * (p.2.1 : ℝ)) = 0
    simp [h]
  · refine ⟨3, ?_⟩
    change (1 - (p.1 : ℝ)) * ((p.2.1 : ℝ) * (p.2.2.1 : ℝ) * (p.2.2.2 : ℝ)) +
      (p.1 : ℝ) * ((p.2.2.1 : ℝ) * (p.2.2.2 : ℝ)) = 0
    simp [h]
  · refine ⟨2, ?_⟩
    change (1 - (p.1 : ℝ)) * ((p.2.1 : ℝ) * (p.2.2.1 : ℝ) * (1 - (p.2.2.2 : ℝ))) +
      (p.1 : ℝ) * ((p.2.2.1 : ℝ) * (1 - (p.2.2.2 : ℝ))) = 0
    simp [h]

def tetrahedronConeHomotopyRel {X : Type*} [TopologicalSpace X]
    (f : C(coordinateSet ℝ (Fin 4), X)) {x : X}
    (hf : ∀ y ∈ boundary (Fin 4), f y = x) :
    (f.comp tetrahedronCone).HomotopyRel
      ((f.comp tetrahedronJoin).comp ⟨fun p => (p.2.1, p.1, p.2.2), by fun_prop⟩)
      {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2.1 = 0 ∨ p.2.1 = 1 ∨ p.2.2 = 0 ∨ p.2.2 = 1} where
  toContinuousMap := coneJoinLine f
  map_zero_left p := by
    change f _ = f (tetrahedronCone p)
    congr 1
    apply Subtype.ext
    funext i
    simp
    rfl
  map_one_left p := by
    change f _ = f (tetrahedronJoin (p.2.1, p.1, p.2.2))
    congr 1
    apply Subtype.ext
    funext i
    simp
    rfl
  prop' t p hp := by
    change coneJoinLine f (t, p) = f (tetrahedronCone p)
    rw [coneJoinLine_boundary f hf (p := (t, p)) hp]
    symm
    have he : coneJoinLine f (0, p) = f (tetrahedronCone p) := by
      change f _ = _
      congr 1
      apply Subtype.ext
      funext i
      simp
      rfl
    rw [← he]
    exact coneJoinLine_boundary f hf (p := (0, p)) hp

end DifferentialGeometry.Simplex
end
end
-- ====== end DifferentialGeometry/Topology/Simplex/TetrahedronConeHomotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/Simplex/TetrahedronGenLoop.lean ======
section


noncomputable section
open ContinuousMap
open scoped unitInterval
open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex
variable {X : Type*} [TopologicalSpace X]

def tetrahedronGenLoop (g : C(coordinateSet ℝ (Fin 4), X)) (x : X)
    (hg : ∀ p ∈ boundary (Fin 4), g p = x) : GenLoop (Fin 3) X x :=
  ⟨⟨fun v => g (Simplex.tetrahedronJoin (v 2, v 1, v 0)), by fun_prop⟩, by
    rintro v ⟨i, hi⟩
    apply hg
    fin_cases i
    · rcases hi with h | h
      · exact ⟨3, by simp [tetrahedronJoin, show v 0 = 0 from h]⟩
      · exact ⟨2, by simp [tetrahedronJoin, show v 0 = 1 from h]⟩
    · rcases hi with h | h
      · exact ⟨1, by simp [tetrahedronJoin, show v 1 = 0 from h]⟩
      · exact ⟨0, by simp [tetrahedronJoin, show v 1 = 1 from h]⟩
    · rcases hi with h | h
      · exact ⟨2, by simp [tetrahedronJoin, show v 2 = 0 from h]⟩
      · exact ⟨0, by simp [tetrahedronJoin, show v 2 = 1 from h]⟩⟩

@[simp] theorem tetrahedronGenLoop_apply (g : C(coordinateSet ℝ (Fin 4), X)) (x : X)
    (hg : ∀ p ∈ boundary (Fin 4), g p = x) (v : Fin 3 → unitInterval) :
    tetrahedronGenLoop g x hg v = g (Simplex.tetrahedronJoin (v 2, v 1, v 0)) := rfl


def tetrahedronConeGenLoop (g : C(coordinateSet ℝ (Fin 4), X)) (x : X)
    (hg : ∀ p ∈ boundary (Fin 4), g p = x) : GenLoop (Fin 3) X x :=
  ⟨⟨fun v => g (tetrahedronCone (v 2, v 1, v 0)), by fun_prop⟩, by
    rintro v ⟨i, hi⟩
    apply hg
    fin_cases i
    · rcases hi with h | h
      · exact ⟨3, by simp [tetrahedronCone, show v 0 = 0 from h]⟩
      · exact ⟨2, by simp [tetrahedronCone, show v 0 = 1 from h]⟩
    · rcases hi with h | h
      · exact ⟨2, by simp [tetrahedronCone, show v 1 = 0 from h]⟩
      · exact ⟨1, by simp [tetrahedronCone, show v 1 = 1 from h]⟩
    · rcases hi with h | h
      · exact ⟨1, by simp [tetrahedronCone, show v 2 = 0 from h]⟩
      · exact ⟨0, by simp [tetrahedronCone, show v 2 = 1 from h]⟩⟩

def tetrahedronConeGenLoopHomotopyRel (g : C(coordinateSet ℝ (Fin 4), X)) (x : X)
    (hg : ∀ p ∈ boundary (Fin 4), g p = x) :
    (tetrahedronConeGenLoop g x hg).val.HomotopyRel
      (GenLoop.congr x (Equiv.swap (1 : Fin 3) 2) (tetrahedronGenLoop g x hg)).val
      (Cube.boundary (Fin 3)) where
  toContinuousMap := (tetrahedronConeHomotopyRel g hg).toContinuousMap.comp
    ⟨fun z => (z.1,z.2 2,z.2 1,z.2 0), by fun_prop⟩
  map_zero_left v := by
    change tetrahedronConeHomotopyRel g hg (0,v 2,v 1,v 0) = _
    rw [ContinuousMap.HomotopyWith.apply_zero]
    rfl
  map_one_left v := by
    change tetrahedronConeHomotopyRel g hg (1,v 2,v 1,v 0) = _
    rw [ContinuousMap.HomotopyWith.apply_one]
    change g (tetrahedronJoin (v 1,v 2,v 0)) =
      g (tetrahedronJoin (v (Equiv.swap (1 : Fin 3) 2 2),
        v (Equiv.swap (1 : Fin 3) 2 1), v (Equiv.swap (1 : Fin 3) 2 0)))
    simp [Equiv.swap_apply_def]
  prop' t v hv := by
    have hb : (v 2,v 1,v 0) ∈ {p : unitInterval × unitInterval × unitInterval |
        p.1 = 0 ∨ p.1 = 1 ∨ p.2.1 = 0 ∨ p.2.1 = 1 ∨ p.2.2 = 0 ∨ p.2.2 = 1} := by
      obtain ⟨i,hi⟩ := hv
      fin_cases i
      · exact Or.inr (Or.inr (Or.inr (Or.inr hi)))
      · rcases hi with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · rcases hi with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    exact (tetrahedronConeHomotopyRel g hg).eq_fst t hb

theorem tetrahedronConeGenLoop_class_eq_inv (g : C(coordinateSet ℝ (Fin 4), X)) (x : X)
    (hg : ∀ p ∈ boundary (Fin 4), g p = x) :
    (⟦tetrahedronConeGenLoop g x hg⟧ : HomotopyGroup (Fin 3) X x) =
      ((·⁻¹) : HomotopyGroup (Fin 3) X x → HomotopyGroup (Fin 3) X x)
        ⟦tetrahedronGenLoop g x hg⟧ := by
  have h : (⟦tetrahedronConeGenLoop g x hg⟧ : HomotopyGroup (Fin 3) X x) =
      (⟦GenLoop.congr x (Equiv.swap (1 : Fin 3) 2) (tetrahedronGenLoop g x hg)⟧ :
        HomotopyGroup (Fin 3) X x) :=
    Quotient.sound ⟨tetrahedronConeGenLoopHomotopyRel g x hg⟩
  exact h.trans
    (Topology.homotopyGroup_swap_eq_inv_of_ne 1 2 (by decide) (tetrahedronGenLoop g x hg))

end DifferentialGeometry.Simplex
end
end
-- ====== end DifferentialGeometry/Topology/Simplex/TetrahedronGenLoop.lean ======

-- ====== begin DifferentialGeometry/Topology/Simplex/TetrahedronJoinBoundary.lean ======
section


namespace DifferentialGeometry.Simplex

open scoped unitInterval

theorem tetrahedronJoin_mem_boundary_iff (v : Fin 3 → unitInterval) :
    tetrahedronJoin (v 2, v 1, v 0) ∈ boundary (Fin 4) ↔ v ∈ Cube.boundary (Fin 3) := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · change (1 - (v 2 : ℝ)) * (1 - (v 1 : ℝ)) = 0 at hi
      rcases mul_eq_zero.mp hi with h | h
      · exact ⟨2, Or.inr (Subtype.ext (by dsimp; linarith))⟩
      · exact ⟨1, Or.inr (Subtype.ext (by dsimp; linarith))⟩
    · change (1 - (v 2 : ℝ)) * (v 1 : ℝ) = 0 at hi
      rcases mul_eq_zero.mp hi with h | h
      · exact ⟨2, Or.inr (Subtype.ext (by dsimp; linarith))⟩
      · exact ⟨1, Or.inl (Subtype.ext h)⟩
    · change (v 2 : ℝ) * (1 - (v 0 : ℝ)) = 0 at hi
      rcases mul_eq_zero.mp hi with h | h
      · exact ⟨2, Or.inl (Subtype.ext h)⟩
      · exact ⟨0, Or.inr (Subtype.ext (by dsimp; linarith))⟩
    · change (v 2 : ℝ) * (v 0 : ℝ) = 0 at hi
      rcases mul_eq_zero.mp hi with h | h
      · exact ⟨2, Or.inl (Subtype.ext h)⟩
      · exact ⟨0, Or.inl (Subtype.ext h)⟩
  · rintro ⟨i, hi⟩
    fin_cases i
    · rcases hi with h | h
      · exact ⟨3, by simp [tetrahedronJoin, show v 0 = 0 from h]⟩
      · exact ⟨2, by simp [tetrahedronJoin, show v 0 = 1 from h]⟩
    · rcases hi with h | h
      · exact ⟨1, by simp [tetrahedronJoin, show v 1 = 0 from h]⟩
      · exact ⟨0, by simp [tetrahedronJoin, show v 1 = 1 from h]⟩
    · rcases hi with h | h
      · exact ⟨2, by simp [tetrahedronJoin, show v 2 = 0 from h]⟩
      · exact ⟨0, by simp [tetrahedronJoin, show v 2 = 1 from h]⟩

end DifferentialGeometry.Simplex
end
-- ====== end DifferentialGeometry/Topology/Simplex/TetrahedronJoinBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/Simplex/TetrahedronCubeSphere.lean ======
section


noncomputable section

open scoped unitInterval

open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex

private def cubeSphereProjectionTriple :
    C(I × I × I, Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  toFun p := Topology.cubeSphereProjection 2 ![p.2.2, p.2.1, p.1]
  continuous_toFun := by
    apply Continuous.comp (Topology.cubeSphereProjection 2).continuous
    apply continuous_pi
    intro i
    fin_cases i <;> fun_prop

private theorem cubeSphereProjectionTriple_zero (t u v : I) :
    cubeSphereProjectionTriple (0, t, u) = cubeSphereProjectionTriple (0, t, v) := by
  change Topology.cubeSphereProjection 2 ![u, t, 0] =
    Topology.cubeSphereProjection 2 ![v, t, 0]
  rw [Topology.cubeSphereProjection_boundary 2 _ ⟨2, Or.inl rfl⟩,
    Topology.cubeSphereProjection_boundary 2 _ ⟨2, Or.inl rfl⟩]

private theorem cubeSphereProjectionTriple_one (t u v : I) :
    cubeSphereProjectionTriple (1, t, u) = cubeSphereProjectionTriple (1, v, u) := by
  change Topology.cubeSphereProjection 2 ![u, t, 1] =
    Topology.cubeSphereProjection 2 ![u, v, 1]
  rw [Topology.cubeSphereProjection_boundary 2 _ ⟨2, Or.inr rfl⟩,
    Topology.cubeSphereProjection_boundary 2 _ ⟨2, Or.inr rfl⟩]

def tetrahedronCubeSphereMap :
    C(coordinateSet ℝ (Fin 4), Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  tetrahedronJoinDesc cubeSphereProjectionTriple
    cubeSphereProjectionTriple_zero cubeSphereProjectionTriple_one

@[simp] theorem tetrahedronCubeSphereMap_tetrahedronJoin (v : Fin 3 → I) :
    tetrahedronCubeSphereMap (tetrahedronJoin (v 2, v 1, v 0)) =
      Topology.cubeSphereProjection 2 v := by
  rw [tetrahedronCubeSphereMap, tetrahedronJoinDesc_apply]
  change Topology.cubeSphereProjection 2 ![v 0, v 1, v 2] = _
  congr 1
  funext i
  fin_cases i <;> rfl

theorem tetrahedronCubeSphereMap_boundary (p : coordinateSet ℝ (Fin 4))
    (hp : p ∈ boundary (Fin 4)) : tetrahedronCubeSphereMap p = Topology.cubeSphereBasepoint 2 := by
  obtain ⟨⟨s, t, u⟩, rfl⟩ := tetrahedronJoin_surjective p
  rw [show tetrahedronJoin (s, t, u) = tetrahedronJoin (![u, t, s] 2, ![u, t, s] 1, ![u, t, s] 0) from rfl,
    tetrahedronCubeSphereMap_tetrahedronJoin]
  exact Topology.cubeSphereProjection_boundary 2 _ ((tetrahedronJoin_mem_boundary_iff _).mp hp)

theorem tetrahedronCubeSphereMap_surjective : Function.Surjective tetrahedronCubeSphereMap := by
  intro z
  obtain ⟨v, rfl⟩ := Topology.cubeSphereProjection_surjective 2 z
  exact ⟨tetrahedronJoin (v 2, v 1, v 0), tetrahedronCubeSphereMap_tetrahedronJoin v⟩

theorem tetrahedronCubeSphereMap_isQuotientMap :
    _root_.Topology.IsQuotientMap tetrahedronCubeSphereMap :=
  .of_surjective_continuous tetrahedronCubeSphereMap_surjective tetrahedronCubeSphereMap.continuous

theorem tetrahedronCubeSphereMap_fiber (p q : coordinateSet ℝ (Fin 4))
    (h : tetrahedronCubeSphereMap p = tetrahedronCubeSphereMap q) :
    p = q ∨ p ∈ boundary (Fin 4) ∧ q ∈ boundary (Fin 4) := by
  obtain ⟨⟨s, t, u⟩, rfl⟩ := tetrahedronJoin_surjective p
  obtain ⟨⟨r, v, w⟩, rfl⟩ := tetrahedronJoin_surjective q
  let a : Fin 3 → I := ![u, t, s]
  let b : Fin 3 → I := ![w, v, r]
  have hab : Topology.cubeSphereProjection 2 a = Topology.cubeSphereProjection 2 b := by
    rw [← tetrahedronCubeSphereMap_tetrahedronJoin,
      ← tetrahedronCubeSphereMap_tetrahedronJoin]
    exact h
  by_cases ha : a ∈ Cube.boundary (Fin 3)
  · by_cases hb : b ∈ Cube.boundary (Fin 3)
    · right
      exact ⟨(tetrahedronJoin_mem_boundary_iff a).mpr ha,
        (tetrahedronJoin_mem_boundary_iff b).mpr hb⟩
    · have hbi : b ∈ Topology.cubeInterior (Fin 3) := by
        simpa only [Topology.cubeInterior_eq_compl_boundary, Set.mem_compl_iff] using hb
      have heq : a = b := Topology.cubeSphereProjection_eq_of_mem 2 hbi hab
      exact (hb (heq ▸ ha)).elim
  · have hai : a ∈ Topology.cubeInterior (Fin 3) := by
      simpa only [Topology.cubeInterior_eq_compl_boundary, Set.mem_compl_iff] using ha
    have heq : b = a := Topology.cubeSphereProjection_eq_of_mem 2 hai hab.symm
    left
    exact congrArg (fun c : Fin 3 → I => tetrahedronJoin (c 2, c 1, c 0)) heq.symm

variable {X : Type*} [TopologicalSpace X]

theorem genLoopSphereHomeomorph_tetrahedronGenLoop_comp (g : C(coordinateSet ℝ (Fin 4), X))
    (x : X) (hg : ∀ p ∈ boundary (Fin 4), g p = x) :
    (Topology.genLoopSphereHomeomorph 2 x (tetrahedronGenLoop g x hg)).val.comp
      tetrahedronCubeSphereMap = g := by
  ext p
  obtain ⟨⟨s, t, u⟩, rfl⟩ := tetrahedronJoin_surjective p
  rw [ContinuousMap.comp_apply,
    show tetrahedronJoin (s, t, u) = tetrahedronJoin (![u, t, s] 2, ![u, t, s] 1, ![u, t, s] 0) from rfl,
    tetrahedronCubeSphereMap_tetrahedronJoin, Topology.genLoopSphereHomeomorph_projection]
  rfl

end DifferentialGeometry.Simplex
end
end
-- ====== end DifferentialGeometry/Topology/Simplex/TetrahedronCubeSphere.lean ======

-- ====== begin DifferentialGeometry/Topology/Simplex/InactiveFaceContraction.lean ======
section


noncomputable section

open ContinuousMap

open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex

variable {n : ℕ}

private def inactiveDisk : Set (boundary (Fin (n + 3))) :=
  {p | ∃ j : Fin (n + 3), j ≠ 0 ∧ p.val.val j = 0}

private theorem vertexContraction_mem_inactiveDisk (t : unitInterval) (q : inactiveDisk (n := n)) :
    ∃ j : Fin (n + 3), j ≠ 0 ∧ (vertexContraction (0 : Fin (n + 3)) (t, q.1.1)).val j = 0 := by
  obtain ⟨j, hj, hz⟩ := q.2
  refine ⟨j, hj, ?_⟩
  rw [vertexContraction_apply]
  simp [hz, Ne.symm hj]

private def inactiveDiskContraction :
    C(unitInterval × inactiveDisk (n := n), inactiveDisk (n := n)) where
  toFun z :=
    ⟨⟨vertexContraction (0 : Fin (n + 3)) (z.1, z.2.1.1), by
      obtain ⟨j, hj, hz⟩ := vertexContraction_mem_inactiveDisk (n := n) z.1 z.2
      exact ⟨j, hz⟩⟩, vertexContraction_mem_inactiveDisk (n := n) z.1 z.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (vertexContraction (I := Fin (n + 3)) (0 : Fin (n + 3))).continuous.comp
      (continuous_fst.prodMk
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))

private def oppositeFaceBoundaryToInactive :
    C(boundary (Fin (n + 2)), inactiveDisk (n := n)) where
  toFun q :=
    ⟨⟨coordinateMap (0 : Fin (n + 3)).succAbove q.1,
      ⟨0, map_succAbove_apply_pivot (0 : Fin (n + 3)) q.1⟩⟩, by
      obtain ⟨j, hz⟩ := q.2
      refine ⟨(0 : Fin (n + 3)).succAbove j, Fin.succAbove_ne _ _, ?_⟩
      rw [map_succAbove_apply_image]
      exact hz⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (continuous_coordinateMap (0 : Fin (n + 3)).succAbove).comp continuous_subtype_val

private def inactiveDiskBoundaryInclusion :
    C(inactiveDisk (n := n), boundary (Fin (n + 3))) :=
  ⟨Subtype.val, continuous_subtype_val⟩

private def oppositeFaceBoundaryContraction :
    C(unitInterval × boundary (Fin (n + 2)), boundary (Fin (n + 3))) :=
  (inactiveDiskBoundaryInclusion (n := n)).comp
    ((inactiveDiskContraction (n := n)).comp
      (ContinuousMap.prodMap (ContinuousMap.id unitInterval) (oppositeFaceBoundaryToInactive (n := n))))

private theorem oppositeFaceBoundaryContraction_zero (q : boundary (Fin (n + 2))) :
    oppositeFaceBoundaryContraction (n := n) (0, q) =
      ⟨coordinateMap (0 : Fin (n + 3)).succAbove q.1,
        ⟨0, map_succAbove_apply_pivot (0 : Fin (n + 3)) q.1⟩⟩ := by
  apply Subtype.ext
  exact vertexContraction_zero (0 : Fin (n + 3)) _

private def boundaryFaceInclusion (i : Fin (n + 3)) :
    C(coordinateSet ℝ (Fin (n + 2)), boundary (Fin (n + 3))) where
  toFun p := ⟨coordinateMap i.succAbove p, ⟨i, map_succAbove_apply_pivot i p⟩⟩
  continuous_toFun := (continuous_coordinateMap i.succAbove).subtype_mk _

private def inactiveFaceInclusion (i : Fin (n + 3)) (hi : i ≠ 0) :
    C(coordinateSet ℝ (Fin (n + 2)), inactiveDisk (n := n)) where
  toFun p := ⟨boundaryFaceInclusion (n := n) i p, ⟨i, hi, map_succAbove_apply_pivot i p⟩⟩
  continuous_toFun := (boundaryFaceInclusion (n := n) i).continuous.subtype_mk _

private def inactiveFaceContraction (i : Fin (n + 3)) (hi : i ≠ 0) :
    C(unitInterval × coordinateSet ℝ (Fin (n + 2)), boundary (Fin (n + 3))) :=
  (inactiveDiskBoundaryInclusion (n := n)).comp
    ((inactiveDiskContraction (n := n)).comp
      (ContinuousMap.prodMap (ContinuousMap.id unitInterval) (inactiveFaceInclusion (n := n) i hi)))

private theorem exists_boundaryHomotopy_contraction_inactiveDisk :
    ∃ K : C(unitInterval × boundary (Fin (n + 3)), boundary (Fin (n + 3))),
      (∀ p, K (0, p) = p) ∧
      (∀ (t : unitInterval) (p : boundary (Fin (n + 3))), p ∈ inactiveDisk (n := n) →
        (K (t, p)).val = vertexContraction (0 : Fin (n + 3)) (t, p.val)) := by
  classical
  obtain ⟨F, hF, hside⟩ := exists_continuous_homotopy_extension (n + 1)
    (boundaryFaceInclusion (n := n) 0) (oppositeFaceBoundaryContraction (n := n))
      (oppositeFaceBoundaryContraction_zero (n := n))
  let L (i : Fin (n + 3)) : C(unitInterval × coordinateSet ℝ (Fin (n + 2)), boundary (Fin (n + 3))) :=
    if hi : i = 0 then F else inactiveFaceContraction (n := n) i hi
  have hL (i : Fin (n + 3)) (j : Fin (n + 2)) (t : unitInterval)
      (p : coordinateSet ℝ (Fin (n + 1))) :
      (L i (t, coordinateMap j.succAbove p)).val =
        vertexContraction (0 : Fin (n + 3))
          (t, coordinateMap i.succAbove (coordinateMap j.succAbove p)) := by
    by_cases hi : i = 0
    · subst i
      simp only [L, dite_eq_left rfl]
      exact congrArg Subtype.val (hside t
        ⟨coordinateMap j.succAbove p, ⟨j, map_succAbove_apply_pivot j p⟩⟩)
    · simp only [L, dite_eq_right hi]
      rfl
  have hfaces (i : Fin (n + 3)) (j : Fin (n + 2)) (t : unitInterval)
      (p : coordinateSet ℝ (Fin (n + 1))) :
      L i (t, coordinateMap j.succAbove p) =
        L (i.succAbove j) (t, coordinateMap (j.predAbove i).succAbove p) := by
    apply Subtype.ext
    rw [hL, hL]
    congr 2
    rw [coordinateMap_comp_apply, coordinateMap_comp_apply]
    congr 1
    funext k
    exact (Fin.succAbove_succAbove_succAbove_predAbove i j k).symm
  let G (i : Fin (n + 3)) : C(coordinateSet ℝ (Fin (n + 2)), C(unitInterval, boundary (Fin (n + 3)))) :=
    ((L i).comp ContinuousMap.prodSwap).curry
  have hG (i : Fin (n + 3)) (j : Fin (n + 2)) (p : coordinateSet ℝ (Fin (n + 1))) :
      G i (coordinateMap j.succAbove p) =
        G (i.succAbove j) (coordinateMap (j.predAbove i).succAbove p) := by
    apply ContinuousMap.ext
    intro t
    exact hfaces i j t p
  let K : C(unitInterval × boundary (Fin (n + 3)), boundary (Fin (n + 3))) :=
    (boundaryDesc G hG).uncurry.comp ContinuousMap.prodSwap
  have hK (i : Fin (n + 3)) (t : unitInterval) (p : coordinateSet ℝ (Fin (n + 2))) :
      K (t, boundaryFaceInclusion (n := n) i p) = L i (t, p) := by
    change boundaryDesc G hG ⟨coordinateMap i.succAbove p,
      ⟨i, map_succAbove_apply_pivot i p⟩⟩ t = L i (t, p)
    rw [boundaryDesc_face]
    rfl
  refine ⟨K, ?_, ?_⟩
  · intro p
    obtain ⟨i, hi⟩ := p.property
    let q := faceDelete i ⟨p.val, hi⟩
    have hq : boundaryFaceInclusion (n := n) i q = p := by
      apply Subtype.ext
      change coordinateMap i.succAbove q = p.val
      exact congrArg (fun r : face i => r.val) (faceInsert_faceDelete i ⟨p.val, hi⟩)
    rw [← hq, hK]
    by_cases hi0 : i = 0
    · subst i
      exact hF q
    · simp only [L, dite_eq_right hi0]
      apply Subtype.ext
      exact vertexContraction_zero (0 : Fin (n + 3)) _
  · intro t p hp
    obtain ⟨i, hi0, hi⟩ := hp
    let q := faceDelete i ⟨p.val, hi⟩
    have hq : boundaryFaceInclusion (n := n) i q = p := by
      apply Subtype.ext
      change coordinateMap i.succAbove q = p.val
      exact congrArg (fun r : face i => r.val) (faceInsert_faceDelete i ⟨p.val, hi⟩)
    rw [← hq, hK]
    simp only [L, dite_eq_right hi0]
    rfl

theorem exists_boundary_homotopy_contracting_faces_through_zero (n : ℕ) :
    ∃ K : C(unitInterval × boundary (Fin (n + 3)), boundary (Fin (n + 3))),
      (∀ p, K (0, p) = p) ∧
      (∀ (t : unitInterval) (p : boundary (Fin (n + 3))),
        (∃ j : Fin (n + 3), j ≠ 0 ∧ p.val.val j = 0) →
        (K (t, p)).val = vertexContraction (0 : Fin (n + 3)) (t, p.val)) :=
  exists_boundaryHomotopy_contraction_inactiveDisk (n := n)

theorem exists_boundary_homotopy_collapsing_faces_through_zero (n : ℕ) :
    ∃ K : C(unitInterval × boundary (Fin (n + 3)), boundary (Fin (n + 3))),
      (∀ p, K (0, p) = p) ∧
      (∀ p, (∃ j : Fin (n + 3), j ≠ 0 ∧ p.val.val j = 0) →
        (K (1, p)).val = coordinateSingle (S := ℝ) (0 : Fin (n + 3))) ∧
      ∀ (t : unitInterval) p,
        (∃ j : Fin (n + 3), j ≠ 0 ∧ p.val.val j = 0) →
          ∃ j : Fin (n + 3), j ≠ 0 ∧ (K (t, p)).val.val j = 0 := by
  obtain ⟨K, hK0, hKA⟩ := exists_boundary_homotopy_contracting_faces_through_zero n
  refine ⟨K, hK0, ?_, ?_⟩
  · intro p hp
    exact (hKA 1 p hp).trans (vertexContraction_one (0 : Fin (n + 3)) p.val)
  · intro t p hp
    obtain ⟨j, hj, hz⟩ := hp
    refine ⟨j, hj, ?_⟩
    rw [hKA t p ⟨j, hj, hz⟩, vertexContraction_apply]
    simp [hz, Ne.symm hj]

end DifferentialGeometry.Simplex
end
end
-- ====== end DifferentialGeometry/Topology/Simplex/InactiveFaceContraction.lean ======

-- ====== begin DifferentialGeometry/Topology/Simplex/SphereCollapse.lean ======
section


noncomputable section

open ContinuousMap

open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex

variable {n : ℕ} {S : Type*} [TopologicalSpace S]

private abbrev B (n : ℕ) := boundary (Fin (n + 3))

private def vertexZero (n : ℕ) : B n :=
  ⟨coordinateSingle (S := ℝ) 0, ⟨1, by simp⟩⟩

private def inactive (n : ℕ) : Set (B n) :=
  {p | ∃ j : Fin (n + 3), j ≠ 0 ∧ p.val.val j = 0}

private def faceB (i : Fin (n + 3)) : C(coordinateSet ℝ (Fin (n + 2)), B n) where
  toFun p := ⟨coordinateMap i.succAbove p, ⟨i, map_succAbove_apply_pivot i p⟩⟩
  continuous_toFun := (continuous_coordinateMap i.succAbove).subtype_mk _

private theorem face_zero_boundary (p : coordinateSet ℝ (Fin (n + 2)))
    (hp : p ∈ boundary (Fin (n + 2))) : faceB 0 p ∈ inactive n := by
  obtain ⟨j, hj⟩ := hp
  exact ⟨(0 : Fin (n + 3)).succAbove j, Fin.succAbove_ne _ _, by
    simpa only [faceB, ContinuousMap.coe_mk, map_succAbove_apply_image] using hj⟩

private theorem face_inactive (i : Fin (n + 3)) (hi : i ≠ 0)
    (p : coordinateSet ℝ (Fin (n + 2))) : faceB i p ∈ inactive n :=
  ⟨i, hi, map_succAbove_apply_pivot i p⟩

private def collapseBoundary (q : C(coordinateSet ℝ (Fin (n + 2)), S)) (b : S)
    (hb : ∀ p ∈ boundary (Fin (n + 2)), q p = b) : C(B n, S) :=
  boundaryDesc (simplexSphereFaces q b) (simplexSphereFaces_compatible q b hb)

private theorem collapseBoundary_face (q : C(coordinateSet ℝ (Fin (n + 2)), S)) (b : S)
    (hb : ∀ p ∈ boundary (Fin (n + 2)), q p = b)
    (i : Fin (n + 3)) (p : coordinateSet ℝ (Fin (n + 2))) :
    collapseBoundary q b hb (faceB i p) = simplexSphereFaces q b i p :=
  boundaryDesc_face _ _ i p

private theorem collapseBoundary_inactive (q : C(coordinateSet ℝ (Fin (n + 2)), S)) (b : S)
    (hb : ∀ p ∈ boundary (Fin (n + 2)), q p = b)
    (p : B n) (hp : p ∈ inactive n) : collapseBoundary q b hb p = b := by
  obtain ⟨i, hi, hpi⟩ := hp
  let z := faceDelete i ⟨p.val, hpi⟩
  have he : p = faceB i z :=
    Subtype.ext (congrArg Subtype.val (faceInsert_faceDelete i ⟨p.val, hpi⟩)).symm
  rw [he, collapseBoundary_face]
  induction i using Fin.cases with
  | zero => exact (hi rfl).elim
  | succ i => rfl

private theorem collapseBoundary_zero (q : C(coordinateSet ℝ (Fin (n + 2)), S)) (b : S)
    (hb : ∀ p ∈ boundary (Fin (n + 2)), q p = b)
    (p : coordinateSet ℝ (Fin (n + 2))) : collapseBoundary q b hb (faceB 0 p) = q p :=
  collapseBoundary_face q b hb 0 p

private theorem exists_collapseBoundary_homotopyEquiv
    (q : C(coordinateSet ℝ (Fin (n + 2)), S)) (b : S)
    (hb : ∀ p ∈ boundary (Fin (n + 2)), q p = b)
    (hquot : _root_.Topology.IsQuotientMap q)
    (hfiber : ∀ p r, q p = q r → p = r ∨ p ∈ boundary (Fin (n + 2)) ∧ r ∈ boundary (Fin (n + 2)))
    (K : C(unitInterval × B n, B n))
    (hzero : ∀ p, K (0, p) = p)
    (hone : ∀ p ∈ inactive n, K (1, p) = vertexZero n)
    (hpres : ∀ t p, p ∈ inactive n → K (t, p) ∈ inactive n) :
    ∃ e : HomotopyEquiv (B n) S, e.toFun = collapseBoundary q b hb := by
  let g : C(coordinateSet ℝ (Fin (n + 2)), B n) :=
    K.comp ⟨fun p => (1, faceB 0 p), continuous_const.prodMk (faceB 0).continuous⟩
  have hg : ∀ p ∈ boundary (Fin (n + 2)), g p = vertexZero n :=
    fun p hp => hone (faceB 0 p) (face_zero_boundary p hp)
  have hgf : Function.FactorsThrough g q := by
    intro p r h
    obtain rfl | ⟨hp, hr⟩ := hfiber p r h
    · rfl
    · rw [hg p hp, hg r hr]
  let R := hquot.lift g hgf
  have hRg : R.comp q = g := hquot.lift_comp g hgf
  have hRb : R b = vertexZero n := by
    let v : coordinateSet ℝ (Fin (n + 2)) := coordinateSingle 0
    have hv : v ∈ boundary (Fin (n + 2)) := ⟨1, by simp [v]⟩
    rw [← hb v hv]
    exact (ContinuousMap.congr_fun hRg v).trans (hg v hv)
  have hRK (p : B n) : R (collapseBoundary q b hb p) = K (1, p) := by
    obtain ⟨i, hi⟩ := p.property
    let z := faceDelete i ⟨p.val, hi⟩
    have he : p = faceB i z :=
      Subtype.ext (congrArg Subtype.val (faceInsert_faceDelete i ⟨p.val, hi⟩)).symm
    rw [he]
    by_cases hi0 : i = 0
    · subst i
      rw [collapseBoundary_zero]
      exact ContinuousMap.congr_fun hRg z
    · rw [collapseBoundary_inactive _ _ _ _ (face_inactive i hi0 z), hRb]
      exact (hone _ (face_inactive i hi0 z)).symm
  have hleft : (R.comp (collapseBoundary q b hb)).Homotopic (ContinuousMap.id (B n)) := by
    refine ⟨(show (ContinuousMap.id (B n)).Homotopy (R.comp (collapseBoundary q b hb)) from ?_).symm⟩
    exact ⟨K, hzero, fun p => (hRK p).symm⟩
  let F : C(unitInterval × coordinateSet ℝ (Fin (n + 2)), S) :=
    (collapseBoundary q b hb).comp (K.comp
      (ContinuousMap.prodMap (ContinuousMap.id _) (faceB 0)))
  have hF : ∀ t p, p ∈ boundary (Fin (n + 2)) → F (t, p) = b := by
    intro t p hp
    exact collapseBoundary_inactive q b hb _ (hpres t _ (face_zero_boundary p hp))
  let L : C(coordinateSet ℝ (Fin (n + 2)), C(unitInterval, S)) :=
    (F.comp ContinuousMap.prodSwap).curry
  have hLq : Function.FactorsThrough L q := by
    intro p r h
    ext t
    obtain rfl | ⟨hp, hr⟩ := hfiber p r h
    · rfl
    · change F (t, p) = F (t, r)
      rw [hF t p hp, hF t r hr]
  let J : C(unitInterval × S, S) :=
    (hquot.lift L hLq).uncurry.comp ContinuousMap.prodSwap
  have hJ (t : unitInterval) (p : coordinateSet ℝ (Fin (n + 2))) :
      J (t, q p) = F (t, p) := by
    exact ContinuousMap.congr_fun (ContinuousMap.congr_fun (hquot.lift_comp L hLq) p) t
  have hright : ((collapseBoundary q b hb).comp R).Homotopic (ContinuousMap.id S) := by
    refine ⟨(show (ContinuousMap.id S).Homotopy ((collapseBoundary q b hb).comp R) from ?_).symm⟩
    refine ⟨J, ?_, ?_⟩
    · intro z
      obtain ⟨p, rfl⟩ := hquot.surjective z
      change J (0, q p) = q p
      rw [hJ]
      change collapseBoundary q b hb (K (0, faceB 0 p)) = q p
      rw [hzero, collapseBoundary_zero]
    · intro z
      obtain ⟨p, rfl⟩ := hquot.surjective z
      change J (1, q p) = collapseBoundary q b hb (R (q p))
      rw [hJ]
      change collapseBoundary q b hb (K (1, faceB 0 p)) = collapseBoundary q b hb (R (q p))
      rw [← hRK, collapseBoundary_zero]
  exact ⟨⟨collapseBoundary q b hb, R, hleft, hright⟩, rfl⟩

theorem simplexSphereMap_homotopyEquiv_of_isQuotientMap
    (q : C(coordinateSet ℝ (Fin (n + 2)), S)) (b : S)
    (hb : ∀ p ∈ boundary (Fin (n + 2)), q p = b)
    (hquot : _root_.Topology.IsQuotientMap q)
    (hfiber : ∀ p r, q p = q r →
      p = r ∨ p ∈ boundary (Fin (n + 2)) ∧ r ∈ boundary (Fin (n + 2))) :
    ∃ e : HomotopyEquiv (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) S,
      e.toFun = simplexSphereMap q b hb := by
  obtain ⟨K, hK0, hK1, hKpres⟩ := exists_boundary_homotopy_collapsing_faces_through_zero n
  have hKone : ∀ p ∈ inactive n, K (1, p) = vertexZero n := by
    intro p hp
    exact Subtype.ext (hK1 p hp)
  obtain ⟨e, he⟩ := exists_collapseBoundary_homotopyEquiv q b hb hquot hfiber K hK0 hKone hKpres
  let h := stdSimplexNormedBoundarySphereHomeomorph
    (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm
  refine ⟨h.symm.toHomotopyEquiv.trans e, ?_⟩
  change e.toFun.comp (⟨h.symm, h.symm.continuous⟩ : C(_, B n)) = simplexSphereMap q b hb
  rw [he]
  rfl

end DifferentialGeometry.Simplex
end
end
-- ====== end DifferentialGeometry/Topology/Simplex/SphereCollapse.lean ======

-- ====== begin DifferentialGeometry/Topology/Simplex/TetrahedronSphereCollapse.lean ======
section


noncomputable section

open ContinuousMap
open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def tetrahedronSphereCollapse :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  tetrahedronSphereMap tetrahedronCubeSphereMap (Topology.cubeSphereBasepoint 2)
    tetrahedronCubeSphereMap_boundary

theorem tetrahedronSphereMap_eq_comp_tetrahedronSphereCollapse
    (g : C(coordinateSet ℝ (Fin 4), X)) (x : X)
    (hg : ∀ p ∈ boundary (Fin 4), g p = x) :
    tetrahedronSphereMap g x hg =
      (Topology.genLoopSphereHomeomorph 2 x (tetrahedronGenLoop g x hg)).val.comp
        tetrahedronSphereCollapse := by
  let f := (Topology.genLoopSphereHomeomorph 2 x (tetrahedronGenLoop g x hg)).val
  have hfg : f.comp tetrahedronCubeSphereMap = g :=
    genLoopSphereHomeomorph_tetrahedronGenLoop_comp g x hg
  have hfx : f (Topology.cubeSphereBasepoint 2) = x :=
    (Topology.genLoopSphereHomeomorph 2 x (tetrahedronGenLoop g x hg)).property
  have h := simplexSphereMap_natural tetrahedronCubeSphereMap (Topology.cubeSphereBasepoint 2)
    tetrahedronCubeSphereMap_boundary f
  simpa only [hfg, hfx, tetrahedronSphereCollapse, tetrahedronSphereMap] using h

end DifferentialGeometry.Simplex

namespace DifferentialGeometry.Simplex

variable {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]

theorem tetrahedronSphereMap_class_eq_precompose
    (g : C(coordinateSet ℝ (Fin 4), X)) (x : X)
    (hg : ∀ p ∈ boundary (Fin 4), g p = x) :
    (Topology.homotopyGroupFreeSphereEquiv 2 x).symm
      (ZerothHomotopy.mk (tetrahedronSphereMap g x hg)) =
      Topology.homotopyGroupSpherePrecompose 2 x tetrahedronSphereCollapse
        (⟦tetrahedronGenLoop g x hg⟧ : HomotopyGroup (Fin 3) X x) := by
  unfold Topology.homotopyGroupSpherePrecompose
  rw [Topology.homotopyGroupToFreeSphere_mk, Topology.freeSpherePrecompose_mk,
    tetrahedronSphereMap_eq_comp_tetrahedronSphereCollapse]

end DifferentialGeometry.Simplex

namespace DifferentialGeometry.Simplex

theorem tetrahedronSphereCollapse_homotopyEquiv :
    ∃ e : ContinuousMap.HomotopyEquiv
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      e.toFun = tetrahedronSphereCollapse :=
  simplexSphereMap_homotopyEquiv_of_isQuotientMap tetrahedronCubeSphereMap
    (Topology.cubeSphereBasepoint 2) tetrahedronCubeSphereMap_boundary
    tetrahedronCubeSphereMap_isQuotientMap tetrahedronCubeSphereMap_fiber

variable {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]

theorem homotopyGroupSpherePrecompose_tetrahedronSphereCollapse_bijective (x : X) :
    Function.Bijective (Topology.homotopyGroupSpherePrecompose 2 x tetrahedronSphereCollapse) := by
  obtain ⟨e, he⟩ := tetrahedronSphereCollapse_homotopyEquiv
  rw [← he]
  exact Topology.homotopyGroupSpherePrecompose_homotopyEquiv 2 x e

end DifferentialGeometry.Simplex
end
end
-- ====== end DifferentialGeometry/Topology/Simplex/TetrahedronSphereCollapse.lean ======
