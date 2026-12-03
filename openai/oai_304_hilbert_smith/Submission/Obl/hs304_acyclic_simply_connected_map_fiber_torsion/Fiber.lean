import Mathlib
import Submission.Lib.HS304HomotopyMaps

namespace Submission.Obl.hs304_acyclic_simply_connected_map_fiber_torsion

open scoped Topology

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- The concrete homotopy fiber, with the product and subspace topologies. -/
abbrev Fiber (f : C(X, Y)) (y : Y) :=
  {p : X × C(unitInterval, Y) // p.2 0 = f p.1 ∧ p.2 1 = y}

/-- The canonical point over a point of the source. -/
def fiberPoint (f : C(X, Y)) (x : X) : Fiber f (f x) :=
  ⟨(x, ContinuousMap.const _ (f x)), rfl, rfl⟩

/-- Projection from the concrete homotopy fiber. -/
def fiberProjection (f : C(X, Y)) (y : Y) : C(Fiber f y, X) :=
  ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- The path recorded by a point of the fiber. -/
def fiberPath {f : C(X, Y)} {y : Y} (z : Fiber f y) : Path (f z.1.1) y :=
  ⟨z.1.2, z.2.1, z.2.2⟩

/-- Paths of paths with fixed endpoints give paths in the concrete fiber. -/
def fiberPathHomotopy {f : C(X, Y)} {y : Y} (a : X)
    {p q : Path (f a) y} (H : p.Homotopy q) :
    Path (⟨(a, p.toContinuousMap), p.source, p.target⟩ : Fiber f y)
      (⟨(a, q.toContinuousMap), q.source, q.target⟩ : Fiber f y) where
  toFun t := ⟨(a, H.toHomotopy.curry t), H.source t, H.target t⟩
  continuous_toFun :=
    (continuous_const.prodMk H.toHomotopy.curry.continuous).subtype_mk _
  source' := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · ext t
      exact H.apply_zero t
  target' := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · ext t
      exact H.apply_one t

/-- A path in the source contracts its own terminal path in the fiber. -/
def fiberSourcePath (f : C(X, Y)) {a x : X} (p : Path a x) :
    Path (⟨(a, (p.map f.continuous).toContinuousMap),
      (p.map f.continuous).source, (p.map f.continuous).target⟩ : Fiber f (f x))
      (fiberPoint f x) where
  toFun t :=
    ⟨(p t, ⟨fun s => f (p (Set.Icc.convexComb t 1 s)), by fun_prop⟩),
      by simp, by simp⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply p.continuous.prodMk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : unitInterval × unitInterval =>
      f (p (Set.Icc.convexComb z.1 1 z.2)))
    fun_prop
  source' := by
    apply Subtype.ext
    apply Prod.ext p.source
    ext s
    simp
  target' := by
    apply Subtype.ext
    apply Prod.ext p.target
    ext s
    simp [fiberPoint, Set.Icc.convexComb]

/-- Simple connectivity of the target suffices to connect each fiber point
to a canonical point whenever their source coordinates can be joined. -/
theorem fiber_joined_point [SimplyConnectedSpace Y] (f : C(X, Y)) (x : X)
    (z : Fiber f (f x)) (h : Joined z.1.1 x) : Joined z (fiberPoint f x) := by
  obtain ⟨p⟩ := h
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (fiberPath z) (p.map f.continuous)
  exact ⟨(fiberPathHomotopy z.1.1 H).trans (fiberSourcePath f p)⟩

/-- The homotopy fiber of a map from a path connected space to a simply
connected space is path connected. -/
scoped instance fiberPathConnectedSpace [PathConnectedSpace X] [SimplyConnectedSpace Y]
    (f : C(X, Y)) (x : X) : PathConnectedSpace (Fiber f (f x)) where
  nonempty := ⟨fiberPoint f x⟩
  joined a b :=
    (fiber_joined_point f x a (PathConnectedSpace.joined _ _)).trans
      (fiber_joined_point f x b (PathConnectedSpace.joined _ _)).symm

end Submission.Obl.hs304_acyclic_simply_connected_map_fiber_torsion
