import Submission.Obl.hs304_homotopy_fiber_rational_acyclic.PathModel

namespace Submission.Obl.hs304_homotopy_fiber_rational_acyclic

open scoped ContinuousMap

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- A path from the image of a source point to the chosen target is a fiber point. -/
def fiberPointOfPath (f : C(X, Y)) {y : Y} {a : X} (p : Path (f a) y) :
    HomotopyFiber f y := ⟨(a, p.toContinuousMap), p.source, p.target⟩

/-- The distinguished point of the homotopy fiber over `f x`. -/
def homotopyFiberBasepoint (f : C(X, Y)) (x : X) : HomotopyFiber f (f x) :=
  fiberPointOfPath f (Path.refl (f x))

/-- Projection from the homotopy fiber to the source. -/
def homotopyFiberProjection (f : C(X, Y)) (y : Y) : C(HomotopyFiber f y, X) :=
  ⟨fun p => p.1.1, by fun_prop⟩

/-- A homotopy of paths with fixed endpoints is a path in the homotopy fiber. -/
def fiberPathOfHomotopy (f : C(X, Y)) {y : Y} {a : X}
    {p q : Path (f a) y} (H : p.Homotopy q) :
    Path (fiberPointOfPath f p) (fiberPointOfPath f q) where
  toFun t := fiberPointOfPath f (H.eval t)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_const.prodMk H.toHomotopy.curry.continuous
  source' := by rw [Path.Homotopy.eval_zero]
  target' := by rw [Path.Homotopy.eval_one]

/-- Move a source point along a path while retaining its image's remaining path to the basepoint. -/
def fiberPathToBasepoint (f : C(X, Y)) {a x : X} (p : Path a x) :
    Path (fiberPointOfPath f (p.map f.continuous)) (homotopyFiberBasepoint f x) where
  toFun t := ⟨(p t, ⟨fun s => f (p (Set.Icc.convexComb t 1 s)), by fun_prop⟩), by simp⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact p.continuous
    · apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun z : unitInterval × unitInterval =>
        f (p (Set.Icc.convexComb z.1 1 z.2)))
      fun_prop
  source' := by
    apply Subtype.ext
    apply Prod.ext
    · exact p.source
    · ext s
      simp [fiberPointOfPath]
  target' := by
    apply Subtype.ext
    apply Prod.ext
    · exact p.target
    · ext s
      simp [homotopyFiberBasepoint, fiberPointOfPath]

/-- A simply connected target makes every point in the based fiber accessible from its basepoint. -/
theorem homotopyFiber_joined_basepoint (f : C(X, Y)) (x : X)
    [PathConnectedSpace X] [SimplyConnectedSpace Y] (z : HomotopyFiber f (f x)) :
    Joined z (homotopyFiberBasepoint f x) := by
  let p : Path (f z.1.1) (f x) := ⟨z.1.2, z.2.1, z.2.2⟩
  let q := PathConnectedSpace.somePath z.1.1 x
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic p (q.map f.continuous)
  exact ⟨(fiberPathOfHomotopy f H).trans (fiberPathToBasepoint f q)⟩

/-- The based homotopy fiber of a map from a path connected space to a simply connected space
is path connected. -/
theorem homotopyFiber_pathConnectedSpace (f : C(X, Y)) (x : X)
    [PathConnectedSpace X] [SimplyConnectedSpace Y] :
    PathConnectedSpace (HomotopyFiber f (f x)) where
  nonempty := ⟨homotopyFiberBasepoint f x⟩
  joined a b := (homotopyFiber_joined_basepoint f x a).trans
    (homotopyFiber_joined_basepoint f x b).symm

end Submission.Obl.hs304_homotopy_fiber_rational_acyclic
