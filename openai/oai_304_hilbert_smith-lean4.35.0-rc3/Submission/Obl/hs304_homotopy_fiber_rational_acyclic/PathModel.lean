import Mathlib

/-!
The mapping-path replacement with the compact-open topology.  All maps and homotopies
are given explicitly, so the strict fiber has exactly the topology in the obligation.
-/

namespace Submission.Obl.hs304_homotopy_fiber_rational_acyclic

open scoped ContinuousMap
open CategoryTheory AlgebraicTopology

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- The mapping-path replacement of a continuous map. -/
abbrev MappingPath (f : C(X, Y)) :=
  {p : X × C(unitInterval, Y) // p.2 0 = f p.1}

/-- The concrete homotopy fiber, with its subspace topology. -/
abbrev HomotopyFiber (f : C(X, Y)) (y : Y) :=
  {p : X × C(unitInterval, Y) // p.2 0 = f p.1 ∧ p.2 1 = y}

/-- Projection to the original source. -/
def mappingPathProjection (f : C(X, Y)) : C(MappingPath f, X) :=
  ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- The endpoint projection of the mapping-path replacement. -/
def mappingPathEndpoint (f : C(X, Y)) : C(MappingPath f, Y) :=
  ⟨fun p => p.1.2 1, (continuous_eval_const 1).comp
    (continuous_snd.comp continuous_subtype_val)⟩

/-- Constant paths include the original source in its mapping-path replacement. -/
def mappingPathInclusion (f : C(X, Y)) : C(X, MappingPath f) where
  toFun x := ⟨(x, ContinuousMap.const _ (f x)), rfl⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_id.prodMk (ContinuousMap.continuous_const'.comp f.continuous)

@[simp] theorem mappingPathProjection_inclusion (f : C(X, Y)) :
    (mappingPathProjection f).comp (mappingPathInclusion f) = ContinuousMap.id X := rfl

@[simp] theorem mappingPathEndpoint_inclusion (f : C(X, Y)) :
    (mappingPathEndpoint f).comp (mappingPathInclusion f) = f := rfl

/-- Shortening each path towards its initial point contracts the added path direction. -/
def mappingPathContraction (f : C(X, Y)) :
    ((mappingPathInclusion f).comp (mappingPathProjection f)).Homotopy
      (ContinuousMap.id (MappingPath f)) where
  toFun z := ⟨(z.2.1.1, ⟨fun s => z.2.1.2 (z.1 * s), by fun_prop⟩), by
    simpa using z.2.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · fun_prop
    · apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun z : (unitInterval × MappingPath f) × unitInterval =>
        z.1.2.1.2 (z.1.1 * z.2))
      fun_prop
  map_zero_left p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · ext s
      change p.1.2 (0 * s) = f p.1.1
      simpa using p.2
  map_one_left p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · ext s
      simp

/-- The mapping-path replacement is homotopy equivalent to the original source. -/
def mappingPathHomotopyEquiv (f : C(X, Y)) : X ≃ₕ MappingPath f where
  toFun := mappingPathInclusion f
  invFun := mappingPathProjection f
  left_inv := by rw [mappingPathProjection_inclusion]
  right_inv := ⟨mappingPathContraction f⟩

/-- Identifying the strict endpoint fiber with the concrete homotopy fiber. -/
def mappingPathFiberHomeomorph (f : C(X, Y)) (y : Y) :
    {p : MappingPath f // mappingPathEndpoint f p = y} ≃ₜ HomotopyFiber f y where
  toFun p := ⟨p.1.1, p.1.2, p.2⟩
  invFun p := ⟨⟨p.1, p.2.1⟩, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The mapping-path replacement preserves simple connectivity of its source. -/
theorem mappingPath_simplyConnectedSpace (f : C(X, Y)) [SimplyConnectedSpace X] :
    SimplyConnectedSpace (MappingPath f) :=
  (mappingPathHomotopyEquiv f).symm.simplyConnectedSpace

end Submission.Obl.hs304_homotopy_fiber_rational_acyclic
