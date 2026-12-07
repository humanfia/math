module

public import Mathlib
import all LeanPool.HopfProblem.Hurewicz.SecondHurewicz

/-!
# Homotopy extension for the literal Mathlib cube boundary

This is a public wrapper around the dimension-general simplex HEP and
simplex/cube homeomorphism in the pinned `LeanPool.HopfProblem` module.
-/

public section

namespace Submission.Obl.hs304_odd_sphere_telescope_groups

open scoped unitInterval Topology
open Mathoverflow1973
open SecondHurewicz.SimplyConnected

universe u

theorem cube_boundary_homotopy_extension {X : Type u} [TopologicalSpace X] (n : ℕ)
    (f : C(Fin n → I, X)) (h : C(I × (Cube.boundary (Fin n)), X))
    (h₀ : ∀ z : Cube.boundary (Fin n), h (0, z) = f z.val) :
    ∃ H : C(I × (Fin n → I), X),
      (∀ z, H (0, z) = f z) ∧ ∀ (t : I) (z : Cube.boundary (Fin n)), H (t, z.val) = h (t, z) := by
  let e := HigherHurewicz.simplexCubeHomeomorph n
  let b : C(SimplexBoundary n, Cube.boundary (Fin n)) :=
    ⟨fun z => ⟨e z.val, (HigherHurewicz.simplexCubeHomeomorph_boundary_iff n z.val).mpr z.property⟩,
      by fun_prop⟩
  let eC : C(FirstHurewicz.Simplex n, Fin n → I) := e
  let f' := f.comp eC
  let h' := h.comp ((ContinuousMap.id I).prodMap b)
  have h'₀ : ∀ z : SimplexBoundary n, h' (0, z) = f' z.val := by
    intro z
    exact h₀ (b z)
  let H' := extendBoundaryHomotopy f' h' h'₀
  let eInv : C((Fin n → I), FirstHurewicz.Simplex n) := e.symm
  let H := H'.comp ((ContinuousMap.id I).prodMap eInv)
  refine ⟨H, ?_, ?_⟩
  · intro z
    change extendBoundaryHomotopy f' h' h'₀ (0, e.symm z) = f z
    rw [extendBoundaryHomotopy_bottom]
    change f (e (e.symm z)) = f z
    rw [e.apply_symm_apply]
  · intro t z
    have hz : e.symm z.val ∈ simplexBoundary n :=
      (HigherHurewicz.simplexCubeHomeomorph_symm_boundary_iff n z.val).mpr z.property
    change extendBoundaryHomotopy f' h' h'₀ (t, e.symm z.val) = h (t, z)
    rw [extendBoundaryHomotopy_boundary f' h' h'₀ t _ hz]
    change h (t, ⟨e (e.symm z.val), _⟩) = h (t, z)
    congr 1
    exact Prod.ext rfl (Subtype.ext (e.apply_symm_apply z.val))

end Submission.Obl.hs304_odd_sphere_telescope_groups
