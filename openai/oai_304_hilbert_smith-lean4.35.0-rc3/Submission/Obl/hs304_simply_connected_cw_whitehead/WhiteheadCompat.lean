-- Adapted from o123 `hs304_cw_integral_em_homotopy_equiv` (this tree), branch x0445,
-- file Submission/Obl/hs304_cw_integral_em_homotopy_equiv/WhiteheadCompat.lean at commit d39704d
-- (session x0445's adaptation; where it adapts LeanPool.WhiteheadTheorem, its own comments say so).
import Mathlib
import LeanPool.WhiteheadTheorem.Auxiliary
import LeanPool.WhiteheadTheorem.Defs
import LeanPool.WhiteheadTheorem.Compressible.Defs
import LeanPool.WhiteheadTheorem.Exponential
import LeanPool.WhiteheadTheorem.RelHomotopyGroup.Defs
import LeanPool.WhiteheadTheorem.Shapes.CubeBoundaryMap
import LeanPool.WhiteheadTheorem.Shapes.MappingCylinder
import LeanPool.WhiteheadTheorem.Shapes.Pushout
import Submission.Obl.hs304_postnikov_mapping_fiber_homotopy.HomotopyInvariance

/-!
Compatibility with the disk definitions in the pinned Mathlib. The disk and disk-boundary
objects there are the same as those used in LeanPool.WhiteheadTheorem, whose Shapes/Disk.lean
cannot be imported because it redeclares these names.
-/
namespace Submission.Obl.hs304_simply_connected_cw_whitehead
open CategoryTheory
open scoped ContinuousMap
universe u

namespace TopCat
abbrev diskBoundaryIncl (n : ℕ) : _root_.TopCat.diskBoundary.{u} n ⟶ _root_.TopCat.disk.{u} n :=
  _root_.TopCat.diskBoundaryInclusion n

-- Adapted from LeanPool.WhiteheadTheorem, Shapes/Disk.lean.
@[instance_reducible] def isEmpty_diskBoundary_zero : IsEmpty (_root_.TopCat.diskBoundary.{u} 0) := by
  unfold _root_.TopCat.diskBoundary
  simp_all only [isEmpty_ulift, Set.isEmpty_coe_sort]
  apply Set.subset_empty_iff.mp
  intro x hx
  have x0 : ‖x‖ = 0 := by rw [Subsingleton.elim x 0, norm_zero]
  simp_all

with_weak_namespace _root_.Submission.Obl.hs304_simply_connected_cw_whitehead
attribute [scoped instance] Submission.Obl.hs304_simply_connected_cw_whitehead.TopCat.isEmpty_diskBoundary_zero

end TopCat

namespace HomotopyGroup
open _root_.HomotopyGroup

/-- Homotopy equivalences induce isomorphisms in the pointed category. -/
theorem isIso_inducedPointedHom_of_isHomotopyEquiv
    (n : ℕ) {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (f : C(X, Y)) (hf : IsHomotopyEquiv f) :
    IsIso (inducedPointedHom n x f) := by
  obtain ⟨e, rfl⟩ := hf
  exact (Pointed.isIso_iff_bijective _).mpr
    (Submission.Obl.hs304_postnikov_mapping_fiber_homotopy.BasepointPath.HomotopyGroup.inducedMap_bijective_of_homotopyEquiv n x e)

theorem isIso_inducedPointedHom'_of_isHomotopyEquiv
    (n : ℕ) {X Y : _root_.TopCat.{u}} (x : X) (f : X ⟶ Y)
    (hf : IsHomotopyEquiv f.hom) : IsIso (inducedPointedHom' n x f) :=
  isIso_inducedPointedHom_of_isHomotopyEquiv n x f.hom hf

theorem isIso_inducedPointedHom'_of_isHomeomorph
    (n : ℕ) {X Y : _root_.TopCat.{u}} (x : X) (f : X ⟶ Y)
    (hf : IsHomeomorph f.hom) : IsIso (inducedPointedHom' n x f) :=
  isIso_inducedPointedHom'_of_isHomotopyEquiv n x f
    ⟨hf.homeomorph.toHomotopyEquiv, rfl⟩
end HomotopyGroup
end Submission.Obl.hs304_simply_connected_cw_whitehead
