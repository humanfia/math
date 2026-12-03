import Submission.Obl.hs304_relative_cube_compression_homotopy_groups.GroupCompression
import Submission.Obl.hs304_postnikov_mapping_fiber_homotopy.FiberConsequences

/-!
# Simple connectivity from relative compression

Compression in dimensions zero and one makes the maps on path components
and fundamental groups surjective. Their source sets are singletons.
-/

namespace Submission.Obl.hs304_relative_cube_compression_homotopy_groups

universe u

/-- Compression of points and loops preserves simple connectivity. -/
theorem simplyConnectedSpace_of_compression {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace X]
    (f : C(X, Y)) (hf : Function.Injective f)
    (hc : ∀ (k : ℕ), k ≤ 1 → ∀ g : C((Fin k → ↥unitInterval), Y),
      ∃ h : C((Fin k → ↥unitInterval), X),
        ContinuousMap.HomotopicRel g (f.comp h) (g ⁻¹' Set.range f)) :
    SimplyConnectedSpace Y := by
  classical
  let x : X := Classical.choice (inferInstance : Nonempty X)
  have hs0 := inducedMap_surjective_of_compression 0 x f hf (hc 0 (by omega))
  have hs1 := inducedMap_surjective_of_compression 1 x f hf (hc 1 (by omega))
  let : Subsingleton (HomotopyGroup.Pi 0 X x) :=
    (HomotopyGroup.pi0EquivZerothHomotopy (X := X) (x := x)).injective.subsingleton
  let : Subsingleton (HomotopyGroup.Pi 0 Y (f x)) := ⟨fun a b => by
    obtain ⟨c, rfl⟩ := hs0 a
    obtain ⟨d, rfl⟩ := hs0 b
    exact congrArg (HomotopyGroup.inducedMap 0 x f) (Subsingleton.elim c d)⟩
  let : Nonempty Y := ⟨f x⟩
  let : PathConnectedSpace Y := pathConnectedSpace_iff_zerothHomotopy.mpr
    ⟨inferInstance, (HomotopyGroup.pi0EquivZerothHomotopy
      (X := Y) (x := f x)).symm.injective.subsingleton⟩
  let : Subsingleton (HomotopyGroup.Pi 1 X x) :=
    (HomotopyGroup.pi1EquivFundamentalGroup (X := X) (x := x)).injective.subsingleton
  let : Subsingleton (HomotopyGroup.Pi 1 Y (f x)) := ⟨fun a b => by
    obtain ⟨c, rfl⟩ := hs1 a
    obtain ⟨d, rfl⟩ := hs1 b
    exact congrArg (HomotopyGroup.inducedMap 1 x f) (Subsingleton.elim c d)⟩
  exact hs304_postnikov_mapping_fiber_homotopy.HomotopyFiber.simplyConnectedSpace_of_pi1_subsingleton
    Y (f x)

end Submission.Obl.hs304_relative_cube_compression_homotopy_groups
