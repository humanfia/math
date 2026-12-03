import Submission.Obl.hs304_postnikov_mapping_fiber_homotopy.FiberConsequences
import Submission.Obl.hs304_postnikov_mapping_fiber_homotopy.BasepointPath

/-!
Original work from o029, session x0165, commits 8e0acde and dc89936.
The allowed pinned-source adaptation in BasepointPath retains its own attribution.

# The homotopy part of a connected-cover step

Once a map to an Eilenberg--Mac Lane target has been constructed and is an
isomorphism on the first nonzero homotopy group, its path-model fiber kills
that group and preserves all higher groups. The conclusion includes every
basepoint of the fiber. No Postnikov or finite-type homology existence is assumed here.
-/

namespace Submission.Obl.hs304_postnikov_mapping_fiber_homotopy

open scoped Topology unitInterval

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The homotopy-fiber construction performs one connected-cover step. -/
theorem connected_cover_homotopy_properties (r : ℕ) (f : C(X, Y)) (x : X)
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (hX : ∀ i : ℕ, i < r → Subsingleton (HomotopyGroup.Pi (i + 2) X x))
    (hY : ∀ m : ℕ, m ≠ r + 2 → Subsingleton (HomotopyGroup.Pi m Y (f x)))
    (hf : Function.Bijective (HomotopyGroup.inducedMap (r + 2) x f)) :
    SimplyConnectedSpace (HomotopyFiber.Fiber f (f x)) ∧
    (∀ (w : HomotopyFiber.Fiber f (f x)) (i : ℕ), i < r + 1 →
      Subsingleton (HomotopyGroup.Pi (i + 2) (HomotopyFiber.Fiber f (f x)) w)) ∧
    (∀ m : ℕ, r + 2 < m + 1 →
      Nonempty (HomotopyGroup.Pi (m + 1) (HomotopyFiber.Fiber f (f x))
        (HomotopyFiber.basepoint f x) ≃* HomotopyGroup.Pi (m + 1) X x)) := by
  have hs₂ : Function.Surjective (HomotopyGroup.inducedMap 2 x f) := by
    by_cases hr : r = 0
    · subst r
      exact hf.surjective
    · let := hY 2 (by omega)
      intro a
      exact ⟨default, Subsingleton.elim _ _⟩
  have hF := HomotopyFiber.simplyConnectedSpace_fiber f x hs₂
  refine ⟨hF, ?_, ?_⟩
  · intro w i hi
    let := hF
    have hbase : Subsingleton (HomotopyGroup.Pi (i + 2) (HomotopyFiber.Fiber f (f x))
        (HomotopyFiber.basepoint f x)) := by
      obtain hi | rfl := (Nat.lt_succ_iff.mp hi).lt_or_eq
      · let := hX i hi
        have hs : Function.Surjective (HomotopyGroup.inducedMap (i + 3) x f) := by
          by_cases he : i + 3 = r + 2
          · rw [he]
            exact hf.surjective
          · let := hY (i + 3) he
            intro a
            exact ⟨default, Subsingleton.elim _ _⟩
        exact HomotopyFiber.subsingleton_pi_fiber_of_surjective f x (i + 2) hs
      · let := hY (i + 3) (by omega)
        exact HomotopyFiber.subsingleton_pi_fiber_of_injective f x (i + 1) hf.injective
    let := hbase
    exact BasepointPath.HomotopyGroup.subsingleton_at_all_basepoints (i + 2)
      (HomotopyFiber.basepoint f x) w
  · intro m hm
    let := hY (m + 1) (by omega)
    let := hY (m + 2) (by omega)
    exact ⟨HomotopyFiber.projectionPiMulEquiv f x m⟩

end Submission.Obl.hs304_postnikov_mapping_fiber_homotopy
